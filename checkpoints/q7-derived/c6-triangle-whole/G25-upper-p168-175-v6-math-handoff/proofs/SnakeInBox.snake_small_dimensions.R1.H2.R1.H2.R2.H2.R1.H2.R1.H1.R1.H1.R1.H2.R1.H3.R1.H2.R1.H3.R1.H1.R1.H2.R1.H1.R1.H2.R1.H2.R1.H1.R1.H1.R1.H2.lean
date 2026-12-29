import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x69b5a6c0cd1a6869742320659a6f0649a69699eb81adeeb71ad9eb59ad22b3b3da4f6a3ee4f6c574d5b862158df56fd76a61ecf033ba0ef45ffcefbad1eb3a320d3003256b6f27f92c04f5527ead15196acdc3c60f0d31a08a11924640226acd43b132d03b02920219172c1f40e2447a else (if page < 2 then 0xadb5cbcaf0ab8f5c01c967265d73af06bafae3ab6b52f14b852e54bb5351c08533dc015345c034fb13fb4fe1b504b812df4bb92e9aebab8dad32b3e3c5cf146fb4f153cb0f163830dff3829b436ba1c906b99b3e6f61adf6b79b396ce2b8cadceb4b6f785a717905e36fd1bd71221a70 else 0x8fb23c88fde3cd8f927969e527939b4679987261c69e46702824e703824a08f8d3e34e8caa3368b2a49286da58086ce12d923a128925e48f81e248d81de23b84661188b1a2c18b0223e890223a8616184847e1218481f9181119be66fd9ca00059cbaf3abc4aecab91ae1eb50af2eb90)) else (if page < 5 then (if page < 4 then 0x954655b954254e956241d907e41990722ba6e45c217091c23708225589529c2a7029bf894a1d28746a0aa81a9bca6ea9b9a6ce9d9a745a826a2da8a6a226636915a436931a446922632a03662e98fa81398c2893a026644a05a631a27e80ba40663da04a8925f0a58b5a1168e926a3d4 else 0x78a9e0877adde77695d947631d8075d1d5a74b9ce37331cc072b5c9a71edc456d4daf4647989a5df1638587d4dc4ff53304bc11ad4520f33383cccf3168a5d2734893179c48c0f4033a08dc19ca67699ea692ab3a69aaeea46a91ca49ea96aa228aaa2ae8269f8aa51a93ea50995ea28) else (if page < 6 then 0x50613934e453894de13764dd13724dc535f4d5933d4cf1247490123e48f123b48d923348b12274895223487d21c48251ff47b91eb47a51c7432909b3a7ce9d3a70e923a18e853a10e833a08e7e39f0e7b39e8e3e38ace2934d4d183434d0b3418cfb24e092c24a490c23fd994a6b5a5b else 0x60c18244cd096423108b23303b608b421a0610167052813fb02abfc76e1daf73e5cf76db5b696d89b606cadb2a6ca1b256c89b206b3dacc6b2daca6b25ac66b15ac46b09abc6ae9ab96ae1ab76abdaad6aadaaa6a8d7a45e517935e3d78a59a965b5161447511543d50e943950dd435))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xa985f819f4e94a97ae7d2a3e28f794f252494ee531910e465916e45f9b668e291766d7a1ca86f9b3a4567f2645386d219d866a18b8626186825607c7fbdfa5813df9a7e2dde3776932f4cb51a969ecccd332dcb82970a5a049188437dd3e05f9176f4b316b427009c545009c458cd631 else 0xafeebfaafdebf6afd6bf4afcebf2afc6bef01024bd05d4f488a9603aa3005178a9aa32a800f95278a3f951ea9ef9110e4351e43f75659023407959b8c11adcabaa7a39e8aad7ab569e0a77a6daa7369cca72eacbaafeabb9646a93963ea91a82e4a6a7764a5a9ee9c9a7229c7a9e2a65) else (if page < 10 then 0x74d6c009180ec33611fc18ac62a300e9e423ee231f8761e727ef8ff287753c956c14c555f9bfc42b18cdaff4f1b52fc00c40e20603af603841dc01122e401800796a6519939e492d7da747dc526f3dd6175a5d477519cb271a5c686cd5dcd01c5ad678069766ee1e25786ac09b012c03 else 0xa5de979a5f294380620e383d21749e2a22fa35a8d895c6aa0a50a9e58319c9e966a59c82822a2843a0c782c609f876609e829668e9a4a0cc89f627189ca28c83869e69c6a717a786a15797a7ac8366a97802a8d5343804301811085c954c402e2932611d4744ad979f32291f56d34c86)) else (if page < 13 then (if page < 12 then 0x5d1fda83b691586841c35de20d1a20e02f80ca16880d1f56aa3615980a2a5fa484f8e26e0dc956114ac29623fa4070ddf9e1e11089a587561b055f013902140b10e744284370b582d111058c613e451856a159d567c57189803f989ba0c37eaa9299f7e60e983e7f8984a7f99216694 else 0x5f1dfe10b410dfb014095100440074cdaa4711893d7772c083dad8b76fa45316f9251172849ea8041d5d37194117521bd06cd9b374e8124d6f457dc5aa14686b611d973a9cae31c5c4b7211c5561b8c9785a5fb6803125159d9fcd43ec3ba458c2d960b10e45d120d3481a37687f509e) else (if page < 14 then 0x4efca014a69ac873944234b60e07820d2428ee246805f9dc233a5dbc50f9667139008a53a856e53a0f47151055e146859340f4f4e37485204b590013ae02d74449b9906313cd960e1fc6f954cb82dddc9572dd34b00493e0eed1a381a932a713dd1d6fa1c5874f0e766ad5ab661d1bfb else 0x3d996bca789c80756dbe0ab1c19fa30569663ed7c563f200e63e57529ada14d6f6dc7e8ea634917996a966626644cc41a1a9b4f13371168f15300bf8e2e26c1124fa35fd55625598ffc51cd2bd453d1af8ae4ec13fe98bb8cc54c36fe81029c4df5c74e4fba43a04f53e892811068434)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x36c9ff54c18c7d364a99413e2ac566c04046aa541d3e14f7c9818f0c23cd405148dbfe405102b8e5444ba2f8f7f90a8a8063c98f06cb1d0f3abcd854225e3c6241d3d99360ec5732071a36c59b24144eb57f23b53cfe3fc95c88f6088dc198288f12145a4bc57fe34883744e58d2ea6f else (if page < 17 then 0x7c9cf9e5169e9178fa01b7ac29507ac88ca7ac5e305b7217846ca0d482be19263000c062798aba59973d158c5a6380a3ef15aaa6050c5bd345263de739988e95a55fe57e9bbe80a5b6c15399c73cb54af15f23474fca28a3e527884b6e0b510f8f5891ea934772e6150661d30a4fe6cd else 0x94be960688d2d71091bf855a0dac4b64c63a61e9587a614cc5335a3f49526be969630966e13f577fe99876d233376d5fb33a80d7773f1d013fa128285ee01e8531fc0288440a8d31e498e86a297a3a27c7681e4e692a42c5254dcf6948ed489be6ec5ee9f5894f625a7989e43a96def5)) else (if page < 20 then (if page < 19 then 0x7d565398c3d2b977221aca4d90188cc172d3e71cf17dc1bcd066c00b3fd5e6e55829525dcdbe24054fed7b98fe0586de85886e369624dd64aff9cedaae9f3908b9d5e06c82ea942408e163c0893fb80ff9ba8c984ae80fe6fb8f414028f463d59f197951e0710b91045fb5e7c7b742c7 else 0x73a5f739fbdf5774ca60290c1a85956a86ea97a53fa0a628b7dde659a27aa3c928e7e17759dd5a8f665aa926823994ea5aaade8ad3f2e35888de3557eba21624fd09458ed7774bfc4f3953d2b7561d4f37cf58ef63840e004616204b553c56805a0c68f94018a357bb6d596819989c86) else (if page < 21 then 0x8d595fb58129083c7dd77afba0da37a2bed43892e878da2b27f6601a8ca5b797a3dbbf03863457b69fba7ee6537897ded28971fa77c29ecd147287a7a21e8d588567c02e8c8402a1d3f7b7df037da5f4c8d35b7da4f2957a2e68a37ca2546a559e397a9a4f8870da0e4b19ea96df2684 else 0x785685e744288d3739bda0b25bf26f2c19e8e6e41215158489ea0f6d7565561623cf1a0fd9dc073ecec231e4cce6dd1332a6099c3680dbb5832d9c1671297f68364d3066a1f3553155b6e8cf4d5a798f46ed1f099bd8fa979c155d3cf60ae8081609573a5968d415d057e15cd5f55fb5))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x2399c823cbe1fa638216461fd54171cdceb74358e971f45997385d9f8f8dba910d988c16692b55db1eb37ab688f9649b126421b1454ca9628a16a3619117f0573dda444e989b79e9dcc5a568bb5ea259797a018e591d6894708f273c4451f0c0857695b278416a19fe5ae29954a79ddf else 0x6b756ac3e1e3533dedbca14fdba8741153156953c2874d8ed3e20f993e7417f6ebd7d17ad1df37b61fbd550cf9f3fcd57c3e0176d3d0e4a05264f426860f440bb528a6d9ccf00c2de409ea9dbe288d73aa79191980352cb69e289a63c5e0da1b60c963768070cf632d59d617ca4d57b9) else (if page < 25 then 0x283d8946751d0501059cf13f205898940023e30ff75de692d40a2264376e7b068c65266809f501499dc77705acd770c0a5675a53416b555003067649531d1b7b9188d47ed5369631538547d4f14aad2af4b512ae93d8fff94ae5108d692b17541e7b4f1c97a66f4e11370dedc3de633d else 0x600e3208c8632482ea11e8cfe4f953815853272322539c45e819de6154a6270702d118440cf8b68ad4a2167c0667a6e0236baa09d844625e81a646d85cdc0e7b3e17632521da944dece80c6151850236e58aa10479fde4d79be0b974663d08d4a33c6ad226306762aa57e68977ec9ed5)) else (if page < 28 then (if page < 27 then 0x6a958837dc8c5c37b99ed54499f43c414b431b4da63d6d4716794a3c07005693c3457fa244ed63b5cf1956f23c58f992a35efa3ce4ad03b542b406e3da0eec52f5643413a32566959e049e42d44b9235b183c6118c9e52c43c953a7b46332677d9e38c1d102938d27756b5fd573b2512 else 0x63aa8883fd95537eed3bca2315486fd95237bcceeb5568f70620239c53b5c0662d54ee54e553768bd51c044cc6c4e854ba546a3975635fbf7bdc10353d19fb496d2aca299f4099dd849547a3aa57595ca640d5dc7aa18f3635e3e57bee8fa184098949ecfab53ddfff48412a66369367) else (if page < 29 then 0x14d4dec54b9591672434f546cee1368167066ec53402ac2c54a41a29686d605638d5d557f55f1552e1807a9154e554a26d3e5d2a54f115903478f403eb93bd3cf927a8f458578e755925621276551e36454f9df154158895464fac53d955c8d9927152c8faa3bb5eef3ebcee7666d504 else 0x2c0e5b398a1629454a628d1d047455226785ed7547588636619968100d883784dab3b552a968a84324068525678946f8d00f18)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5bf59db27a2ba454ac532ae90f3192ad538880eba408eeba4ae92ba4ae92ba4ae92160ae92ba45434531ae919b953e951267ceba47dc5531ae92ba4ae92ba4ae919c3571a1768b62ba47c2807793019ec36acecc88a6ba48bc62f2ae92ba43cc22fc0000d8653999f25404fbc456d9ed else (if page < 2 then 0xae92ba4ae92ba4ae916fcae92ba4ae92ba4ae9052bae92ba4ae92ba4ae90109ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4378eba4ae92ba4040eba4ae92ba4ae92ba410c2ba49416ba4ae92ba4ae90540ae914fbae914e4514e2f6669999fae9041cae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba44a42ba47d62ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba44012ba4ae92ba4ae92ba4ae92ba4ae919f5ae90ed7ae92ba4ae92ba4ae92ba4ae92ba4)) else (if page < 5 then (if page < 4 then 0xae92ba4ae92ba44e92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba478f2ba4ae92ba4ae92ba4ae91024ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae91291ae91616ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae90efaae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4) else (if page < 6 then 0xae92ba4ae92ba43eeeba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae90ecbae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba40422ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae9129eae92ba44986ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba47abeba4ae92ba4ae92ba46f4aba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae91521ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae91598ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba43bdeba4ae92ba4ae92ba4) else (if page < 10 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4545eba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4)) else (if page < 13 then (if page < 12 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae90fbaae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0x7c96ba4ae92ba4ae92ba4ae92ba4ae92ba453c2ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4) else (if page < 14 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae914fdae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else (if page < 17 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4)) else (if page < 20 then (if page < 19 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4) else (if page < 21 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4))) else (if page < 26 then (if page < 24 then (if page < 23 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4) else (if page < 25 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4)) else (if page < 28 then (if page < 27 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae90533ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4) else (if page < 29 then 0xae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4 else 0x2ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4ae92ba4)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x36814409a045ba0510268116c812408a009d20590248116c812408e0459e049023801f140aa045002e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b40040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e004140060020008203c01c00c00418208102080c704082039018e0820408203dc1040810407f8204101f80c70408203f01ce0810407e03dfe04101f807e080fc05e01f8203f01b807ff810407e03b8203f01d807e7611f9d8476740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a6e12f9b02d807c03801b80c804c016e204101880a78810406202d8203101680a65e11fde02f015809e5a11dd602f015802fb01680ac017ac05e02d015e7014809c00f9c06e029013e701780a404f780a404e0078f8477b00e806c017d807c03a01bf807403600bae03700f805eb807c02e0079e02f00f803e7807c01e0079e01f007802e680b403a00d,0xbfe0bd00ba20b740b460b180aea0abb0a8c0a5d0a2e09ff09e909d309bd09a70991097b09650901089d083907d507a607770748071906ea06bb068c065e0630060205d405a60590057a051604b2044e043803d403a60378034a0334030602f002c2029502670239020b01dd01b0019a016d0140011400e600b8008a005c002e0000) else (if page < 2 then (0x2fa12dfe07b035816ef2161bc8507f81dc0ae037f2077033815ff81e40ee057fe07903b819ee2161b8853ee2141b884b7f81bc09e02fde06702780bf781ac09e02fe206f02780bff81c40de02ffe071037813f881bc0ce02fe206f033813f881bc0d602fe206f035813f881b409a02dfa07103680b7881b40d602de206d0358137c81a4092029e206902480a7c81c40d2029e206903380a6c214fb08506c211fb08477f817c09e01fbe057027807ff817c0ae04fbe05b027807ff81840be01fc205f027807fe81840ba01dc205d0268077081740b601dc205d02d8137c81840b2049f206102c815f081640ae049e20610288137881840a204fe205102781270814409e049e205102781370814409e04da785069e12fa7847f881bc0a204fa703380dc05e028013c08c00ecf037813c01f9e05f027803f3c0de05f027e7817c0a204fda04d02280376817409a045,0xa6a0a540a260a1009fa09cc099e09700942092c0916090008ea08bc088e08600832080407d607a8077a074c071e06f006c2069406660638060a05dc05ae05980582056c0556052804fa04cc049e04700442041403e603b8038a035c032e030002d202a402760248021a01ec01d601c001aa017c011800e900ba008b005c002e0000) else (0xc105882b4123620ad0548247041620af048d882bc152091b105782b41237e0b105782afb41620ad055de82c415a0abb105682ac14bd60bb05782aeec15e0ab045d782b415608bbb05782b41577e0b7057829f9c15e0a7043f382dc15e0a7b7057829c10f5e0a9053821f84142099048e08284132091a104e82641234209f04c8246fc13e097047df827c136097db05d826c117b60bb04f826f6c13e09b045dc826412e089d9050826412f3209704a8226fc16e09f04beb82dc132097b704c825c10fae09f04c825e7c132097043d8828412208dd104882341136209104682273c15e091047e7827c12208faf04f824411f620ad04882373415a091046e6827412208dcd04882341175a091046822e84132091044e48264122089a904c824411332091044821664122089043c081c40c20418103c8184083020790388106040fa061020c081f40e2041bf85e6fe161bf853efe141bf84eefe11fbe85c6fa141,0xaf80ac90a9a0a6b0a3c0a0d09de09af09800951092208f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d010e00df00b0009a0084006e00580042002c00160000))) else (if page < 5 then (if page < 4 then (0x1f20d90648267e41c20d904cf08364192099d906b8324133c20d906b8267841a20cd048f0834419e091d10678324123a20cf0668247b81bc0d0067832818c08ede068033c1940c6047013b7c19e0cb027f7834419e04fdf068833c09fa20cf065813fb419a0c5046ee833418a08ded06e833418bda0d10668317741a20cd062e6832c18a08deb067832c117b60cf065822fac1b60cf065ed833c19a0cbe906c832418bd20d10648317641a20c9062f4832418e0c5e706b833c18fae0cf064831f9418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00504041820b1020e082f416204180830417e041c105f82c4083820bf05e8107fc17e0af04fff82fc16e0afbf05b82bc13ffe0bf05d827ffc17e0bb057df82ec15e09fff05f82ec16f7e0bb05b82bffc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bdf02f01760b20550268075f60bf05d826ef81700b7059029812c036f605f02e016e0b204b00dafc16e0a704be082c4152091,0xcad0c7e0c4f0c200bf10bc20b930b640b350b060ab00a5a0a2b09fc09cd099e096f0940091108e208b308840855082607f707c80799076a073b070c06dd06ae067f0650062105f2059b056b053c050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be018f0139010a00b4005e002f0000) else (0x808207ec0f7ee077f503af781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d702bea8157440a39a04dc9024df80fef407b72039b3019d880c6bc05f5a02dab015d480a69c04f4a0259f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e00785002c041fa0e1060c041fe0e1060c041fe0f9060c041fe0f9070c041fe0fd060c041fe0fd07cfd83ac1b60bbff07d836c177fa0fb07582effc1fa0fb06dfc83dc1d20d9f7073835c16ff20f706b82dffc1de0cf057f683ac19a0ad8083841b20d1e106e83641a3c20df06c8347fc1be0cf04ffe83741b60cd,0x750073a0725071006fb06e606d106bc06a70692067d06680653063e0629061405ff05ea05d505c005ab05960581056c05570542052d0518050304ee04d904c404af049a04850470045b04460431041c040703f203dd03c803b303830353032302f302c3029302640235020601d701a80179014a011b00ec00bc008d005e002f0000)) else (if page < 6 then (0x1e00ba05701c007402efe07802b00fc0700167c03c015807803800b3c01c00ac0380180059fc0c805601f809002cf806402b00f004801678032015807002400b3381900ac0270120059980c8056013009002cc805d02b009003a0166402d815804801b00b33015c0ac02600b8059900ae056012005c02cfe07c02a00fc0780147f03c015007e03800a3e01e00a803c01c0051fc0e005401f80c0028fc07002a00f806001478038015007003000a3f819c0a803f0138051f00cc05401e0098028fe06402a00fc0480147c032015007802400a3c01900a80380120051c00c80540180090028cc06402a00980480146402e815004801d00a32016c0a802400d8051e00ae05401c005c028ce05702a009c02e0146402b815004801700a3c01580a803800b0051e00ce0380138047e00ac03800b0047fc0f004f01f80e001ef807802780f007000f7802780e607000f78038013c070030007bf819809e03f013003df80cc04f01f009801ef806602780f004c00f78033013c070026007b8019809e030013003dfc0c804f01f809001ef806402780f004800f78032013c070024007b8019009e030012003de00ac04f01c005801ef005402780e002800f6702a013c04e014007bc016c09c03800d8039e00ac04e01c005801cfe05402700fc02800e7c02a013807801400733015009c02600a0039e009c038008c039fc0f003f01c0027e00ce0380138027f00c803c0120027e00ac03800b0027e00a803800a00279e0c5060813c08a041e283138a044,0x1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e0845080907cd0784073b06ff06b6066d062405db05920549050004b7046e042503dc0393034a030102b8026f022601dd01a10165012900ed00b10075002c00160000) else (0x2d012801690128016d0148096b011ce023940477009d601b005c7013801e700b801e2809400b1402a0058a00d002c50048017a01cb7611abff81f80f003f01f00e1fc0f003f01cc0e1fc0f007001f80e0060f807803800f00700307c03380f00730277c03c019c078038013be01c00ce03c018009de00e006701c00c004efe07803300fc0700267e03c019807c0380133e01e00cc03c01c0099fc0e006601f80c004cf807003300f00600267803801980700300133f819007e0398123f81e00c803f01c0091f80f006401f00e0048f807803200f00700247803200e60700247f038019007e0300123f01c00c803e0180091f00e006401e00c0048f007003200e00600247f033819007e0270123e019c0c803c01380919c0c80398138091e00ce06401c009c048e006703200c004e0247f033019007e0260123f01980c803e0130091f00cc06401e0098048cc06401cc098048e006603200c004c0247f03c017407e03800ebe01980ba03c0130075e00cc05d01c009803af806402e80f004801d66032017404c02400ebf81e00b603f01c006de00cc05b01c0098036fe07802b80fc0700177f033815c07e02700bbe019c0ae03c013805dfc0cc05701f809802ef006602b80e004c01770033015c06002600bbf81900ae03f012005df00c805701e009002e,0xf220f020ee20ec20eaf0e9c0e890e770e570e360e160df50dd40db30d920d7a0d620d190cdd0c940c4b0c0f0bc60b7d0b340aeb0aa20a590a1009c7097e094208f908b00867082b07e207990750070706be0675063905f005a7055e051504cc0490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x6b8357901a80cc0640314109fa0bd056fe830417b820bd04ee082f415bfa0bd05de082f4177f20b904cdc82a4133820b904cdc82dc133e80bc05c02c8148094f504ad28256f412b7a0a5bd05cd98256cc14b720b3bb05b82ceb41520a5d504c82566412a0859d04c8256ac13608bab047822e6c11e08bcb046822eac11a08b9b046822f1c14e087a704b821f1414a085c504682162c10f1608587042fd03c81d7d81cfd81ac057b40d602bd2067013ed0328117d816c037740b601bf605d02df702b805ec815c02f4403201500980480228013e810407b0407a01d8203d016c101e80efc8104073040720298203901bca015e402bc8097300af2033ec06e033,0x7fb07e6079d077b07590737071506f306d106af068d066b0649060005eb05d605c105ac05970582056d05580536051404f204d004ae048c046a04480426040403e203c0039e037c035a03450330031b02fa02e602c502a4028302620241022001ff01de01bd016601450124010300e200c100a0007f006c00590046003300200000) else (0xd60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa80860420018009b80c104e82681331c02280f004001d00d001680071030810407c03c0148083b81760b0057829811dcc0d6064031c10d0007c83941b00c505c4001840bc05802800f804001f00d003bb817c0b0057829811dc507283378a0e5064d0018008002080f80600208f013c07c02000f806802d00070830417c0bc05c02bc1237004001c40d806102780c005fc50668327d01820bb05b8290129c5056027810a02c00f5c0100071034018409e030017de01f00ec04001f00e805802800cb801e40e206e03401840a0030b002000c205e02e01400416003081780b80580280082e008003881b00d005001854828013209604a02478a04d024fe83e41ebf60eb055f783ac157f60ed075f783b41d7ee0e7063f4839c18fca0c5052fa839418bda0e5062f4839418bd60e7eb072f38397ec1b609bfb06f836f741b609bfb06e836f741b60cbf706b825fdc1ae0c7df06b825fdc1be0d7f506a8317741aa0c5d906a83176c1afb60d5,0xc4c0c340c1c0c040bec0bd40bbc0ba40b8c0b740b5c0b1d0ae10a8a0a2609dd09a1095708da0891086e084b07f4079d073906d506b20669061f05bb054c04e80491043a03e3039a037703550333031102ef02cd02ab0289026702450223020101ec01d701c201a0017e015c013a011800f600d400b20090006e004c002a00150000)) else (if page < 10 then (0x74037681a80cc064e046b1e4066032018a095b002000c2058027812404001fb4c09c00e5b82bc152091042f702f81600af055023bb817c0af055029811d55001400600268033014009c048823811408804250018007102080f80780380106682f013a09a04c8247241600a00488238119980ac04e023c11a084d006282c0140091042d8010006102f01700920450106483141700b005002641280910465c0100071037013c09a030016f803a01800b805702b01520a605200c3ab1c0c0e206f03200bee008003881b80d004d01875638181c40de064027cb80dc03e01800bc0477e04001fc0e606e01f6ec357eec361817c09e01fe80717037813c05fc80e206a03480a40440120050018009c00d006002c013c09c0488238118020b805802a414808f043d0018008002080f006e02000feb03381900c70434340e406a0330190045c80b405602a008802400a00300123607202d01580a80128b808802400a00300128a022009002800c004c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054d60687067013ba01c541d40e6035019b961c5c1cc066e5870307201938b1bb41c8064e046d906d016b6d1ac41a8054db06af06a0153581a1c19804ceac74107801c2aa022810800a00268832e8320091dac1f0078e28338181c5060013bb583f80fddac1f807ce7c717e286ede046db,0x104f10100ff80fbc0f580f330ef70eae0e650e330dc30d5f0d160ccd0c840c3b0bd70b670b030a860a3a09e30997094d090308eb08ac086d07f10774072b06c7068b064105d20588053e04f404c20490045e042c03fa03c8037c034a02fe02cc029a02680236020401d201a0016e012f00fd00d800b50092006d0048003000180000) else (0x8083f01f00f00700302020fe07e03c01c00c08083f81f80f80780302000fd07a03b01b80bcce057027811e08a0437402e01520a60520223a01700b00548298111940aa04d023811808bfa07703b01d60ca0557603701a00cd0650233e41ec0f407403601710007c83d81d00d805c7d03781b80db065026a000ff07d03d81dc0defd07d03d01d80dc05e7c03801b20d606a0322e014009904b02501117804001e40ec06802c7003741b40d40660273f01c00dd06a0330139a00b00488238118088ee05802bc1540a60477403601a00c906302236017009904b0250111a00b0050024411c088d0050024411c08c0446802c01400910470232c01400910470230111a00b00500244118088e106f03701b00d00504001c20de06c0340141b00b80500264128088de05f028013e0960475f028013e09a04b023b7814009f04d025811dbc0be050027c13408eb805802a414c0a40447c03c01d20e60720323e01e00e90720320151e00e907303901900a8f0070034419c0cc0647e03c01da0ea07203333015809c0468228109e00ed07503901980acd806082741320888003f41f40ec06e7141920858003fc1f20f40738360171c506a82a013802800e4a00e406a03200dc06002d014804801400800272035019006e029013804801400496013407803001680a8049c505b80dfa01bb40e206f03200beaa00bc03e00f0024001fa0fa07a033418a0bce282ec077d58e0617004001c40d805002280c005fd58e0617004001c40c804f02680c0053c00cc06402e80c003a9d02e80f403e01d80a8035c5066032015c0a801700a38a065026ce817403e01d80e405401a,0x12c8127e123411ea11a01157110e10c5107c10330fea0fa10f570f0e0ec40e7b0e320de90d9f0d560d0d0cc40c7b0c320be90ba00b570b0e0ac50a7c0a3309e909a00957090e08c5087c083307ea07a10758070f06c6067d063405f805bb0598054104f7045f03f003990376032a02eb0294027101f10171012800d1007a00570000))) else (if page < 13 then (if page < 12 then (0x47005a02000e806800bb00c505c0280132085e705c02c01520a40444001fa0fa07c8334177760a004e825012208b8b015806c01800b801b5416c0a802080e70413a09904b0223f81ee0e606b02dad815c0a8053821b9816c0a8053821ba815c0ac055822b9816c0ae053821b901580a80528213f81f80fb075036b6813c09c04d822b5816c09e04b821bf01f00f50720352000ff07e83d01b80bbc004001840bc05c028010407c0300105d02000f404101f00ec06002000d0056c008003881840bc04d0100076e00cf04001c40d805f02780c2e0071034018409e041017de010007903a015c070017ff07083041780b80578246c008003081700ae0500104b009a03b01780b405201dff07603ac19e0ca05d82abe41ce0d8068033c192088d006483041520a0048823af808003e81e80e806c01e5f010007d03d01d00b803c9701b807c030017809801d0c026007002000d0050012c008003081780b005001058010006102f01700b00209401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032fc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00309701b807c03001780a801d9e0c9058028013209104747007802000e806802800ced06683141600a0048823adc15e0a90520244111a00c5050024411c0858003f41f40f407602ee000fd07a037019a0adc005f82e816c0ae04f7f02fc1740b6057027bf81800bf05d02d815dfc0c005f82e816c09ef007783a81cc0ce0577b03781b00d7063025a000e106f03701a00a0,0x13e7139d1354130b12c11278122e11f211b6117a113e110210c6108a104e10120fd60f9a0f5e0f140e970e1a0db60d520cfb0ca40c4e0bf70ba00b4a0af40a9e0a4709f00999094208eb0894083d07e6078f073806e1068a063305dc0585052e04d70480042903d3037c032602dd0294024a020001b7016e012500dc0093004a0000) else (0x1f40ec05d82c015e0ad04d00ebd018a0bc05c02c81320859400e00600290118023a01bb4047cf8ddbd58e0655409701b80c803e01800bc05200e0024700c204d01e008003a0140064001840bc05002680f004001d00a0033b51abc0d40660326603200d40660320130091abc1c006002d01580a9c08d5e013e046af039f6a381d0018007f02080f00700300105f810007f039813c07dc08d5e07f02f815009f1e02d813c07c03b010007c01dc08d5e06102f815009fc20de06e033c1920a004cf0235781e40c205a02cc780bc03e01d808003e01d00b6ae0e282175707140cbac42c00d404001840a804f026808003b8d816c0ae01b00bb8a03900c9a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce02765c05d00eb1a02d806d8d015c02ed0c0c80245fa05602a0058028e2c0e407001900c1b641c00da030016a3c06102b80f806e02000f806b811abc0b405602a70236183540b4056e046af06b81680a97c04001f40f407902e00f38a13a03d00f807803b01b806bb415c0ac055822aec13e09d04882178a0cd042cb009a03c01780b4054029be05c02c815c0a8053825810c036c505c0280132096042ca00e206701b80c0052024a080ec06002d01000740172e02780f806002f015009a5003701800b40520260045f010007d03a01c40d603b94012407003001480980497804001e40ec07402480e3601820a004c8258111980c805b02a006c028ec05782b414809d048f0833417809d04c82325806c01e00c005a023,0x116110fe10a8105e103910210f870f230ea60e670e110dc50da00d7b0d630cff0cb50c690c050bb90b630b170ab30a8e0a6909e909aa09850960093b091608f108cc08a70882085d0838081307d40795075606f206b30674063505de057a053e050204df0488041803cf0378032102ca0273021c01c5016e012500dc0093004a0000)) else (if page < 14 then (0x2f812c04001f40d603b01800b66c0b602080ec06e02600b5c0100071033814005e029f006401c00d40660320123f81c007e03501980c80608e017007602000f80740197003c81c40d804f02080a6f808003e81b00aa01dd806482dc140099043dfa2d383c01500700147403241820a905202472418a0c104e826412d2c01800b405401d002f3f07f03c00fc070ba409e04e0078039cfc1f80f003e01c2aa833015c04c01770035416c06001b47c19c08003f81c80dc06402f01500a004f02680f80440120076b12aa04781a805e02a00f804001f00e80380098008003f81d80dc05e02080f80780380186002000dc04101f00f007003001780a801d8008003881b80d805002080f80780380187903881b00c205002080f80780290106002000dc04101f00c005e026010003a000e206e036014007c030017809801de807c03c01d80c005e02a013006801d0007f038819c0bc05001f00c005e00ee006c030017a09e04e026412c020ba04001e808203b01b80c0054020b002000fa06102f016004001d8f017807c03b010007c03a00eb802000e206e0280124082029b002000fe06102c013c092020a002000e204101b80b404001f9401e409203001480900112c03881ac07603001680939c1bc0d0067832811c04e9601b008a03c01800b400b7004001f40e206802780c005b740ae05602ac137b80bc050027413208cd6206102f815009fd00dda07f037819005fb00b804e8264122088d620f00385fa05602a00e2041018eb103501980c9d5cd63ac4027e80b803e01d80b404001d005e3405702a006e027d805b8280132091043e3405702b007602bdb46af070836413205602a6b107001835783800fe05f02a013f811abc0fe06102f8153ab1c0c0fe07103781938a0f004f01c009804800f6b032e8714098048d5c1c50260122f808003e81cc0d803ced46af03881bc0c804f,0x157a151614bf1468141213bc1365130e12c4127b122f11e6119d1153111410d510961057101b0f4f0eb50e2b0da10d170c9b0c1e0ba10b250aa80a3809c809640900089c083807d4077d072606d00679061505d905900551050504bc0497044b0419040103e90387034802ff02c00267024201f601aa015e010700c80096004c0000) else (0xa0030008203e01e00dc060020e284d80be05702080ec06fac0cba1c506603235707140abac0cba1c5032eb032e87140e2051027eae0e2839758197438a005f907b03941c20c505c7f835c17c0b805b82c8132036d505b02b808203ffa05f02ec15409a01d6f82d815c04101feb032e871410b740b6057010407f7804001f40f206802c00e3441920c505c02c01520a4ee074839c1600af0560238115ac0cba1c5030814409fac0cba1c502ac001c20dc06c0324140091f506c0324140099048f14180051007c001f20e806b82f81700b701b64030413e0910478130083fe0fd06082f81700b005065c05d02b815802bd5c1c5002eb032e87141abac40be054027807f58858010006102a013c0920450100077fc1f20be05c02dc16409601b58029c0ce04001b80c205e027812408a02000755402780bc01e00480030417c0b8056827c123b20c906282c01400910474b00d803c01800b405200cbf82000e206e030817809a0450180083a01c08d5e17e04001fc0dc06402f015007c03bb802000e206502801140617004001c40dc06502280c2c008003081780aa0450106af0b803f8100071036014008a030017f5638185c010007d03881b80a0030014ca00ca04501c00c0052026c680b605702a004fee0e705f02c015e08ee046af0b002000c2058028011404001fe046af0b002000fe06102c014008a020e806af0bf02000fe07d03701900bc05401f6d833418209d04c82475783f80e206f03200bf5783f80e206f032013eaa04b80dc03e01780b405201f0024001f20f407803601900c505c02a2000f907803901980c806282e0150084eac70307303900cc064c003e81840bc050026810407c0380106002000d004101f00f006002901300937017807c030017809804001f00b003a8208003881b80c205e0268114060020aa808003881940a003c01c00b40532c08e00c005a02a010007403400c8002080ec07002f016809004000c,0x163015cc15751536151114df1493146e143c13f313901354130b12cf129d1261120a11b41151110510d3107c103310030f9f0f490ef30eb40e8f0e5d0e1e0d9e0d3b0ca30c640c0d0bb70b600ae20a4809f1099a094308c3084307ec07ad076406e4066405d7058e054204f6048304120394034802cb024e01d2015400e100700000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x19702740ba03980f807801f00ee082d81600ae05482172e04e817407301f00f00553a05d00f807803b011806a3805502280ec04001f00eff83e41d00e706c03075784781c00d402a013c07c02000f805801dac0cba1c5072e002fc0c2055020c700b8041010007402800ce283c01ca07002601232e02fc13e03a0176002000c2055028011408203e0180083c81840bc058028010407c03c0180082000ff07e83d01b609dbf02000fe07a037013c08201fc0027810407c03c01c00c004001f009e5e06082fc16e03a01b00bb5884780ac05402780f804001f00e803bab1abc1e007f037819009fac0cba1c50b002000c205e02c013c04197438a16007002000bc0550107141c20d504f8246000e206e036014007802d0148032000f9072835c18a0b8a001e40c204101f00f0060020d806082dc13e09904a5d006e030411801c00c63405b027808203fc680ae04f010407f5541e00cc0380132aa83f81c007e0305d004f007ae80270039740b4e022bb04f826c10c084e283f01980c804e010407bfc0ce05701c40de064e106a830413ff00f007203201700b00548290111c5066032015c0a80388104063b00b8050027c132094043c001fa0f907b036017197025c0ba05702b00dc03e018003a740ba01f00f007602a009de02e00f807602000f807402800ebf00ac0540104063c80d406603141820a905302901236009602000c205e026811407803001680a4041fe0de068033c1940c60578247f41f40de06d833c19a09a8f017807c02000f804e5c06e01f00c005e02900f801e000e106a833c18a0a0027e8030412208e0460223811abc0be054027807e3c06102780f804001f00d003b3418a0c104e82681338d015c0a802080c6000f907403241700a004c82475c1920b8050027c1320888f00f804001f009803be41ea0c90500264123ab838a0d5,0x152114bb1472141913c2136b132212951263122711d01186114710ca104e10040fa00f230eca0e4a0df10d710d0b0cce0c5e0c140bb00b670b1b0adc0a9d0a5e0a1f09fa09d509b00974091d08d408a5083507d1077b073106be066705f805b9054904b1044e03f803ae034a02f302aa025e01fa01b10172010e00b8006e00250000) else (if page < 17 then (0x1bc0cf05f02ec14009f04c8213f01f20f00608104060020c6c55507802b80e002eee05b82bc15a0a904c8238109dc0e605f02d815e0aa04f82181095a091046821a7c12208f0427f83e41dc0e406f03501820becf048823c1095f8aaa012af048823c109140860426b10bf02000fe06e03201780a803e01be502fc1760ad04f823811808bc6c5d1077026411c08401b00b8058028d8050026412c088f0068030015c0a8050024411c088de06d82dc14009f047022f5887142fc10106081e00c806102a00fb58974013c084027803c009ac42fc0e406a01fc0f206402a013c08203ed6217e072035010007f03c81900a804f01f7f83e81f20ee06f02faf008003c81940b004501c4b80dc03e01780a805200ea703380dc05e027813408c00eb002000c205e02c014003bfa0e1066830415a09197019c09e03e01800bc05200ed841c506a6b00e282b813806102e812005dc507f83e409d7e8ba20ac0540097fc19e0be05802bc154091d5e0e003501980c8060fc05d027008203de283e817c0bc05d82a81358d8ba20ae0540104063c507803941580a802080c72e871419c0cc064013bfc1ac0c105f825c10dc507803381980c8038013a5c03e01800bc04600ebc02000f2073034010781071419c0cc030817c03fc0c2e00fe07801b00d0041017e34097030417609a04b00f807403601800bc01d0007c83441920c505c0280132091ed46af03901c40da066016ef02dc14009f04d023b0010007f03b01b80bc04101f00c0041fa0ee07603ac1940bb0556b103881a80d2045014e082941320960488222000e206c03401400780300168090019f40f206102f013c09a02d0107141ec0b805b82c814c0968003f41ca0dc06282f38183c00e1fc0e006f833813dc502680178181c80d40660324001fe0fd07a03b01b60bce406282b01500a5,0x14f1148e143813ec1389131912ea12bb12581229120411d511b3113310d0105010140fa40f4e0ece0e750de80d5b0d120cbb0c640c000ba90b600afc0ad70a710a410a0209ac0960092408cd0881082a07de0795073e06f406aa065105eb055104e00487043e03c1036b031f02d6025901f701a00156013100f500d20093003c0000) else (0x3fc1fa0f9072036c1800b604cc001fe0fd07703901bc0d405f6d830417c0bb05902b4116041b803c00e206e030812408202980030816c0a003c00f8074019c507f03c01c006f030013ee0080038819c09e04901871427406b01d80dc03e01db801e40e206e02801040531c030815407802000e806a000fd07c83bc1c80c9060c001fe0fd072035019e0bede05d82dc14009f04702138a83f81e00ce037819005fcfc1fc0f006701bc0c802fdb06082f81760b205501065807d03880f005a02a014f602ec1600af05682935418a0bb050027c13bb80ad0500274128091be01f40f206c02e01075783f00e206d03300b79f83f81f007e03c7e83e41d60dc060d5507c03c00f0070fd0668274132091e7e0f807801e00e16e09f04c824410b5541e009e038007aaa83c013807000e55507803800e0060d5e0e00398182800bf0588200082020eac7032aa04b0250071035019807803801680a70417609d04c8230117fe0d606782f816c09f04d023810ddc0ea05802bc1580a6047022aec15e0ad052024410b97026c0ba05b02b815003e01c005b2e02e816c0ae05602a007c03800b0032000f90780354140099048e803301600a004e025c1220880424001820bc05c02dc15e0a0048c001fa0eb06d8337781b60be050027c13208e0426d82f814009f04b023b58197438a0fe06701c40dfc80cc06403141700a004c8220109fe0fd07c83341820be020ec03241520a004c8252fc08003f81e40bc04f01b80bf5885801f008003081780a002000ee5f0e281075884b80dc06402780f806002f01680a403fdc0d806b834019e0ca05c02801320940477141f20e705f02e016e0b205375836c17c0bb04580ebb819e0be05802bc14c084fd07d83e41b20bb04cec833418a0b0050026412a09104774031416e0b00548244114084cf066828012208c0440213ec1be0d606a77034017c0b00578280122084,0x15aa154714e31480141c13b91362130b12b4125d120611af1158110210a910500ffa0fa30f5a0f110ec80e7e0e320df30db70d780d3c0cfd0cc10c820c430c040bd20b880aee0aa50a3509d2098909160896083f07cf076b072e06cb0682062905b90563051a04b60443041e0391030702a3025a020401bb014b00e8009200630000))) else (if page < 20 then (if page < 19 then (0x7203301900c505e02e01640a40424001fa0f907b03ac19a0b804cf08324132096048eaf0b803e010007103701b409a030014f6a35783c00e1c507d02f81760af04d022e000fd07d039418a0bcd6065d0e2858010007903081780b604f01070832418209d04c8246f817808003fc1dc0de066032017c08003e81e40d40660320114078038ed60f907a03c01d80e006a033018209c02080c0041c507803941c00ae03781839019e0be05b82c015e084cba1c5072833809d97438a0ce0270016740ba02d01580a803e01e00ec0340120050018009abc2c00fe04001840b00500278114041dc0e706f033c19a0c5048823811a084b802000e206502781140610007f83b81c80de06a033c18e0bec6c5d1077033c17c0af0488104073fc0f003801840be054027d8019e08003781840b004f0106af0b003f01e00d404001c00c2054027812408a020ff072033c15e0ad04f8244109abc2c00fe06002fc10006102c014009e04101071419a09f04880c7b81c80de06a033c19a0c806282c01400910470213b01600ad05502333413e09d048e5e05d02b008203de7c1c5035019bb51d04d5f97438a0e003501980c1c58d6065d0e283935019e0bb05b828013e0849701b809e03e01800bc052007cba1c507801c00d4066cba57e0e283c0158070016002800dabc2500fe07801f80d403801780a4011fa0e106f034019209f04cd5408f0178076037010007c01c004ed46af04001fc0e206e03201780a003b01800bc01dd0023c07202f015007c037010007c03a00e00270235785801a808003e81840a804f0248114041ac4aa811e042015009e03e01b808003e004fe07c03c01d00e706b033818c0b6057029a740ee07603ac1940ba01f00f007603700d7563819ac0cba1c50b802000e204f01800a7811abcaa811e030815006e02f010007c0098d02fc0bf05d827c10007f038815c09f0006102f013408a04101f00b4052020d6216004001e40e206102f014009a0208003881b80c204902080f80780290106002000e206e02781340820380168083901ae0d006783281920af04b82136c1940c705882a813e0910448213ab1cb417c0bb05782680fe07d03ddf023808003e81b009a02000e80328208003e81e409204501800a40497e04001fc0e205b02780f8077b60d0066827413209104702133c19a0cb06282801320910426002000d004101680a4040008,0x1b2b1abb1a571a1b199b1969191218c8183b17f2170c1665160e15b81579153a149514151398134112d0125d120711a310fc10990fff0fc20f1e0ee20eb30e740e420e1d0dd10d920d3c0cd80c8c0c190b990b430ad00a29098f08f5086807de075306c6063905b9053c04bc043f03c2035202e2026f01fe018d012900c600630000) else (0x70033815c07103781900c1c80cf05f02ec1600af0427e83b41cc0ade406782f815e0aa0530213819740aaa06a0330193841ba0d604efc83681a80b70500264129c20de06b033c1920c504e826408bf20da06c8266e816c0b3ff070837c1a9fe0fd07c83b81c80de06a033417e099ff077839015fa80cf05f028013e09a0477203781a00cf065031815e084e106f835013ffe0fa07c838417c0b7e106f835019fbe0dd06a025fb41cc0cd056f5703976a3a081cbfc1be0d4067ff837c1a809fff077839019fde0e406782bf7c1a80cf04fed03581a9d40e60727f83e41e80e806c02df811abc180079030813c09a04101f00f0041c20cd05802bc132091cd05802bc14009904882378419e0b005682641239c0ae04f023c10bd80c105802b414808cdd8013940124070030014808f2f17e418a0af055829c08a03a01b6362e882bc14e04101cdfa2e884b01580a802680f006002a8f00f807602000f807402c00eda06c8324133abc2e00f804001c40dc04f02680c0053ac4cba170066032010007903881b80c804f0186340a082d815c0a804201b809e03e01c00c3fc1a80cf05b828013e084cbc63605d02b813c04101fe3606f035016c0ae050023810804101fd5409701c80dc06402780f806e03001780b4024004d6255409701b80c804f01f00dc06002f0027f83bc19e031b802000e206e0278124082029eac7030b80390100071037013c092030016eed07c03c01c0081020f3f07e03e01e0081020e082b4152041cbc0ba05b02b806602eff06a030414009f04d023b901820bb05802bc15a08e01d687078038019c0cc028813bfc1b00d705f02e016e09904400dbfc1c20c105e02ec1700b005070232e87140b4056,0x1393133d12e712b81262121611e71191112110f210d010a110240ff50f9f0f3c0f0d0ec40e950e660e370e1f0dfa0dcb0d9c0d6d0d3e0d0f0ced0ccb0c820bf50bac0b560b0d0ad10a880a700a2609b3096708f40890086107e1074706ba0664060b058b04e40457042803c4033702eb029f0270022401ce016b011200a2003f0000)) else (if page < 21 then (0x2000c105f02b4132091bf45d105602a0082031ba20c10570104063c507f83f41bc0c105deb1030817c0a801fd6207903881a80d3ac4ba0555dd06d030413a0990445f010007d03c81c40c203c0168077b51abcba0555e7c023d5e0f803881a80d2066014f141c80da06b03301820af05682a013809904b824410c084e283901820bb05802bc15a08ed706282e0140099042e2827412208d0436a83141780b80500274132091cf06483141820a004f0274132091042013bfc1a80c1050027c13208e0426b00e283381980c80275d009701c80dc06402780f806e03001780b4024004e406a034019e0c50580280132091f807803901a00cd06403041520a004c8244109a00ce06282b814009e04882173818a0b0057028013c091042fc83941c20c506082e0133c80d406803141600a004c824411df00e507003501900c506082d814009d04c8244109c80d406883141820b005002741320910476282c01400910470217901c20d40688314122084e2837c1a80c1057828013e09c04d8264122084a703380dc05b027811803600eff07d03e01c20de06b030417c0b6d406482f81760b8050027c1320960470213781a80be050027c13208e0426b109b02d80b405902280f80700370196803041760b7058028012208701b554027807c01e004e284e807c03c01d80c805401ae807172aa053825c0ce03f81780a004f01f00c005e00e0026b107f01c40de064e283f81f20e406f035c1a00cd060028013e09c0488213901bc0d406783281900c606282bc122084e406782f81600af05682139019e0bb05802bc13e084fd07c8384140099048ff83901a80cf064824410804e8003f41e80df06c8350179fe0fd07c83901a80cf05f7f83f41f20ef072033418a0bc05c7141fe0f907203781a80c105bea033c17c0a004f8264109f20e10680334182099ff07d03d81c80d406782fb581700a004f826c1320960430213b81c80be05b82c015e08e0426002f816e0a004f82679019e0b005782b414c08be7e0fe07e03c0102041e8213607802d815c07001f00dc053dc0e405f02ec1600af0470213b81c80de06a033c192091042013bfc1f20e106a034019a0a0,0x18ba1870182417e5179b175c171d16f816af163e160c15f4159b14dc1478142f13f31390130612a3125711b0114010a910460fe30f8d0f1d0e790def0da60d500cb80c540be40b5a0af70a770a0709c8096408a3086407b2072806d2067c063305d00579052304b3044f03f903b0035a02ea0287023e01e8019c012900c600560000) else (0x1dac2020c103f01f38a10106702c7a083f81c007e0307f839c1c80db06a033c17c0bb05be870b003e019808003081780a002000ef80330190061028813f1b04a01f00e006a83301900b605602a010005e022810407c0360180080011c506a82780c205f027d550e2835419c04ed601c5066032000b0006082f81780a905002478a0ff0708354182091c6814106c03041760a004f02500bc03e01d00c005e0200076b107e03e01e00e406082b8100050022810407c03c8003f41e80f007203701980bc0566b132e87141980c805702780fa07903881840a805001e00e0060020cba1c506603200cbac4cba170066032010007903881b809e04501865e0e283fc1e80dc066032018209c02080f7811b0c1c005f027807e3803c010007402600ce283f81e00cc06401f80e1c507803801980c80380183811abc2c008003081700a0045010007f2e02e815008003d010407c03c01900c004001aba009e04e016c037c5040813b2e07142000ff07e83b81a80c105702b00570007c83941ae0c5060fe03e01e00e407002040c8041dda0fe07803801020418003f41f20e8072035019e0cc06403141820b70277c03801a80c805c028013209404473f07c03c0102061020ff03e01e00e407002040c80418003f41f20ef072033418a0c1e7e0fe07c03c0102041e283301900c105d82dc14009d04cf1419c0cc064013800bb60c1050027412808ced60f907803301900c5060826412208402080c3e41e00ec074032418204101871415e09102765c05d027813808002080f807003201800a8041ae0c806382f81700b7059029c06d97017409e02080ff8a0f907803941c00b805b013b901a80d10678314122084c705b02a014fac41fc08003c81c40c806102f01500a004d0180083fc1c80cc06082c015e09c0470234109f20f007403601820410184001c40dc04d022810407c03c01c00c005a0290106683141600a004f824411c088be05b02c015e0aa054023810dc502700c70415c07102080c6000fd07283801a80cc06282f0139d00c10548290132091bf00c103881040638d815c0ac05401040638d815c0a80388104063f00eb07203501980c806282f81780bb05c02c815403af807003501900c50608264122085,0x19711932190218c3185317d3178a1695164b160c15cd1576152c146b13c4135312781239119f111210c6107c10250fce0f4e0eb40e750e520dc50d7b0d180ccc0c270bb70b6b0b080aa40a5809e7099d095408ba08570827078d071d06de067a062405f5054e04d1047b03d70374031102ee02b2024101f801b9016d012100700000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x4700b803c0100074027ac0cba1c503901a80cc05a02b65d0e283f819c0c802f807fe41a80bc05b828013a0990466f035019e0ae050027c11c08402080ff8a0ea05b82bc14e08abf00c5060824410804e02080f7b583c01d80dc06081e0082030e283801980c803001578a0e006603200ca060e283f81c00cc06401f80c1978c6a1c507f02e810a04101feb00e283940ababc2c20ce04001fc0c805e02a014009e04d02080bc01dabc38a0fe070033019009e02feaf0e283f81980c805701c40dfa80cc06403141820ba05702b4123c5070833c12204ecb80ba05702b013c09c01f00c004000cbf40ac04e010407b9701740ae056027813806e01f00f0064030007504100079028812408a030014fc033815004e02080e70417809d04c823c1090007f83f01f00e405f02c015e08e0424001fe0ee06f035017c0bb05bf141fe0fd070030417c0bb04f0273381980c10270133381980c1027013007fc20ce066030409c04ceac6b10a083f01e00e404001f40f207102801140820308003fc1f40f807383781ac0bee2830416e0a004f826411dfc0e006f835419d8d838a09e02700b803c010bf02000fe06b02f013c07c03bbf45d106081c4082031d6065d0e283f81e00ce037df8074030412208801680973807ba80c506082f015a09d04c824411c084ed473f07801c3641ae0be05c02dc16409901b7e83e41d40d80628304171dac38a0d406082f817609c03f01f0075c508003f41ca0e006a02f01390007f83f41c20d406603141820bc04ee5d0e285f81fc080037017807c037002e5c07b030412c03a01b6362fc83041760a604b00dafc030408202c01470235783800be05400feaf07f017c0a804f00feaf08f03800a804f01f00ec04001f00e803aaa011402e00a004e350e284b81820b705882a00dc04101f00d805e02d0077141f40be05e02ec16409ad106683141600ad05576a357853819c06e03201780a8050027812401dcfc1f80f00608204083c0c2fc08003f81c80dc06402f00f80760378003f41f20e706c03075785e02500fc07c02000f806a03200dc060029dd8073,0x17ef17a5173f16e61683160615bc155614f014a6145c1405139f136d12b9125311ed117d114010c010810fe70f830f3a0ef10e730e0f0d9e0d620d190cd00c1c0bb80b610b250acc0a680a1c09c3096a095508d808a6084307ed076d0709068b060b05bf0566052704db048f040203c3030f02b8026f01d5018900fc00b200180000) else (0xe281380938d038a0d6064031c1820bb01b4001fc0f2076037017809204101f00c00419e0cc06403141820b80548264123e40c205e028012408203e01e00c0041c507c83c019e0cd0276ec2e8155023c0e406a03040bc04101f007c01dc507f833c19a0910275d02aa83e01c007803073f35783f81f00e006082000f0071032015009204502080c35887141e00ce06681e00c0030ed46af0b802000e206e028012408a030016e082a413209104702331b02d815c09e02080fe000f2071037018409204101f00c0041da8d5e0fe07c03c01c00c104001b80c805402481140820300104001f20f006f83501820b802080c00410004502080ec07002f016808000bc504f813be01c80db06a03301900c505f02f01760b8059027c0758209d04c823c109dac1be0d406082e00f8078cd062830415209f04c82441099e0c50580280122085e284041bc0d406082d815c0a804f82141000410184041f20c102080c0041abc2c00fe07c03c010007003081500a004d02280835797e82e00f805602a0100071037014009a030a003e016c0a8040018408203e01e00c0041f00e00540180082039cba1c50a083f81e008003881b80c2050026010407c0300148083981900c704be340e282d815009104201b809c03e01c00bf58997438a0cc06402b010007103701840a804101f00f00600290107203781a80d0062830413e0990488210083ac42fc1700b003f81e00e0040014008a03e01800a40412803281140700300148023ab1c0ccb8554060821010007f03701900bc04502080f807803601800bc05397438a0ce032813ae807141bc0c105e02ec03c01cba00c1047014401a009e4066032018a0c105002641220870427141fe0fd078039019e0c105f02b39f83bc19e0af03f01c32e04d81740b605702a0070016bc02000f206802a8114071ab838a0cc0646082bc10a03fe2835410b7804001f40f207603880e00539741980c8062815408b0007f83b81c80de06a02f816f9781740b604f010407fdac38a0ee06a030417c0bb03f01f38a0df06b035017c0bc05d82cbfc1f00d4064030417c0bb05b028013e09904b82501118207f02080ff8a0fb077839017c0b805b82c815f1c08d00f007402000f007402800c0057141760b704e8264123c80d406783341960be05b821006d9e0ca05d82bc13408c045c001fa0f4073037018a0bce283e817c0bc05d82c811603a,0x1b401b1d1ab71a2d19bd194118f7185d181317c7170616a0161315ca157e1501143313b5134513221271123511dc11791130108b10410f9a0f000e750e2c0d5e0d2f0ca20bc70b3d0a890a32093d08fe0898084c07cf075e071206ac0655062305f405d1056d052104bd047103fe039a02e902ba024901cb0181011100bb00640000)) else (if page < 25 then (0xc6c13605b02b81580a801f00e006402c00b7141f80cc06402b008203dfe07c03c01c008103f0107a083e01c007803055404c824411200600273f07c03c01c80d406782dc15e08103c0107811974aa81c50a701b80a004f00f806c02e00ecf06482dc15e099047021ffc19e0be05782a814c09f9002200c004802000a0048018009abc1e00c004001fc0da06403081780a004f02080f8060020d5e16007f02000c205c028013c08a020c6c0b605401040730007e83e41d40e607003641900c506082f2c00fd07c83141820b804001840bc0500107f83901bc0d906a034019e0cc06282801380910474001c40dc04f02680f006002d0120077f01e00ed06602b2000fd07c83c01c00d806082e015a09c020c001f20f406482a4133bb41f80f00700204083c507f83b81bc0d0065031817e09f0426af08f03800a804f02080ec03e01d0075550e283c01aa070aaa1c507f03c01c807e0385d02aa83c01900700245550e283c010a070e7c5540e284b80dc03e01d80c005e00e0024081fc083bb02000fd07c83681a80b704cf40357155038a14e07003380dc06002f014009e00e8003e41e00e106883141820a804881040618d8aa80ae04f013c01e0048003e41e80e705b82a6000f9072838418a099d5e5d02aa83800c1f20ee072033c18a0ba05802bc15a0a904f0244109c5066032017409c02080f78a17007c03301900a804001c409e04101800a38a17007c03301900a804001c40d804f02080c3741ac0c504df142e00f8066032015008003c01c409e0410185041e00cc05c827c13207102080f80614107f03e01e00e0066030016c0af054028013e09d038810407c0380185041fc0f8078038019e0cc05b02b013808003881b80d404f024010407c030014e5d0e285c01f00f007001c40c004f02080c0053abc2e00fe07c03c00e20640278124082029d5e17007c033019008003881b80a004f02080c0053e00e106482e415e0a004f82675785801f00e006782000e206f03301900a004f0248083c01980b90570266000e106a033c1920a004cc001fa0e106f033c132091d5e17007c033019008003c01c40dc04f02080c0053c50780330190070032e802c013a0990488238109ac42e0080038819009e04d01800b65811c026811408203001680a804001d00a5041980c806082700fe07103081078a160066032013c09c04001c40c205e010007b811abc2c007903081780a004101000774019a0c1057828013209104279030817809e04902080f80780300107c03c01c80e006a03201700b00548280132091,0x1d181c8b1c341bde1b9f1b531ac61a2c19d619801911185017d017911706167b15d7155a151e1493144913fd137f12ff12c01267121b11dc114f112d10c710200f950f3c0ef20ea80e690dc50d6e0cd60c3e0c0f0b770af90a130913087907ec074506e2062e05f2059b0544049d045303fd038a02ff028e01f60176011300970000) else (0xd6214104001fc0fa05e027811408203be283841a00c005b82a814009f04e0264123c5070834019a0c005b02b81580a004f8270132091e283841a00c005782b014009f04e0264123dc0e406f034019e0cd064031c18a0ba055028013e09c04882236c1b20cf062828013e09904882275418a0a90500264123b00d505b828013e099ba21c509d04a01fc0f0068033418e0c005882b01540a8050027c13809104580f807803b01c00dc06197438a1700780380190080035018009e030cb81c509d02e816c07a01f00f0035e00e407003501a00cf066832018a0c005702b014009f04e0264123abc1fc0c004001c40d8064028013c08203e01e00e0061978c6c5d109602e815c0ac0540033c015c09f04e8264122087d8050027c13209104502132e04b81740b605702b015004f01f00c33c18a0b8050027c13409904b023bab07141e00cc06401fc0de04f9601ec0d603c01800b40498008003b819c08203e01e00c0052024d5e0f007003000fe07203881b40c8054028013c08203e01800838a0fe07e03c01c20dc06a034019e0a00488107f819c0c104f013808203f017f020e2838019c0cc05702700f204e01c003abf00dc03e0170050013781a80c105d828013e08e0427602ec1600ad048821b7683e01e00e003801640930107082e014009904a024411c08c0444c8244114089d005802b4140099048823bc01a00cf06002b81500a004c824410faa0c505c0280132096de06c02f01600ad050027c13209604a023811808be006783301900c5056828013e09c04c824411a084027f141fa0e0067833415a0a004f82701320910427f83901c00da06a034019e0cd06502b413808e046022f8a0fe07e03e01e00ea07203801800ba05702a00d8066032018008203e01e00c806001a8003f81d80e006f03681a80d006783341940ba05c02b41540a004e026411c08c8003841bc0d00668280133c5070833c1900c005882b414009f04e0264122084ef05702a014e086e2839019e0ad050027813a099048822b8a0cf0668280132091046022b3c18a0b0056828013a0919d02e80da06b01f00f0076032e706c034019e0c90548223401980cb06482e41400990488238109c80d7068033c1940c9057828013208804272033c1920b705802bc13208e0468213901a80cc06403141820b805b02bc1320910446af2aa87141c00cc06401830416e0af05482479418a0b005482641239e0af0548280132091aaa0cc06401300919e0cc06283041700b0054826412208ecba1c5066032000bfe0ee07202f81600af05682a411d7e838a0f006603201580a802080c7fc1f80fa07803b81c00de06002f816fc505c02c013a09904882178a0d105e02e01640b004e8264122084,0x1ee41e641dd91d341ca91bde1b6e1b251adc1999190c189917c1170d169a164415ee156e14fe1498144113c412f6125e11fb116e112210bf1076101d0f9f0f700f1a0e9d0e540db00cff0c670bb60a9c099c094508a0086407e60782072c06c8067205f5056b04ee045703fe03c20379033002f10274023501c5015200d5007e0000))) else (if page < 28 then (if page < 27 then (0x7141e00850380130091e00ba04e01c008203dff072033c16e0b00578212aa05040bc04f02280f807802000f8074035ac4bf21c50b003fc1dc0de06002f810007c03081780b4054028010406001ddda1c5078038019e0af04f8204083c08d5e0c004001840be04f022810407c030dda0f0070033c18a0bb0578204083abc1c005f02a013c03fc507803800de06002780be3c06102780f805e02000f806b8a14105d02000e2061026810407c03b01800bc03e01dcb814105d027813806e027811407c03c01800bc04197438a170097038013c080038818009e03e01800bf7683c01c00cf06282ec13e09c0408107811ac0cba1c50b002000c205e027808003e01b00bd540e284700c204d01e008003a014003756381955038a12e038813407c03001780a401d97438a078030817c09c01fc6c5f909703501820be05d81b807c03601800bc01dc508003fc1dc0de05f02ec16fb0c2e00f0070033c1800bb05b82000be04f02080f806c03001780a403fabc2820f0070033c10005f027811407c03001780a403f97438a0e002f813c03f74438a0f006002ec15e0a904e024410804101f00c73c18a0b705802bc15a0a9048f2034019e0c505f02bc15a091cba1c5078039418004101e00e0060029cf06282f81760af05682440759e0c505d82dc15e0a9048e5d0e285c01e00e506001040600299600f006002d012006c0177e8ba21c509604a01580a801e00e0060023cba5540e2847811404f01f008003e01d0050013f81e80dc05e02080f80780380180083f81e80dc04f02080f8078038018007f2e87141e006f02780bf2e033c18a0b005782a410803a01b41010f083401980c905c02c014009c04c82478a0f0070834019e0a004c824410207002781077683c01c00cf06282dc15e09904081075885c0100071037014008a03001680a75885040e204501d80e006002d0148090011c00c803881a80d206403000a7fc1fa0e106782641237809402000f2071032013009004501c00c005202400c0042f012806002000f2071032013009004502080f80780300148090030010e2838419e0cd06402bc14009d04c82471b17e438a0ff064031c17c0b705902bc133ac0cba1c50a084041e00e106f0280100071027810406002d01480936d9ac4bf20f407083301900c005b027413208003c81c40dc06402a0104061f20e406a033c1900c5057828013a0990488213e41ca0e106a033c18a09d04c82477683c01c00c9062828013209404081077683fc1e00ee07203801bc0d406682641020418003e41920c50500264128091d6065d0e284a01f00f0068032014009d048823807003001480938419a0ad04e8267b59ac0cba1c50a083f01f008001e00c005a029f0070834018a0c005702b014009d04c824411c0840185c02d814009e04c82178a0f007001c00d40660304001c20de0678334140099,0x207320291fe01f8a1efd1e081d951d081c951c491bf21b8e1adc1a35198e190e186717e7174d16f4164d15e91501144d1401135a12f71294121411b1115b10e8109110040f6a0eee0e720e260db30d9f0d220c8a0c0a0b8a0afd0a9a0a51099208ac082e07a106c605d1053a04ca044a03b0034c027e024201a800f700ae00570000) else (0xd601c506a03041760b6057027c12204101ff141be0d405f02f01760b805beb10b002000c2058028013c08a020e283fc1f20f006a030417c0bb0500104061c5078038019c0ae0500278122085e5a6b10be03fc1f80f8072035019e0c005f02ec16e08003e81d00e204f0228104070030016ff839c1c80d4067831c17c0bb05bf3f0e283f81e00e106a03041400910408104061b0c1fc0f007002780e005f027f1425c0fe07203801900ae05602780fc064030013c07c030e406a034019e0c506082b414009104265d0e285041fc0f807203801a80cc06082ec15008404001c40dc04802080f8078038018007f8a0fe07c83c01c80d4067832418204101865d0e285041fc0f0070035019e0c805402000e206e02700f80700300105f806783141820a0048813808203de406a033c18a0c105482801238d038a14106a03041760ae054027810806e027810407c0380187141fc0f006702b80e006f027e5d0e285f81fc0fc0780390100070037013c07d8d038a14106a03041760ae0540278108071027810407c0380187142e00fe07803901c20cc064030415c0a80500278122080038813c082030d5e1c50b803c01c20c105702a014009e0488214100071037013c082030e2838419e0c104881072e87141fc0e50708300152080038810407c030e7c5540e284b80dc04f01f00c005e0290024780bc04f01f00bc04001f00d5d00e284b81fc0f8078038018007002a010407c03701800bc05bc507f03c00e006f02780bf8a0fe07803801980c806002000e004101f00c38a0f907803901c20d406483001620ae054828012397438a17007c0354100071037013c061c5078038019c0b0050024410bc507f83901c20cc06082ec1400910425d0097038019c0ae03881900c004e01f00c005e02d00f80131a050416c0ae05402100e204f01f00e0061bb438a0ff07c03c01a80c105d8204083abc2e012c07c02000e204d02280f006002f01680a72e87141e00e5060010407c030014c001fe0f9072831416ffe0d406782ec14009f0427f83841aa0d006282832e87141f80f807803901c00d506603201820ae04001c409004101f00f32e87141fe0d50678300140091038810407c030ff07083701b00cf0500246fc039019e0be0578238108041018df807202bc1560a703881040639701740b602080ff8a0f0072033c17c0bb05782b011c041018ff839017c0b705802bc11c084e283f81ca0ba04f010407ffc0e005d02780c004101ff141fe0e406782f816e0af0568247b81c80cf05f02bc1520910424001fe0e406a033c17c0bbbc04a010007903881900c2059026011407003001480900300108003f41e80f007202f0158071026810407803001680a403a014eac7030b80390100071032014009e03001680a758197438a14107f02000e206e030813c060020d5e5f80b803801980c806283001760b704882000e206e032018009e04802080e0061c507e03e01780b805902178a0cc06402b815009e02080fc05197438a0ff07803941800bc05d82000c204101c00c00538d815c09e03f810407f8d815c0ac04f010407e02c,0x233822ab224721d4214920d81faf1f3f1ea51e3f1d801d031bda1b4f1a6719f4199118c3185f17c516f71604151c14d2143813ab134712791222118a10e5106510010f830ec20e350db50d0e0c9b0c510bfb0bb20aca0a3009da0967090108c2083707d4077d072706b6065305fc0530046403ca0330022101ca015900a500590000)) else (if page < 29 then (0xe284781c00d505c028013204f01f008003e00ea003000e206e03081780a004d022810406001de283901980c80570278138084038818409e04101f80c32e87142e00ff06a83301900bb04001c409e030e283c01c80e0066032016e09904202040e0041aa81c5078038019008403801800b401f00b802ae887141e00e006002c415c09e04e024410007102080f806197438a14107002000e206e030813c08203e01800bc03f974ba01c50a083c01c00cc05702000e206e027810407c03001700a403e01de283fc1c80d006783341760b805b829811c08401b7f03c01c00c9054826410207c03001078a11e0700354170099044013c07c02000f803b811974ba05540e2830013c09c040017808203e01e00c001c004cba1c507f03f01c80c004001c409804101f00f006002900f80232e174038a0e106002b413c09c04c824411808904201c408203e01800bc053c50780260122041e283901c20c104f8244108041c680c105701040639701a80cf05b028010804101ff141e00e406783301900be0578238108041018f141e00d505702a0082031e283901a80cf0570280122041018f141e00e006a83041020410185f02d81600af054023811a08be283f81f00e406082f81760b705802bc11c084f9078032418a0c1058028012208e02080c3e41e00c105f02c01400410186e833418a0b0050024411d97438a14107f03e01c80e006a02000e204f01f00c0041abc28210107f03841a80cc0640304100071027811408203801800a75785c01fc0cc06402000fc071027811406002dcba1c50b804041c20d503881b809e030bf00ec057829012202c00e6870b805802580e40678330100071030813c08a03c01800b4052020cba1c50a083801980c804001c409e03001065d0e28380180080038818008203801800b6e0160096033c100071030813c09a04501e00c005a0290106b10b80390100071032014009e03001680a79418a0b705782a41238d038a0f807803b81c00d4066030015e0a004f82440e006002080f3901a80cf06282bc15a0a0048f6a32e87142e00fc07c02000e204f01875638199742e00cc06402000fa071032013c0617c09602000fa074026811407803001680a72e87141e00e106a030415c0a00488204082030c906082f01740ae056828013c09d048fe03c01c00c104081c4082030ed60e106f034014007c03c6340e284b81e00cc06402b80e004f01f00ec061c506a82e814009102080f72e87141e00e106a030414009f04882000e206e02080f806197438a141070033019008003881b809e03001065c09d04b81740ae05602000dc04f0228104070030f907803541820410186a83141820ba050027813a091eac7032aa04b025007103780f007003001680a72e87141a80cf04881c40de04e017eb10e285041c808003881b80c205002680c004197038a13a097035019e0c105d02b814009104202000dc04101f00e006001fd406783141820ba05702b41400910426b032e871428208003881b80c205e02800c0041ac42fc0d404001fc0f206402a00f805e01fd621c50a083fc1c20d40680304140079027010758197438a0f807083501800a004882000e206e02080f8076030,0x2434239c2304225221b8212020861fc51f111e1c1d771cfa1c621b941ac619d11994193018f1188b17f3179c172b16c7166415cc154214df148913d512fa126011e0118710ac101f0f920ed30e460dfd0d220cbf0c3f0ba50b1a0a800a0309a0094708ad0856079506fb0654060b05a8050e049b0401030c028f01f5016800ce0000) else (0xdd85d00e283c01c80e006a03301920c005b027813809904081f80e006102f015009e04101f00f0070037010007c03a00ccb80f0070035019e0cc06002fc15e09e04e02000e006102f013c08a04101f00f006f8d038a0f007203501980c004f02440c004101f7141e00e406a03301900c004f024408203ed5e5d02aa05041e00cc04f027010007003081780a004f02280f80780200077141e00e406a033018009e04881c408203ebf45d1057826412208d04400b00517e015e099048823411002c0147141e00e406a033018009e048810407c030dda0f007203801a80c90600264102041f007203841a80cf066031415e09e04c824410997438a0cc060026412208e04281c408203e0185f8068033c15e091044010407b60040018409e04d010007c03be00e407003501980c9060026410207803001300835e0ad0548264110087e065d00a081f00f006a03301900bc05d02a013c08a03e01e00e004802000f80765807102680c005a02900ee5c0e283c01c80e006603201800b105782440e204101f00c003e01dd5e0e4070033c1980c806002000e204f022810407c03c01800b405201fd5e0e0066032018008003881900c004f02080f8078030014f141e00e406002b813c091020d0018008003081780a004d02080f803a00ce046b032e974838a141078033015c09e04e02000c204f0107020e283801a80c004001840a004802080f806001f00e803b7683c01c80e006a033c19a09904081072e07141e00e006a032018009e04e0210100070026010407c030017ff03e419e0c90548280132091d860fe070017c09e01f,0x125c10d80fc90f2f0ea40daf0d240cb10c4b0bc00b400aa90a0f09a9094508a10858075606ff0624053c047b0417038c02cb020a018a00af004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1885 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11278 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000010011001012010040000052000002400100024010800251800001a0001000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11279 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11279 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11279 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11279 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11279 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11279 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11279 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11279 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11279 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11279 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11279 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11279 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11279 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11279 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11279 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11279 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11279 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11279 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11279 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11279 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11279 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11279 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11279 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11279 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11279 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11279 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11279 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11279 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11279 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 29, refAt (1856+i.val)<11279 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1885) : refAt i<11279 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he22_26 : i<1664
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11279, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1885) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11279, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1885
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f01e9c322c07a70b9f01e9c097c07a7048d01e9c3a3c07a709cd01e9c398407a7089701e9c11e407a7047501e9c302407a7070d01e9c12bc07a704b101e9c047c07a703ed01e9c0f4c0f630d4f03d8c30dc0f61070d842c81c360f7a070d83ed81c36073a05a6836ec122c0dbb0d33036ec38ec08a906d783a381b5e09fa06d7824581b5e050206d7814181b5e037606d7856f81b5e0d3e06d7826a81b5e091a06d7873081b5e112e06d7823c81b5e08ea06d780ad81b5e0f2a06d7867981b5e0dae06dd812781b76137a0c86836bc09fc0daf048b036bc34cc0daf0e41036bc03ac08a901d180b1807460f0201d1826780746050601d1820380746080a01d1814080746037601d187308074607a201d185cf8074607fe01d18246807461d1e01d184e680746026601d182458074608ee01d182398074608de01d183df8074603a206d7843c81b5e0dae06dd80ab81b7611b206dd867981b760c8606dd832081b76072a06dd874981b7604fe06dd84578264a0daf0e61036bc3a3c0daf048d036bc04cc0daf09cd036bc058c0daf03ff036bc2e7c0daf03d1036bc0a0c0daf0405036bc11dc0daf0473036bc21e40daf0281036bc122c0daf0781036bc07440daf046f036bc133c0daf01bb036bc097c0daf0d33036bc1ef40daf0397036bc1b5c0dbb0119036ec34b40dbb05e1036ec1dfc0db906d7823b81b5e08e606d7823781b5e0f7a06d7873081b5e1d1e06d7824681b5e026606d784e681b5e02c606d781ff81b5e173e06d781e881b5e050606d7820281b5e10f206d7824581b5e04be06d783df81b5e0f0206d7814081b5e03a206d786b781b5e037606d7869981b5e0dae070d812e81c360e1a0861822a821860bb20861802e8218600be0861803482186015a086180558218210f3002d043cc00ac10f30641043cc190c10f3011f043cc0fb410f30e9b043cc21e4110305df02a8421861a6608618245821861ade086183cc82186072e0861823b82186091a08618140821861d2a08618335821861af60861833f821860c760861831e821860ffe0861800782186162a086183fc8218608ce0861831782186000608618002812f20e1b046f0386c1ef40e1b03970386c1efc0e1b02810386c0a0c0e1b01bb0386c1e040e1b025f0386c12340e1b048b0386c34cc0e1b05e10386c11540e1b04c30386c093c0e1b002d0386c00ac0e1b06dd0386c19040e1b0d4d032141b5e08ee06d7823981b5e08de06d783de81b5e072e06d7824581b5e02c606d7812f81b5e0f7e06d783c081b5e050206d7814181b5e1cc206d7824681b5e1d1e06d785cf81b5e03a206d786b781b5e037606d7809981b5e1a6606d7826e81b5e08aa06d7874a81b5e00ba06d7802f81b5e00d206d7806081b5e098e06d783cc81b5e046206d782f081b5e013e06d782ea81b5e11ee06d7833581b5e1af606d7831d81b5e0cfe06d7831e81b5e001e06d7858a81b5e08ce06d7831781b5e000606d78002825820cff01a504fe419ae1a66066b822a819ae0182066b804f819ae0b72066b8075819ae12b6066b838b819ae0b42066b82cf819ae00f2066b863580c9a0bc3028102f0c1a440bc30c9702f0c2bb4053504dd869981376049e04dd801681376005604dd8263813760c8204dd808f83aaa053707bf014dc28cc053707bd014dc35bc0537005f014dc35e4053705a7014dc2b340537000d014dc19ac0537000902774074608ee01d182398074608de01d183df80746080e01d1820280746037601d181e88074604be01d181ff807461a6601d180f98074602b601d183ca807461b5e01d182a28074619e601d1813f80746162e01d180f4807460c8201d181c780746005a01d1822a8074600c201d180318074601d601d184ad807460e2e01d184cb807460c6e01d180b38074611b201d1832180746072a01d1826e8074606f601d1872180746064201d1824b80746191e01d1836b807461a7601d184eb8074609fa01d1866b8074619b208bc80b3c34cc02cf047700b3c11cc02cf046f00b3c1efc02cf005f00b3c1e6402cf006100b3c0e3c02cf09cd00b3c04cc02cf07bd00b3c0e5c02cf016700e8c08b403a30cc300e8c19ec03a307bb00e8c11b403a3086d00e8c35e403a3023d00e8c003c03a3063d00e8c2e1403a3013500e8c049403a3088100e8c118c03a3064300e8c067c03a3024500e8c18440c75016784508059e10c2016782768059e07d2016781db8177a02c7048d00b1c3a3c02c7013300b1c122c02c70e6100b1c225c02c7047900b1c11d402c7047100b1c0a0c02c70d3300b1c3aa402c7024f00b1c3abc02c7080b00b1c1a9402c70eb300b1c096402c7052300b1c048402c701f100b1c3a9402c70c1100b1c155c02c7023100b1c326c02c70eb500b1c11ec02c7075900b1c1a1c02c7047d00b1c133c02c70ea700b1c12ac02c7075b00b1c196c02c7016300b3c1b8c02cf00ad00b3c3a3402cf00c102204058e09160163823d8058e08fa016384058058e0d4a016383ac8058e0cb6016383ad8058e1276016382428058e0ee2016381188058e091a016387478058e139a016380998058e112e0163823c8058e08ea016386998058e1d6e016384628058e0536016385198058e071a016383868058e0dc2016386b08058e0986016381c98058e16b2016386be8058e10ea016380928058e02ce016382318058e02c601d184e38074613f601d1810b80746103201d1833f8074603a205e086b0c11ec1ac3047d06b0c1d641ac3065b06b0c017c1ac300c106b0c169c1ac30d6102d243ade1a660eb7874683ade01820e9e875ac3aa41d6b024f075ac3acc1d6b048d075ac3a3c1d6b0133075ac39841d6b0523075ac04841d6b01f1075ac155c1d6b0c9b075ac08c41d6b0c11075ac0a0c1d6b0ea5075ac3abc1d6b080b075ac21141d6b048b075ac0a041d6b0d33075ac11dc1d6b0473075ac18ec1d6b046f075ac3a841d6b0da7075ac0e341d6b07bf075ac1ef41d6b0ad9075ac3ad41d6f07ef075bc3adc1d730c47075cc3a9c1d71) (ReplayFast.packedGroup 3 0x378245800de1cc20037844b800de08f20037823a800de1a660037801b81ec610c607b1825781ec6098607b186a7830d2006f0473001bc1a44006f0119001bc11e4006f0d33001bc2164006f07bd001bc0e5c006f04eb001bc130c006f0383001bc12d4006f019f001bc0594006f04ad001bc1554006f000f001bc2c54006f0249001bc00ec006d070d814181c36080e070d814081c360376070d873081c3607a2070d844b81c3608f2070d823a81c3602ae070d846c81c3619e60c8681e9c122c07a7016301e9c074407a7074701e9c1b5c07a7069101e9c2bc407a7009f01e9c046407a70d3301e9c030407a705b901e9c017c07a7028101e9c0a0c07a701bb01e9c1b7407a7002b01e9c00b407a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x897001bc11e4006f0475001bc11c4006f0d33001bc0744006f0747001bc322c006f06d7001bc1a44006f0119001bc1b74006f0e59001bc00b4006f002b001bc21e4006f070d001bc0f4c006f00370275c1efc09d706e30275c218c09d703970275c0e3409d500378015800de005a00378127800de0d220037808c800de091a00378099800de049a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x283001bc058c006f0405001bc0a04006f01bb001bc3984006f03d1001bc2e7c006f0781001bc097c006f03ff001bc1234006f0e8f001bc2734006f0133001bc0934006f) (ReplayFast.packedGroup 0 0x6f))))))
def a0 : List (Nat × Nat) := [(27,0x38a0f0072033018009e04881c408203e), (177,0x38a0f007203501980c004f024408203e), (179,0x65c0a083901b00d6068033c1980ca064031415e0a004f0270132091042017809e04502080f8060029), (333,0x1abcba05540a0838013c09c030015009e04501f00f0040004), (622,0x5f807003401800af04f027013209104701c4082031), (752,0x1abcba01c50a083801980c804f02700c005402780f8078020), (821,0x35783f81e00cc0640300100071030817809e04c022810407c030), (831,0x3fc1c80cf05d82c015e084), (878,0x197438a0e00660320180080038810407c030), (902,0xe283c01aa0cc04e8244082031), (1712,0x3811ac0cba1c50a082000c204f01f008003e00e), (1883,0x6002000c205e028013c09a04101f007c03a00c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cd00e8c04cc03a303fd00e8c274c03a309c900e8c058c03a30af900e8c086403a309c700e8c321403a3085300e8c05b403a303f3054140376174600dd826780376006e00dd874780376091a00dd8245803761cc200dd844b80376050600dd80e88037601ba0449813f8112607a604498696811261ae20b9681e9c056c0f2900dd8246803761d1e00dd801b8037604ae00dd80e880376173e00dd81ef80376026600dd872c80376139a00dd86cb80376091600dd873080376112e00dd823c8037608ea00dd86998037601ba03d381e9811260e8e0449871d811260d220449857881126089204c383df8130e12ae04c382588130e072a00548224c0e94089304730224c122c0893009f0224c1d1c089304fd0224c1994089302830224c200408930b9f0224c225c089304790224c11d408930d330224c01140893003d0224c0104089303bd0224c12b4089304b50224c39e4089303e90224c2e24089303d50224c03bc08930b590224c25fc089304410224c0154089303f30224c0e3c089304870224c02bc0a3d03d3823b80f4e07a6044982398112608de07be81efc05dc144d03d3801b80f4e007a03d3802280f4e1cc203d3874780f4e03a203d3812b80f4e091a03d3809980f4e173e03d3872c80f4e01ba03d384e680f4e1b2e03d3814180f4e080a03d3869980f4e08ee03d3855280f4e0f8e03d386a380f4e07d203d385c480f4e07aa03d3840080f4e077a03d384bf80f4e07e603d3836380f4e18ba03d3809f80f4e10d203d380b580f4e09e203d380b080f4e138e03d380ea8171a01bb0257006ec123401bb09cd006ec2e7c01bb0d97006ec122c01bb0897006ec11e401bb0475006ec0a0c01bb0d33006ec07cc01bb015b006ec1e5401bb0daf006ec352c01bb03bd006ec037407a7004501e9c1efc07a7046f01e9c255c07a704b101e9c11cc07a7039501e9c11dc07a7066301e9c03ac1c8103bd85d180ef6091603bd814080ef6091203bd833280ef609fa03bd83a380ef608ee03bd823980ef60c8603bd81d280ef601d60e4280e8c2e8c03a304cf00e8c00dc03a3025700e8c123403a30e8f00e8c273403a3013300e8c398403a3028300e8c0ff403a3016300e8c0ef403a301d101e9c09fc07a70c5701e9c23a4158503bd814180ef6077603bd812b80ef6112e03bd823c80ef608ea03bd812780ef6005a03bd801580ef608b603bd827980ef61b4a03bd823980ef6049a03bd83df80ef6089203bd825780ef6116a03bd864482da2049b08970126c0a0c049b02810126c00f4049b004104d940746050601d1873080746091a01d1874780746026601d181fe8074602c601d181dd80746006e01d1812b80746139a01d1824580746112e01d1823c8074608ea01d186998074603a2024d871d80936049a03bd83df80ef608de03bd84ab80ef608e603bd802a80ef6072a03bd81c980ef6096203bd845a812b2049b077b0126c13f4049b06650126c0a0c049b048d0126c04cc049b03fd0126c058c049b06910126c34cc049b048b0126c38ec049b0adf0126c0a04049b0b9b0126c0ed4049b02570126c2734049b08970126c11e4049b04750126c0114049b003d0126c0104049b04890126c0934077b03bd01e9c1ef407a7046f01e9c255c07a704b501e9c015407a70d9905ac40ef6091a03bd844b80ef608f203bd80ab80ef6195203bd864880ef6074a03bd823980ef6096a03bd85c4812b2074b0d3301d2c1904074b064301d2c0e3c074b0395002a409360d56024d804f8093609fa024d834f8093609aa024d8332809361a66024d81cb809361cfa024d802a809360c8e024d81c8809360922024d8247809360e86024d850e8093601de024d87158121a03a3028300e8c398403a3048d00e8c3a3c03a3013300e8c0ff403a3016300e8c0eec03a30ba300e8c00dc03a3025700e8c273403a3048b00e8c225c03a3047900e8c11d403a3028100e8c34cc03a3047700e8c2a9403a3047300e8c1f1c03a3050f00e8c22d403a3046f00e8c145c03a304f500e8c0fa403a30b8900e8c0f5403a3064300e8c2d6403a307bf00e8c190403a3004500e8c0e3c03a3005500e8c03ac03a30e4300e8c274c03a3076d00e8c272403a30af900e8c086403a309c700e8c321403a3085300e8c05b403a303f305414058e03e6016380ad8164a006f0e8f001bc3984006f0283001bc0a04006f0d33001bc058c006f03ff001bc1e04006f0b9f001bc06ec006f0405001bc1024006f0407001bc133c006f003700e8c1a9403a3074700e8c11dc03a3047300e8c11bc03a307bf00e8c0744049b024d01d2c09fc074b0e7701d2c264c074b0c5701d2c2b0c074b08af01d2c0fbc074b052101d2c2e0c074b015701d2c048c074b071101d2c0f7c074b06c701d2c05e4074b053701d2c0ef40bbd024d8245809360502024d81418093602c6024d80dd80936006e024d8352809360e8e024d823b8093608e6024d8237809360f7e024d80e88093615a6024d857a8093618a2024d8576809361466024d83c0809361016024d812f809360f22024d81b080936173e024d8246809361d1e024d84e6809360266024d8730809361a66024d812680e96049e03a5872c80e960e1a03a583de80e96072e03a5875880e9600ae03a5826180e9604a603a581c780e960c7603a5832080e96033e03a580b280e96023e03a5869a80e960aaa03a5873480e96001e03a5812480e96007605008126c34cc049b04550126c1764049b005f0126c0304049b05a70126c1694049b05b90126c0e8c049b039d031540746091601d1862880746050201d1814180746037601d183528074615da01d18519807460f0201d184058074604be01d183c8807460cce01d184eb8074606c201d18246807461cc201d1844b8074608f201d1823a8074603e601d180ad807461b5e01d186978074619e601d1856a8074619b601d180e880936049e024d84de8321a03a30d3300e8c115403a3081b00e8c017c03a3010900e8c169c03a305a500e8c16a403a3039f00e8c0e940c55) (ReplayFast.packedGroup 3 0x1d182da80746138e01d180628074604e601d18447807460cde01d184d580746139201d184c28122201bb0037006ec095c01bb048d006ec3a3c01bb0133006ec122c01bb0e61006ec0a0c01bb0ba3006ec133c01bb0677006ec037403a3080b00e8c1a9403a3077b00e8c11dc03a30aa500e8c11cc03a307c700e8c143c03a30d4700e8c11bc03a3051700e8c0fa403a30b8900e8c0f5403a30d4500e8c200403a30da100e8c1efc03a307bd00e8c011403a30ad500e8c1db403a301d10224c097c08930b9f0224c1e440893097f0224c0fcc089306e10224c112409d70ad30275c2bd409d700af0275c34b409870d330261c0e94098700c102204112603e6044980ad836ba03a303d500e8c0fa403a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d1835180746050201d1814180746037601d1809080746026601d182458074608ee01d185528074608e601d183e38074608de01d18321807460c8201d181d28074607d201d1863880746171201d183de80746071e01d181bd8074600c201d180318074601d601d18434807461d2e01d184ad8074602d601d183228074609e201d181228074602c2) (ReplayFast.packedGroup 1 0x1d1802080746007a01d180228074604ae01d1824680746139a01d18291807461b2e01d1844b8074608f201d1823a8074607be))))
def a1 : List (Nat × Nat) := [(27,0x1c507803901980c004f024408203e), (110,0x1c507803901980c80600278122041), (177,0x38419e0c504c824411c085), (232,0x197038a0e406603241800af04f0264122080038810407e01f), (294,0x2fc871415e0ab053810407e01f), (466,0x2fc05001800ac0540200082030), (478,0x1c507f03541980c806002b015008003f01c4082030), (489,0x8003841aa0cf062826412204f), (495,0x39019e0be05782b4122084), (609,0x17e01800ac05402000c205e02e0140082030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e180758078600c601e182458078611ea01e180f08147e132e051f866b8147e10360338827ac0dec09eb06b7027ac0e3c09eb0395027ac11cc09eb046f027ac1efc09eb048b027ac0a0409eb095b027ac0a0c09eb01bd027ac113409eb025b027ac123409eb023b027ac34cc09eb063b027ac161c09eb0617027ac274c09eb04f5028fc027c0a3f00b1028fc11040a3f05b9028fc364c0a3f04bf028fc1a140a3f00c9028fc01ec120104bf81bd812fe0d6e04bf812d812fe0cde04bf8247812fe13d204bf8243812fe11aa04bf846f812fe015e04bf8359812fe0d0604bf8300812fe0b5604bf800f812fe097e05ba827ac185c09eb038f027ac0a0409eb095b027ac34cc09eb0d27027ac20ec09eb05b5027ac1d2409eb0685027ac0ddc09eb0997027ac1eec09eb0087027ac022c09eb046d027ac21b4125904eb80f7813ae026604eb808f813ae192204eb80bc813ae02ae04eb82ab813ae0f7a04eb8118813ae024e04eb8007813ae10d204eb8381813ae02ba04eb81248155208c704730231c122c08c702810231c34cc08c704550231c03ac08c7095b0231c042408c700c10231c018c08c700610231c0a0c08c701bd0231c211408c7048d0231c07bc08c7061f0231c113408c7025b0231c04cc08c70e610231c069408c7019f0231c3a0408c7063b0231c0e3408c701df0231c190408c7037b0231c185c08c701e10231c027c08c705b90231c0d7c08c706850231c032408c7007b048040d7e013e035f81ca80d7e1a66035f867380d7e18d6035f806780d7e0912066e80f0c0dec03c3039500f0c0a0403c3095b00f0c23d403c3099700f0c1a1403c3033900f0c20ec03c30cd902d44077e023e01df80bc8077e0aae01df82318077e024e01df80ae821a203a3017700e8c04ac03a30c1102634070e08ee01c382398070e08de01c380348070e00c201c3802f8070e00ba01c381408070e050601c380de8070e089a01c382468070e091601c387308070e112e01c3823c8070e08ea01c386998070e02b601c386488070e1a3e01c387178070e0c8201c385ac8070e0f7a01c383218070e071e01c381bd8070e0fbe01c380e1807460c7a01d1830a80746001e01d182338074608a601d183fc807460f7601d182368074610da01d1827780746162601d181b6816b20387047300e1c39840387015b00e1c32440387064100e1c0e3c0387046f00e1c113403870d1f00e1c1ef40387028300e1c0a04038701bd00e1c38bc0387089700e1c11e40387047500e1c2d64038709c100e1c05d40387061f00e1c240c038709cd00e1c04cc03870d3300e1c06940387019f00e1c18ec038700dd00e1c221403870ca700e1c15c40387022d00e1c08bc0387023d00e1c19ec0387046700e1c114c038707bb00e1c11b4199900dd8141803761cc200dd830f8037602b600dd848180376050200dd80de8037613ba00dd80f78037603c200dd80ef8037612ba00dd866980376103209c6801bc1234006f0e8f001bc04cc006f0e61001bc0a0c006f0281001bc00dc01bb0257006ec03740387052300e1c0484038701f100e1c06ec03870ea500e1c0f7c038701d100e1c1124038701c301afc09fc06bf0c4701afc3a9c06bf04cf01afc11f406bf047b01afc11dc06bf0aa501afc1f1c06bf050f01afc365406bf0c7101afc31ec06bf035b01afc21a406bf01ff01afc171406bf011301afc271c06bf035f0275c223c18890449812b81126112e04498127811261b42044984b382e5a0387048b00e1c398403870e8f00e1c12340387013300e1c00dc038700dd00e1c0484038701f100e1c095c038709cd00e1c148c03870d9700e1c0f7c038701c30224c11ec0893047d0224c07440893080b0224c1a94089307590224c0a0c089302810224c06ec08930ea50224c133c089304ab0224c196c089302590224c1a1c089308970224c11e408930d330224c07540893040b0224c1efc0893029f0224c0a84089309570224c0e54089300550224c018c089300c103cf4102e04ae040b801e8102e0082018480eac34cc03ab064300eac3a8403ab064100eac0e9403ab006300eac03040f3d01c381408070e050601c380dd8070e0a4601c3812b8070e091a01c384e68070e08ee01c385528070e08e601c383e38070e0a1e01c386d08070e0c8601c383208070e074a01c386388070e071e01c381bd8070e00c201c384348070e02d601c382788070e048a01c380b08070e0b6a01c384e38070e04e201c384478070e135601c384e48070e0386055280e8c0a0c03a30e6100e8c123403a30e8f00e8c0a0403a300dd00e8c06ec03a3052300e8c3a9403a301f100e8c048403a3003700e8c095c03a3013300e8c074403ab027f00eac045403ab011900eac3a9c03ab0e9d00eac133c03ab050300eac11f403ab063300eac11ec03ab048500eac11dc03ab0aa500eac1f1c03ab050f00eac365403ab0c7100eac31d403ab0a0900eac21a403ab01ff00eac171403ab0c4500eac223c138d01d1812b80746091a01d184e6807460a4601d186cb80746112e01d1823c8074608ea01d181ef807460d4601d1824580746050201d186998074603a201d583df8075608de01d584ab80756095e01d582588075608e601d581ca8075608ee01d5802a8075608f601d5871c8075600c601d580608075601d60e3c80e8c095c03a3048d00e8c273403a3052300e8c365c03a3089700e8c11e403a3047500e8c0f7c03a306a300e8c0a0403a3028300e8c06ec03a301f100e8c048403a3013300e8c00f403a3004100e8c074403ab018500eac11240749018584e68061608f20185823980616096a018582568061607d2018586388061607aa018584348061602d6018582788061602c2018584e38061603aa01858447806161392018580e1806161222018584f180616081601848224c03ac089300c10224c018c0893047b0224c225c089304790224c11d4089306a30224c12340893048b0224c0a0408930d330224c190c08930ea10224c190408930e3d0224c0e3c1c71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x46381408118e1a660463822a8118e01d6046384ad8118e02020463807c8118e0182046380318118e00c20463802f8118e00ba046381418118e006e046380de8118e108a046382468118e03de0463830f8118e089a0463812d8118e1d1e046384e68118e0266046387308118e046a0463823b8118e08e6046382378118e0f7e046380e18118e03a2046383218118e072a04638231813ae0c7a04eb8275813d60c8204f581c7813d60fbe04f5827a8147e0356051f87408147e03c2051f804f8147e0b72051f81af8147e0d0a051f80648147e00f6090081afc027c06bf038f01afc34cc06bf045501afc03ac06bf071701afc0d7c0a3f00c502d04078606f601e181ca807861a6601e1822a807860212) (ReplayFast.packedGroup 2 0x1bb0283006ec0a0401bb01bd006ec113401bb09dd006ec187c01bb0e61006ec056c01bb0903006ec28a401bb09c1006ec05d401bb01ef006ec273401bb0133006ec069401bb00dd00c4c329c0313057100c4c053c0313018900eec272403bb01f700eec071403bb054500eec271c03bb01dd02b74118e0916))))
def a2 : List (Nat × Nat) := [(27,0xe283c01c80cc0600278122041), (110,0x7141e00e4070833c19a0bf05d82bc122041), (194,0xcbc5f907203501a00cf06482f815e0990470210074036), (225,0x197038a14107803901c20cd06002fc15e09102080f806001f), (232,0x70034019a0c005782b413c0990488238108020), (234,0x2fc034019e0c005782b015009104402000c205e0268114082030), (239,0x1dc0d006682ec15e0a904c824411c084), (240,0xe283f81e00e00640300100071030017809804101f00c005a029), (431,0x1abc1fc0f006002000e2064030817809e04101f00c005a029), (517,0xcbc5f907203501a00cf06482bc13208e042010407e01f), (548,0xe283c01c80cf05782b013c08e042010407e031), (561,0x65c0e283c01c80c005f8278122080038810407c030), (607,0x6af0be04b01fe0ee07203781a80cd05f826410007803881980c806102e811407803b01800b4052010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38f01b9c0dec06e707df01b9c077406e7031701b9c18f406e707ff01b9c1adc06e706c101b9c003c06e7061501b9c1d4c06e7008b01b9c001406e707f901b9c119c06e704c902d040c5e089a0317809980c5e05be0317827880c5e153e031780b080c5e077e0317828b80c5e07d2031781ea80c5e154e0460816fc092405bf016b016fc16c405bf0231065340776050201dd84ad80776010a01dd8043807760ba601dd84cb8077611de01dd82d08077601a201dd8067807760d0a01dd8062807761c42066e800dc122c00370281000dc34cc00370455000dc03ac0037095b000dc030400370063000dc123400370037000dc07bc0037061f000dc096c00370e8f000dc273400370133000dc398400370897000dc11e400370475000dc118c0037001b00eec074403bb01dd016fc1efc05bf04b1016fc0e5405bf01f7016fc12bc05bf0365016fc027c05bf0e35016fc1a1c05bf0997016fc032405bf0953016fc01ec120101dd823d8077608fa01dd824580776050201dd86998077608aa01dd80758077612b601dd80808077601f201dd80608077600c601dd80308077600be01dd814180776037a01dd82268077604b601dd824680776139a01dd873080776047601dd844b8077608f201dd823a80776046a01dd86a88077603ba02df84a180b7e048602df823980b7e095a02df818b80b7e09d602df816f80dce071e037381bd80dce06ca0373804f80dce0b72037382ec80dce06be0373871a80dce1b26037384e980dce0d0e03738479812fa05bf048b016fc354405bf047b016fc11f405bf0281016fc34cc05bf0455016fc03ac05bf095b016fc042405bf0897016fc11e405bf0475016fc12bc05bf0373016fc06ac05bf0717016fc0b7c09eb009f027ac363409eb059f027ac13f409eb0c6b027ac12240cc902df867680b7e167202de81b9c122c06e70d5101b9c34cc06e7045501b9c123406e7089701b9c11e406e70c6701b9c38e406e7009f01b9c0dcc0bb104eb8245813ae1aa204eb823d813ae08fa04eb8140813ae1a6604eb822a813ae01d604eb84ad813ae091a04eb844b813ae08f204eb823a813ae096204eb831a813ae071e04eb81b2813ae013e04eb82ec813ae06e604eb80d5813ae0e2e0bc281b9c027c06e700c101b9c16e406e7006901b9c019c06e7028101b9c12d406e7038101b9c0dcc09d70a370275c0e8409d703a3031240dce013e0373814080dce01d6037384ad80dce00be0373834380dce0ee20373870380dce11e60373804580dce01aa037386b080dce13ee092c81b2c11ec06cb047d01b2c133c06cb069101b2c230406cb04ab01b2c275c123d0317824680c5e03de0317830f80c5e02660317824580c5e023e031781f680c5e1922031780bc80c5e03ee031780ab80c5e0aae0317825880c5e0f7a0317809380c5e0d820317843480c5e0ea60317804580c5e02ba031782d080c5e04e205728121c122c048702810121c256c0487048d0121c07bc0487061f0121c096c048709cd0121c04cc04870d330121c190c048701f70121c19040487038f0121c38e40487009f0121c16e404870e350121c1a1c048700c90121c01ec120101f7808f807de07da01f780bc807de0aae01f78118807de024e01f78434807de02ba01f7829b807de0aaa01f78121807de049205b080eec34cc03bb045500eec030403bb048b00eec354403bb07d500eec11ec03bb047d00eec0a0403bb00eb00eec256c03bb010900eec017c03bb048d00eec07bc03bb061f00eec113403bb025b00eec04cc03bb0e6100eec225c03bb047900eec11d403bb01a500eec067c03bb01df00eec1c5c03bb0c6700eec037403bb04b500eec2c8403bb01dd00fbc38e403ef035f00fbc363403ef092500fbc12bc14e501dd823d8077608fa01dd838b80776112e01dd823c8077608ea01dd831a80776132e01dd817b8077610ce0686806ec122c01bb0281006ec34cc01bb0455006ec03ac01bb095b006ec190401bb0643006ec0d7c03c1001b82318006e0916001b81408006e1a66001b822a8006e01d6001b84ad8006e00c6001b80308006e0506001b801b8006e037a001b82268006e1d1e001b82468006e1cc2001b811d8006e112e001b823c8006e08ea001b82388006e046a001b80ad8006e13ba001b86488006e1a3e001b87178006e1a02001b85ac8006e01ba001b80c48006e0f7e001b83718006e08de001b82578006e0962001b841f8006e08e6001b81c78006e1a36001b82568006e1a7e001b827e8006e0d3a001b834f8006e1a52001b830a8006e0d6e001b826a8006e132a001b81b28006e18da001b840b8006e0d42001b800d816d20313089700c4c11e40313047500c4c2d6403130e6100c4c056c0313048d00c4c0a040313028300c4c06f4031309dd00c4c34040313048b00c4c34cc0313045500c4c03ac0313095b00c4c03e40313006300c4c0184031301ef00c4c096c0313023b00c4c08d40313018900eec11cc03bb04ad00eec077403ef04af00fbc12c403ef083f00fbc0e3c03ef0d1b00fbc1adc03ef04fd00fbc1a7c03ef081700fbc199403ef04d500fbc265403ef06b100fbc348c1c4101dd823d8077608fa01dd86998077608aa01dd80348077600be01dd802e80776091a01dd80f780776050201dd814180776037a01dd8245807760f7a01dd83fb80776001e01dd8229807760ff201dd81b9807760f7601dd82368077610da01dd86bc80776010e01dd83a280776162e01dd8500838020313089700c4c11e40313047500c4c2d6403130e6100c4c056c0313048d00c4c0a040313028300c4c06f4031309dd00c4c34040313048b00c4c34cc0313045500c4c03ac0313095b00c4c03e40313006100c4c017c031301ef00c4c11340313025b00c4c08ec0313023500c4c11bc0313064100c4c190c031307bd00c4c0e3c0313037b00c4c346c03130a7300c4c38d40313075300c4c02140313009d00c4c169c03130d7900c4c1b0403130d2300c4c00340313031700c4c2c4c03130a2300c4c28041cc9) (ReplayFast.packedGroup 3 0x4bf811e812fe121a04bf8710812fe10ae04bf806382e9208c702810231c0a0c08c701bd0231c277408c7015b0231c07bc08c70d250231c280408c70e2d0231c123c08c704870231c031c08c707610231c2e7408c703b10231c098c08c7027b0231c151408c70a130231c099c08c7027d02df40bd6010a02f5804380bd6017602f584cb80bd611de02f5817b80bd6140202f481b9c225c06e7047901b9c11d406e7048d01b9c113406e7015b01b9c347c06e70b5901b9c0a0406e7028301b9c06f406e709dd01b9c34cc06e7045501b9c03ac06e7006901b9c018c06e7005f01b9c017406e701ef01b9c096c06e7048b01b9c11dc06e7047301b9c11bc06e7064301b9c190406e707bf01b9c1ef406e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f5823a80bd61a3e02f585ac80bd6091602f5869980bd608aa02f5807580bd612b602f5808480bd6020202f5807c80bd603de02f5812d80bd6096202f5831a80bd60f7e02f583de80bd6071e02f580c480bd605ea02f7823180bde0e2e02f784cb80bde05ee04bf8343812fe0b5204bf827e812fe0d3e04bf8539812fe0cca04bf8250812fe1af2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f5830f80bd61b2e02f581ef80bd6050602f5814080bd6037a02f5822680bd613ba02f580ad80bd6120602f5851480bd606e602f5823d80bd608fa02f5844b80bd608f2) (ReplayFast.packedGroup 0 0x2f5873080bd61d1e02f5824680bd6139a02f5801b80bd60036))))))
def a3 : List (Nat × Nat) := [(13,0xe283c01c80c005f8278122080038810407c030), (110,0x6af2fc07141fc0f007003201800ac05402000e205e026010407c030), (196,0xcba1c507803901c20cd06002e81580a804e024410007102080f806001f), (238,0xe285c01c20de068033c140080038817c09e04c02080c005a029), (251,0x12c077034019a0af054826412208e04200f006002d), (289,0x32e97e038a1700b004b01c80e0066830015e0ac04c824410007102f0104078030), (367,0x38a12c06783341760af055828013209101e00c005a024), (378,0x1c507803901c20c004f024410007102080f806002c), (395,0x1c509603b819e0cd06382f81760af054028013209101e00c005a024), (434,0xcba1c50b80380100071030013c060029), (441,0x197038a0ee070833418e0c005f02bc1580a804f0264122080038810407c030), (561,0x32e87142f81780b803fc1c80e1067833417c09904882000e204f01e00e0060029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb98124802e6010a00b9802b802e6071200b98280802e6007205988042c0174010b00690042c1664010b038505184006e0502001b81418006e006e001b80de8006e04b6001b82468006e0916001b86998006e08aa001b80608006e01d6001b84ad8006e00360085805c8021605ea008581b980216010a00d181b280346013e00d180c4803461c6a00d1819b803460d0e00d184a980346019200d1803d82402010b03730042c0bd4010b00b90042c1234010b0e8f0042c00dc010b061f0042c006c010b03df0042c2734010b0d970042c122c010b02810042c34cc010b04550042c03ac010b095b0042c0304010b044d0042c096c010b04770042c11cc010b046f0042c1efc010b00850068c034401bb00dd00f0c078406eb068501bac027c06eb05b901bac032406eb007b04804034606e600d1817a80346017200d1800d80346050200d1814180346006e00d180de803460c3e00d182268034604b600d18246803461d1e00d184e6803461cc200d1811d80346046a00d184e98034601a2037580ab80dd6119a0375848180dd61a2e0375851480dd60afe09588068c122c01a3048d0068c34cc01a304550068c03ac01a302810068c256c01a304770068c11cc01a3046f0068c1efc01a300850068c0dec01a3038f0068c0e5401a300f90068c030401a300610068c1ef401a300d101bac027c06eb072d01bac16e406eb05d901bac02bc06eb0d9301bac0cdc06eb008b01bac035406eb00d901bac3a6406eb0e8901bac032406eb007b048040cde132e033782d080cde0b3e0337834280cde018a0337806780cde14d20337850e8235201a304770068c11cc01a3046f0068c1ef401a3048d0068c274c01a3048b0068c34cc01a304550068c03ac01a302810068c256c01a307bf0068c021401a3037b0068c0e3c01a301010068c03e401a300610068c017c01a3037f0068c265c01a303750068c1a1401a30d230068c1d4c01a303350068c169401a306c10068c287401a308530068c2b3401a3063d0068c0cdc01a302190068c034407bb06f101eec18c40931037f869980dfe08aa037f807580dfe12b6037f804280dfe072a037f81c780dfe0fbe037f81bd80dfe00be037f804580dfe01aa037f82d380dfe0b4a037f869380dfe001a037f848080dfe0e16037f858980dfe06ee037f843680dfe0f76046c81bac168406eb059f01bac033c1a4d0085804280dd6010e0375805880dd60ba6037582d080dd6019e0d2681b9c0bd406e7039501b9c02e406e7003701b9c187c06e7048d01b9c3a3c06e709cd01b9c006c06e70d9701b9c34cc06e7045501b9c0a0406e7028301b9c06f406e7044d01b9c122c06e70e6101b9c190406e7047301b9c11dc06e7037301bac391c06eb037501bfc055c1a2d0375824580dd60c820375823980dd608ee0375823d80dd608fa0375814080dd61a660375822a80dd601d6037584ad80dd60e2e0375806080dd6112e0375823c80dd608ea0375825780dd60f7e037586a880dd60faa037583de80dd605ee0375804f80dd61b1a037582cf80dd60e860375863580b5206e7003701b9c187c06e7048d01b9c3a3c06e709cd01b9c006c06e70d9701b9c190406e7089701b9c11e406e7047501b9c12bc06e702f501b9c0e5406e700b901b9c0a0406e7028301b9c06f406e7044d01b9c096c06e70e6101b9c274c06e7037301bac055c06eb08cd01bac240c06eb0d1701bac28a406eb057f04ac40dce08e60373823b80dce1a660373822a80dce0182037383df80dce0916037386a880dce0faa037383de80dce05ee0373804f80dce017605d8817bc11ec05ef047d017bc0a0405ef0691017bc30e405ef0771014d40bd6017202f5824680bd61d1e02f5801b80bd60c3e02f5800d80bd607be02f584e680bd61b2e02f5869980bd608aa02f5807580bd6018202f580f780bd6050202f5814180bd6037a02f5812d80bd6026602f5824580bd61cc202f5844b80bd608f202f5823a80bd6096202f5831a80bd60c8602f583df80bd608e602f5823b80bd606ca02f586a880bd6013e02f582dc80bd60bb202f5813180bd604ce02f580c480bd6017602f583de80bd6079a02f5809480bd602ae02f5848280bd60d5a02f5848180bd6139202f581ee8224a0313009f00c4c11ec0313047d00c4c0a04031300eb00c4c256c03130d3300c4c1c5c178500bb8246802ee13a600bb8699802ee018200bb8140802ee0e5a00bb8245802ee013e00bb8239802ee08ee00bb823d802ee08fa00bb8075802ee12b600bb8057802ee015600bb86bb802ee0d0e00bb8703802ee11e600bb8340802ee183a00bb850e8121a0173048d005cc3a3c01730037005cc187c0173001b005cc0f7c017309cd005cc365c0173048b005cc0a0401730d33005cc1154017300eb005cc256c01730101005cc03e401730063005cc0184017301ef005cc0a0c017301bd005cc11340173025b005cc39840173023b005cc225c01730479005cc11d401730235005cc056c017309dd005cc240c01730d1f005cc340401730a29005cc2d6401730373005cc11ec0173047d005cc0bd4017300b9005dc11bc01770957005dc12bc0177083f005dc11cc01770463005dc077401770d1b005dc0c5c01770717005dc13f4017704ad005dc062401770997005dc1994017702a9005dc348c01770cff0710402e605ea00b98730802e61d1e00b98246802e6139a00b9801b802e6003600b9830f802e61b2e00b981ef802e6050600b98140802e6037a00b98226802e613ba00b980ad802e6120600b98514802e606e600b9844b802e608f200b9823a802e61a3e00b985ac802e61a6600b9822a802e601d600b98031802e600be00b98245802e60f7e00b983de802e6031200b9818b802e6070e00b981ba802e606fe00b983ef802e60f7600b98236802e610da00b9805a802e61af200b9811e802e6001a00b9869e802e6024e0b84805ac1234016b048b005ac02ec016b00b9005ac02d405ef05d3017bc260405ef00d1017bc199405ef0487017bc34940911) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47c8015c202c0057048b0015c225c005704790015c11d4005702830015c0a04005706ed0015c0b44005702870015c0a7c005704af0015c19040057046d0015c01bc0057006b0015c11cc0057086d0015c11dc00570a330015c399c0057047b0015c1e4408f9001b82468006e006e001b80f78006e0502001b81418006e037a001b830f8006e1d1e001b84e68006e0266001b87308006e112e001b823c8006e08ea001b86998006e0036002b8127800ae005a002b8015802e6149600b98608802e6138200b98263802e6024600b9826e802e603a200b98118802e6024e00b98756802e608e600b98351802e616b200b98434802e60f7e00b983de802e603be00b980ae802e6095a00b982aa802e6001e) (ReplayFast.packedGroup 2 0x2e6112e00b9823c802e608ea00b985ac802e6101600b98245802e6050600b98140802e6051200b9815e802e605e600b98150802e6096200b98321802e60f7600b98037802e600d600b98239802e608da00b9823b802e610da00b9823d802e6146600b98733802e60f22))))
def a4 : List (Nat × Nat) := [(13,0x38a0f0072030013c09104001c408203e), (21,0x38a0f0064030015009e04e02000e004101f00f0060028), (66,0x38a14101f00f007602a010007403400c), (90,0x65d0e285c01c20c004c824410007102f80c005a01f), (92,0x1c507803201800ac04f027010007002080f806002c), (93,0x17e438a14107f83b81c80e006a030017c08003881840bc05d026010406001d), (196,0xcba1c50a083f81e0080038818409e04c02080f8060029), (379,0x65d2e807142820e004f02700c005402780f8078020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3009cc2314027308f704c04029e112e00a7823c8029e08ea00a7830f8029e049e00a786088029e16b200a786998029e08ee00a782398029e08de00a783d18029e0f7a00a780ef8029e02ba00a7831e8029e0aaa00a780078029e049200848015c202c005702830015c0a04005702f90015c0a24005702bd0015c0bcc005702a10015c12c4005706430015c0a640057009b0015c23dc0057006f0015c2b64005707bb0015c11cc0057046d0015c11dc0057086d0015c24cc005709810015c28cc0057000d0015c028c08b9000b80688002e0036000b83528002e091a000b801b8002e03de000b81408002e0506000b80de8002e0c3e000b82268002e1d1e000b80998002e0916000b87308002e1a66000b822a8002e00c2000b80318002e0182000b80808002e0056000b81c78002e014e000b81bd8002e0016013981e6804e60252013980ab804e6119a01398442804e6194e0139868b804e6045a013982fb804e61a1a013985db804e61202013982d6804e60c7a0139823b804e6075201398239804e608de013983df804e60272019f81608067e067e019f837f81be202730333009cc1ae406b1000b80158002e014e000b81bd8002e072a000b81238002e1a66000b822a8002e0182000b80318002e01a2000b800d8002e0d4a000b84058002e0502000b81418002e006e000b80de8002e108a000b830f8002e089a000b812d8002e091a000b87478002e139a000b82458002e1cc2000b80e78002e08ee000b809c8002e08e6000b84818002e08de000b83df8002e0f7a000b856c8002e03c2000b83968002e0582000b83428002e189a000b80d58002e0932000b86bc8002e0682000b811e8002e159a000b80078002e0c5a000b824e8002e0c7a000b80058067e05be019f831d8067e033e0287818b80a1e0ed20287820c828a2039f048b00e7c225c039f047900e7c11d4039f047100e7c0a04039f0d3300e7c11ec039f068700e7c1d64039f047d00e7c133c039f04ab00e7c0b04039f075b00e7c196c039f06e300e7c1104039f05b900e7c02ac039f00a304c0404e6014e013981ca804e6005601398699804e608aa01398060804e601a20139800d804e6101601398140804e605060139801b804e6037a01398422804e60c3e01398226804e604b601398747804e6091a01398245804e61cc20139823b804e608e601398237804e60f7e013983de804e615b2013980f0804e60e5a01398160804e60d0a01398626804e6099e0139824c804e61af20139833b804e6047a01398566804e6001e01398316804e6093a0139831e804e6039e013980d5804e60dca01398005804e60c76013981f4804e6033e013981ea804e612ce0139809c80a1e170a0287843480a1e02be0287809f8061a00170d330005c11540017005f0005c002c050f00f70143c1fcc050f008b040d406ae050201ab8141806ae037a01ab8422806ae091601ab8405806ae08ee01ab8239806ae08de01ab83df806ae15b201ab83de806ae091a01ab84e6806ae035602868160c34cc058304f90160c01e40583007b048040a1e091a0287814080a1e0506028780de80a1e13a60287842280a1e09160287840580a1e08ee0287823980a1e08de028783df80a1e15b2028783de80a1e089a0287812d80a1e0d0a0287862680a1e0932028786bc80a1e047a0287856680a1e001e0287824e80a1e0c7a0287810c80a1e0f36028786ca80a1e10a6057e80f0c1ef403c307bf00f0c017c03c3028300f0c0a0403c308c300f0c0ccc03c30d7900f0c01bc03c30acd00f0c003403c30a3300f0c39d40b4d01ab823b806ae08e601ab8237806ae00d201ab802f806ae00ba01ab80d580786034a01e1831d807860c7a01e18007807860c2a01e1832a807860bfe01e183fc80786199a01e183dd811b2014f0d330053c1154014f00c10053c3984014f0e8f0053c1234014f01330053c00dc014f061f0053c07bc014f00d10053c0744014f001b0053c0a04014f02830053c06f4014f044d0053c122c014f02f90053c0bcc014f02a10053c02e4014f04f90053c055c014f00a700f0c345c05f5002b8699800ae08aa002b8060800ae00c6002b8730800ae1d1e002b8246800ae0266002b801b800ae0c3e002b80f7800ae01a2002b80e8800ae0036002b8140800ae0506002b80de800ae089a002b84e6800ae0916002b80f0800ae072a002b80fb800ae00560287816d80a1e05a20287814f80a1e02ae0287827c80a1e1a2e0287805380b8203c3048d00f0c398403c302c100f0c02e403c30157064840346003600d1835280346101600d1814080346050600d1801b80346037a00d18226803461d1e00d1824680346091600d1873080346112e00d1823c8034608ea00d186998034602b600d184e080346192200d1868f803461c5e00d181278034616b200d1822a80346005600d1805c8034601a201e1823d80786127601e183ac8078608fa01e182428078612ee01e180e1807860dca01e1832f807860d4a01e183bb80786101601e1823d8078608fa01e183338078613ae01e18245807860fb201e181bd807861a6601e1822a80786021201e1803180786103601e182d48078619ae01e1866c824d20387015b00e1c07bc0387028100e1c0a0c038701bd00e1c349403870a0106844037608f600dd823e803760cd200dd8245803760f7e00dd83dd803760f2200dd82368037610da00dd85198399a01a3037b0068c0e3c01a300690068c018c01a300610068c017c01a3005d0068c3a3c01a30e610068c123401a300370068c113401a3015b0068c347c01a308970068c11e401a304750068c0a0c01a302810068c06f401a30e2f0068c2d6401a309c10068c093c01a3061f0068c240c01a309dd0068c28a401a30c910068c273401a3048b0068c34cc01a304770068c11cc01a3046f0068c1efc01a307bd0068c1f7c01a301c30068c0c5c01a3063d0068c003c01a306150068c17fc01a304530068c1fe401a307bb0068c11b401a3086d0068c2c4c01a304ef0068c0db40b59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1180de80046108a0011873080046091a00118099800460c3e001180f78004603a200118127800461822001185ac80046098e0011811880046024e00118434800460456001180158004600520011812d8004608e20011809c800460f7e0011834480046118e0011814f800460dc6001182378004600de00118249800461a9e0011823980046095a0011800f8004600220084809cc030402730897009cc11e402730475009cc187c02730e61009cc093c02730c11009cc2d64027306a5009cc202c02730281009cc0a0c027301bd009cc21140273025b009cc34cc02730ad9009cc029c0273047b009cc1a1c02730771009cc11f4027304cf009cc12ac0273075b009cc3584027307d7009cc28cc0273) (ReplayFast.packedGroup 2 0x3f0869000fc093c003f09cd000fc04cc003f0e61000fc0a0c003f0473000fc18ec003f0da7000fc1e8c003f0165000fc1654003f013f000fc221c003f03d9000fc0f8c003f0551000fc203c003f075d000fc084c0a690011869980046112e0011823c8004608ea0011824580046089a00118140800460506))))
def a5 : List (Nat × Nat) := [(5,0x38a0f0072030013c091040010407c030), (8,0x7142820f0077038019a0c00578278122080038010407c031), (15,0x31a07141e00e406783201700af0560244114088042010406c031), (83,0x65c0e285041dc0d006682bc158099048823810e04101f00c403e00c), (104,0x38a0f0072038418009e048820008203e), (110,0x1c08cba5d00e2830013c09c040015008203e01e00c0044004), (225,0x3b59ac0cba1c50a083fc1c20cf066826412208001e00c005a029), (231,0xe046b032e87142c00e00600278138080026010405a029), (240,0x2e807142820f0070032013c09c04201c00c005e02780f8078020), (352,0x580180080030813c09204502080b405201f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b804f800ae0b42002b82cf800ae018a081e800fc0a04003f0283000fc06f4003f061f000fc145c003f0b87000fc0fa4003f03d5000fc07bc003f044d000fc04cc003f09d3000fc1e74003f0e6d000fc37cc003f076d000fc0efc08c1001b82468006e1d1e001b80998006e0016001b801b8006e0c3e001b812b8006e07be001b82248006e139a001b86cb8006e0502001b81418006e037a001b82268006e0916001b87308006e112e001b823c8006e08ea001b86998006e02b6001b84ee8006e0022001b84818006e1a3e001b85148006e04fe001b85ac8006e0036001f823d8007e08fa001f82678007e0cee001f800f800ae0f7e002b8237800ae0962002b8257800ae107e002b84ab800ae08e6002b802a800ae00c6002b818b800ae095a002b801f800ae005600d183528034612ee00d180e181b92005701010015c03e4005700eb0015c0a04005702830015c06f4005700110015c09fc0057044d0015c00ac01a3046301544007e08f6001f823e8007e091a001f830f8007e04ae001f81ef8007e112e001f823c8007e08ea001f87308007e089a001f80ad8007e1a3e001f85ac8007e0502001f81418007e037a001f80088007e04fe001f84818007e13ba001f85148007e139a001f86cb8007e0916001f86998007e008a001f801e8007e0082001f800f80346074a00d1802a8034608e600d1825a80346070e00d181c780346095a00d1831a8034607aa00d1818b803461a3a00d180748034605c600d182448034605aa00d184ad803460d0200d1804e82fa2003f047b000fc11f4003f04cf000fc19dc003f048d000fc187c003f03df000fc225c003f0479000fc11d4003f0e61000fc1134003f015b000fc347c003f0b59000fc0a04003f0283000fc06f4003f0011000fc09fc003f0903000fc2774003f01ef000fc096c003f09cd000fc04cc003f00f9000fc0404003f001f0068c202c01a306a50068c1b9401a304810068c199c01a306870068c24ec01a307590068c349401a30a010068c275c01a306e10068c232c01a304950068c0e4401a303b10068c182c01a303630068c09ec01a30a130068c09f401a306270068c170401a302670068c09d401a30da90068c15b401a306930068c257401a300f502514007e01d6001f823d8007e08fa001f82468007e0c3e001f81ef8007e112e001f823c8007e08ea001f82268007e02b6001f868f8007e16b2001f81408007e0506001f80de8007e0022001f813f8007e1206001f84ee8007e1452001f84e68007e1b2e001f82458007e12b6001f800f80346013a00d18015803460c6a00d183208034608e600d1825a80346095a00d181ea803461a3a00d1838b8034609120be88015c0274005702810015c0a0c005701bd0015c00440057027f0015c03ac0057095b0015c0404005700f90015c11ec0057047d0015c0e3c005706bf0015c118c0e2d001f82468007e0502001f81418007e037a001f80088007e04fe001f80758007e0916001f84ad8007e0202001f807c8007e02b6001f80f78007e089a001f812d8007e112e001f823c8007e08ea001f83438007e09fa001f83328007e0942001f82448007e1a4a001f85008007e090e001f82478007e0722001f81d88007e08c6001f831a8007e0592001f86fa80b2a00370257000dc123400370477000dc2a9400370473000dc190c00370641000dc0e940037037b000dc018c062d000b81408002e0506000b801b8002e037a000b84228002e091a000b80f78002e0c3e000b82268002e04b6000b87478002e139a000b80998002e0916000b87308002e1a66000b80058006e04fe001b80088006e03a2001b87438006e099e001b84db8006e08fa001b83a48006e0d0a001b823d8006e08ee001b82398006e08de001b83df8006e099a001b80158006e0036001f81278007e1b4e001f83d18007e098e001f808f8007e07da001f80ef8007e024e001f80eb8007e10d2001f800f8034602ba00d1828b803460a6e00d182b9803460aaa00d1845b803460b0e00d181f1803460eba00d1829a80346086a00d184e9803460f3a00d185e0803460aca00d181098154200570e610015c0a04005702830015c06f40057027f0015c004400570e870015c133c005706510015c187c0057044d0015c055c005708cd0015c345c1589001b86998006e0266001b80f78006e03a2001b823b8006e08e6001b83218006e072a001b82378006e0f7e001b83de8006e0036002b802f800ae00c2002b8031800ae03ee002b8320800ae071e002b84da800ae06f6002b8306800ae0f76002b8236800ae10da002b8519800ae1af2002b82d3800ae001a002b81b6813ba00370477000dc11cc0037046f000dc1ef400370d33000dc04cc003701ef000dc074400370643000dc0e54003707bf000dc1dfc00370059000dc0e240037038f000dc190400370179000dc07dc00370d35000dc131c00370023000dc003c0037023102cc4004603de001180ad8004613ba0cae8005c1234001700370005c07bc001702810005c0a0c001701bd0005c187c0017044d0005c096c00170e8f0005c2734001701330005c122c00170e610005c225c001704790005c11d400170d330005c006c0017080b0005c1a94001700d10005c07440017000b0008c093c00230a4b0008c3044002304c70008c048c00230b590008c08c4002301270008c21a4002300110015c015c005702530015c0e34005703910015c007c005704770015c11ec005706870015c24ec005707710015c1d640057047d0015c1214005704cf0015c199c005708cb0015c12ac005709d70015c1254005706790015c00ac0273065b009cc00a40f7d002b81c6800ae04a6002b8127800ae112e002b823c800ae08ea002b8237800ae14fa002b84d8800ae096a002b829b800ae0ae6002b809f800ae07b2002b81f1800ae0aa2002b81098203a0053009b0014c11ec0053047d0014c19a4005307bd0014c1eec005308f70014c11b4005309810014c21b4005300a30014c28cc005304930014c003408b9) (ReplayFast.packedGroup 3 0x3f827e800fe0d22003f8332800fe013e003f8244800fe007e00d1871a80346059200d1800f80b2a007f061f001fc0f7c007f044d001fc0bac007f001f0176400ae0036002b8246800ae1d1e002b8099800ae0016002b801b800ae0c3e002b812b800ae07be002b8224800ae139a002b86cb800ae089a002b812d800ae0916002b8730800ae0502002b823b800ae154a002b8239800ae0f8e002b8237800ae0c86002b8320800ae074a002b83df800ae0182002b8075800ae008a002b800f800ae0056003f81a0800fe0582035a8015c122c005702810015c256c0057002b001fc23cc007f0997001fc0b04007f00d5037b400ae0502002b84ad800ae0912002b8342800ae0672002b81a1800ae0e2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd18068803a6072a00e98121803a608e600e9825a803a6095a00e9800f803a6091200e9838b82fa201a3061f0068c0f7c01a309cd0068c365c01a308970068c11e401a304750068c190c01a306350068c11cc01a304b50068c265c01a304ad0068c007c0e2d003f8140800fe12b6003f830f800fe139a003f86cb800fe089a003f812d800fe0d0e) (ReplayFast.packedGroup 1 0xfe01d6003f8060800fe00c6003f823d800fe08fa003f8246800fe0c3e003f81ef800fe0916003f844b800fe08f2003f8140800fe12b6003f801f80346013a))))
def a6 : List (Nat × Nat) := [(5,0xe283c01c80c004f024408203e), (8,0x4001c20d40678334132091), (13,0xe283c01c80e10600278122041), (15,0x7141fe0e4067833417c0bb05b82bc132091), (20,0x1c08cba5d00e2827011408404001840bc04f02480f8078022010007c018004), (21,0x65c0e283c01c80c004f0244100041), (31,0x197438a141072038019a0c005f02bc13209104001f80e205e02080e806c030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f003dc2eac00f70c7d06d6400fe0ef6003f8352800fe0502003f8141800fe050a003f8548800fe1c2a003f8203800fe0812003f85ff800fe1596003f86e9800fe1cc2003f81f5800fe02b2003f844b800fe02fe003f8652800fe15b6003f83a6836b2006f0691001bc0284006f0b63054e4007e0016001f81408007e0506001f81428007e1522001f86e98007e1cc2001f81f58007e02b2001f86998007e0a46001f85cf8007e0772001f85e88007e1a0a001f83b28007e17f2001f85408007e02fe001f80db8007e036a001f827e8007e10fa001f85608007e16f2001f83328007e086e001f82988007e12d6001f8210814a20037000b000dc0a0400370283000dc0a1400370acb000dc2a4400370e61000dc0fac00370159000dc34cc00370477000dc11cc00370639000dc006c003f086f000fc007c006f0037001fc2974007f0121001fc07c4007f01bb001fc170c007f059b001fc37ac007f0793001fc13b4007f0641001fc06d4007f0643001fc08c4007f03c3001fc0f04007f03b7001fc0e3c007f037b001fc1c04007f0b5b001fc062c007f03db001fc0f54007f0541001fc157c007f01f902ef400de1cc200378005800de00360037800f800de10de0037823b800de08e600378237800de0f7e00378141800de02b200378140800de050a003786f1800de0c72003785ff800de159600378548800de07d600378699800de17f20037827d800de175a00378450800de07fa00378320800de10d200378116800de07fe0037812f800de081200378203800de1c2a0037865e800de071e00378117800de0472003782ef800de00b600378030800de00c600378034800de176e0037833d800de006e003f8321800fe1002003f81bd800fe0896003f82d6800fe1c26003f831e800fe0e96003f800a800fe0f7a003f85ee800fe0b92003f83d3800fe096e039a801bc0a04006f0283001bc0a14006f0acb001bc2a44006f0d33001bc3984006f0159001bc11dc006f0473001bc378c006f03eb001bc2fe4006f0641001bc0e3c006f005b001bc0304006f0ba3001bc133c006f0677001bc11bc006f0dd3001bc08ec006f017f001bc21d4006f0cc1001bc1f24006f025d001bc00dc007f080b001fc2b4c007f08cb001fc2c64180d00378730800de14fe00378140800de050600378142800de159600378548800de1a66003780ac800de08ee00378239800de1bc6003781f5800de17f200378320800de071e0037802d800de021200378075800de0182003785ff800de0c6e003785d1800de0c72003786e9800de006e003f810f800fe0e56003f85dc800fe0e32003f84bc8125a006f03f5001bc05fc006f0281001bc0a0c006f0285001bc2b2c006f0a91001bc34cc006f0e61001bc0564006f0477001bc11cc006f0de3001bc0fac006f0bf9001bc1904006f038f001bc016c006f005f001bc2ffc006f0637001bc2e8c006f0639001bc374c006f0ae5001bc2bb4006f0497001bc00dc007f063d001fc35a4007f09ad001fc325c0a2500378287800de1992003781ea800de170200378218814b2003f086f000fc11dc003f0473000fc11bc003f07bf000fc0a0c003f0159000fc0a04003f0285000fc378c003f0acb000fc2a44003f0dd3000fc0fac003f0d33000fc06c4003f01af000fc166c003f0c8d000fc2e8c003f0bad000fc0ff4003f0641000fc0ffc003f0cbd000fc297c003f038f000fc08e4003f05df000fc20bc003f07bd000fc016c003f018d000fc2d8c003f005f000fc19540c79001b823b8006e08e6001b81408006e0506001b81428006e1596001b85488006e1ba6001b87308006e07d6001b80ac8006e1a66001b82918006e173e001b81e78006e0772001b81dd8006e17a2001b86828006e17f2001b85408006e13e6001b80bf8006e036a001b83208006e10fa001b85588006e071e001b821b8006e0896001b833e8006e0e96001b812882aa200170e610005c0a0c001702810005c123400170e8f0005c2734001700370005c11340017061f0005c06f40017000b000dc095c00370d97000dc006c003f001f001fc09fc007f0e87001fc133c007f047d001fc1944007f047b001fc11dc007f0aa5001fc1f1c007f050f001fc3654007f0517001fc0fa4007f0abb001fc00ac007f0161001fc057c007f09c7001fc14c4007f0869001fc223c007f075104e4400ae07aa002b84fc800ae1122002b80b68271a003f001b000fc1234003f0e8f000fc04cc003f000b000fc00dc003f061f000fc095c003f03df000fc1124003f09cd000fc365c003f0281000fc0a0c003f01bd000fc1134003f025b000fc122c003f0e61000fc225c003f0479000fc11d4003f0d33000fc00ac003f047b000fc11f4003f001f001fc1efc007f04b1001fc12bc007f0957001fc0e54007f0055001fc0304007f00eb001fc00fc00f7006b003dc01ec0147080b0051c1a94014702b50051c073c014708cd04a8401ee091a007b8245801ee0502007b8699801ee06ca007b84cb801ee0192007b84a9801ee00f60900801fc0a04007f0687001fc0a8c007f02a5001fc13f4007f069f001fc027c007f0d2b001fc256c09a9001f823d8007e08fa001f82678007e0cee001f82468007e0c3e001f812b8007e07be001f84e68007e1b2e001f82268007e0916001f87308007e112e001f823c8007e08ea001f81408007e1a66001f80228007e007a001f80208007e1aa2001f801f8007e074a001f82398007e096a001f82568007e1712001f800f8028e16b200a382448028e0dca00a3802a8028e0cca00a381c78028e09fa00a382558028e0c6a00a3816a8028e052e00a383bb8028e0eea00a3838b8028e17d200a380778028e09f200a382708028e014600d1805582602007f048b001fc3544007f047b001fc11f4007f04cf001fc19dc007f0281001fc0a0c007f01bd001fc096c007f048d001fc3984007f0d33001fc0304007f07d5001fc00fc01a3080b0068c1a9401a306e50068c12ac01a306870068c13e401a309510068c2874198d) (ReplayFast.packedGroup 3 0xd180fc8177a014706390051c383c177d007b8437801ee02b2007b82cd801ee036a007b80d8801ee03e2007b82e1801ee0502007b8141801ee050a007b80dd801ee1442007b8090801ee17fe007b8565801ee1522007b86e9801ee07d6007b8287801ee106e007b86f4801ee0316007b813b801ee07b6007b8501801ee0abe007b82068220a007f001b001fc007c007f047b001fc11f4007f000b001fc0a04007f0283001fc0a14007f0bff001fc2b2c007f0a91001fc374c007f0e61001fc0fac007f0159001fc34cc007f0bad001fc0ff4007f0b9b001fc1dec007f0adf001fc1244007f03ff001fc3854007f0cbd001fc13f4007f06a5001fc191c007f0665001fc123c007f0037001fc20bc007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b8142801ee02b2007b852e801ee10de007b8090801ee03e2007b8276801ee076e007b83c9801ee0782007b81e1801ee0462007b844b801ee08f2007b823a801ee0376007b86f5801ee16b2007b82e1801ee07d6007b8699801ee18ce007b803d8028e19ca00a383de8028e014600d1825680346001e00d182cc80346046e00d182a0803460abe) (ReplayFast.packedGroup 0 0x7b8031801ee00ba007b8140801ee0506))))
def a7 : List (Nat × Nat) := [(5,0x7141e00e40600278122041), (13,0x197038a0f0072033c1980ae04f024408203e), (15,0xcba1c5078039019e0cc04f024410a041), (21,0x7141f20e406782f81760b805b82bc14c084), (27,0x3589abc38a0fe070033019009e04001e40e206402a0134060020), (31,0x7141e00e406783301900ae04f024408203e), (61,0x197438a14107c039019e0cc064830416c0ae04f0264122084038810407c01f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12785988049e02b2012786998049e048e012780688049e1636012781228049e01a601278093804ce00b6013381c8804ce0266013985e6804e60f060c588099c18fc026704cf0099c0d4c026703570099c123c026700a10099c275402670a6d0099c14540267051303664049e01a6012780c08049e0242012782378049e1662012781f58049e02b2012780318049e00ca012780758049e1b7a012780508049e087a012781388049e1516012785998049e07c6012782d58049e046204de8074c0a0c01d302810074c06ec01d3007d0074c211401d304770074c11cc01d3046f0074c1efc01d30e5d0074c18e401d301590074c34cc01d300e10074c03d401d3038f0074c03a4024f06410093c2f34024f0783062c403d608ee00f58239803d608de00f583df803d60c7200f58003803d6050200f58141803d6037600f5872e803d602b200f58699803d600b600f58032803d600fe00f582de803d60f5200f58122803d601a20dde8074c001c01d301210074c056401d30d330074c0e4401d3038f0074c123c01d306410074c199401d300d10074c2b6401d302450074c1c2401d302390074c182401d308150074c07340dd500d180908034607d600d180ac80346030200d183d0803460ae600d181f180346039a0540803fc0a0400ff0283003fc06ec00ff0477003fc397400ff0639003fc11cc00ff0d33003fc092c00ff098f003fc0fd400ff0b1b003fc0e3c00ff0ddf003fc38941acd007d81f5801f602b2007d8521801f612f6007d80fd801f612de007d8698801f6036e007d83ab801f613b60542803dc11dc00f7003f003dc002c00f70e5d003dc0a0c00f70ba3003dc0ff400f704cf003dc385400f70677003dc01ec00fb0e53003ec2ba4156d007b823b801ee08e6007b8730801ee0016007b81f5801ee02b2007b8141801ee007e007b8450801ee023e007b8320801ee071e007b81fe801ee080a007b812f801ee09f6007b85d1801ee08de007b83df801ee1cba007b831c801ee0036007b8598801ee112e007b823c801ee1a66007b802d801ee00ca007b803d801f61016007d8352801f618a2007d8416801f61c3e007d83c8801f615da007d861f801f615ce063c803dc11cc00f70e61003dc002c00f703eb003dc056400f70283003dc00fc00f708a1003dc047c00f70641003dc0e3c00f70e5d003dc34cc00f7001b003dc2cc400f7005b003dc019400f703fd003dc11bc00f707bf003dc18e400f7007b003ec2bbc00fb0a59003ec2acc00fb0b49003ec144c00fb04fd003ec1a7c1ab9007b8239801ee1cc2007b8005801ee07d6007b80ac801ee0506007b801f801ee1142007b808f801ee0c82007b81c7801ee1cba007b8699801ee0036007b8598801ee00b6007b8075801ee00be007b81fe801ee08de007b83df801ee0c72007b8003801ee1cfe007b85748375a007f0473001fc11bc007f07bf001fc002c007f0e5d001fc18e4007f001b001fc3984007f03eb001fc0564007f023b001fc0a0c007f0b9f001fc194c007f011d001fc0f3c007f03b9001fc26ec007f0a4f001fc37dc007f0a51001fc298c007f05fd001fc3414007f04cf001fc3314007f0be7001fc05fc007f01b1001fc0974007f0c41001fc0814007f0207001fc2724007f0677001fc1904007f0643001fc1f24007f003f003dc2c2400f70df1003dc085400f70b99003dc2d0400f70525003dc10bc138d003f81c7800fe0ca6003f8267800fe0a46003f8114800fe1662003f8699800fe00b6003f8031800fe00ca003f8075800fe007e007b8405801ee1826007b8625801ee105a007b8333801ee093e007b838a801ee13ae007b824a8132a007f0e97001fc2d14007f00e106104006e1cc2001b80058006e02b2001b844b8006e08f2001b823a8006e0506001b81408006e1a66001b81428006e1ba6001b85488006e1596001b800d800fe08f6003f823e800fe099e003f833b800fe003e003f8437800fe007e007b852e801ee03e2007b80dd801ee1442007b82cd801ee1bd6007b86f3801ee036e007b80da801ee16b2007b803d801f61016007d8352801f61196007d8372801f60956007d824b801f60eb2007d8346801f60f9a007d8060801f60202007d85e5801f600fe007d803e803460b6e00d1846b8034604c600d1832b803460dc200d183aa8034604ca00d182ad82b8a00f70281003dc0a0c00f70285003dc056400f70a5d003dc225c00f70479003dc11d400f701bb003dc07c400f70deb003dc2d6400f7086f003dc170c00f70bff003dc2b2c00f70a91003dc08ec00f70235003dc34cc00f7007b0068c2cec01a307bf0068c383c01a304b10068c12bc01a3083f0068c0e3c01a3005b0068c2a5c01a300610068c03ac01a300f90068c0abc01a3072f0691401ee0242007b8437801ee03e2007b83c9801ee0462007b8140801ee0506007b8142801ee02b2007b852e801ee112e007b823c801ee08ea007b80dd801ee1bd6007b85ac801ee0b86007b8565801ee1522007b86e9801ee1a66007b803d8034600b600d181c480346072200d181c780346178a00d1816b80346052a00d186ad8034601420670803dc0a0400f70283003dc0a1400f70159003dc297400f7086f003dc048400f701f1003dc13b400f70793003dc0f1400f703c1003dc0f0c00f70231003dc225c00f70479003dc11d400f701bb003dc37ac00f70b59003dc166c00f701b5003dc06c400f705c3003dc2b2c00f70a91003dc0fac00f7023b003dc34cc00f7005d003dc017c00f70061003dc018c00f700eb003dc03e400f7007b0068c028c01a30ce50068c1ef401a300d10074c003c01d306f50074c166401d302670074c08dc01d305d70074c150401d3055f0074c09f401d309ab0074c08e401d305670074c09a40ca900d1823d8034608fa00d185ff80346159600d1854880346112e00d1814080346046a00d182568034608e600d1831c803460c8200d18321803461c1e00d181c78034606f600d186db803460e5e00d1869180c6a0147050f0051c0f540315) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbcd0099c2f7c1431012780908049e02b2012783048049e102a012780e681baa01d302830074c0a0401d301bb0074c01f401d304770074c11cc01d3046f0074c1efc01d30e5d0074c18e401d30b310074c0fac01d301590074c34cc01d300e90093c2d24024f08070093c140c024f01270099c19040267038f0099c016c026700c10099c03ac026700f90099c04cc02730841009cc2f34027307b5009cc1e2402730271026b404ce0c7e01338267804ce1a6601338099804e613fe0139828a804e601b60139806b804e601420139849f804e614d201398247804e6087a01398414804e601020139840282b420267063f0099c25e40267059f0099c168c026700a10099c031c06a5012785a48049e08de) (ReplayFast.packedGroup 2 0x26702810099c0a0c026701bb0099c21140267080b0099c2b64026706390099c001c02670e5d0099c2cc402670e610099c0fac02670d330099c0344026702450099c049c026702390099c169c026707090099c017c02670ddd0099c35b4026700e30099c03940267005b0099c1f34026709410099c0e34026708cb0099c18ec0267))))
def a8 : List (Nat × Nat) := [(13,0x38a0f0072033c1980ae04f024408203e), (31,0x18d038a0f0072033015c09e048821408203e), (61,0x197038a0f007203301900ae04f024408203e), (62,0x3901c20d4066032418a0c104c8244108041), (63,0x32e07142820c906082b815a0a004f024410806e027810407c03c), (81,0x71417c0bc05d82dc15409a), (104,0x1c80d4066032418a0c10548298132091), (116,0x32e07141c80ce06603241820ae04f026412208404001c408203e), (122,0xcb81c507203301920c1057027813209104202000dc04f02080f8078038), (147,0x32418a0c1054826412c091), (153,0xc681c507803901c00ce06603241820ae0548244100070027810407c01f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd10093c0a04024f01bb0093c2cc4024f08970093c11e4024f0d330093c039c024f01270099c12cc0267046f0099c19040267038f0099c016c026700eb0099c39bc026703650099c1ef40267009f0099c381c026707070099c0fdc02670b510099c2cbc02670d2b01744049e1aa2012781418049e1cc2012782918049e01a2012780908049e1662012781f58049e02b20127844b8049e08f20127823a8049e1a66012780038049e02220127802d8049e071a012781c78049e18ce01278093804ce179a0133843e804ce03fe01338410804ce0a4e01338304804ce115a0133862d804ce04720133831a804ce0b4e0133801382c42024f08970093c11e4024f04750093c0e3c024f04af0093c319c024f03910093c001c024f0d510093c148c024f047b0093c11f4024f0d330093c2f14024f048f0093c0b5c024f06650093c29b4024f08070093c049c026702390099c04fc0267007b0099c169c0267046b0099c02440267036f04264049e013e012781418049e0dd2012783048049e0f7a012781318049e0baa0127822e8049e017e012780618049e18e605a68088c0194022300eb0088c39c41ac900e786998039e08e600e7831c8039e0c8200e781c78039e00b600e780328039e01d600e787388359201a301210068c0fac01a301590068c263c01a301810068c049c01a300d10073c2f5c01cf04e50073c22b401cf04df0073c0f8c0ebd00d180c08034607d600d180ac803460b8600d1839c803460ebe00d181f18227200f700070384400fe0062003f800d800fe1662003f8005800fe1cc2003f8141800fe0502003f8699800fe09f6003f83bd800fe15be003f8418800fe09fa003f834f800fe0d4a003f8332800fe09aa003f8547800fe007e007b8557801ee091e007b81c8801ee022a007b856e801ee01d6005a801fc2a3c007f047b001fc11f4007f0b31001fc3984007f03eb001fc0564007f0283001fc34cc007f0b9f001fc0474007f03b9001fc26ec007f0df7001fc2944007f0be7001fc3314007f0e27001fc3104007f0dd5001fc123c007f00eb001fc0e4400b50031800d800c6001600318730800c6050600318140800c608ee00318239800c60c720031872e800c608de003183df800c6007e0031803d800c6037600318422800c600fa00318073800c604fe00318623800c6159600318003800c6006200d183208034601a2011184058044615b201118074804460042011186b68044601c60111807280446157a09408074c0a0401d302830074c06ec01d30e610074c048401d303eb0074c056401d30d330074c21f401d30bdf0074c07fc01d308210074c343c01d308eb0074c1eac01d303f90074c149c01d306090074c2ca401d302370074c0f6c01d304110074c22b401d307bd0074c234401d309c90074c30bc01d301b10074c099c01d304150074c23f401d307a50074c2c3c063900218422800861596002184058008615b20021800380086132600218267800860e9200218010803a6022e00e9855e803a6119e00e986e7803a6004e0bf28010c133c004307490010c21140043080b0010c2b64004300070010c230c00430bf30010c009c004308470010c1e5c0043059d0010c340c004300210277401fe08ee007f8239801fe08de007f83df801fe0c72007f8003801fe0502007f8141801fe0376007f872e801fe00ca007f803f803a61bbe07a88068c2b2c01a300070068c311c01a3027f0068c0a0c01a30e610068c0a0401a301bb0068c01f401a301210068c11bc01a30b310068c0fac01a301590068c34cc01a301190068c388c01a300e10068c0fe401a300990068c2f7c01a301ff0068c1e0c01a308210068c343c01a308eb0068c149c01a306090068c08dc01a308ad0068c1ef401a30c5b0068c06c401a306430068c23f401a30d9101a44026602320099808a80266159600998422802661326009981a38026618f2009985f780266099e0099826680266013200d185f98034601220c428018c11dc006306390018c2b2c006300070018c09fc006302810018c0a0c006301bb0018c211400630e5d0018c3984006301590018c34cc0063098f0018c0604006300d10018c049c006302450018c08e4006300310074c202c01d30ad90074c169c01d307090074c009c01d302770074c377401d30d6d0074c038c01d300e50074c184c01d301130074c250401d30ac90370400c6047200318122800c608ee003181f5800c602220031808c800c61c4600318070800c61cd6003183a6800c60b7a003180c1800c6032600318018803a60c7600e9837e818f201cf02830073c398401cf000b0073c11dc01cf003f0073c01ec01cf02810073c06ec01cf007d0073c048401cf04730073c11bc01cf07bf0073c397401cf06390073c006c01cf0b310073c056401cf0d330073c03a401cf080b0073c039c02670b490099c0a34026702bf0099c0d44026708070099c1eec026708270099c11b40267086d0099c144c02670133009cc19040273038f009cc016c0273005f009cc169c02730239009cc1ba402730609009cc333c027301ff01aa404ce0c7e01338267804ce0cee01338405804ce104e013385a4804ce0a0601338140804ce0506013380dd804ce166201338730804ce1a6601338068804ce024e01338122804ce0472013382d3804ce0e120133802f804ce11c6013383e6804ce108203548073c398401cf000b0073c006c01cf04770073c00fc01cf007b0073c03a401cf080b0073c0a0c01cf02810073c06ec01cf007d0073c211401cf01210073c11cc01cf046f0073c1efc01cf0e5d0073c18e401cf0b310073c0fac01cf01590073c34cc01cf00070073c2b6401cf01330073c190401cf038f0073c016c01cf00f50073c017c01cf00c10073c377401cf0d6d0073c039c027300e3009cc0394027305a7009cc250402730239009cc2cb4027306e9009cc18240273055f009cc1ef402730263009cc0f84027303e5009cc1b0c027306c1009cc3a7c0273034d009cc2bfc0273063d009cc287c14f1) (ReplayFast.packedGroup 3 0x2830047c3984011f05230047c0344011f047b0047c11f4011f0b310047c225c011f04790047c11d4011f0d330047c023c024f07bf0093c11bc024f04af0093c12cc024f038f0093c34dc024f005b0093c0194024f00eb0093c3594024f044f0093c027c024f05d10093c09d4024f08ef0093c09c4024f0aad0093c26a4055d008f81418023e1cc2008f82918023e01a2008f80908023e04b2008f85988023e112e008f823c8023e0502008f86998023e1aa2008f80938023e01c2008f8047804ce01aa0133806c804ce09660133849e804ce0c8201338232804ce018201338075804ce0882013382dc804ce12b601338131804ce0d42013382938210a024f0d510093c0a0c024f0e610093c148c024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe98140803a6037600e9803e803a6099e00e98405803a6095600e98352803a60eb200e9832d803a60eb600e983bb803a604b200e98343803a601a200e98598803a607d600e9844b803a608f200e9823a803a61a6600e98003803a61ac200e9802d803a60f9a00e981c7803a605c200e98257803a6179a00e9843e803a601d2012785b28318a011f) (ReplayFast.packedGroup 0 0x3a608f600e9823e803a6050600e98730803a60a46))))
def a9 : List (Nat × Nat) := [(16,0x5d00e283e01e00e4070035018208103801b808203e01800bc05201f), (24,0xcb81c507803901980ae04f024408203e), (31,0x38a0f007203301900ae04f024408203e), (61,0xdc05e02780f806002f013008003e016), (63,0x65c0e285041920c105702a014009e04882100dc04f02080f8078038), (71,0x65d0e283c01c00ce06603241820ae04f0244100071027810407c030), (76,0x5d00e283e01e00e4070035019c0cc06082040e206e02080f803e00e), (104,0xcc06483141820a904c8244108041), (115,0x32e98d038a0e005702a013c08003881b809e04101f00f006001f), (116,0x65d0e283c01c80ce066032418209104001c009e04101f00c005e01f), (136,0xcba1c50a0838013c08003881b809e04101f00c005e01f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1590047c0a0c011f00090047c05ec011f05230047c21ac011f07390047c1824011f02390047c0fac011f05410047c08dc011f04e70047c149c011f0a9b0047c153c011f025d0047c08c4011f02810047c06ec011f007d0047c2114011f00d10047c2aac011f02850047c2cc4011f08970047c11e4011f04750047c11c4011f0d330047c3934011f003f0047c11ec011f047d0047c133c011f0ac30047c023c026707bf0099c1b8c026704af0099c0e3c0267005b0099c030402670e470099c37bc02670af7015a4023e08f6008f823e8023e099e008f85618023e0cee008f81408023e1a66008f86a88023e011e0133802d804ce018201338723804ce101601338352804ce119601338255804ce024e07208047c34cc011f03910047c0e3c011f0bc50047c0a54011f0671016b400fe1536003f8118800fe08ee003f8239800fe08de003f83df800fe0f7a003f8740800fe088a003f831e800fe1312003f80c7800fe0a56003f8727839420063000b0018c0a04006302830018c002400630aab0018c0a1400630b310018c3984006308970018c11e4006304750018c34cc0063001b0018c00fc006300bd0018c321c006300310047c1dec011f0adf0047c13f4011f069f0047c1a94011f06650047c1354011f008f0099c0ff402670aaf0099c370c0267048f0099c03ac02670391002d4023e09fa008f83328023e0d4a008f834f8023e0016008f81408023e0506008f85558023e050a008f85988023e02f6008f87308023e07d6008f80ac8023e1a66008f86e08023e09c6008f82fe8023e011e0133812e804ce03fa013381fc804ce091e01338243804ce0722013385a18016a017b0283005ec006c017b03eb005ec0564017b03f5005ec023c017b0bad005ec0ff4017b03ff005ec1004017b0cbd005ec297c14cd008f80bd8023e07d6008f80ac8023e0506008f86e08023e09c6008f82fe8023e1a0a008f8104822aa006304770018c11cc006302830018c39840063000b0018c00240063001b0018c19040063038f0018c00fc006302810018c2aac006302850018c2cc400630d330018c00c4011f005f002d400fe0506003f8730800fe0016003f800d800fe1746003f8267800fe0cee003f80bd800fe07d6003f80ac800fe04fe003f8584800fe07f2003f8455800fe0372003f8682800fe0336003f838882ada006304770018c11cc0063046f0018c1efc0063000b0018c0a04006302830018c002400630aab0018c0a140063017b0018c3984006303eb0018c056400630d330018c00c4007f086b001fc2eb4007f03fd001fc0ffc007f0e15001fc32f4007f05df001fc08e4007f0195001fc367c007f0453001fc393c007f0e13001fc18f4007f000f03de400c608ee00318239800c608de003183df800c602f6003181f5800c602b200318141800c61b8200318522800c609c6003182fe800c6190600318682800c60c3200318119800c60412003183de800c6047200318455800c6135a003181f8818f2003703eb000dc05640037011f000dc33cc00370c95064c400261cc2000980058002607d6000980ac80026112e0009823c80026050600098140800261a660009800d800261662000980188002608f60009823e80026099e0009801f8002604b200098291800260242000980dd8002600fa0009806880026011e0009841a80026150a000985488002600a6000983df80026101600098352800261aa200098334800260cce00098255800260d0e000983b8800260eb2000984eb800260eb60009824a800260cf2000983dd8002608da0009843680026187e0009809980026017a0009805f800260fe6000982d280026047200098374800260abe000983de80026159a0009811b800260c5a000980048357a026707210099c3a7c026702630099c149c0f790127823d8049e08fa012784b88195a01d30d510074c11ec01d3047d0074c02fc01d300c30074c373401d30c7303f94023e0506008f87308023e0016008f801f8023e0a46008f81408023e0376008f803e8023e0242008f80188023e08f6008f823e8023e099e008f81f58023e02b2008f86998023e011e00e9813f803a61a2600e9862b803a6132600e98561803a6104200e981e6803a617be00e980ff803a611d600e98438803a60c1200e980d8822b2011f02830047c3984011f000b0047c00fc011f05230047c0344011f02810047c06ec011f007d0047c00c4011f047b0047c006c011f0b310047c225c011f04790047c08d4011f0d330047c023c01d30b490074c129c01d30bb30074c258c01d309870074c13f401d3069f0074c1a9401d306910074c03a4024f0b3b0093c0a74024f04d90093c383408c900e98348803a60d4a00e98141803a6050200e98038803a6166200e98699803a614ee00e980748049e058a012782328049e0182012780758049e02120127848b8049e17720127842080c2a01d302830074c0a0401d300710074c29dc01d306a50074c1a7c01d304fd0074c2cc401d308970074c11e401d304750074c34cc01d304d90074c383401d307350074c016c01d304650074c1f3401d30b530074c12bc01d3085b0074c210401d3087d0074c07fc01d30b050074c29cc01d302d90074c1c3c01d3051303644023e0506008f87308023e0016008f801f8023e0a46008f80688023e0502008f80dd8023e00fa008f812c8023e0062008f823d8023e08fa008f82678023e0036008f85988023e112e008f823c8023e08ea008f82388023e1a66008f8047803a6101600e98352803a6095600e98343803a60eb200e9832d803a601d20127814f8049e071e0127848c8049e00b6012781508049e1d16012781fa8049e16a20b2e8074c00c401d3000b0074c006c01d3003f0074c0a0c01d30e610074c148c01d302810074c06ec01d3007d0074c023c01d306a50074c1dc401d3047b0074c11f401d304cf0074c202c01d304ab0074c034401d30b310074c225c01d304790074c34cc01d300e90093c0b1c024f087b0093c0e3c024f0c3f0093c358400b5) (ReplayFast.packedGroup 4 0x4c39840013000b0004c0fac001301590004c225c001304790004c11d4001304710004c0a0c001302810004c34cc001300090018c2aac0063017b0018c0a1400630b310018c00c4007f0259001fc148c007f0121001fc06ec007f086b001fc0344007f0845001fc01f4007f0739001fc139c007f054f001fc149c007f0541001fc1824007f0231001fc0974007f0a9b001fc08dc007f0239001fc023c007f0053001fc00fc02670133009cc1efc027306e3009cc2cdc02730def009cc0ab402730671015a404ce08f60133823e804ce099e0133833b804ce00a601338140804ce050601338142804ce166201338699804ce1aa201338099804e6101601398352804e60dca01398334804e60cce01398255804e60d0e013983b8804e60eb2013983bb804e6166a01398338804e6052201398462804e614660139836d81fca026708970099c11e4026704750099c34cc02670a890099c2cdc026706a30099c11cc026707bd0099c2994026704450256400fe0242003f80ac800fe0506003f80bd800fe0a46003f8435800fe0e72003f8304800fe0472003f81f5800fe0a82003f811b800fe09ce003f8293800fe1536003f82a7800fe0396003f83aa800fe0502003f80dd800fe00fa003f8422800fe01a2003f8555800fe1a66003f823b800fe007e01338239804ce0f12013382b5804ce0f46013380d9804ce0e4601338208804ce10ea0133834b817ba011f0e610047c00c4011f01210047c002c011f))
def a10 : List (Nat × Nat) := [(4,0xe283c01c80cc04f024408203e), (13,0xe4066032018a0c105782a4132091), (94,0xe283c01c80ce06603201820af0568278132091), (116,0x3811974aa81c50b083801a806e02a014009e03e017808003e00e), (147,0x3811ac0cba1c50b002000f206102f016409e020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x910037c0ca400df006f0059c02cc022708410198402461a660091830f8024608ee00918239802460506009185b98024615960091802d8024600d200918032802460502009180de80246089a009180ac8024603de009184818024610de009187058024603d60091835a802460a1e009185fe8024617820091820782c7a00df06370037c0cbc00df04a70037c0ca400df00c70037c2e9414ed003f8084800fe01f2003f8075800fe089a003f85ff800fe0c6e003f8565800fe071e003f8140800fe0506003f80de800fe0c3e003f8730800fe02b2003f85ae800fe1486003f850a800fe0656003f8197800fe094e003f8701800fe018e003f827e800fe0662003f85d2800fe104a003f81d383812004f00350013c11dc004f04730013c11bc004f07bf0013c18e4004f02810013c0a0c004f00090013c06f4004f08450013c3984004f000b0013c0fac004f02850013c001c004f003f0013c04a4004f008f0013c202c004f0ad90013c009c00df02770037c377400df0d6d0037c038c00df00e50037c044c00df01170037c250400df0b2d0037c2c2400df08cb0037c2f540229002786238009e04fe0027823b8009e08e6002783208009e08de002781408009e0506002780de8009e089a002781f58009e1a66002780108009e10fa002785ef8009e086e002783898009e1572002781fc8009e0a220027808a8009e1116002783728009e1586002786278009e06820027831e8009e17e6002780378009e004e0c488047c311c011f027f0047c1efc011f00070047c0a04011f02830047c0a14011f01bd0047c2114011f044d0047c0fac011f0d330047c0464011f00e10047c388c011f03f90047c04cc011f00910047c2f7c011f04370047c1c4c011f0ab90047c27bc011f01150047c0804011f03390047c2b0c011f0afb0047c163c011f04cf00474045613d2089e8048c0464012301150048c0a04012302830048c0a14012309930048c31e401230bef0048c0cd4012304cf0048c2fcc0123009d0048c0244188501338134804ce099a01338740804ce13260133850d834420253003f0094c002c025302810094c0a0c025302850094c2cc4025304770094c11cc025300350094c19040253038f0094c11bc025307bf0094c18e4025300090094c06f40253061f0094c39840253023b0094c34cc0253005b0094c017c025300650094c01a4025301330094c08fc025303f70094c04a402730b51009cc13a40273071b009cc1f2402730b2f009cc08f402730a71009cc35ac02730cc3009cc35b4027308bb070b404ce08ee0133831c804ce08e601338237804ce0f7e01338003804ce1a660133802f804ce0f0a01338032804ce1056013383dd804ce08da01338436804ce00ce01338030804ce050201338141804ce050a01338598804ce0c82013381c7804ce108a013383de804ce026601398405804e615b2013986bc804e60b4e01398360804e617e60139811e804e6001a0139811c804e616260139831e804e61046013985db804e61bbe0139828b804e6140e013982658127a026702810099c0a0c026702850099c2cc4026704770099c11cc026706410099c0e3c026706390099c34cc026700e10099c37641acd003f823b800fe0c72003f8239800fe08de003f83df800fe000e003f8005800fe0502003f8141800fe050a003f801a800fe0c82003f8004800fe037a003f830f800fe1cc2003f80ac800fe1486003f8083800fe007e0133813f804ce195e01338134804ce13d6013386f8804ce0cee01338535804ce099e013384db804ce0f7601338328804ce0e9201338236804ce0c9601338436804ce11ca013385f9804ce004e0dce8083c0fdc020f01290301400fe007e0107823b8041e08e6010783208041e071e010786998041e0502010781418041e050a010785988041e00b6010782378041e0c72010780de8041e0c3e010783de8041e020e01338657804ce044a013386ee804ce1bbe0d668083c017c020f04770083c18e4020f04730083c11bc020f07bf0083c001c020f02810083c0a0c020f02850083c1904020f038f0083c34cc020f02690083c27ac020f06c10083c3774020f0ddf031e400fe08ee003f8239800fe0c82003f81c7800fe1a66003f8140800fe0506003f8142800fe1662003f802d800fe00d2003f8032800fe0c72003f80de800fe0c3e003f8070800fe1bb2003f870b800fe1a160d66801ac11dc006b0473001ac11bc006b07bf001ac18e4006b0281001ac0a0c006b0009001ac06f4006b061f001ac1134006b025b001ac3984006b000b001ac0fac006b0159001ac34cc006b0247001ac047c006b098f001ac0604006b0de1001ac2c6c006b0b31001ac00c4006b0c01001ac2f34006b087d001ac2f7c006b0437001ac392c006b03f9001ac2334006b0ab9001ac1444006b09e9001ac09f4006b003f001ac2b2c006b0bff001ac0cac006b0329001ac0cc4006b00df001ac02cc006b0d3b001ac16a4006b0383001ac0e34006b0107001ac18ec006b018d001ac18f4006b074b001a400fe08ee003f8239800fe08de003f83df800fe0c72003f8422800fe000e003f8740800fe007e01338623804ce158601338244804ce099e013384db804ce1602013384ea804ce0ca2013383a4804ce0d0a01338325804ce11ca01338047804ce189e013385f9804ce004e013383d4804ce133a013380c6818ea011f06510047c311c011f01190047c0274011f0ded0047c1f04011f00930621400fe08ee003f831c800fe08e6003f8237800fe0f7e003f8003800fe1a66003f843e800fe1662003f8140800fe011e003f86ee800fe007e0133802d804ce0706013381c6804ce16ae013380c6818ea011f04770047c18e4011f04730047c11bc011f07bf0047c001c011f0d330047c0384011f003f0047c016c011f06bb0047c0e0c011f063b0047c063416ad003f823b800fe08e6003f8237800fe0f7e003f8003800fe00be003f86b3800fe0b4e003f8445800fe047206088018c056400630a430018c285414a5) (ReplayFast.packedGroup 3 0x6f85ff801be0c6e006f8237801be0c72006f812d801be0476006f8140801be046a006f85df801be09a6006f8397801be0a2e006f83dd801be08da006f80378044e0f32011384368044e0122011381968044e094e011384eb8044e09fa011380598044e176a011381b58044e0662011386918044e1082032e8059c144c0ce90091828b802461a660091830f8024608ee00918239802460506009185b98024615960091802d8024600d200918032802460502009180de8024607d6009180ac802461c1600918048802ce07e200b380c6837f200df038f0037c34cc00df061f0037c11dc00df04730037c0a0c00df0b730037c2b2c00df005b0037c03e400df0bff0037c113400df02810037c09a400df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xacb0089c11bc022702810089c0a0c022701bd0089c187c022701ef0089c21bc02270bf10089c37ac022707190089c24c4022706430089c0e9c022707310089c2ebc0e6d006f823b801be08e6006f8320801be071e006f8699801be0c3e006f8141801be16e6006f8565801be00b6006f807c801be01d6006f8032801be00c2006f802f801be089a) (ReplayFast.packedGroup 0 0x6fc035c01bf00df0089c096c02270bff0089c1a140227))))
def a11 : List (Nat × Nat) := [(19,0x197038a0f007202b813c091027810407c030), (24,0x7803901c20d4066832018a0c10548264122084), (26,0x197038a0f007202b815209e048810407c030), (31,0x38a14107803901c20cd060824409c04101f00bc05201f), (55,0x32e07141c00cd06082b815009904881c40dc04e02080f806001f), (71,0xba01c507803901c00cd06082b815009e04c82040e204f02080f806002f), (72,0x32e071419e0cd06082dc15c09904881b809c04101f00e006001f), (89,0x3ab1c0caa812e037019007c03001780a403e004), (111,0x2fc07142e012c09403c01c80cf066830414009103881bc09c03c01c00c005e029), (131,0x1c20cd0608274132091), (138,0x3fc1fa0f907703901bc0d40668304132041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93839e8024e0cb6073e8048c34cc012302810048c0a0c012302850048c2cc40123038f0048c016c012300eb0048c0304012300650048c34dc012309970048c35940123095b0048c1744012306870048c027c012301890048c09c4012300c50048c031c012304fd0048c1a7c01230dfb0048c1c3c012302a70048c098c0fe90033801f800ce001600338140800ce050600338142800ce166200338004800ce006a00338012800ce08f60033823e800ce099e0033833b800ce037a0033812d800ce1cc2003381f5800ce1a66003386a8800ce006600918405802460d4a00918255802460d0e009183ad8024617ee0091846580246179a0091843e8024617be0091821b802461572009181fc8024618c60091808a802460a2200918086802461bba009183728024604fa07e08019c3544006702810019c0a0c006702850019c2cc40067047b0019c11f40067044d0019c096c00670e610019c0fac006708970019c11e400670d330019c00cc012304b30048c19040123038f0048c016c012300c10048c03ac012307d50048c0d940123095b0048c027c012305b90048c098c012300910049c0354012700d90049c1a04012706a10049c1a1c01270bf70049c123c01270bcd0049c21f401270437038940246018200918699802460b72009181318024602120091807580246112e0091823c802460966009183208024605060091847c802461c0e009184778024610b6009181808024610fa0091821b81c4a00670d510019c0a04006702830019c0a1400670b310019c06f40067044d0019c3984006703eb0019c225c006704790019c11d400670d330019c34dc006700070019c039c006701110019c016c006703830019c0e3c006704af0019c024400670bcd0019c21f4006704370019c1c4c006703f90019c2334006705110019c1ef40067027d0019c222c006704ad0019c003c006706c10019c00ec00650091844b8024608f20091823a80246071e0091825780246072200918003802461aa20091823d8024608fa009181418024605020091869980246178a0091816980246091e0091804f8024600da00918035802460cca009185368024616160091827e8024601d200918076802460fae0091803c8111a007f000b001fc0a04007f0283001fc0a14007f0b31001fc0024007f0035001fc0094007f047b001fc11f4007f01bd001fc187c007f044d001fc096c007f0e61001fc0564007f0897001fc11e4007f0475001fc34cc007f026b001fc290c007f0a15001fc041c007f006f001fc00fc012307bf0048c11bc012304af0048c12cc0123038f0048c34dc0123005b0048c0194012300950048c03ac012300f90048c0424012300910049c202c012706a50049c0a94012702b70049c231c012702bb0049c0ae4012707710049c1d640127093b0049c2d54012709d70049c197c0127073d0049c1254145d009181c7802460502009184ad80246132e0091834380246054e0091815480246018e009185d282152007f0281001fc0a0c007f0285001fc2cc4007f047b001fc11f4007f04cf001fc19dc007f044d001fc096c007f0d33001fc2dec007f003f0048c202c012306a50048c3774012306e50048c232c012306870048c2fec012303910048c03cc012300f10048c34e4012309810048c03f41269003f8140800fe0506003f8142800fe1662003f823d800fe08fa003f80de800fe089a003f812d800fe112e003f823c800fe1a66003f801f8024609660091832080246071e0091802d8024601d60091807c802460212009184ad802461846009181808024606060091834380246018e009185d282152007f0281001fc0a0c007f0285001fc1134007f0b7b001fc2cc4007f047b001fc11f4007f01bd001fc225c007f0479001fc11d4007f0d33001fc34dc007f0007001fc00fc012306410048c12bc012304730048c1ef40123000d0048c016c0123038d0048c0e4401230c670048c0b4c012302e50048c123c0123006d0048c01ac0123009d0048c24ac01230b0b0048c12b4012300930048c06341ab1000d823980036000e000d823c8003600be000d8032800360212000d86e6800360b4e000d83608003609a6000d82de80036001a0091811c80246095a009183dd80246048a0091858e8024608da009185908333200df02250037c27ac195d003f869b800fe1662003f812d800fe0502003f8699800fe071e003f802d800fe00ca003f8075800fe108e003f8427800fe12b6003f84cb800fe0d0e003f85f5800fe0d42003f81d581bca006b0281001ac0a0c006b01bd001ac187c006b044d001ac3984006b000b001ac0fac006b0159001ac34cc006b0181001ac00c4006b0c01001ac2f34006b087d001ac2f7c006b0437001ac2ae4006b0115001ac392c006b03f9001ac1444006b0027001ac162c006b088b001ac085c16510027821b8009e187a002784e38009e1152002784be8009e041e09c88012c0a04004b02830012c0024004b01bd0012c187c004b044d0012c096c004b0e610012c002c004b01590012c34cc004b04770012c11cc004b06390012c11bc004b07bf0012c00d4004b06410012c0e3c004b00270012c2b2c004b0bff0012c2dcc004b005b0012c1a14004b00610012c018c004b04cf0012c19dc004b003f0012c0cac004b033b0012c07bc004b0bf10012c275c004b0deb0012c1b94004b04950012c190c004b037b0012c01bc004b06a90012c0e9c004b07270012c00940b65006f823b801be08e6006f8320801be071e006f831c801be0c3e006f804882efa007f0477001fc18e4007f0473001fc1904007f038f001fc34cc007f061f001fc0a0c007f0b73001fc2b2c007f005b001fc00fc00df00eb0037c018c00df00610037c113400df0bff0037c18dc00df046f0037c398400df01590037c0a0400df006f006fc036c01bf00d7006fc037c0227032d0089c129c022709d70089c13f402270a730089c1a84022708bd0089c1cc402270bb70089c0bc40227025d0089c08b40227017f0089c04ac0a8d) (ReplayFast.packedGroup 3 0x2c30049c0b9c012703a70049c1cc401270bb70049c11bc01270baf039b402460732009185ac80246119a0486801fc11ec007f047d001fc133c007f0281001fc0a0c007f01bd001fc3984007f03eb001fc0564007f0d33001fc09fc007f0e27001fc2b0c007f0993001fc315c007f0bdf001fc2ae4007f09e9044f400ce001600338140800ce050600338142800ce166200338004800ce006a00338012800ce08f60033823e800ce089a0033812d800ce112e0033823c800ce08ea00338699800ce007e00338019802460f7e0091823780246095e0091825980246071e0091869b8024600b60091804a802460182009180488024e1016009383528024e054a009384638024e056a009383b88024e0eb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd330012c0094006700350019c00fc006700330048c2ffc012304910048c1a1c012306490048c13f40123069f0048c1a9401230dd30048c07bc0123086f0048c2fc401230bf50048c1994012306910048c37ac012304890048c123c012303910048c0244012707cd0049c0184012700630049c03ac01270de50049c383c0127068b0049c12cc0127) (ReplayFast.packedGroup 1 0x12c0a04004b02830012c0024004b01bd0012c187c004b044d0012c096c004b0e610012c002c004b01590012c225c004b04790012c11d4004b))))
def a12 : List (Nat × Nat) := [(6,0xcbc65d2fc974038a14107f030410006e02f013c07c030017808003e01d), (18,0x1c5078039015c09e048810407c030), (19,0x2000fd07c83901a80cd05c02dc152099), (26,0x38a0f0072033415c0a904f0244082030), (55,0x7f83841a80d00668304140099)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3386df800ce13d6003386fc800ce14f20d888012c0fac004b01590012c047c004b01810012c293c004b00d10450400261cc2000980058002607d6000980ac8002604760009844b8002608f20009823a80026050600098140800261a66000980048009604b600258226800960c3e002580de80096108a00258012800ce1556003380bd800ce10d600338602800ce050a003384e0800ce137e003382a4800ce1c92003382cb800ce04ba00338523800ce17ce00338116800ce198600338018800ce0066005383518014e0f460053853e8014e00a6006b8405801ae0d4a006b8239801ae0f7e006b83e4801ae08ee006b856c801ae08f6006b8343801ae0ee2006b83ac801ae08fa006b8267801ae0cce006b8334801ae0956006b84eb801ae092a006b833c801ae0f76006b8236801ae10da006b8519801ae00ea006b859a801ae0336006b86cf801ae0e9a006b825a801ae12a2006b805f824a2006702810019c0a0c006702850019c2cc4006708450019c01dc0067006d0019c00cc00d7080b0035c023400d707bf0035c2b6400d5008d835280236112e008d823c8023608ea008d86998023608de008d825780236107e008d823980236071e008d823b8023600b6008d8343802361276008d8030802360d72008d84658121200d706a50035c0a0400d702830035c0a1400d70b310035c34cc00d707c90035c01ac011b04730046c11dc011b06870046c1d64011b093b0046c0244011b04850046c2fdc1195006b8320801ae0c86006b81bd800fa0067006d0019c01dc006700330035c01ac0f7d006d8699801b6179a006d843e801b6086e006d81fc815e2006708970019c11e4006704750019c12bc006700330258401ae00ee006b803c801ae08e6006b823b801ae08f6006b823e801ae0502006b8141801ae050a006b8598801ae112e006b823c801ae08ea006b8699801ae1aa2006b8035801b6071e006d8019801b600b6006d8258801b600c2006d8034801b60182006d8075801b601f2006d8723801b60f92006d85db801b6184a006d80cd801b613ce006d86cf801b60882006d83a6801b6140a006d825a801b6015e006d8256801b611e20b028035c11ec00d7047d0035c0a0400d702830035c0a1400d70b310035c225c00d704790035c11d400d70d330035c12bc00d706350035c1f2400d7008d0035c01b400d7006b0049c024401270093004ac2fdc012b0b7103404024e099e0093833b8024e1a66009385f18024e16e2009385f68024e17d2009380cd8024e1b3e0093807582f1a01230d330048c2f14012302f7002d402361a66008d834380236059e008d8169802361132008d806081f3200f30641003cc00cc0c8500778699801de04fe0077803b801e610fa0079821b801e607f20578803bc311c00ef027f003bc31ec00ef019b003bc1d34169d003f8405800fe071e003f8140800fe0506003f8142800fe1662003f8699800fe00b6003f8030800fe0182003f80f0800fe0b5e003f8425800fe0882003f8138800fe04c6003f803c800fe0156003f854c800fe0d0a003f832b80cf20067037b0019c0e3c006702810019c0a0c006702850019c2cc400670d330019c016c006700610019c03ac00670bb70019c16bc006700c90019c0314006700c70019c1a1400670b710019c1a040067066f0019c033c0b3d003180b482c32004b02810012c0a0c004b00090012c06f4004b025b0012c3984004b000b0012c0fac004b01590012c225c004b04790012c34cc004b00250018c093c00630a910018c3954006300530018c29ec00630a8f0018c3974006307bf0018c202c006306a50018c11dc006306870018c1dc4006307590018c24ec0063047b0018c12140063047d0018c2cb4006304cf0018c19a4006306670018c1e44006309d70018c1254006306790018c1eec0063046d0018c21b400630c3f0018c00c4006704ab0019c1d6c0067003f0019c2a1c006703f50019c01d400670d370019c3774006702c70019c01dc006700330046c088c011b00bf0046c06e4011b01970046c064c011b064d0046c24b405fd00778352801de10160077823d801de08fa00778267801de0956007783ad801de0f7e007783ac801de0f220077812d801de0d0e00778141801de091e00778663801de01960077827c801de08ba0077805f801de01f60077811e801de0b4e007782ae801de0f1a007781cf801de159a0980803ac1a9400eb080b003ac11ec00eb047d003ac133c00eb04ab003ac1d6c00eb0759003ac1e4400eb0281003ac014400eb0cc7003ac01dc00eb0033003ac030c01190051827c8014608ba0051805f801460186005186398169a007f06a5001fc202c007f047b001fc11f4007f04cf001fc12ac007f075b001fc19a4007f046d001fc21b4007f0667001fc275c007f0495001fc1d64007f0791001fc1dc4007f025b001fc1a1c007f0281001fc0a0c007f01bd001fc1134007f03eb001fc0564007f011f001fc3004007f0033001fc02fc007f00c3001fc169c007f05a5001fc08e4007f0c73001fc17c4007f043b001fc1824007f0815001fc34dc007f0ddd001fc13dc007f03e1001fc2224007f05fb001fc14dc007f0223001fc2c54007f0929001fc2bac007f04c5001fc1f740bcd00338141800ce0502003386318254200630a8f0018c202c00630e5d0018c11dc0063047b0018c11f4006306690018c29ec006304cf0018c199c006309d70018c1254006306790018c1eec0063046d0018c21b4006306a50018c1d6400630a910018c1e440063093b0018c121400630b2d0018c1dc40063025b0018c1a1c006300510018c014c006302810018c0a0c006301bd0018c3984006301590018c39540063024f0018c187c0063044d0018c225c006304790018c34cc00630a430018c2854006300310019c01bc0067048f0019c2a1c00670ddd0019c04ac006708490019c151c00670ddb0019c1b8400670c770019c04140067010b0019c043c006703b10019c01d4006705a70019c169400670a3f0019c173c0c59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9383778024e0282009384348024e11f609c8803bc0f5400ef08ad003bc28d400ef061b00c3401ae08fa006b8011801ae092e006b836f801ae060a006b827e801ae0d3e006b8382801ae1132006b80778363a0047037b0011c140c00470c5f0011c3a5c004700d30011c0004004702770011c1a04004700230035c03fc00d7090b05ca4014e0f8a0053823b8014e0ef60053873d81a42006700090019c1f14006704770019c002c00670b8f0019c3984006702830019c00cc00a704890029c199400a704fd0029c1dec00a707650029c1d1c00f900338004800ce112e0033823c800ce17ca003384d0800ce07aa00338005800ce07e200338025800ce04ae00338730800ce07d6003380ac800ce15d2) (ReplayFast.packedGroup 2 0xd7047b0035c11f400d7004b0035c013400d700470035c012400d70b8f0035c095c00d708970035c11e400d70d330035c010c00d70d510035c12cc00d7046f0035c190400d707bd0035c008c00d703090035c0c1400d7009f0035c37e400d500778090801de07aa007781f5801de02b2007780bf801de00ee009380e48024e0c12))))
def a13 : List (Nat × Nat) := [(4,0x7141e00e404f024408203e), (17,0x6af0e283501820be05d82000fc071027813407803001680a404001d), (18,0x39019c0cc062830415c0a904f0264122041), (24,0x34419a0c505802bc15a08b), (25,0x1c507803901c20cc0570278122041), (31,0xba01c507803801900c104f027010808003801780a004f026010407c030014809003a008), (40,0x3811974aa81c504001b80c205e02c014009e04901f008003e00e), (41,0x38a0e407003301900ae04f0270108071027810407e030), (53,0x197438a0f007203801a80cc06082ec15c0a805002700e204f02080fc05a01f), (54,0x3e41e00ec06e0304082030), (58,0xcba5540e283c01c00d4067030417008003801b809e04901f008003e00e), (59,0xd4066032418a0c105f02ec16e0ae05682a01380990488210082036), (60,0x5f80e283c01d80dc06082b0150080038814009e04c02080f8060008), (70,0x174438a0f807803901580a804001c009804101f00f0060008), (72,0x32e974038a0f807002a013c09c04001800a804f02080f8078030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9844b80026050600098140800260016000980ac8002607d6000980048007e04ae001f85c78007e009a001f80258007e003e0033812d800ce089a0033830f800ce037a00338019800d61556003580bd800d610d600358142800d61382003584df800d61c9600358600800d60a9200358661800d602360035801a8010e1b3e004382448010e1c9e004385528010e08f6004380248010e12ee047c801ac095c006b0b97001ac05ac15250033800f800ce089a00338005800ce0012003385c7800ce050600338140800ce006600358142800d617e2003585ff800d606060035802180aa2006702830019c39840067000b0019c00240067004b0019c007c0067044d0019c225c006704790019c2684006700350019c01dc006707c50019c11dc0067047b0019c11f4006704cf0019c19dc00670be50019c145c006703d50019c0fc40067050f0019c0a04006701bd0019c187c0067025b0019c013400670b8f0019c095c006703eb0019c0564006700330035c01ac012706e50049c1db4012709c90049c1584012702190049c1a5c01270b810434401de07d600778699801de179a0077843e801de086e007782fc801de111607128035c145c00d703d50035c0fc400d7050f0035c398400d703eb0035c056400d700490035c1db400d709c90035c158400d702190035c1a5c00d70b8104344012608f60049823e80126050200498699801260912004983328012609fa00498343801260eb2004983bb8012611460be08023c0fc4008f03eb0023c37f4008f05170023c0f54008f076d0023c2d34008f09c90023c2384008f02190023c10cc008f05e90023c0f2c161d00338140800ce0506003380de800ce07e2003381f5800ce1bfa0033828b800ce02b2003380fa800ce195e0033857e800ce14960033851a800ce0aee003381e4800ce078e00a2800fc002c003f0009000fc012c003f004d000fc2e3c003f0257000fc3984003f03eb000fc0564003f0897000fc11e4003f0475000fc0a0c003f0281000fc34cc003f001f0019c2aac0067017b0019c2e84006702850019c392c0067086b0019c00cc008f02590023c0484008f01bb0023c0344008f07390023c139c008f05270023c153c008f007d0023c1824008f05410023c2a6c008f025d0023c2024008f03db0023c1224008f06650023c13f4008f00470024c14ac00930e510024c0f04009303c50024c283c009301410024c393c009302770024c2e34009309c90024c2a9400930d9b0024c0994009305670024c11ec009306870024c24ec009309810024c099c0093047d0024c1214009305cb0024c03bc00930bc903724011e1742004784358011e02f60047844b8011e14ca0047843a8011e027e0b968019c007c0067000b0019c002400670ba10019c21ac006702810019c0a0c00670aab0019c0a140067017b0019c2e3c006702570019c3984006703eb0019c0564006704fb0019c02f400670bad0019c0ff40067001b0019c2004006703ff0019c102400670cbd0019c177c00670d9f0019c112c006704890019c2a94006706650019c13f40ef5001f80058007e0012001f85c78007e0f8a001f823b8007e08f6001f823e8007e099e001f833b8007e00d6001f800f800ce0066004783528011e0dca004783bd8011e0e8e004785108129a0067001f0019c01ac006700330023c0024008f07c50023c11dc008f047b0023c225c008f04790023c2f94008f05170023c3984008f09a10023c2e24008f000b0023c0fc4008f004b0023c0134008f00470024c2e3c009302570024c0fac009302830024c0a0400930049003bc06ec00ef00d1003bc37f400ef00770049c0254012700930061c210401870de70061c33440619009585a380256092e009585108025609fa0095824481992012707c50049c11dc0127047b0049c11f4012704cf0049c024c012b00a1004ac261c012b04ab004ac2884012b048903324024e1b02009380698024e0f8a0093823b8024e08f60093823e8024e08ea009382388024e01260095823780256095e0095841f80256096600958021802560dc600958000802560fa2009584098025601b60095806b829a2012700d30049c1efc012707bd0049c010c012700010049c12cc012706410049c0dec012707d10049c204c012702770049c031c01270a03018540126003e004980358012617fe00498019801260012004983e28012608ee0049844b8012608f2004985f2801261342004981ea801260016004981f880126009600498023801260092009385c78024e04ae009387308024e07d6009380ac8024e0506009381408024e1a66009385cd8024e0ef6009384508024e07fa009384bf8024e09220093827e8024e0d220093808f8024e1c2a009382f28024e0c8e009383328024e091e0093853f8024e01420093857082bfa003f0033000fc0024003f07c5000fc11dc003f0e61000fc002c003f0159000fc007c1bed006b8019801ae0012006b83e2801ae08ee006b823d801ae08fa006b8267801ae0cee006b844b801ae08f2006b85f2801ae0a2e006b8730801ae1342006b85c4801ae0a1e006b8005801ae0096006b85c7801ae04ae006b80ac801ae0506006b8140801ae1a66006b8142801ae004a006b86fb801ae00d6009384058024e0d4a009384bb8024e0dca009382558024e0ef6009383a38024e092e009383ac8024e164e009386fc8024e00ee0093832d8024e1196009384088360200d7000b0035c0a0400d702830035c0a1400d70e610035c056400d700330035c37dc00d700250035c002400d707c50035c11dc00d7047b0035c11f400d708970035c11e400d70be50035c145c00d709a10035c2e2400d7004b0035c013400d700470035c2e3c00d702570035c11d400d704710035c34cc00d700530035c06ec00d700770035c360400d7006b0049c1efc012706e30049c11bc012704af0049c008c012704b30049c125c012702ab0049c0acc01270d370049c027c01270df90049c2d2c01270d2b0049c0abc012702b10049c040c14dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbd10005c232400170bdb0005c0a0400170d330005c002c006705890019c23fc00670c570019c1154006700c10019c007c0067080b0019c2b4c00670d7302dc4007e1a66001f822a8007e00d2001f80338007e00ca001f81408007e1d46001f823b8007e0c7a001f831c8007e0c76001f837e8007e01c2001f81c68007e0e4a001f80be8385a001702830005c3984001701550005c1234001701310005c164c0017025d0005c306c001705fd0005c098c001706530005c133c001701630005c148c00170bdb0005c0a0400170d330005c188400170d630005c069c001704550005c371c00170b610005c0304001700eb0005c257c0017095b0005c167c00170b6f0005c2dac001708c1066a400261cc2) (ReplayFast.packedGroup 2 0x1702830005c3984001700090005c05540017048d0005c04c4001705930005c097400170c1b0005c1864001702390005c17f4001702630005c2e7c00170a630005c2724001701630005c148c0017011d0005c0f3c00170abf0005c194c001704cf0005c39540017))))
def a14 : List (Nat × Nat) := [(4,0x38a0f00720278122041), (5,0x7141e00e4066030017e0ae048821408203e), (15,0x38a0cc06002e816c0b1057026412208e04282000e204f02080f8060016), (35,0xe284001fe0d406082f81760b705702b0132041), (36,0xcba1c507f03e01e00e0067030410007e0388130082030), (59,0x3e41e00cd06403141820bb0540264082030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8970039c11e400e70e610039c232400e700430039c319c00e706530039c133c00e706770039c2f6c00e702810039c0a1400e70b310039c055400e70d330039c37c400e7005b0039c019400e70cdf0039c1dec00e70adf0039c1a9400e70a2d070d401c60362007180a98291200d70e610035c306c00d700090035c055400d702830035c298c00d709c90035c17f400d705230035c0ed400d70bdb0035c0a0400d7000b0035c0a1400d70d330035c0fc400d701910035c053400d7006b0038c370400e30a810038c05fc00e301b70038c21f400e304370038c222c00e308370038c188c0b21006b8730801ae1836006b8004801ae02aa006b8141801ae14c6006b84e4801ae029a006b8005801ae0322006b81f8801ae0a1e006b8026801ae0766006b8464801ae0086006b82f6801ae112e006b823c801ae18ce006b8329801ae099e006b833b801ae0c32006b811c801ae0a46006b85ed801ae0502006b8142801ae0982006b82fe801ae1662006b8120801ae08ea006b8699801ae13c2006b80fe801ae1be2006b829c801ae0a66006b8491801ae17b2006b85e7801ae00b6006b83a7801ae138e006b8128801ae0e76006b802e801ae00c6006b8033801ae0436006b863f801ae106e006b8124801ae0a32006b84d7801ae0716006b860682ec2009b000b0026c3984009b00090026c2324009b00430026c194c009b04cf0026c19dc009b0c1b0026c0a0c009b01550026c1864009b05fd0026c298c009b03bb0026c0f3c009b011d0026c148c009b0bdb0026c0a04009b02850026c34cc009b001f0026c2d7c009b09ed0026c013400d70dc10035c2a0400d701b50035c21f400d7043701f3401360012004d80ce8013613a2004d844b8013608f2004d8633801361392004d85ed801360502004d814180136050a004d8598801361cc2004d80aa801361a66004d80fe80136044a004d851e80136042a004d820d80136082a004d8584801361316004d82c08013600b6004d83a78013604ba004d8032801360872004d85728013619be004d823f812420087018103fe4007e033a001f86fc82e4200170e610005c306c001700090005c0554001702830005c1234001701310005c002c003f0257000fc2834003f076b000fc1d8c003f0a17000fc2794003f0a63000fc05341391000b87308002e0012000b80aa8002e17b6000b844b8002e08f2000b81418002e0502000b86998002e0016001f800f8010e0f02004380dd8010e080a004383e98010e19e60043872b8010e099e004386788010e18ce00438021801361586004d822a801361b8e004d86dd801360dba04768021c398400870c1b0021c0a0c008701550021c32f4008702390021c101400870cf10021c33cc00870e570021c1234008702030021c00cc008700430026c069c10fd0043844b8010e08f2004386338010e1a660043870e8010e11660043803380162006702810019c0a0c006701bb0019c12340067077b0019c36ac0d49001f80058007e0012001f82468007e0262001f87308007e1836001f80aa8007e0506001f850b8007e07fa001f872a8007e1542001f84e58007e0242001f83c38007e0a9a001f84e48007e003e00338021800ce09da003380198013610ba05888021c338c14c100338246800ce02aa003384d1800ce139e00338098800ce050600338550800ce07fa00338090800ce0a9a003382cd800ce025a0033842f800ce13960033850b800ce183600338276800ce18c2003381db800ce078a0033844e800ce19420033862a800ce07c6003382f3800ce038e04da800fc3984003f0009000fc002c003f048d000fc0554003f0e55000fc007c006702830019c0ff4006701210019c306c006707870019c2724006702650019c04c400670aa10019c1534006702310019c166c0067012d0019c217c00670a170019c2f6c006702810019c34cc0067050f0019c36c4006709390019c053400670e830019c33740067013b0019c21a400670a610019c08bc006700350019c1154006700330021c0194008701090021c202c008700430026c013400d706450035c0c4400d7034b0035c0c1c00d703450035c35cc1135004d869980136006a004d822a801360212004d85ed801360cc2004d84eb801360d4a004d8405801360506004d8140801360a06004d803880136009a006b823d801ae1302006b849d801ae08fa006b805b801ae090a006b83ec801ae1036006b80798232a009b0d330026c00d4009b04550026c0194009b04770026c1fa4009b04730026c18ec009b046f0026c372c0c85004381878010e069e0043817e8010e189e004381478010e06ba004381898010e1b92004384038010e0a06099c801ac311c18f50033844b800ce08f20033823a800ce16b200338287800ce17b600338120800ce050600338140800ce1a660033822a800ce00ba00338032800ce01d600338084800ce1c8e003384ad800ce08ee003383f4800ce08e60033831d800ce01c200338237800ce0c86003381c6800ce0f7a00338489800ce15ae00338019800d609a20035848d800d614ae003581b4800d600e60035825d82e2a006706450019c133c006706770019c34cc006704550019c0304006704890019c0d24006708d30019c19940067009f0019c35cc180d001f82468007e0262001f81418007e1542001f80aa8007e07fa001f80908007e0a9a001f82cd8007e025a001f860d8007e0f0e001f84e48007e10be001f84e58007e1832001f86e28007e1a0e001f80fd8007e0cb2001f84978007e09da001f86508007e082a001f82098007e0af6001f862e8007e0786001f84e38007e139e056e8005c00240017048d0005c04c400170e610005c306c001701550005c2f6c001702830005c148c00170b9f0005c194c001708c90005c0474001703cf0005c058c00170bd10005c298c001706190005c164c00170e550005c272c001704cf0005c2afc001709c90005c08e4001701e70005c002c003f09e5000fc0534003f041b000fc214c003f0ac3000fc007c1b8d) (ReplayFast.packedGroup 4 0xe30e610038c002400e301550038c21cc00e30b3f0038c01ac00e309ed0038c225c00e304790038c319c00e301210038c096400e30a5b0038c397c00e30bdb0038c0a0400e302830038c0a1400e30b310038c34cc00e301b10038c06bc00e30e4d0038c292c00e30c810038c152400e307390038c00d400e302310038c150400e30ce10038c182400e3005b0038c08dc00e301250038c08e400e3005d0038c018c00e308b10038c339400e3047b0038c391c00e307bd0038c11f400e3080b0038c1a9400e307ed0038c133c00e304ab0038c02b40d0d006b8090801ae02aa006b83c3801ae1392006b8439801ae0506006b81f8801ae0322006b8665801ae029a006b851d801ae1106006b85c9801ae0276006b841b801ae07b6006b8434801ae0786006b82a0801ae039207928026c0024009b0bdb0026c0a04009b02830026c002c009b02850026c3984009b0c1b0026c0554009b08970026c11e4009b04750026c148c009b08c90026c17f4009b06190026c010c009b00710026c013400d7024f0035c321c00d70dc10035c138c00d70209039d401360506004d81dd801361cc2004d81e7801360012004d8464801360a46004d85ed801360502004d800580136050a004d860d8013602aa004d869980136009a006b8035801ce13da007380398024e1b82009385408024e036a0093843e8024e086e03e68039c0a0c00e705230039c2d7c00e7))
def a15 : List (Nat × Nat) := [(5,0xe283c01c80cc06002b8122041), (15,0xe283fc1e00d406403041760b6050027c13209704a0220082030), (25,0x32e87141fe0f006a83301800a0048810407c030), (26,0x1fc0f80780380102041), (33,0x1820b605702a4122085), (38,0x38a0f007203501980ae048821408203e), (53,0x38a0d406483041760b804f8264122084), (56,0x7141e00e406a03241820bf05c02b8150091042010407c030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb0038c05dc00e3094f0038c329400e30cb90038c05a400e3054b0038c371c00e309470038c097400e3095b0038c1c5c00e302750369401360fa6004d8246801360f02004d8267801361aea004d86998013608aa004d8075801361cc2004d80aa801360506004d82028013619c2004d81db801361922004d8678801360be6004d8140801360376004d81ff80136025e004d85ed80136112e004d823c8013608ea004d8287801360346004d846d801360f72004d86a38013610fe004d85ac801361172004d84ba8013604d2004d86e38013604fa004d84ad80136077a004d838b834ea0097002f0025c12340097000b0025c3984009700090025c0554009702830025c272c009703fd0025c38bc00970a170025c2a84009701210025c06b4009701a90025c0134009707870025c2724009700710025c024c009700350025c0a0c00970e610025c00240097000b0025c12340097002f0025c272c009703fd0025c2a84009701550025c285c009701ad0025c06a40097004d0025c0484009707870025c2724009700930025c38bc009700710025c09940097012f0025c1534009702310025c225c009704790025c324400970c670025c166c0097024f0025c095c0097001f0025c250c009702590025c273400970bdb0025c0a04009700730025c012c012b047d004ac1de4012b0685004ac11ec012b0477004ac11cc012b0e31004ac255403a9009380908024e02aa009383c38024e03fe009383c18024e0b8a009386708024e0bde009380e98024e0ad6009380e38278a00e70d330039c225c00e704790039c319c00e700590039c03ac00e70bdb0039c0a0400e7095b0039c018c00e7048d0039c391c00e70c290039c11dc00e704730039c11bc00e706410039c190c00e707bd0039c1cdc00e70e970039c033c00e706450039c1c5c184d00718246801c602aa00718141801c60502007184f8833e2009b048d0026c0024009b000b0026c04bc009b0e610026c0554009b002f0026c0a0c009b03fd0026c166c009b024f0026c285c009b02570026c34cc009b0e2f0026c225c009b001f0026c250c009b04790026c3244009b01a90026c319c009b00590026c06b4009b01210026c0964009b0aa10026c2734009b0bdb0026c0a04009b0c1f0026c0fbc009b0c2b0026c327c009b00350026c3274009b09c90026c0994009b004b0026c11f4009b07790026c1a14009b047b0026c11dc009b04730026c38c4009b095500ea4012e1016004b801a8012e04ae004b86998012e00b2004b80848012e01f2004b80608012e099e004b84bb8012e0cce004b82558012e0912004b82478012e13ae004b83f78012e1ae6004b84e18012e0cae004b824a8012e0632004b84a98012e10a207328017c3984005f00090017c0554005f000b0017c1234005f0c910017c2734005f012f0017c2f6c005f08970017c11e4005f02830017c34cc005f05230017c2e7c005f06530017c2324005f011d0017c058c005f0bd10017c164c005f0e2f0017c133c005f0c670017c35d4005f024f0017c0974005f001f0017c250c005f002f0025c368c009700550025c1dec00970e3b0352400be0ca6002f8267800be091a002f86ba800be173e002f84e5800be079e002f8291800be17b6002f8141800be0502002f8699800be08aa002f8060800be005e004b85318012e0bfa004b855f8012e1392004b81318012e0096004d84f2801360836004d84298013612be004d86e38013616de004d85b68013616d6004d84608013611ea004d866a81b4a009704cf0025c123400970d750025c34cc009704550025c030400970bdb0025c06b40097094d0025c371c00970b6f0025c2db400970b6b0025c2304009708f50025c33540da5002f8699800be08aa002f8329800be099e002f833b800be0a46002f85ed800be0502002f81f7800be1856002f8405800be15a6002f8465800be1ae6002f84e1800be18060d7e800fc272c003f01a3000fc2794003f053f000fc0534003f013d04e44002e1cc2000b80048002e02aa000b844b8002e08f2000b860d8002e0016001f80178007e003e004b84398012e167e004b83b58012e0ece099e800fc012c003f0b8f000fc3984003f0155000fc0a0c003f0523000fc2e7c003f08c9000fc0474003f03cf000fc1864003f0763000fc37fc003f001f0026c13f4009b04890332400be0012002f85ed800be0502002f8141800be0016002f8142800be1662002f8730800be1836002f80aa800be112e002f823c800be1a66002f8026800be173e002f81e8800be0376002f8202800be0f66002f8679800be197a002f872b800be10e6002f83d6800be1142002f83e5800be1ca6002f8297800be18ce002f811c800be045a002f802d800be00ca002f8035800be1002002f8017801c619be007183bd801c61c7606a48017c2f6c005f02810017c0a0c005f02850017c2cc4005f08970017c11e4005f0c670017c34cc005f0e570017c1ecc005f0e530017c016c005f00eb0017c019c005f00610017c3854005f04090017c06ec005f0b9f0017c0fc4005f01910017c1ee4005f05390017c09a4005f0b3d0017c2bcc005f03e70017c0944005f002f0038c1c9400e304770038c1dec00e30e790352401ae02fe0cc08026c002c009b0e610026c306c009b00090026c0554009b08970026c11e4009b02830026c013400d708730035c0ff400d701210035c034400d7006b0038c093c00e30a870038c152400e307390038c049419c1006b8730801ae0012006b8035801c60242007180aa801c60f0e007184e4801c604b200718439801c614b60071859f801c61cbe007185ed801c6050200718141801c6050a00718598801c61a6600718038801ce114e00738452801ce04d20073811c801ce00e6009385e682f7a00e708970039c11e400e70c670039c0a0400e70d330039c00d400e7005b0039c019c00e700c10039c2e9c00e7047b0039c391c00e707d50039c11f400e7080b0039c1a9400e704cf0039c12ac00e706870039c025c1795) (ReplayFast.packedGroup 3 0x7170039c11dc00e7063d0039c198400e7068f0039c206c00e7063b0039c241c00e700f70039c2c1c0c55003383e9800ce091a003383c0800ce099e003386ba800ce1a660033822a800ce00ce003381db800ce1cc2003380aa800ce050600338202800ce19e2003381ff800ce025e00338101800ce035a00338019801ce11720073829f801ce08ee0073831e801ce07960073811c801ce0c7600738637801ce048a06fc8038c398400e300090038c055400e3004b0038c002c00e3002f0038c013400e30e1d0038c1f4c00e3048d0038c1e0400e304cf0038c35d400e30d330038c115400e300eb0038c324400e302830038c101400e30cf10038c17cc00e30ce10038c0a0400e301bb0038c04bc00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90019c012c006707d30019c002c0067048d0019c1e04006704cf0019c35d400670e610019c00bc006701550019c0a0c006704050019c338400670cf10019c0d84006702810019c06ec0067025f0019c324400670bdb0019c34cc006704550019c03ac006701090019c0134006700710019c00cc00e70dc70039c256c00e706dd0039c0ef400e7) (ReplayFast.packedGroup 0 0x67))))
def a16 : List (Nat × Nat) := [(5,0x7141e00e406602b8122041), (15,0x6a033c1760af050027c13208e), (23,0xe283c01c80cc060024410a041), (25,0x1c507803901980c0048810407c030), (37,0xe283c01c80d40660300122041), (53,0x3401820ad050026412208e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1983de8006608ce0019800c801c608f600718343801c6130200718676801c608fa0071804d801c601560c68800cc0a0400330477000cc33ac00330473000cc18ec003303af000cc190400330643000cc275c00330bb7000cc18440033051d000cc1254003300190038c13fc136d004b82468012e0066004b80058012e0c3e004b81408012e0506004b80de8012e0012004b84e58012e1cc2004b80aa8012e1206004b80f78012e13c6004b84398012e089a004b84e68012e1292004b850b8012e02ea004b800f8012e128a004b867b8012e121e004b84e48012e038a004b84e38012e04e6004b87178012e19f2004b80d68012e1456004b801a8012e1986004b809a8012e0ae2004b811e8012e045e004b84a58012e04ae004b86998012e112e004b823c8012e08ea004b85ac8012e1922004b80d48012e18ce004b802c8012e01d6004b80348012e00c2004b802e8012e045a004b85ed8012e12b6004b87238012e08ee004b831e8012e19d6004b82398012e0c76004b86778012e1242004b81d78012e0c82004b83218012e0f7a004b813a8012e1202004b83798012e0c22004b82338012e0192004b81458146a006700090019c002c0067061f0019c21cc006702810019c0a0c006701bd0019c252c0067025b0019c3984006701550019c2f6c006708970019c11e4006700330025c0a1400970b3f0025c2f4c00970e5f0025c296c0097004d0025c012c00e3076704cf401361cc2004d81f5801360502004d8141801360016004d80de801360012004d84a5801360c3e004d869980136179a004d85ef801361776004d80ec8013603b6006c8025c225c009704790025c319c00970b310025c34cc009700350025c016c009700c10025c012c009b080b0026c1a94009b0ddd0026c2694009b04770026c11ec009b06870026c24ec009b047d0026c1214009b04cf0026c1b94009b04ab0026c331c0d79004b86dd8012e1c8e04768019c00240067000b0019c187c006708730019c2514006702810019c0a0c006701bd0019c252c0067044d0019c3984006701550019c2f6c00670d330019c1234006701ef0019c240c006709cb0019c285c00670a550019c2ddc006700330025c050c009709a30025c2074009708e70025c0fa40097023d0025c012c009b0ce90026c05f4009b012d0026c32dc009b085f0026c32fc009b0ca70026c15f4009b08390026c08b4009b0a110026c2174009b03cb0026c28ac009b0cb10026c00d4009b02750026c082c009b09d90026c22fc009b026f0026c0714009b02110026c0174009b00610026c01a4009b00c10026c03ac009b01090026c07b4009b05830026c09dc009b0cab0026c098c009b080f0026c0944009b004d0038c376c00e304770038c18f400e30acf0038c11cc00e30a310038c11bc00e306410038c0eb400e307bd0038c0e3c00e30bb70038c340c00e306f90038c23b400e309550038c026c0b71004d801a801360502004d84ad801360b3e004d804f832ca0097048d0025c055400970cad0025c1abc19f900338730800ce0012003380aa800ce00160033830f800ce091a00338439800ce050200338141800ce037a003384e5800ce16ee003380f7800ce14aa0033850b800ce1206003384a2800ce129600338226800ce04b6003385ed800ce112e0033823c800ce1a6600338017800ce19d2003380be800ce025a0033865b800ce18ce0033842f800ce197e00338653800ce10ca003384f6800ce0b120033841c800ce139e0033865a800ce18aa0033802c800ce04ca00338201800ce19ea003380a5800ce121e00338230800ce00ce00338060800ce0a7600338124800ce02e2003380b7800ce02e600338137800ce085600338216800ce0472003380a2800ce0292003381f3800ce0ada003385d3800ce04f2003382ee800ce04ce0033823d800ce0ad20033823e800ce04fe00338267800ce0cee003380198012e1016004b83528012e0dc2004b82558012e0d0e004b83ac8249a00670d330019c225c006704790019c319c006700590019c0404006700eb0019c03040067048d0019c36ec006704ad0019c012c0067009f0019c11040067008700194012e19da004b81b28012e0c1e02dc8019c34cc006700590019c03ac006702810019c256c006700690019c019c0067048d0019c225c006704790019c0224006705d30019c1b540067064d0019c2634006706c50019c1df400670ca30019c0ebc006706a105be400be091a002f80f7800be128a002f830f800be089a002f80aa800be195a0cfa8005c3984001700090005c055400170bdb0005c0a0c001702810005c002c005f012f0017c00bc006702850019c05ec006701990019c2cfc00670a450019c397c006700330025c2eb40097052f0025c006c009708690025c39440a95003380aa800ce025e003380bd800ce148a003380cc800ce01a20033839c800ce09ce0033872883382005f000b0017c3984005f00090017c0554005f0bdb0017c0a0c005f02810017c34cc005f048d0017c3244005f002f0019c012c006703ff0019c1004006707810019c06ec006704050019c1f4c006704cf0019c33c400670ce10019c35d4006705f30019c0134006700330038c095c00e300710039c387400e70da30039c015400e7077b0039c38ec0d49007181db801c6139a00718097801c602aa007185ed801c6050600718287801c6144a007183dc801c602d60071843f801c61172007184ba801c610ee007180f4801c60842007185c2801c60bc60071809a801c607e600718450801c607ae018a8026c3984009b002f0026c0024009b01550026c0a0c009b004b0026c1014009b0ce10026c0edc009b0cf10026c1f4c009b02810026c06ec009b03d10026c002c009b048d0026c3244009b012f0026c2f6c009b08970026c11e4009b04750026c093c009b0c870026c3964009b070d0026c3304009b0a0b0026c32e4009b01690026c0794009b01e30026c17ac009b09470026c15c4009b04210026c0544009b052d0026c0fec1975) (ReplayFast.packedGroup 3 0x790025c11dc08e50019801980066001200198005800660c3e0019843980066128a00198140800660506001980de800661296001982268006604b6001987308006602aa001985ed80066112e0019823c8006608ea0019869980066091a001984e6800661922001980f7800661206001984e5800661c5e0019800f80066142e001984a48006613c60019867c8006616b20019812b80066035a001980d48006602ea001986338006619ee0019802c80066045a0019866180066026a001984878006600ba001980308006600d2001980608006601d600198117800660ae2001984e480066047a00198130800661456001980e280066006a001984e38006604e6001980258006610160019835280066011a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7183fd801c608e60071831d801c60f4e00718320801c60c8600718362801c60dfa007185db801c606f600718373801c619b2051a8025c00d400970d330025c391c0097) (ReplayFast.packedGroup 0 0x6786998019e00b6006780348019e00ce00718031801c600c20071823b801c60c7a))))
def a17 : List (Nat × Nat) := [(5,0x38a0f00720330122041), (12,0x38a0f00720300122041), (23,0x38a0e1066830016c0b1057027c132091), (25,0x38a0f007202b8122041), (37,0x1c50a083f81f00f007603901c00dc06a03041580a8038814009e04c02080f8060008), (38,0x7141f20f00720304122041), (51,0x65c05d02d81580a8040011408203e01e00e006002a00e8058014008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718246801c6091600718213801c60ee60071822b801c608b200718136801c6047600718140801c6046a0071836e801c608ee00718239801c608de00718320801c60f7e007183de801c6072e00718748801c615ea00718058801c61d3e007182ec801c60cd600718133801c6015e007180d2801c61a8e00718321801c606f600718160801c61a4200718192801c6185a0071810e8176a003301790649400061cc2000180ad800060012000183b980006099e0001822b8000608b20001844b8000608f2000181418000600660001800c80006009a00018000801c600e2007386c1801ce1342007383e2801ce1b0e0073823b801ce071e007383bd801ce1a920073827e801ce0d220073812a801ce0cca007386c28122200e302830038c002400e307730038c133c00e30e610038c056c00e300330038c006400e3004d0038c055c00e3048b0038c115c00e304590038c34cc00e304550038c019400e300710039c01cc00f306a5003cc1fc400f30477003cc387c0c790073861a801ce1a660073822a801ce091600738140801ce0dba0073823b801ce0c72007380708359a00e302830038c002400e307730038c133c00e30e610038c056c00e300330038c006400e3004d0038c34cc00e304550038c030400e305170038c116400e30c1b0038c122c00e306770038c109c00e304230038c0a0400e301bf0038c115c00e303d50038c01c400e7080b0039c1a9400e70ad30039c371c00e704810039c2d9c00e70af50039c35cc00e705b90039c068400e702630039c1db400e709c50039c12a400e700a50465401c6050600718004801c60ee600718267801c61cc2007180ad801c600660071800c801c6009a00718699801c608aa00718075801c600ca00718000801c60a2e007180ab801c6091a00718245801c606c20071822b801c608b200718136801c605020071836e801c608ee00718239801c60c7200718237801c60c8200718070801c60f7e007183de801c6071e007186aa801c6132e00718003801c6072e007186c5801c60daa00718423801c60e0e00718227801c60756066c8000c0a0c000300090000c1dcc000304cf0000c39840003015b0000c00cc000300190000c0134000305170000c116400030c1b0000c055c0003048b0000c109c000304230000c115c0003026d0000c225c000304790000c11d400030d330000c324c0003017d0000c2d64000300010038c095c00e30d830038c268400e307c50038c0f5400e304770038c1dec00e304fd0038c1a7c00e306a50038c199400e304d50038c386400e304890038c015400e303910038c123c00e307410038c051c1389004d813f801361586004d86d98264a006700090019c115c006704590019c3984006702830019c093c00670c930019c1e2c006707af0019c11dc006706a503bd40066112e0019823c8006617ca001987308006600120019822c800661836001980ad8006602ae00198246800660916001983b980066099e00198140800660506001980df8006608ae001981368006608ea001986998006600660019863380066009a0019813f8006615860019862b8006613260019800c801c613a600718546801c60f9e007182c6801c6186a007181fd801c613920071802c801c6042a00718032801c610a60071866f801c604ee007186da801c61916007183bd801c60a0a00718257801c60c0e007185398266a009b08970026c11e4009b0be50026c122c009b02810026c0a0c009b01bf0026c0704009b04570026c1164009b0d330026c1154009b00c10026c012c009b06a50026c2b4c009b07f10026c11dc009b04730026c18e4009b046f0026c3a14009b07bf0026c3a7c0f79004b86998012e08aa004b844b8012e08f2004b86338012e0916004b86dd8012e0dba04768019c225c006704790019c2f9400670e610019c0024006704590019c306c0067015b0019c055c0067048d0019c122c006707730019c133c006702810019c0a0c006701bf0019c11d400670d330019c324c0067017d0019c2d64006700010019c09fc00670ac30019c315c006709930019c0064006709d30019c1f3c0067058d0019c2724006702150019c214c006702770019c002c006701190019c1a94006707f10019c11dc006706390019c18ec00670d6703bf4002e0ee6000b822b8002e08b2000b83488002e192e000b82848002e0fe2000b85768002e187e000b823b8002e16ae000b81c0818ea000300090000c3984000302830000c324c0003017d0000c056c000301570000c122c000302810000c06fc000301c10000c1dcc000304570000c11640003000b0000c202c000306a50000c02e400030ad30000c1fc400030af50000c35cc000304770000c11cc000306390000c11bc00030e850000c1efc000307bd0000c00041d6d0019813f8006618ae001981f982a3200170e610005c0024001704590005c306c001702830005c108c001701230005c10a4001705750005c091400170c930005c056c001701570005c122c001704570005c34cc00170e730005c1b74001707bf0005c11dc001706390005c001c001700e10367400261cc20009811d80026050600098140800260012000b85ed8002e02aa000b80058006604b60019830f800661296001980de80066128a001984398006600660019800c8012e050a004b80bd8012e0332004b859f8012e17a6004b872f8012e180a004b852d8012e009a004b84df8012e1c92004b82cb8012e152a004b851c8012e04ba004b801a8012e045a004b86618012e0236004b85208012e045e004b80188012e1526004b829e8012e0492004b80b58012e0472004b8025801c6171e007186d1801c609120071823d801c60092007184bb811f2009700350025c225c009704790025c319c009702810025c0a0c009702850025c2cc400970d330025c016c009700c10025c012c00e3080b0038c1a9400e3008d0038c1f2400e300670038c11ec00e306870038c24ec00e3047d0038c121400e304cf0038c1b9400e304ab0038c331c0e3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3857a8000e0162000381bc8000e0c5e000386758000e08ce0003800180016000a007382ec801ce074204bc8038c34cc00e304550038c030400e300630038c0a0c00e30e610038c002400e300010038c006400e3015b0038c055c00e3048d0038c122c00e307730038c115c00e304590038c225c00e304790038c11d400e302810038c143c00e300710039c202c00e706a50039c2b4c00e70dc70039c35cc00e707f10039c069400e704770039c351c00e704730039c2d6400e706430039c11bc00e706410039c1e7c00e707bf0039c0b040fd500718287801c61a660071822a801c601f200718075801c6018200718030801c6050600718730801c6001200718000801c60032007180ad801c602ae) (ReplayFast.packedGroup 2 0x3861a8000e1a660003822a8000e00d20003802f8000e00ba0003844b8000e08f2000386338000e0916000381408000e0dba0003823b8000e0c7a000382398000e0c76000382378000e0c82000381c08000e0f7e000383de8000e1d22000385548000e001e000383ef8000e0ffe000383fb8000e18a6))))
def a18 : List (Nat × Nat) := [(0,0xe283c01800ae0508278122041), (1,0xd5e1c507803801980c806002e816c0a804f0270100071032010407c030), (4,0x1c50780390122041), (5,0x31b07141ca0e005d02d815c0ac04f02700dc06002780f8078030), (12,0x1ca0c505782a4132091), (25,0x38a0f00570244082031), (37,0x38a0e006603201800b605702a0108080038810407c030), (38,0x37683c01ca0e006282dc102041), (56,0x7141e00c005d828413c091040010407c030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89811a8022608ee00898239802260c72008980018022608de008983208022601c20089826980226002a008983df802260f76008981c780226132e008980038022608da008983c28022610da0089863b80226100e008981b58022615da0089869180226112a0089860a8022605de0089868a8022610ea0e62800ec34cc003b0455000ec0194003b0e61000ec0024003b0459000ec306c003b048d000ec07cc003b0001000ec0a04003b0283000ec0704003b086f000ec122c003b0773000ec133c003b0429000ec108c003b0457000ec09b4003b011f000ec324c003b017d000ec15d4003b0d07000ec0914003b0089000ec202c003b06a5000ec02e4003b0667000ec1fc4003b09d7000ec11dc003b0495000ec11cc003b0639000ec11bc003b0613000ec1efc003b001d0046c001c011b04ff0046c03940d9d008986998022608aa0089807580226091a008982458022608ae0089822c8022604da008980018022608ee008983bd802261ba20089827e802260d3e00898692802260cca008987158121a00070d330001c11cc000706390001c11bc000700e10001c1b3c0007000703df40006091a000181418000600120001821480006084a000181408000603820001820f800061cc20001844b8000602ae000180ad8000600020003800c8000e00060089841980226049e0089846e802260116008980448023604ae008d85cb802361b3a008d841e802361332008d80b48023616ea088c8045c1dcc011704cf0045c0a04011702830045c06fc0117027f0045c315c011703fb05924022600120089822c802261cc2008980ab8022608ae0089814180226085200898212802260006008980008022600320089841980226049e0089846e80226186a008981258022602b600898245802260502008980df802260382008983b980226112e00898699802260026008981c780226005a0089802b802260d4a008985698022600be00898060802260fe2008985768022616ce0089823b802260c7a008982398022608de0089871f802260f7e00898629802261d3e008983e1828ca002704790009c11d4002702810009c1904002704af0009c01c4002704730009c1efc002707bd0009c004c011300bf0044c11dc011304ad0044c1fdc0113077b0044c1a44011307430044c193c05990071823c801c608ea00718320801c6095e00718239801c60f7e007183de801c608ee00718256801c61aa200718360801c619160071842c81dea000702830001c3984000700090001c0004000700190001c056c000701570001c12340007048b0001c1dcc000704cf0001c115c000704590001c225c000704790001c34cc000700030038c34b400e300710044c095c011300890045c367401170c350045c2a940117020d0045c1dec011706a50045c38ec011700550045c0e3c011709570045c1904011707bf0045c11cc0117003d02564022600e20089812b802260002008987308022602b60089814180226091a00898004802260ee60089826780226000600898696802260032008980ab80226084a00898213802260502008980df8022608ae0089822c80226112e0089823c8022608ea00898287802261a8e008985ac8022600e600898043802260d4a0089856a802260fe2008980228022608ee008983df8022608e6046e8043c122c010f08970043c11e4010f04750043c0a04010f0d330043c01e4010f04730043c11dc010f077b0043c38ec010f04fd0043c0154010f06650043c0e3c010f04890043c12bc010f004503df401e608de007981d2801e60c86007983df801e601d6007980228390a00e703d50039c0fa400e705170039c123400e7020d0039c274c00e7076d0039c272400e702190039c321400e703f30039c158c00e704170587401c6000200718730801c602b600718141801c6091a00718004801c60ee600718267801c6000600718696801c60032007180ab801c609160071833b801c6084e00718211801c608ae0071822c801c6050200718699801c608aa00718038801ce01820073861a801ce000a0073857a801ce0fce0073802c801ce101600738352801ce1b8e007386b9801ce0fe2007382dc801ce08ee00738131801ce08e6007384e2801ce08de00738465801ce180e07bc802cc30d400b30d33002cc115400b300c1002cc017c00b3048d002cc122c00b30281002cc1b7400b30477002cc18f400b30473002cc11bc00b30641002cc1efc00b307bd002cc003c00b30d6f002cc314c00b30e9f002cc35e400b3008b002cc2454191d000381418000e1cc2000380048000e00020003800c8000e02b6000380ab8000e091a000382458000e0ee6000382678000e08ae0003822c8000e112e0003823c8000e08ea000386998000e18ce000380018016604ae005985cb801660f8e00598287801661ae20059823b801661a8e005983bd8016616b200598352801661c7600548001c225c000704790001c0a0c00070e610001c0024000700010001c006400070c670001c056c000701570001c12340007048b0001c1dcc000704cf0001c1094000702810001c06fc000704570001c116400070d330001c000c00b3027f002cc35c400b30ac3002cc315c00b30993002cc30d400b3020d002cc274c00b303ef002cc1f3c00b3045f002cc016400e709c90039c098c00e700c10039c085400e708530039c149400e702670039c001400e70af50039c046400e707ef0039c10fc00e7080b032d400160ee60005822b8001608b2000585b7800160d22000582f0800160fe2000582378001608ee04728001c0a0c00070e610001c0024000700010001c00640007015b0001c055c0007048b0001c1dcc000704cf0001c115c000704590001c09b4000702810001c34cc000704550001c01c400070c350001c000c000b080b0002c1a94000b0ad30002c199c000b06690002c35cc000b07f10002c275c000b04770002c18f4000b04950002c11cc000b06790002c11bc000b07bb0002c1efc000b07bd0002c11b4000b000f0002c21b41af1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d84eb8023608ee008d824a8023608e6008d831c802360cf2008d8237802360c82008d83df802360f76008d80038023608da008d84238023610da008d82528023618ee008d8071824da011300010044c39840113048d0044c07cc0113001d0044c32fc011302810044c0a0c011300090044c07040113086f0044c217c01130d330044c1154011300eb0044c122c011304570044c11640113026d0044c0224011b0db50046c1dec011b0c330046c13f4011b069f0046c288c011b06650046c38ac090d008986998022608aa0089807c8022601d6008980328022600c20089802f80226091a008982458022605020089814180226037e008980e0802260ee60089822b8022608b200898136802260476) (ReplayFast.packedGroup 2 0x76091a001d80f9800760002001d8140800760506001d8004800760382001d8437800760916001d83b980076099e001d82418007608ae001d822c80076083e001d820e800761cc2001d86998007608aa001d803280076003a0089842f802260112008d8405802360d4a008d8333802360cd2008d83f88023615da))))
def a19 : List (Nat × Nat) := [(0,0x7141e00c00508278122041), (1,0x18d01800ae04f02000e204f02080f8060026), (2,0x7142820e5070027813806002780f8078020), (9,0x32f07141c00d406603201740a804f027010808002780f8050020), (14,0x7141e00e106002b813c091040010407c030), (44,0x6af0e283801980c806002e815009e04e02000e206102a010407c030), (56,0x197838a11e07003301900ba054027813808402780f8050020), (57,0x1c507f83d01e00ec07003501800be05d82dc15e099), (60,0x35797e01fc0cc06403001580a804f02000e204f022810407e030), (67,0x35787141fc0e006603201800ac054027810007102080fc078030), (69,0xe283c01ca0e00568270102041)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d828b800761712001d81ea8007608ee001d83bd8007609fa001d834f800760cca001d8244800761a4a001d83b6800760f6e001d8243800761392001d8715800760432001d80758007613be001d802a800760722048e800bc122c002f0009000bc1dcc002f04cf000bc0a0c002f0425000bc109c002f0457000bc1164002f0e61000bc34cc002f001d000bc005c00b3027f002cc2b0c00b30c57002cc264c00b3004d002cc0fbc00b3045f002cc098c00b309ef002cc085400b30803002cc1f8c00b30525002cc095400b30267002cc0164012f0af5004bc0464012f080b004bc1a94012f07f1004bc2d9c012f0477004bc196c012f063b004bc10fc012f00c103bf40166091600598699801660d2200598002801660fe2005983bf8016608ee063a800bc0074002f048b000bc0024002f0773000bc133c002f0457000bc1164002f0281000bc34cc002f0455000bc017c002f00c1000bc005c00b3080b002cc1a9400b30ad3002cc199c00b30669002cc35cc00b307f1002cc2bb400b30b67002cc2bd400b309d7002cc176400b305b9002cc11dc00b30495002cc11cc00b30679002cc11bc00b307bb002cc1efc00b3046d002cc21b400b30a33002cc1e3c00b305a7002cc0e8c00b3039d03164005e0002001787308005e091a0017800b801661922005986998016608aa0059807580166003a005982458016605060059800480166084e005983b98016608ae0059822c8016604da0059820e8016605020059836e8016608ee005982398016608de00598320801660f7e0059802c8025e09fa0097834f8025e0d22009782858025e09aa0097857a8025e0162009783358025e132e009786108025e1a56009783948025e0bb2009781928025e05de009781338025e043a009781fd82e0a00b30009002cc116400b30457002cc007400b306dd002cc11dc00b30473002cc11bc00b307bf002cc000400b30e61002cc123400b30017002cc324400b30641002cc34cc00b30455002cc03ac00b300c1002cc018c00b3048b002cc0a0c00b30429002cc109400b30773002cc09b400b30281002cc0164012f023f004bc38fc012f0395004bc3a44012f0e37004bc0b04012f0497031b4016609160059800e8016600120059822c8016608ae0059836e8016608ee005982398016608de005983df801660ee6005985b3801661ade00598000801661cc20059824680166002e00598648801660c82005986998016608aa005980608016604da00598141801660502005983de80166072e005987488016600b20097874f8025e0a1e0097824b8025e0cd60097831b8025e034a009781608025e1a8e0642800bc34cc002f0455000bc0304002f005f000bc0074002f048b000bc0a04002f0283000bc0024002f01bf000bc1dcc002f0457000bc1164002f026d000bc026c002f0017004bc202c012f06a5004bc2b4c012f0d73004bc1fc4012f0b67004bc2bd4012f05d9004bc16e4012f0477004bc11cc012f0639004bc11bc012f07bf004bc001c012f0dcd004bc1fcc012f03a3004bc0e740c59001786998005e08aa001780758005e00ca0017802f8005e091a001782458005e05020017836e8005e012e0017823b8005e06ee001782398005e0c72001782378005e0c82001780708005e002a001783df8005e0f760017800b80276132e009d8003802761aa6009d86e68027608da009d83c2802760b3a009d81b88027610da009d827780276100e009d818f802760cda009d81d58113a01370e61004dc002401370459004dc306c01370d33004dc1154013700c1004dc00740137048b004dc0a0c01370429004dc108c01370281004dc06fc013701c1004dc1dcc01370457004dc047c01370575004dc091401370097004dc202c013706a5004dc2b4c01370d73004dc1fc401370af5004dc16e401370477004dc098c01370473004dc18e4013706a7004dc11bc01370e85004dc1ef401370e9f03df4025e09160097836e8025e08ee0002800ec0004003b048d000ec122c003b0009000ec1dcc003b04cf000ec115c003b0459000ec3984003b0281000ec34cc003b0089000ec1154003b001d004bc017c012f0061004bc018c012f0c91004bc0234012f0097004dc202c013706a5004dc199c01370669004dc1fc401370aed004dc2d9c013709d7004dc11dc01370495004dc11cc01370679004dc11bc01370641004dc190c013707bb004dc1efc0137038f004dc0e540137037b004dc11b401370791004dc21b401370a33004dc1694013705a7004dc350401370b13004dc13bc0137036d02d64025e1cc2009782468025e01120097800e8025e011a009780008025e1922009786998025e08aa009780758025e00be009782458025e0502009781418025e0012009780df8025e03820097822b8025e08b2009781368025e112e0097823c8025e08ea0097804a8025e08e60097823b8025e1b6a009785cd8025e1916009783bd8025e095e009786198025e0c6a0097842c8025e14e6009786078025e0f7e0097868a8025e016a0097836c80a4a012b0d33004ac1154012b00eb004ac018c012b048d004ac07cc012b048b004ac0a04012b0283004ac06fc012b0773004ac115c012b0459004ac09b4012b0235004ac11bc012b0641004ac190c012b0093004ac0254012f00d3004bc3a5c012f0c31004bc34540f790095822b802560c6e009581bd80256072a009581c7802561a660095822a8025601f2009580758025600c6009580308025605020095814180256037e009582468025613ba009582458025608b200958136802560476009580ee802561a460095819080256191e0095824b80256185a009584eb8025609fa009581f7802561876009583b7802560cca009587088025604420095813d80256103604888049c0274012709970049c23cc012700c90049c1c5c0127043d0049c349411a9008d80bb826f2011302810044c0a0c011300090044c06fc011309dd0044c1dcc011304cf0044c19dc01130e610044c09fc01130c170044c30ec1321) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd42802cc398400b3048d002cc007400b3008d002cc000400b30c91002cc0a0400b30283002cc002400b301bf002cc277400b30017002cc095c00b3048b002cc1dcc00b30457002cc116400b3026d002cc08ec00b30235002cc11cc00b307c7002cc11bc00b30079002cc190c00b303a5002cc190400b3020d002cc0dec00b30061002cc018c00b300eb002cc03e400b3038f002cc350c00b30093002cc2a9400b30b89002cc2d3400b307bd002cc088400b30e97002cc348c1859001d800b8007604ae001d8246800760916001d8140800760506001d800480076037e001d822b8007608b2001d8136800761cc2001d844b8007608f2001d8699800761836001d86c1800761342001d85f2800760f8a) (ReplayFast.packedGroup 2 0x12f0665004bc11dc012f09dd004bc095c012f0479004bc34cc012f0045004bc00f4012f0041004bc1224012f04ad004bc12d4012f0d25004bc0834012f0b4d004bc121c012f0221004bc38ac012f048f004bc03ac012f0391002a4024e074a009383208024e01d6))))
def a20 : List (Nat × Nat) := [(11,0xe283c018009e048810407c030), (14,0x7141e00e106002b813c09104001c4082030), (44,0x18d038a0f0070830013c09104001c4082030), (68,0x7141e00e10678244102041), (70,0x1c20cf05782b4132091), (73,0x1974bf01c507803941800ac0540200082030), (74,0x17e038a0e507083001580a80500264122080038810407c030), (75,0x1d58e0665e31a97e41c20d406783301900c00578264122080038819009e04101f80f006001f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d80df800760382001d822b8007608b2001d8136800761a66001d8526800761ba6001d859880076002e001d8405800760d4a001d8416800761196001d8333800760fe2001d81c88007613ae001d823b8007600b6001d824a8007608e6001d831c8007600ca001d8237800760c82001d870f800760f7e001d831e80076000e001d86ef80076108e001d8071813fa002f0b31000bc0a04002f0283000bc06fc002f01c1000bc1dcc002f0457000bc1164002f026d000bc34cc002f0017000ec11dc003b0965000ec1dec003b04fd000ec1a7c003b0665000ec1354003b048f000ec0e44003b09a7000ec03ac00b5001785988005e0506001786998005e08e60017831c8005e08de001783208005e0f7e001781c78005e00b6001780328005e01d60017800b8007601c2001d8003800761bb2001d84d480076132e001d85af800760f52001d832381242002f0ab3000bc2964002f04fd000bc1a7c002f0a73000bc13640165000181418000600120001821480006084a000181408000603820001820f800061cc20001844b800060916000182468000610de000180008005e002e001d8127800760066001d8649800761066001d846e800761982001d80f380076003a002d812b800b6172e002d822d800b609e6002d80b482dd2003b0009000ec1164003b0283000ec10a4003b0425000ec005c003b0033000ec3984003b024f000ec324c003b0833000ec1814003b0457000ec2374003b0c35000ec1234003b09bd000ec022c003b024b000ec122c003b0281000ec06fc003b01c1000ec1dcc003b0897000ec34cc003b0013000ec0e3c003b002d000ec015c003b080b000ec1a94003b0ad3000ec0304003b07f1000ec2d9c003b065b000ec11dc003b063d000ec11cc003b046f000ec38fc003b07bf000ec3a7c003b000f000ec1f0c1af1001782468005e0012001783b98005e099e0017844b8005e05060017800b80076003a003d8044800f6012e003d8026800f61ae20b96800ec005c003b0257000ec0004003b048d000ec0a0c003b0009000ec1094003b0427000ec0a04003b01bf000ec0704003b0457000ec1164003b0e61000ec0074007b0097001ec00f4008306a50020c1fc4008304770020c2a9400830e5b0020c11cc008300730020c11bc00830ad50020c01140f7d003d8000800f61cc2003d8246800f6002e003d800e800f6012e003d8648800f604ae003d8245800f60506003d8004800f60852003d8212800f608ae003d822c800f6112e003d823c800f61a66003d803c800f608ee003d871d800f60126003d8043800f60c0a003d8020800f61712003d86ce800f6095a003d84a1800f6041a003d801e8015600aa009b84ab81efa008304750020c34cc00830c670020c12d4008300550020c010401370395004dc12c40f7d008786998021e003a008780048021e08ae008782458021e08b20087803c8021e08ee0087871d8021e0002008787308021e091a0087800b8021e012e008786488021e04ae008781408021e0506008780e08021e10de008782148021e084a008782138021e037e008783b98021e112e0087823c8021e08ea0087804d8021e16b20087802a8021e010e009d81c78027618ce009d803980276095e009d825680276007a07be804dc095c0137048d004dc122c01370897004dc11e401370d33004dc05dc013708dd004dc3304013704ad004dc30d4013701e7004dc00f401370055004dc255c0f7d009381418024e0012009382148024e084a0093822b8024e08b2009383208024e0126009b81c78026e02ee009b83028026e1a92009b846e830d200f30001003cc398400f3048d003cc005c00f3001d003cc025c00f30c91003cc0a0c00f30009003cc10a400f30425003cc115c00f30459003cc11cc00f30641003cc0e3c00f30079004dc2a9401370093004dc352401370605061a401e6002e00798239801e608de007983df801e6007a007983e3801e6000200798730801e6091a0079800e801e6012e00798648801e604ae00798245801e6050600798004801e6084a00798213801e60502007980df801e60ee60079822b801e608b200798039801e61a8e0078804bc095c012f0001004bc1234012f0281004bc0a0c012f0009004bc06fc012f01c1004bc115c012f0459004bc3984012f0897004bc11e4012f0c1b004bc360c012f09a1004bc2f94012f07c5004bc2e24012f03d5004bc145c012f0477004bc1dec012f04fd004bc1994012f0489004bc274c012f076d004bc2724012f0219004bc0164012f0869004bc04fc012f0697004bc1d040ac1005982878016603a6005980a7801661702005982b38016607e60558800ec005c003b0257000ec0004003b048d000ec0024003b0773000ec133c003b0677000ec0a04003b0283000ec06fc003b01c1000ec115c003b0459000ec3984003b0897000ec11e4003b0475000ec2774003b001d002cc1a9400b307f1002cc11dc00b30aa5002cc396c00b30473002cc1f1400b30b89002cc38cc00b3046f002cc190400b3008d002cc2d6400b307bf002cc190c00b303a5002cc011400b3037b002cc018c00b30101002cc2b5400b30ba9002cc349400b30b4d002cc1b8400b30221002cc232c00b30909002cc0ec400b30e2903f5400760502001d8141800760012001d80df80076091a001d84ee8007603e6001d8000800760916001d82138007608ae001d822c8007604da001d873080076112e001d823c8007608ea001d800e801661922005980468016600b20097823b8025e1736009783bd8025e09360097827e8025e0d3e009783328025e09aa009780498025e012e009b81cc8026e16b2009b84a18026e1c42009b85c483462012f0009004bc0004012f0e61004bc1234012f001d004bc3244012f008d004bc0164012f0477004bc024c012f0457004bc1164012f077b004bc1a7c012f04fd004bc005c012f048b004bc0a04012f0283004bc06fc012f026d004bc225c012f0479004bc11d4012f0097004dc1efc013704af004dc0e3c1a91) (ReplayFast.packedGroup 3 0x86f0016c18e4005b01590016c1094005b04570016c1164005b026d0016c05fc005b006b0016c26e4005b025d0016c08c4005b01370016c1bec005b003d0016c2efc005b002d0020c035c0cd9003d8141800f60012003d8212800f602fe003d8664800f61cc2003d81f5800f602b2003d8140800f6037e003d822b800f60a2e003d80c6800f607aa003d834b800f61c96003d859581582005b06390016c0a0c005b04290016c108c005b0a8b0016c0fac005b01590016c0a04005b01bf0016c0704005b04570016c2a8c005b0bbf0016c2afc005b09690016c08dc0ce5001d8141800760012001d8214800761cc2001d8211800760002001d85458007607d6001d83b980076099e001d833b800760502))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8136800b60476002d811a800b60f7a002d8016801060c86004181bd801061d2e0041818f801061a46004186058010606460041842080c9a005b02830016c0024005b04290016c3984005b04230016c2a2c005b04730016c1904005b038f0016c34cc005b02810016c0704005b02850016c2dcc005b005b0016c03ac005b005d0016c2ffc005b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d8239800b60c82002d81c7800b61a66002d8140800b60382002d8142800b616e6002d802d800b601f2002d8031800b600c2002d85ff800b608de002d822b800b608b2) (ReplayFast.packedGroup 0 0x2d8141800b60012002d8214800b61cc2002d8211800b61516))))))
def a21 : List (Nat × Nat) := [(0,0x38a0f00600278122041), (11,0x38a0f807283381820ae0540278122080038810407c030), (14,0x38a0f007082b813c091040010407c030), (22,0x18d038a0f0070033c1820bb0570270122080038810407c030), (30,0x38a0f007003041760b70568244082030), (44,0x1c507d03801bc0db06a033c1980be05d82c813808b)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b0003c001c001f000f000ac141c002b06cb000ac00e4002b003b000ac0ddc002b0699000ac0054003b0b7f000ec26b4003b04b902fa4005e0506001780048005e0852001787308005e0846001780008005e1516001781f58005e02b2001781408005e03820017822b8005e08b20017820f8005e083a001786998005e002e001d85558007610d6001d80bd80076050a001d859880076003a002d8020800b60a5e002d8035800b61822002d82a7800b60a96002d8116800b60462002d8016800de08e60037823b800de0ef60037827e800de0d4a00378348800de0cca0037871d800de0f9a048e8016c0a04005b02830016c0a14005b0b310016c0704005b07730016c115c005b04590016c34cc005b046f0016c1904005b06430016c1efc005b07bd0016c0e3c005b037b0016c016c005b00610016c018c005b00050016c16bc005b05ad0016c1cdc005b05b10016c2bd4005b00b10016c2464005b03a90016c0eac005b0a69001f400760002001d8140800760506001d800b800761556001d8142800761662001d87308007607d6001d80048007608ae001d822c8007604da001d869980076149a001d800e800b608e6002d823b800b60ef6002d827e800b60d3e002d8352800b60cca002d826a800b6091e002d84d3800b60722002d80758016a003b0001000ec0a04003b0283000ec005c003b0aab000ec0a14003b0b31000ec0024003b0429000ec3984003b0423000ec2a2c003b03eb000ec0564003b0773000ec133c003b0457000ec1164003b026d000ec34cc003b046f000ec1904003b07bf000ec0e3c003b005b000ec017c003b0109000ec0074005b080b0016c1a94005b06670016c19a4005b07f10016c2bb4005b0b670016c275c005b07910016c1254005b06790016c1eec005b046d0016c21b4005b0a330016c1694005b023d0016c00b4006f063d001bc1b04006f065d001bc1ef4006f0629001bc27d408d1002d8405800b60cce002d84eb800b6092a002d80bd800b61556002d8267800b60cee002d81f8800b6031e002d84c1800b608a2002d856a800b6044e002d866d800b60e3a06e0800ec0004003b0281000ec0a0c003b0017000ec2aac003b0285000ec2cc4003b0d33000ec0024003b0429000ec3984003b0423000ec2a2c003b0641000ec0e3c003b005b000ec0404003b00f9000ec03ac003b0061000ec017c003b005d000ec0fac003b0a4d000ec05ec003b0159000ec1094003b01bf000ec0704003b0773000ec115c003b0459000ec09b4003b023b000ec30b4003b0c31000ec031c003b0829000ec275c003b001d0016c00dc005b06370016c00b4007b063d001ec0c54007b077b001ec142c09f9002d8063800b6174a002d8237800b60f7e002d811a800b6005a003d8691800f6092e003d81bd800f606fa003d842c800f60e8a003d8360838fa006f038f001bc265c006f08f3001bc308c006f0277001bc0354006f0681001bc066c006f09eb001bc0894006f096d001bc1d34090d002d8040800b601a6002d8041800b60dea0e3e800ec0e3c003b017b000ec0fc4003b018f000ec260c003b0e4502284005e1cc2001780008005e07d6001780048005e0ee6001782678005e0cee0017822b8005e08b20017820f8005e083a001781418005e1a660017800e8005e00820017800b800b61016002d8352800b615a6002d8465800b60fe2002d85b3800b60722002d823b800b608e6002d8237800b60f7e002d858c800b6005a00378598800de105a0037802d800de18060037857a800de0182003783f5800de0fca00378220800de015206568016c0024005b07730016c202c005b06690016c133c005b06670016c275c005b04950016c19e4005b06a50016c1fc4005b04770016c11cc005b046f0016c1eec005b046d0016c21b4005b0b670016c2c64005b02830016c10a4005b0e610016c108c005b0a8b0016c1904005b06390016c19dc005b041d0016c107c005b04570016c0fac005b00410016c232c005b03910016c1164005b0aed0016c2b4c005b01590016c0a04005b01bf0016c0704005b0d330016c0a14005b0bff0016c2dcc005b07eb0016c016c005b09190016c017c005b06430016c2474005b0e090016c00f40c75001781418005e00120017820e8005e083e0017822b8005e0002001787308005e07d60017800e8005e0082001782148005e0846001785458005e0502001780df8005e0382001783b98005e08b2001781368005e112e0017823c8005e1a660017800b800b6050a002d85ff800b6005a0037823b800de1736003783bd800de09220037827e800de0d2200378323800de0cca00378247800de07220037801b8011613a600458022801560966005587078015600aa005780758015e00b6005781cc8015e0726005782438015e14f204ac802ac028400ab069f002ac13f400ab0443002ac143400ab00cd053a401160142004586998011608de004583208011616e6004583df8011608ca004583688011614ee0045806080116010204408016c0024005b00010016c0a0c005b04290016c3984005b04230016c2a2c005b041d0016c107c005b04570016c0fac005b001d0016c0104005b00170016c11cc005b002d0022c11bc0f7d0041869980106179a0041843e801061652004181fc83192005b02830016c0024005b04290016c3984005b04230016c2a2c005b04730016c1904005b06390016c0564005b02810016c06fc005b01c10016c115c005b04590016c09b4005b0d330016c0a14005b0b730016c00b400830e090020c0104008b0b9b0022c1dec008b0e0f0022c2ef40d210041823980106050600418704801060c86004181c7801061a660041814080106050a004185b98010600b6004180348010600ca004180318010617fe0041831c801061c160041831e801060d2a0041806d8010601ae0041830e819b2005b02810016c0a0c005b02850016c3984005b03eb0016c0564005b00090016c06fc005b01c10016c115c005b04590016c00b400830ab50020c2a8c1491) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf84d08003e17ca000f83e28003e0b0a000f81f88003e1bfa000f823b8003e0ef6000f827e8003e0cca000f82448003e044a0d568003c0a0c000f00090003c10a4000f0e610003c108c000f00010003c2a2c000f03eb0003c0564000f07730003c133c000f06770003c0a04000f01bf0003c115c000f04590003c08ec000f0d330003c005c000f027f0003c2b2c000f004f0003c2c24000f03f90003c2034000f09730003c099c000f027d0003c1054000f09c90003c0984000f0ac70003c2adc000f09930003c36e4000f0b230003c1734000f0b5f0003c389c000f074b0003c11dc000f063d0003c2d6c000f04730003c18e4000f03670003c11bc000f06410003c190c000f07bf0003c1ef4000f) (ReplayFast.packedGroup 0 0xf844b8003e08f2))))
def a22 : List (Nat × Nat) := [(3,0x7141e009e048810407c030), (7,0x1c507803a81cc0e106a03381980c806082f81700ae04f01f808203f), (32,0x3e41e00ea07303801900c506082e0082030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1885 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1885 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1885 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1885 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1885 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1885 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1885 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1885 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1885 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1885 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1885 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1885 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1885 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1885 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1885 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1885 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1885 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1885 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1885 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1885 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1885 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1885 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1885 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1885 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1885 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1885 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1885 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1885 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1885 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1885 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1885 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1885 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1885 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1885 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1885 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1885 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1885 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1885 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1885 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1885 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1885 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1885 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1885 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1885 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1885 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1885 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1885 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1885 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1885 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1885 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1885 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1885 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1885 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1885 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1885 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1885 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1885 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1885 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1885 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1885 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1885 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1885 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1885 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1885 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1885 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1885 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1885 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1885 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1885 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1885 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1885 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1885 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1885 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1885 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1885 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1885 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1885 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1885 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1885 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1885 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1885 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1885 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1885 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1885 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1885 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1885 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1885 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1885 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1885 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1885 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1885 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1885 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1885 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1885 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1885 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1885 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1885 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1885 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1885 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1885 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1885 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1885 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1885 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1885 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1885 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1885 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1885 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1885 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1885 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1885 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1885 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1885 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1885 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1885 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1885 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1885 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1885 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1885 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1885 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1885 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1885 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1885 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1885 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1885 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1885 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1885 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1885 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1885 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1885 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1885 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1885 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1885 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1885 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1885 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1885 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1885 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1885 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1885 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1885 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1885 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1885 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1885 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1885 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1885 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1885 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1885 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1885 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1885 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1885 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1885 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1885 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1885 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1885 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1885 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1885 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1885 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1885 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1885 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1885 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1885 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1885 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1885 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1885 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1885 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1885 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1885 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1885 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1885 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1885 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1885 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1885 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1885 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1885 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1885 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 36, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1885 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11172) : outRef i%2≠0 → outRef i/2<1885 ∧ newAt (outRef i/2)=i := by
  by_cases he0_87 : i<5568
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
    · by_cases he43_65 : i<4160
      · by_cases he43_54 : i<3456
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
          · by_cases he48_51 : i<3264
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
        · by_cases he54_59 : i<3776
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
              · by_cases he57_58 : i<3712
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
          · by_cases he59_62 : i<3968
            · by_cases he59_60 : i<3840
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
      · by_cases he65_76 : i<4864
        · by_cases he65_70 : i<4480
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
          · by_cases he70_73 : i<4672
            · by_cases he70_71 : i<4544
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
            · by_cases he73_74 : i<4736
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
        · by_cases he76_81 : i<5184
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
          · by_cases he81_84 : i<5376
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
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
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
  · by_cases he87_131 : i<8384
    · by_cases he87_109 : i<6976
      · by_cases he87_98 : i<6272
        · by_cases he87_92 : i<5888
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
          · by_cases he92_95 : i<6080
            · by_cases he92_93 : i<5952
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
        · by_cases he98_103 : i<6592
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
              · by_cases he101_102 : i<6528
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
          · by_cases he103_106 : i<6784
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
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
      · by_cases he109_120 : i<7680
        · by_cases he109_114 : i<7296
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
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
          · by_cases he114_117 : i<7488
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
        · by_cases he120_125 : i<8000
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
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
          · by_cases he125_128 : i<8192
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
    · by_cases he131_153 : i<9792
      · by_cases he131_142 : i<9088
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
          · by_cases he136_139 : i<8896
            · by_cases he136_137 : i<8768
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
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
        · by_cases he142_147 : i<9408
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
          · by_cases he147_150 : i<9600
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
      · by_cases he153_164 : i<10496
        · by_cases he153_158 : i<10112
          · by_cases he153_155 : i<9920
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · by_cases he156_157 : i<10048
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
          · by_cases he158_161 : i<10304
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
        · by_cases he164_169 : i<10816
          · by_cases he164_166 : i<10624
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
          · by_cases he169_172 : i<11008
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
            · by_cases he172_173 : i<11072
              · have h := routePg172 ⟨i-11008,by omega⟩
                rw [show 11008+(i-11008)=i by omega] at h
                exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11172 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11172 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11172 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11172 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11172 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11172 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11172 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11172 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11172 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11172 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11172 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11172 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11172 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11172 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11172 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11172 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11172 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11172 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11172 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11172 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11172 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11172 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11172 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11172 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11172 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11172 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11172 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11172 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11172 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 29, newAt (1856+i.val)<11172 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1885) : newAt i<11172 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
    · by_cases he22_26 : i<1664
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
