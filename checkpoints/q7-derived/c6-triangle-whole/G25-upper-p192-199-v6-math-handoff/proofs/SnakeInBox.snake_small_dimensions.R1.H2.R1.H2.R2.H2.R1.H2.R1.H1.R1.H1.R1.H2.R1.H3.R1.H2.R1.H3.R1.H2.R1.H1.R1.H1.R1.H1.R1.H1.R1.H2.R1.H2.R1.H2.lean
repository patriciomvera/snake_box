import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3b0d5dca74527031f69d028590f728c889e20a923320a484a4d0884947e481121b13fa21a920c20753142101313475d3f9a67e99e083d1121cd47722e0c7021e54ba71c30d781d6cb67a6fe9af1654ca10de0c99a66ca4e07f858d16081dd0d2c429108833a0b882e80b902e304b01ce else 0x68d88d6234c8c967708cc68c9a31a8569a615d457c16d05b316c9abf6ad99fe110844165ad96567de9a40c04300658d9586638188061d96a6591962a82aa04a7c29e3a74a9b5a68cf1f3c80f5a3c894ff54095055a357983ab8ebd5020ea93b1140e5774eba500cecb3ab560b3af1721) else (if page < 3 then 0x6fb9bf3724dbf47255ccca8f2a32a86a9da72bea3ba8669aa5ce57475ce174da8eaa18a81d61f58b162b58bdb6f70edae16b8d42e6b9d4436b893584d5925767b6a2ea85aa0ca8169d6a69cee23b7dacd3bd8ee16b40dd4372da40374db4868edb7b30bcc3f6794c3830e8c3967748cd else (if page < 4 then 0x99be27899ba5d6992207c991e07b990a07899065a97d4659f7d3a59e95263b3879a1e591c62118dae36a871e4ca88b622c8e3238b874245191423538ca20fa907a42381864208ed23277ce631b85f1f257c8616e7c79f1d83ee03780d9fe57f5df0d63318cd6365beb6fb18de6fc9c92 else 0xa24e8928ac28dda25a8958ab28bea2f61676bc5b0284168638215ff27fc685d7d69f59a1dd97d6625988661d986943d93c652993b651594793926b893824f19afe4e29cee4ea9ada6c2938e6b79eb24f09afa73a56896409c1e29d89ae60b89aa28299fe5e589765e48a3a6b597de5f6))) else (if page < 8 then (if page < 6 then 0x4da12a24985130433cefc3770cb43110a7123bc5b711183940c1818ca102845a536842a11a94ea122950a602847a53e849a54a982a12e954a612989a0667d59b4a6d1a3c66a59a869739892631a2a262ea29a9689412501a38a503a39a4b192823ff8fea3fc8aca2ab8aaa2ae8ab68c7 else (if page < 7 then 0x74014004a4943aa0aa7f6f159ad61156b45acd6ac55812f84bad2e146ed1b64645189452903040a4e5b3964e3d34c8cc12ac895125246c01a4c5de170c5be62c6852655dcfb73ddcec7349cce72c1c9871a1c5a7149c48708dbb26e79b930005b706d49b22692d83b5ec169e550944d else 0x44bd12e666912d70d90c965dd97665d5c13418105f32c8cb06e2da0229c0a6e6da09e765c596f65b89686d08dc64d30dbd5e7934b5c0cdc04d19702309923f3015691309523e5760c1948d95d627ac9df5ebc9e5432169d5a2c9e3555155205d10bb410102e275895924b49200d0c203)) else (if page < 9 then 0xa1ce872a1c695ea56a8b38cc28818bca86fa1ba86da411e4a925247d9fca4939a1e4869a0a79f8f7a6188f1a78e8f766179cbe3d1983a72e960e2ec8bbe78b95f67177ad657795d62eb7a3e2e4812e0357cf5f3a7c7df117c21eb67a41e6f798df147991e556d3dca872792a1714129f else (if page < 10 then 0x4c01b26f09c2571930947296f46fa4d632d51c327041c0f68b9c4b7128068674dcc9732d8afa0718516a7679d5bde72c5739cf6739ea71a9c2a6da9b2a6ba9aaa69a9a2a67a991ce500f188d5c6e3ce8556156a35a8a59b4cf3627ee8948b4cfb872c572a676664fa5d25b1a5a6580 else 0xa08218f8cd9b9490627ed849a152963a6fd9bee781a03a810848df01954e1a899720c97e3ded0028dad25c6aa7c2ec65fb95a164619c237902b17631459e4c9b9525d98a1a456099bfea9d5e5297f216000d423799d0f59068a6de72ed7856ffea736b7187f982a2f63d4ce7e808e915)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x3c2a3060a1987461ec39e9b8686a986e6979bfd18a900e0ae61e0f6806ea5d891e67276c142363d8cf303bf874f2f70a6c3b585ca29cc5cc174c2c93ed4fb341c90920fd42aa0a9d6755f757df13384e9093c3a009e097a17b02397aadec0834d89c7e164bb94ee8f209f60a0826681e else (if page < 13 then 0x7e7c3baa3a66714e280cd6b7db231186028839814f41a897372841efa9f4f211b957cf20908005531b2599c87dc6ca1b350e7c43e6b205056b102386ddc5065f863589df1ed67099b3268bd30b4731ab162b96f657213d36755b2f4571b276cc67d80f3cc7f59758958271ed27cf994d else 0x15c8f6228f44dd0670ea8121d87a13303611a086801f5c17d9215fb675ddac50a5e2b32ea4b9435edc8d29924466ff4daa0b3ea7641ac97427fcfc80b286c467092bb8b65be70b31ac73a3214d033c2de66ed9bc25c52a92f807fa0a9872991520c124b0beea9e8270980d72f0b340a6)) else (if page < 15 then 0xa440ede364587d56b049802c65d310166073e3580c97c1c048591c023d6cf243cc93d813f47370fcc78521187bb1ec8a1312245871c51f0528642072050b915ca0a351b984e1690a06e35468ea61d6359739060218685e82aecabc2d04cce2a8237b8f05f92a34d06e5178f0809ac517 else (if page < 16 then 0x8f6827e60cca3c61dd5283c0e3466d7c9423db47d61b518793b744e78b0ded8877e0109b804b923829123c7651ca21dd7897ba2699b8d3806d5d87c70908dfa59818f7b555b67b50e753e496769aca56a9b8a55c3d60904596177a47b989d6aec3e46d555c98aed1553cd1c1f8b04191 else 0x95d2721567a6153b4cc613c0a75f3c969169b2c8779b0e96409b046c22918c119c43424e2cf2c93e5b30a06cf2aa221e463b60d0e50a894024fc5153efdfe18668f2b7200a986040d6038286c539b53053978b5639bcd6523d9022408cddd5e9d4f693ea51093621af98594e48b59ca3))) else (if page < 20 then (if page < 18 then 0x4f54f3a77b0e6c2a84cd34be9a6275bda9475c211175b1d562479d7274066f63d5e2ba62fc67f9bd4f5d5ef97b45efe349597a5cf61d9ef0093424c760de5093990d026c151f54720c87a3048a092d5fc84f0f3598ce14b59807b87ae097e8c256039f766fa06247257e9dbf99610490 else (if page < 19 then 0x22e83af26c91d397e0c00202480a638560c6b0d87e63218c798025658d717a46f388f7609e4a703e5712139941c6c5c7160dcd2715481e11548921703965ef2f5de847e660c702ec7fd036657c82e9e9b6388a2e2068f807da8e9896459343e09e10593d45a76118e982456f10182249 else 0x11a8f331e70f521fc82ae5855d16360cf411de498159a4c1b03ce61d114c9854c655f952048103e545324234f09425cb722600db120490d30d7170514cc27b14f0ec107b652527b87590a80ed50eb606c2f110f9a02280780112470fb81d6491028c3608c43a0b81ec2dd65f958607fc)) else (if page < 21 then 0x1becd66015554616e45bc74ccf2812a426e01c96161580f882f69f174f5ddb82400522146c29b3c8c0f8013451f4fdc6cf2e3c4691c20bab2e104541e40724153cb872e18d87205c37e2f455e01534c8111747223c5c7564760f0430695483eecf9d50011eb2178f111bc4c273c4883a else (if page < 22 then 0x2e85aa760a0e9d16e81ab43f084493f4cd22e828238359f2b5c554eb48c546e21a07f81f6244e22da3374d1cf3c1c1c14b09cc6f906823515478cc86ab9b531e61e351d5dcbd1545aad00a9b2a6cfcf899fe541761cdf12309179a7ea2076754e2065ea8c13a9d29595bfc07f03194bd else 0x873e3f31e3a3694758bfc2ff4b882eb9d402efcbbe00d94d160340da3c31f3b3de953669d0d6c35ba1e88efd5412da42794ff086b2f6223b67a4dada25e94ca1c0cc964fc66e23565df0f0539956056971aa48d109f25dc83bcece567c4a429adb5d05f8e1953f950c542e3db56ca3dc))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0x39f0bf12e04f7c7ac8d778d2cb59367875899a666820d5ba5634c7233f9c6f01dcd02d6fb4b749cd55ba374155d1f55698635566b0ed660450809af3df47337eb57b2804825c1b313f4976d4069a1649b92724471e5cb9397fc6e28dc8ebb774c6303ae050243a02e19298592123e5d7 else 0x791667778865c98d763a456cc8f38e0e07575825cb756649878e2981783a4cc5faa95192ae27ba54d981918a3a78d540317569dbea4026099b5a6d59659e4077928e071b28ed726a957a386507a3b9efba44e6cf94028fda55a57057508ad1d68cd031986dd0ecaa803c3cf6c3df9ea2) else (if page < 26 then 0x5819d46945408347f5e808f65d4a5d3a46864da06a707854775163e893ee3635b7156b8d9165c5e01a79059d5449175de9a37cf017b100ad1b086aa16b0c6994a252a902933c1fec6f3099a28f3f3a7fb1bbe1db3f81df98e6de27780e985879284a8291e2423ba74f7e5dd12740e69a else (if page < 27 then 0x6ab15239e4df9b4ff4eea57f98b04c54d69913ccd70c2814d1bd084820f802f0d753101e2e192a98913a36f06321fad0c5a984a831c7cdc566c87ed1fb803301a91f7370c6035f9520f0d8e2a588aa00711247497c4d4a00a1216179e9e9d8719d4b74fe46c14d93f2023010548891dd else 0x780850752ae04428065b83c2c96797f65fe65309f40c2da7c317a86c02f1f4702810a99ed0e734a922a09a24755947d92b9f4a7c569926e8790e825a0c47e38d8a0a17575812758e59c77b8f0710443d551397a25ea26db54b4fa35d99f765485ebd78a151b699660d7866180545cf65))) else (if page < 31 then (if page < 29 then 0x23724842f351499b7c6c620a050c39edbf19cdcedc36244aa0b38f2779d593e90481441f9457b16d5e0b76c8c7a576de3625042eb71a683a1d2c6f236954ec26947005389b3a5cd90691b0c12801412352aade8d8be1e94206dbdc2e78fda9ccdbf03e40b7d06397641254ce17089ac9 else (if page < 30 then 0x6f68bdf600580055bdbb15e965c076c592e9bc673622564383c58b7b604d7726835771305148b52604686998a7584d1569939460a52e65f198195cd57326fe5c4de1c3ae614684517b1774459374f1cdf5bcdb614aac45c333d2ba3a515b59da16c8429e1c0924248f334644956f5148 else 0x11c183460d98317ae5ed348f123d47489ef82799737afdee458dd7ff9d1980f7370f265fd0aba55b52a81d88cbb1f493728726655292a67d54a5ade0b6d59576b202b80b60565b616ab5b4a4915635b586d659745dace1a72884864d053440fdc6cd1b2214f5fe592f69c61628059b4a)) else (if page < 32 then 0x5225aab4a987b6203daa4a0aa15d60a57ac3ce4b5205c5a97117cd628c60c721fd448c75b42a52f31cb877ed2137a097fd3cecf878cbe4336525de3481010c482072f0afc71c1cf26c71cc1d6e5284bec2dfc25d5a59d0c23842597649c7e0821d4c21144922a26889235d882807c8d4 else (if page < 33 then 0x92d26c412140ce1452285593624013ed7543c42094956575363907cb0c7d5252289bc27925cba8fde50ea58e3efa34994b76b80fa761dbe554465d17c71e205c95e2e52597a64880f911f06352618112944a86d748e82b6762da6d676809141b40c43c7121b98661eb5e6e61a6050f29 else 0x2e98f813cc4f8b5a6a7d93ef1b1976026c615285381c287af266db4b3a3e20889293527a612073a6e38940208691bfd8c6589430701b66da1b4d3fe01c04745ffa4f89162144917a4391a5548836c236815a5e087950dd111b96fc2e763815458f7f638c57ea1547285265bc78b61524)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x7f157513f861d984361da4816169591e10c6c180438eb80775fb0ff880f1009748d0d874d5be339365f42cca112999818d168615a53297ab52f94c94b007bf014850b6f488c522aa38d642475313446e81c25f1b93387b47ea575676edf9465e1dca77253d02d45455750c2b99b30abf else (if page < 36 then 0x441d4d5779dea7a5a34f84ca35065fe19154e950a5c99eb175e5d087a56388948d7e958ed8e815415ed7a1d92901d930e3211db758cca3e7c604195f25d2b28fcc8584810a142308d93dccf75546551a5475e007ecd5bc894d0f20b1173f9ebdb4c0321dbd5f6df681f68cd986c0fe3 else 0x2f94b667d98ed923e67393b90eda89703660de903f3c78e91016899849288f8559cb610158fe85ee16388829be48715cf86bda6bb8d3a3615f2d1f4495618948859808d95eef38f94d64829d0d4c91dce5455d7f78b66028d3635e6bb23747d09af547c530f7a6a2cc7415dc57555514)) else (if page < 38 then 0x35d1f0736d9f8a565d5980f517fb4400fa547bd4a688011ea5095ead766815f3d205195278eac88364679cb4f8a735e2289cc949a51b142d57c8f4c6095823544d81a4569824757d8112c50b7e66b9da39e916d66081821464dd4e2dda14e0a2153b4509e01455de3793a40e703a0c2b else (if page < 39 then 0x896850e8728e823b2547247c00785ff0b1384e60e706bdd6657e8c038478ca90194bd31514db447c9e1f019031c3b99e2f2ed550e7281c77524410e4cacbcb41fd21457413e59d8225273898f63b5d5cf534da68738565169e8b6551458db84ce10e8ea23c57848e993b30ecf5251e39 else 0x86477b085d93549e527388be21d083163a4212287880628681526e69ce1da589a227d815627c899e5739cf18c558b93e35e2da8b6a1a90164b451a9abe67a6a9997e6aea2027906756730e7346bd01737d14bea995853404657bb5ef438014dd80275896537908fba1424d253a217ba))) else (if page < 43 then (if page < 41 then 0x1bb48db56c08ec225defa999e3bd22c96f88e3d6fb57658ba8e4a15b936c40f9355a2d955409022a24d45a54e6e5249806683a3d254b1e1a12e089a45057095c2089b54ae6bc570da0f22a63a05d9e39101646ea4f6d34e8e415e14ca150844dd3da208c31945b10497da55d257a0192 else (if page < 42 then 0x5c3164803a86d863bd90239fde9f365176819eddd8556d774937d72256c5cef3e9a3e96a4d47e84ea3c0644a19c93f28289b2949d8679931864e3948699e3378f5e228eee3ba2299e1d029661293a19286bde3a156d23a293be3ee8f564ee228673160c24d762e26ae6a663939754b53 else 0x5f4507c1a4156604516f28661e3c5a7d80b5a6d68f8e69dda23ad7c053759331641e53164489697cd6564e248b521f99af78c177366e65d066c19a523619225fdd7f664425576361143543de04643a4e166e170a228e6ec1a508f2019d9ba66de53da032a656a599845fd5930549d70b)) else (if page < 44 then 0x901cc46065dbc1180beb6058be94c21a6c78587d42a5c2d266c54603eba48c91d072b8bde50c1e2079415388671fa80c777a0dc89779e1575f809992f107b62f16e878c9e171e4900d9e8549023695b857063959e8a7a35a515659cfd6b67819a104fa085c5b448f057d28351405469 else (if page < 45 then 0x221180866d08043b41982106ddfd22c58e0639a6d420356fe0c518e5933e5d28d524d0755e45977485ea8ae04838ae473201f84ae925da982d5c7a51e9c7a662c88b421f18df0b4547a989887b9181deb772cf9e1a0cfa7220c4b178c57a066d9dcc51e4f973ed856f035c4a53e7dacb else 0x2a8322147e212208811629d5c7ac04a6222887631c006e01bc805869dfb197c88f1578a0cb64e0786))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xa95ce7463a5dd453d54f8972aa5763a87c520852071ecc7ef4c587ea46f014d21851cc03011d31af402e12212dd03dd3cca95dcfa21c80431cc025e277806d1ea00e41c24d6c1d38b54950d90c291c6785f688a103b4b5c97408605ee00d2969aa571d0d0570b900001ce4001052146b else 0x3d906fd74e80553d551ad09bc785856807f2a196bda95c7a0a95d4212069d9d975a5dd01f8eae50e161a5eeaa575b396691e20eb621a80f95cd48f7a95ea57a95ea57a95ea5705c9426509d61c50a98f05b1c87176857783a84e6f022c58a35cc09413d49ef1522a571e42a57a95d777) else (if page < 3 then 0x35dc29c358cf4a6ae974f766d61fa95e195578aa17a95d6ed3bc85083a3e25a2e9aa57030418d1e1ca1ca95d42ca95c6884c313b4516519d524cda120e12187765114a95c0e15e0dd9e1e287b13b34a373a4cee935e4dc64800f65356db137414f791e32a573c04bde09e88db3c4d6d6 else (if page < 4 then 0xa95e225991638b60488b6224a36d9a414d762787af54e50ee79f88e233063b35e19cc59195cf675c5a2386294fe87e66ca64f5d007336a5763d215053d9395a95e44829594fb1afcd5453cd47da95df0655ae72868adee95f91da88eca2cb9ce9f054c4d3a65d0410c36cd8910fe1621 else 0x9ae5f6f758ea5775cda318059fef72f61bd86bd4f43b1593b53c06755f957ef7da625b876ea57a95ea5764f2a5796e879e19da41686ba1da5601591a95dceb9a51dc0741d53a74556f676e9538902153c937854276a560022965b90b165e8834e0a99975d868699e7a866d425a95dd0c))) else (if page < 8 then (if page < 6 then 0x14546841172a57306099e11b94e12ecaa57119a1221f91ba58ccea577771dfe560e45e77ce0569eb270e77f5df2910959a949aa5749aa5ad6508dbf8f2dda092c6a579c1577d51f14e088784a78a15daa226e42792be3da68ce54b7699e4b12c1aa86bc85f656d92e98616251878e6c3 else (if page < 7 then 0x4a02a571ffc05887907fd5da520263d61a9881226b16f8a6517005c7178145767367fa8d8a361672d9cc92914fda480f447d59ace62c6a57a95ea5763c57ec909aa57a95c50f7279c35861d23fa95d8c143b57dba95ea578471e7490a27a5a95e798a02ea577952a576ea552e53bc612 else 0x38263038e3e5a591b4769a95e46ca95c8509b2280197b2a57a95c1ee2deea5757925ff8a8977285bc95f86ccb8346ccda4a95ea57585a3c45876a572f8509e2d2d26c8816a5756bc71f472228ca95e28626f22289911194477ea57a95d47b05e9d83972cbf00f5003428f005c19e6a57)) else (if page < 9 then 0x6339b7ba95dba38eb64fa0d9282685467875c11f609024dcb7c2908218a25cfa262a5787819085609da74b58f6986aa59b7742a574bb5d6e3e8ddcb43ecfee5f60ec1052e5c17cadd393ece31c235c85ea95ea5746954d47bae0b179ba84168b9eda3981eeca47d0ba554dcaf880ea57 else (if page < 10 then 0x85c621479561cca95ea57a95ea57a95d776a95c8b5a95e1e1738c6c05dc48c617fd2dea95c17fa95c06ea95d4e449b8c7613eaa57a95d802a95ea5731dea57a95ea57a95ea57a95ea57a95e7fd610a7fca95ea57a95ea57121a8a57191f2c83626d183d539c4c60aab22414fc382aa57 else 0x9a6cda69a09f085f464aba95e1f663357c9891e2532d7513388728d45f4a0178351c98447aa57013e4be2d814f24fc57f25fc235da95db98036de09147234d75a2a579abaa575f1120ca95ea57543aa57a95c23b537d61b7924b0461e57dda95ea57a95e49f1a393bd56f4ead7dae1ac)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0xae5f590eba02d50f4bb7a95d4303b2d736867d0bb56155977f1941e97665a255f25c2747c23a228944a4148b992e192057de0a5536682df3ba03f1a95ea578a95428a95e37ea95ea57a95ca01a95ea5712841d8482ea573a89f739aa25f919ea45b8b0a4dc770d4eea95c671763a781 else (if page < 13 then 0x1fc0c0479895f62ea0b791d586e63ab0d9d5c048c84ef13e2189a53fa95e0381d4aa579335c1fa1a1b5a96f8275a95cbd909764175b566584d7a5606692a575690eb53c6a3c79c31a7461c9e5b8dac5760a2589f504d1db93d656202d86f9306ceb4128aa57585c7559c8aa5746847ad else 0x5d0967828aa3c65a89ed98a8e52956121101cedb665c86a57882d4f1752aa5797ad12c97b6650359ce6e697242da95e345a95ea57a95e71127ba7f79972a5731ad8fb4856a578486a5793be43a9199fc965b5e4204357b22f4035e17e25cea95d4eb97807e27a1a88e2a6c7d64444f66)) else (if page < 15 then 0xa95d4f936048963b2987504597379c4e5d43d2580428ac5598d6c6ca588d42f513139d141d6f10fddf759321eea8da5e589c502ba63808a484a60cf3324b6c5430fa57569d178715cc1795a31e20186c61b3aa57a95ea57489521a7510cbb909270f5f317ca5f36a57a95d1fe4e58523 else (if page < 16 then 0x4152a573014a392de096fa95c803424aa570d748a05bc852c01d427d5711e9914d16fc8c74b492d0c8639e0e3645e5e290598a2324f998de1b49d5ea95cd7692fea578e8da50a95c20e0e0638d519d663a95d8a08dc90403b0974993323bba95e250a95e4a7581d5b1513e35488e269e else 0x2e753d94f293f52d662077b58e5e73dd0a76976325527ea577f5156f489a7cca95d51450fd446768ea57771543c5ff5e073d08804045093124c0511a95df2d20582ae57815bb525476f7acaa5725c1638302c0f155ba5f01f81cc0a95ea5799b94811e509784b6880714a94a24806a57))) else (if page < 20 then (if page < 18 then 0x3a1d46e29e5193236930a562cc63123da4b5f2020a736c73a5812a573aa972275954e676206f51bf0f295e30f928d11d03a95e02e8cc0dac095025374ee3b51bcea57a2c8e6689b4cd077ea709094a1f19aed4518b1450b4714d693e91e3c20ec72a53091bd1d08f872fb873d1bf8ba9 else (if page < 19 then 0x9ca87714ea1afe6bfe7083a300c56aa6a5711b23505f2dd062e59d7f620d4c6502c5027ca54714552a5728ecbbe3c6611ba95d60673eea5786c4b7c037e5a158224b964f9aaa5c904198cae18984154ea2d0a32383d1d7e5434e8a86014902a78cc0397d4208c9c8405502a5705f17f5 else 0x2fa80361b10c581e3cc1c1f3c7f81b51d8756054c01d4c54a31ccc0d1cbcf021d3dcd046711be30313c246d93071b9d30920cd44d859d96f91a54505f887985ac55875f597435f158cb9f798aa2055a3e857a36069298a253e9aab06d59e8086421b88c6a57690a35f778238c83821e8)) else (if page < 21 then 0x782d4754210efb5746a57a95cb9f3c1cef958e854b01c0573529cf435fd827ca95cbc73be85188d1aa576256317227c5ad2e106f8363885a54694042e6ddc82dc44542dd4b74202c37f75a48172c1473f6e9e5864c0026720dc9321e09e056bb4b9002dc3d626515c914b86f40eccb76 else (if page < 22 then 0x71ee16654f852d729c6d9404a3947ac43d547d2a57621d78d51ca0fa83ec3671e0c9873a0deb036811bf7858b8f262c05201641ae0689cf38d1d1ce1526a5728b2a5744017b60205c8f774dd824c15c8a5f858ec5f7cb6f120dfe170cd43b7a9645f0c8190774f9b854752a577501def else 0x48e40657af052f2e9d41657791b221b95e1042578b97944117775a3014c07ba5cc90734b865c95c7c6f152b0f7f72c50b32f4c70f7ff9aa01d6472c4ce1c711c48c012e06a5715e0050482506677b1da414fc28536552e252dc4a52fad7331c5c3b60c5e4a08c6c56a775d58f94358ed))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0xa95ea57a95ea57a95ea57a95c6e101d053d0c69d7a74d54365e6946115180674f353ce11d1d363bc141a8cb98eb7626a57481986c0a94801775410a46ad46663258ee98a811341154a9843c85b15861cf5ea1935117946d1cd046a1b9430c0c2dddb2daea5731b16f003c15bf5f0d8bd else 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57) else (if page < 26 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else (if page < 27 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57))) else (if page < 31 then (if page < 29 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else (if page < 30 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57)) else (if page < 32 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else (if page < 33 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else (if page < 36 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57)) else (if page < 38 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else (if page < 39 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57))) else (if page < 43 then (if page < 41 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else (if page < 42 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57)) else (if page < 44 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else (if page < 45 then 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57 else 0xa95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57a95ea57))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x8203f01d807e080fc0760379d847e740ba03d00f807803b01900aa740ba03d00f807803b019006a6e11f9b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016e20410188047880c4052011e204101880a6080c4052011e203101680478810406202d820310168047880c405a029c405a029008f101880bc023c4082031017c101880bc023c406202f014e202f0148047880c405e02dc405e02d008c101880bc05b880bc05a0298203f01880be5a111948447380a404e007dc05e029013e101080640238404201d008e1010807403308074032011c202100f80470808403e0198403e019008e1010807c03b0807c03a0118403e01d00cc7c23b1f08cfc036017007db01d807c037d807c03600bec03e01d00dc64223b807c032017f806402e0079e02f008803e7807c02200f9e011007801e7804401e00b9a02d00880366807402200db402200d005c20190088026480a4022009920190088026900c80440139008802400b48064012007,0xbd00ba20b740b5e0afa0a960a800a1c09b80954092608f808ca089c086e0840081207e407b70789075b072d06ff06d206a406770649061c05ee05d805c2059405670539050b04dd04b004820454042703f903cc039f038903730347031902ec02bf02a9027c0250022201f401c60198016a013c010f00e200b400860059002d0000) else (0x1c40c2051026f1028813c023840a204f008d10278124023c40a204f024d10278134023c40a204f026e1028813c09b4f0a0d3c2234e06701780a004f025011801d4e06701b80bc050027812801d9e06f027803f3c0be04f007e7814409e00fcf037814409f9e05f028813f3c0a204f025ed026811401b7409a045006ed02e813408b7409a04b022eb027813409749088e9024811401364092045004e902c812408b64092047022e7027812408f8a0650228017140aa045002e2815409a045c5032812408b8a05502481168213ba084de8212da084a68211fa0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070020a0030010004101e00e0060020c102080e40638204101e80c70408203f018e0810407e039c102080fc07bfc07e02f00fff01f80dc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff80fc076037fc07603700ffe03b01b80bff810407e01f8203f017807ff810407e0378203f01b807ff810407e03b,0xbe10bb30b850b570b290afb0acd0a9f0a710a5b0a4509e1097d094e091f08f008c1089208630835080707d907ab077d07670739070b06dd06af06810652062305f405c505960580056a0554053e0528051204fc0498043403d0036c033d030e02df02b002810253022501f701ca019c016e0140011300e600b8008a005c002e0000)) else (if page < 3 then (0x8103f81c40c30207f03c8186040fe079038c081fc0fa0618103f81f40e30207f03e81e6fe161bf853efe141bf847e040fe07b03bdf42c37d0a0df4223fc0f605b01dff03d81ac077f40f605b01dff03e81ec077790b0de42837909bff03b815c06ffc0ee06701bf903b819c06ffc0f207701bff03c81dc0affc0f2077033ff037819c09ffc0de06b027f1037813c05ffc0e206f027f103781ac05fc40de06b027fd036813405bb40d604d016f10348194053e40d2067024d8429f610a0d842776109bd8423f61088ff02f813c03f7c0ae04f00fff02f815c09ffc0c205f00fe102f813c03ffc0c205f027fd02e815403b840ba04d00efd030817409b840ba05500efd03081740ab840ba05b026c081e40c2059f20590248067c81840b2019f206102c8127c81640aa019f205902b8067081640ae019e206102881270814409a011,0xa0809d909aa097b094c091d08ee08d808c208ac089608670851083b082507f707c9079b076d07570741072b06fd06cf06a106730645061705e905bb058d055f0531050304d504a70479044b0435041f040903f303dd03c70399036b033d030f02e102b302850257022901fb01cd019f01700142011400e600b8008a005c002e0000) else (if page < 4 then (0x1e20b105782b6c415e0ad048e082c415e0adb105782b4153de0bf05782afac15e0ab045f582ec15e0abbb05782ac117d60af05682aebc15a0ab045dd82bc15a0abbf05b82bc14f6e0af053821f9c15e0a9053d782a414e087b705782a414f010708304143c20c1050826784142099048e08284132091e1060828413b820a104e82478414209d04ce0828413a099a104e8264123c20c1050827f8414209f048e0828413e091e1050827c133820a104f82668413e099048f0828413e09dc1050827c13b4209f04e82677c17e09f04bee828413a08da104f8274137b60bb04e826eec13a09b045ed827c13a09be106c8284133ae0b704f825f5c13e097043eb827c132097cf057827c11f9e0af047821ebc13e08f043e7827c12208fcf048823c10f3e091047821f3415a09d046e6827411a08bad04e8234117920a904c822724132091044d48264112087810388184083020790308106040f2071020c081e40e20618103e81c40c30207d03c8106040fa079030c081f40f2071,0xbc10b920b630b340b050ad60aa70a780a490a1a09eb09bc098d095e092f090008d108a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1e20d10668327841a20cd064f8834419e091f1070834419fe20d10678327841a20cf064e8833c19a091f1068833c19bc20d10678337b81bc0d0067832818c08edf067823c09fbe0d1067813f4419a0c5046ee834419a0c5eb067832c117b20c90628227441920c5044ec83441920c5e7067831c10fae0cf063821f5c19e0c9063f2831410a045e506a831408baa0cd0628117941920c5022ea832418a04580030417c0bc05c02c01410106082840830106082fc083820bf05081070417e0b9020e082fc17a041ff05f82bc13ffe0bf05b82befc16e0af04fff82fc17609fff05f82ec15f7e0bb057827ffc17e0bb05bdf82ec16e09fbf05d82dc15ffe0c105f82bf0417e0af04fe082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7be05c02dc1640a604b00dae416e0a701bc041e20c1058f88304162091f105882a4123e20c105882a7041620a9048f882c415a091f106082c415be20b105682a6c415a0a9048e082c415a0a9f105882bc123e20c105882bfc41620af054e082c415e0a9,0xc390c0a0bdb0bac0b7d0b4e0b1f0af00ac10a920a3c0a0d09de09af09800951092208f308c4089508660837080807d907aa077b074c06f506c5069506660637060805d905aa057b054c051d04ee04bf049004610432040303d403a503760347031802c2029302630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x5680b6ac05752029a7013d280967c03f3a01d9b00dcc80665c02f220118f007c680362c0171200985002c041e20e1060c041f20f1060c041f20f1070c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fa0f9078c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc041fe0f705fff83ec1d60bbff077833c15fe20ef06782bffc1e20ef067fe83c41da0adf107683ac15bfa0f107683afc41d20c9054fc83c41d20a9f907883a4193e20e907382a7c41d20e7064fc83c41d20e7ff06f833c13fbe0d7067827ffc1be0d7067f0837c19e09fff070837c19ffa0e106e8277841ba0cd04efc83841b2099e106c8354133c20d906b8267c41c20d1048f88344192091e10688324123e20d10668247841a20cd048f883841a20cd,0xa330a1e0a0909f409df09ca09b509a0098b09760961094c09370922090d08f808e308b308830853082307f307c3079307630733070306d306a306730643061305e305b305830553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x9c0120078a00d002e802400b1804fb51d5fa01cb7f01e00e003e01c00c1fc0cc06401f8098048ce066030009c04c0207f033017407e02600ebe01980ba03c0130075980c805d013009003ae005d02d80c003a01b7f038015807e03000b3f01980ac03e0130059c00c8056018009002cfe07002a00fc0600147002a00e60600147e02e815007c01d00a3f816c0a803f00d8051900ac0540120058028e00560180058023e00540180050023fc07002780f806000f7c038013c078030007b3019009e026012003d980c804e013009001ce004f02700c001e00e70027813006000f006380158060016004f80150060014004ff81f009003f01e0021980c80480130090010cc04c02400980180086002400800130084e024003801300867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bf881c7bc0dfda06deb035f481a7940cbbe05fdd02eed816f640b3ae057d502ae881473409b7e03fbd01edc80e6c40635e02f,0xb580b380b170af90ae60ace0ab60a6d0a2409db09920949090008b7086e082507dc07930757070e06c5067c0640060405bb0572052904e00497044e041203d6038d034402fb02bf0283023a0224020e01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1dc0ce027de067013ef033811f4819c04fdc0d2067ca045012f503281176819408ba40ca045da069032eb011e7011fb02d806ee816c037ec0ba05bba05b025f702b805ec815c02fdc0b2057aa04500af502a8116e815408b640aa045aa013ae055fa03d00efd01e80b7d0168077e810407b0407a02dfa03d01dfa03b00efa03b016c101e80efc80e4033e4072029e4052019f204101cc101c8066080e4053e4072037e406e019e406e0298203901bf500aca015ea03df402be8097a80e7d01ce6015f4067d80dc0674809400b680a404b9808eb011f4032015cc027b009dc0272c01a00b9c02e007,0x73d071c06fb06da06b90698067706560635061405f305df05cb05aa0589056805470526050504e404c304a204810460044c0438041703f603d603b50394037303530333031202f102d002b0028f026e024d022c020c01ec01cb01b701a40190017d016a015601430130011d00fd00dd00bd00aa0097007800650053004100200000))) else (if page < 9 then (0x1ea0e5062f6839418bd20e5062f583979c1cbf60db065eb831c12fb20d7063ea831412bea0d5062ee835418bb20d5062eb8357901a80cc0640314109fa0bd04ede82b413bfa0c105ee082f413b820bd056de82ec13b7a0bb056e082f4177f20b904cfc82e4153720a904cfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416fea0a5a504adc8256f4173660a5bb05b82ceb414a085e50548296b41520a5d504e82567412a0859d04c8256ac11e08b9b046822f1c12e087a704b821e5c11e087c7044821e3c112087c505282171412a085c50468217141120858b043c582161c10be40ea055fa07903afb039fb03580afd81bc0d7b40d602b,0x80507e307c1079f078a077507530731070f06ed06cb06a9068706720629060705e505c305a1057f055d053b051904f704d504b30491046f044d042b040903e703c503b0039b03860371035c033a031802f602d402b20290026e024c022a020801e601c401a20180015e013c011a00f800e300ce00b9009800770063004200210000) else (if page < 10 then (0xe406a0330190044012005001800927011004801400600247c0e803c01c00c8048014a081d007803801900900298d8bf20b601b5fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00305a82bf82700396a0afe09800c72c38b83980cdcb0e060e403271637683900c9ac0d0e0cc02675639683a80d5d00e2e0ea0355540450210014004d1065d0640123b483f81f007e03c76b07c01e38a0ce02071419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807cd60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57fed20fe07e01f80f955010c0840030012000c105682a4140040bf02000fe07d037017807c03b8003841820be05e02c0133dc0bb05802bc14c08eee05f02c015e0a60477141ca0cde283941930007883b01d00d0057d0018008002080f80600208f013c07c02000f806802dc50668327d01820bb05b82901296004001840bc05c0280082020f106081f80f8078c105d8104077c50268127b41d60abfb07683afa41ce0a7f7074839f9418a0a5,0xc400bd10b870b300ad90aa70a750a430a1109df09ad097b0949091708e508b30881084f081007de079f077a07570734071106ee06d806c206ac06960671064c0634061c060405ec05d405bc05a4058c0574055c051d04de0494043003d9039003470324030102b70260020901e6019d014600fc00cd00aa00880066004400220000) else (0x10107f03f01f00e006070030014209e04c0243801800a104f02701317c04001f40f406c02e7d03781b80db065026a000fd07d03d01b80bcde05f027c1340960477702c015e0aa053023bb817c0b005782a814d0007883b81d80d00584001e20ee07403401610007c83d01d00d805c4001fe0f6077037817d0007f83e81dc0de05f6f028013e09a04b023b1814c096047022010fd00b805802a414c0a4e006883381980c80487e03b41d40e406602b3b01780b00568290119b00c104e8264111c50648216aa007c02200f0026b106a81840be04fbf02000fe076030816c07c03be80703fe079030814006e01f00cf8839416e0af054f883ac1760b005682938a0b701bdb024006c01080030417c0b004e8266aa00bc03e00f00271417603bc002080f807803801800bc054026010003bf41ea0cc06403141090007883b81ca0c505875638183900f206a03480a6000f107703b01a00a9e2819409bc402080ffa01bb40d4066032702358f883901a80d10678314109e20ed05b82bc153dc0be05802bc15408eaa800a00300138804f02080c00400110060023c41d80e8068033c15e0ada003000e204101f00f0070020aa8085005001bc41d80e807083401820b0ed610106081f00f17c04001f40e806c02e00f3ab1c0c0d40660326ec357f5638183900fe06f032013e000c105f02f01700910207883b01ce0d006782c0153b00b804f8274132096a0030010007f02080f006e020a0030010004101e00dc04001fea06d033019608afe07c03dc1cc0d6,0x1179112f10e6109d1053100a0fc00f770f2e0ee50e9b0e510e070dbd0d730d2a0ce10c980c4f0c060bbd0b810b5e0b1f0ae00a7c0a640a0f09d3098a0967093808ee08af088c080207b9076f071606cc06a906860647062f05d9059d0554052204be0468040403d2037c033d02e602a7028f023601df0189014000dc0078003c0000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x14003e81c408203e01480838a0c105b82c815e0a604b4600b0037010007c032008c105f02ec15209904881030417c0bb0548280122040880124060020008803801900078839419e0c50587f83c41c20d50678317e41e20ee07603041530007883b81d00d0056f883b81d80e807082c3301900b605400d8051aa0c505e028013a09ae106682f013a0990466082f815209d0488102800bb040010407602093019806c02e013801bb01760af05682a7c419a0ad0548277e01ee0e606b02db880cf027e0014008203e01e00e006002000880300110007903b01d00c205e02c0140070020c004001840bc05c028010407c0300106001b008203b01c00bc05a0240104780fe04f01f008003e01a008d8010006102f013c09202000cde010007903a015c070017b001f40c204f026810403f20020008403c01c00c004240060020008403c01c00c4800c0040010807003001090018008002100f00600214803401600a00490230022c008003081780b005001058010006102e01600a00209401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900117804001e40e806802c00e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a20050018008002200e0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b005240060020008403c01c0084400a00300100044018008dc06282f013a09a042e282f01600ad0550217c419a0c105682a8119c20c105f02b4152040e105c02741320960447f030017e0ba05b027a000e106f03701a00a08003841bc0dc06c034230058010006402c008dc05e028013a0940465e028013a09a04a0232020fe07c03c01c00c0,0x14b1145a140313ac1356130012a9125f121611cd1183113a10f110a8105f10160fcc0f820f460f0a0ece0eab0e210da40d270cb70c530bef0b980b410aea0a930a3c09e5098e093708e00889083207db0784072d06d6067f062805d1057a052304cc0475041e03c70370032702de0295024c020301ba0170012600dc0093004a0000) else (if page < 13 then (0x7c83c415e0a90520222aa04400a004f02280c00400110067c83c41dc0ec074038419fe20e505d82bc15b9701e20ee05f02b411c03a017554088013c09a04501800a404001100274037681fc0de064027eaf07001800b405602a44009e04901800800320110075d828013a094046022fc41d60dc067833411910027811406002d010004400bda8d5e023e046af009f0235781ce2005002780c0052020008801fb51c0e800c003f810407803801800823c05e02780f804001f00b0046fc08003f81cc09e03e94019c09203701800a40232803401240600290130046740ba03f81740b603e01e00ec065da80e406a03301900b405602a7883a019e0cd05782b6c008003081780ae04901000475881680ac054d6207f030817c0a90006102f01700a0030010004401c00cbe02000fa074026811407800de046af03f817c0a804f8f016c09e03e01d808003e00ee046af030817c0a804f88013c0600200088030011c08d5e07903081680b31e030816c07c03b010007c01d7e04001fc0e605e01f6c02dc13e09d04cfe83e41d00e106c02e357071410bab838a065d620d702d01534483300997e015802cbf00a80146ae067013b2e030008197017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c01470235781680ac054e046af06b81680a9fc0fd07d03e01e80e006e03001791c01e008003a01a00c80338a13a03d00f807803b01b806af008003c81d80aa04501c4001820be0580280081c20bc04e826812808ce2833410bdc0de068033c194097043f10182041,0x11ef11a6113310dd10a1103b0fbb0f6f0f230ebf0e760e2d0dc90da40d7f0d5a0cf60cde0c7a0c160bcc0b750b1e0aad0a4709fe099a0968092908ac084807fc0798074c06f506a9064505fb05bf05760551052c04fa04d504b0048b04660441041c03f703d203ad036e032f02f002b1024101ea0186012f00e5009c007900230000) else (0x16106702000fe06702f014009e03e0074001e40e806803081780b005001c00838817e09b02000fe07a033810402d1e02b813c07c02000f806401dc80b4056011006402a00a0037101c0080038818006002f00fc4009e04901800a40400110076082f81700af04e82440811e02f00ec04001f00b003a5803b01800b4048011005ff02b813c09002080fc021f80ba048010407a010a001f40e204101f00e00400119601b008a03c01800b400b00070830417c0b80580276000f907b03a01700b00548223701980bc056028013a09404802135881840be054027c600c205501c0080032008e203e4123c403a01840aa03c012007c033c403f816c07802a010007c033c403f81940c205501e009003e01dd620f003871028208003f81c406002f00bf101fe0fd07c8380139ac40d40660326002a013c09802000a004201daa802900c8028013d5cd63ac4047ac4027ac438811e030815004001f00d005b8807f03e8082aa009c01a00a004d7e04800432e83c41c20d102701231a07101f80f005480b8059c408083e41d20c105882a4129ac41c0060aa80290088028013abc1c007f02f815009fc408882000fe06102d808003fdc0bb05802bc15a09f0475540a7044010806e02f013c09a0450180080022004aa81c401e007c03a019008802758197438a04c0246ae0e281300915500279701d80a901d00b80596004001840aa05002680800332c036013407803001680900232801c00c0052023004554088013c09a0300100064023c20cf05d82bc13e09dec070833c19a0ca04e82323005801c0080032013b002000fe06102b8140040019e7c6ed8c00e00400190098023e41e20e106782bc1537c03f81f40d806102680eeaa012402200a004d54027804401e004,0x14051387130a1299123511d3116f110b10b5105e10070fb10f680f040ead0e560df20d820d430cec0cc90c650c010b900b6b0b070abd0a8b0a2809e909d109b909a1092e08fe08bf089a084e07f50791076c072d06e1067d06270580051a04db04a90491044503e1037d033302cd0284022e01e401800168011e00d5007e003f0000))) else (if page < 15 then (0x1ac0cba1c506aeb102f815009e01fd6216004001840a804f024811404001d8003841820be0578244081fe0f905f02e016e0b204b00db3810006e030817809e04902280c004001100755402780bc01e004e807303041700b605702b41532c03600f006002d0148032000f907b032418a0b805802a6c008003081540a00450107f02e815c09e02080ffe41ca0c505c02d81600ae054f6a35781fc0e206f0327703ac1820be05782b411dd58e060e607201980c98007d03081780a004d02080f8070020c003e81840bc05002681040700300106001fc0e206702f014008203e0180082dc10007f035810407603701800bedc0bc04101b80c005e02000f803b0008203e01e00a404c02400c80460008203b01c00bc05a02401000322004f02480c005202000f80462208003e818409a0300168046aa044009e04901800b4040011aa8110028013c05a02901000478807f038819c060029012005a2004f0248104052020008803aaa044009e045018008002200f88013c09203000f80640239e0c905b82bc12c088043cd816c04101d80dc04c0169400dc060029012006400f2c036013407802d0148046c008003081540a001d00cdf80fe07d037017808203be284d80ec04101d80dc02d1e030813c07c01f00b00463c05e02080dc03e0190075f00fa07a038818409b760b0056829013a08bb5055507002700c001cff07883b01d00e1067e082f815a09904881033417609f04e82679f83f81f807e03e5d204e0240038010ba409e048007802174813009000c0042aa827813001e00c5d204f026003c018aaa0e004c018003174813c09c00f0072e9027013001c00c70836c17609d04cf8832415a0a904cfc838413a0990447e83e81e20e1066f03011e002000fe076037017808203e01e00e0061e40e206c030814008203e01e00a4041550220084028013c08a030010004401180080037010407c030017809804000e,0x15dd15ab156c14ec14951432139b135c12f912a2123e11e7119e113b10ef1099104d0fd00f530ed60e660df60d860d160cb20c4e0be80b820b1e0aba0a5409fd09a7095008f908a2084b07f4079d074606ef06a5065c061005c7057e0542050304c404850446040703c80389034a030b02cf02930257021b0203017900fd007d0000) else (if page < 16 then (0x8003e41e80f106482e01331803c818404001900b00231a02d815c07f01fe5c05d02d810007f03c81b80bc03e00b4001820bc0580264122040bf00ac05401040636009602000c205e026811407803001680a4041c20dc05e0274134099dd81c502d015a3c05e01f008003e013a003000f206102080f8078020a001fc0e204101f00f0070020008c001840bc04901c006402801180030415209d0488103811abc0be054027807e3c06102780f804001f00d003a000f907a032418a0b805002641290007f83e41d00d805c02d813c099044021a000f907403241700a004c82477c17409e04d822a000f107703b01920c505847807c02000f804c01dab838a05102780475707141ab40060010407c03c01b80c0041c40800304141ac0cba1c506603238a0d505e02b014009d04a0240109e20ee07583a01a00ad054f283241600a9048c001e20e506803141618d01820bf01b00bb5707140ab0006082f01520a0048810358197438a065d6065d0e2814409e011d5c1c5072eb032e871400b97c38a085ff06b82f81700b7059026406dac0cba1c5042eb12e803fc1be0d400f6b10b002000f206102a013c092020bc02000fa0790340160071e20ec074034019e0b0057e8833418a0bc05802b4149e20ee072834018a0b0d106483141700b005482930010007f03b01b80bc04101f00f0070020e0617e0be05e01c807f03e81e40e406402f015008203e011004afc17804001fc0f2074033817807c038eac7030be039010007f03e81d00e406603201340792c028813408a03c01800b40530006082f815a0a90206b032e87140c2051027c700b802000e8068019ac0cba1c502ac001f20e806b82f81700b701b7c835c1700a004f82641297e814a08501600a2e208003c81a00b004101f00c0041ac038a085032eb83241700b70500264129ab838a005,0x150814b1145a141b139b13441305126d122411f211a8114410d3107010260fda0f760f050e7a0e160dda0d830d390cfa0cd50c710c410c020b910b3b0aff0ab50a760a5109fa09c8097c095709250900089d086b081f07ac075506ff06a90660060a058004b20434038d032902df02930249021701b3015d011e00ad007b00250000) else (0x7203141580a8052c001fc0f907a03a01cc0b805b5f02e016e0b205802a414808701b7c83c41aa0c506082e0153c401f807e740ba01f00f007602300d6001b008203b01780b40520208003fc1f40ee06f02de800c003e81c40820380180083f81f00f7074835be41e20ee07603a01820afed60fe07e03000dc05e02080f806e030008f1017e0afd6065d0e28397581974aa81c5088013c06002000880222006102480c00320110075fa05602a0082031008e002fc0c2055020f6b31b03fc1e20cf05b01040720109d02e807c03c01d80c801a00bcb80bf04f80e805d8008003081540a004502080f8060020e202fc13fac41f006102d01640a9c407f82ffc81840bc058028010407c03c01800832f87141980c8f107703b01d00e406a033c18a0b00425f810007f03d01b809e04100fe3406f033c17c09f04b00b8039d58e0606f032013c05f80080027810407c03c01c008003e013c0027810407c03c01c00c004001f009e0010407c03c01c00c005e023010003b2e87142c00e004001780aa020d604f026012e089e283541820ac05002741214003c818408203e01e00c0041ac42020c103f01c2e8037018208c00e00631a02d813c04101fd5507f02700fc01caaa0ac04f00b003d740120010aaa0fe04f01f803d5541f80ac03e00b2aa838013c06000f5d004c0062e8027803d74013801cfe07e03e4180011ba05a70115d22d4808ae9169c13c02200f7141f80cc064027008203dd6065d0b8033019008003c81c40dc030e106a830413ff20e106082f81780b00507883841820bb054827f601700a905002641280918003e41e80f106c02e01537004001c40dc06502800c3d01820b805902b4152094d62073,0x1373133712d31263120d11ea1193113010e6108210460ff00f630f400f0e0e8e0e370deb0daf0d3c0cd80c990c1c0bf90bad0b8a0b0e0adc0a5f09fb0995094908cc084f07d2076c073006d90675063605ea05ab056c052d050804c9048a044b0426040103dc03a0037b0356031702c00240021101bb0172011c00c5006e00180000)))) else (if page < 20 then (if page < 18 then (0x31a15f826c12e09402d815c0a804201b809e04501f00e006e030017fe03e41e00c102080c0041f20c905d82e01600ad05482741095541f809e03e007ae8030414201c00c5d0060828403c01caaa0e00560180059ac0aaa0fe06701f809d5e09f0478213b81bc0dc068033c19a0be05d827c13a04ecf04f823c109a00cd058028013209104767824411e084ee05f02bc15a0a90470212bf15540259e0af04782122810c084cbe1c507e83e41e20cf05850018008003f81040760380107f83e41e20e8064828013c09904a6b10a081f40f206c0340150083740ac048010407a010cbe1c508003f41e20ee06782c32f871410007903a01a00c205e0278124070020d6217e06a02000fe07d03701900a804f01f6b10bf03901a807f03c81900a804f02080fb5885f81c80d404001fc0f206402a013c07dfa0e104e82681337804001e40ca05802280e2000fc07883b81ce0d106282c01580a980030415a0990488103241700b605802b815a0a904c821b0010005002080f80600200088038011800800280104078038018008002200e0047141fc0fd07c83c41dc0e8070835019e0900427c83c41d20d40660314109dc0e1068033c1940c6057827efd17441580a8012f02357871023a08003e81e40e406d03501840b805a02b009404402000a7802b815809002080c7c015c0a80480104063e20eb05e02c015a0a40466282f01740a004f0274128085880140092041014808002200ec003f814008203c01c00c00400110070022fc08003f81e80f204f01f00df7816e0a004f826811d8008003f81d80dc05e02080f8060020e506282f01600ad0557703041600af055027c11d7804001e40ec06502280e3581974aa81c5088013c0600290100047141700b0054829810b3c09203e01b808003e01a00c80538a0f605c02dc1640a604b4001fc0f207403701a00bc03e01bc001fa0e506e0314179fa0f107703a01a00b0e2813400b550388178096046010007903080c005a02000c8047041700ad0548298111c0c0e406a03301932418a0b805802b41520a688014009a030016808002200e,0x17e6170b16b51645160615c71588154914fd14ce1444141513bf1390133a131512e612c4126b12071197113110e810820fe80f5b0ece0e410e050dae0d300ce60c760bf90b6f0ad70a810a1e09df08f708ae0865080f07ac074806be065a06110594054b04f5049e041e03d50366030f029f0255020c01e9014200f900ba00640000) else (if page < 19 then (0x16003c81840bc04902080462005002080a40320110067100fe07903281040400149601f40e203c01680a8053c507b02ec1700b705782a65007102480c005a02900cd540e200c005e02d01480478816105700bc05a029008fe83341820ad04e81f0083740b604f010407e037d5e0fe030817c0a804fff070830415e0910205f00fa07903601700837c03e81e40d805b020fb039c19e0c905782a7f41d60b005782b4149fa0db04f8274133f80ac04e010407babc1c00730304041f20f1008e5f02080fe000e106f03601a009deac7032aa05f823c0e404202000fe06402b813c07c02000f8013ab1c0c2fc08003f81f40c805e02780f80771e02f00dc04001f00d003b8803f017eb032e87140e2061028f902f013c09203e01b807c0320119d02e807c03b01900b403400b9d02e80fe07d01f00ec06402abf00ac0480104063e20cf05f02c015e0a60426340570240082031bc04a010007903380dc060029ba055403400ec06e03001680a404c0220100074032004e203c415a0a9e202000f206802c0104040019bb05782b4148091042f882e01520a60520222ec1600af056829011955038803c00f807403201100255409604a007603801680a404c011aa807f03e81e40e406e03201780a802f01680a404401f00900139018a0c105882bc14baa0c505e028013a08cd606282e016c0a004f026410b74c1f80f006002e010007f020f563819abc1c80e005b02000fe06402b815009e03e01c00dc0640169701b80ce04f01f00c005e029008eb10e20204082020cbe1c507e83e41e20e10678230111ac425c06e032013c07c03001780b405201fe283e41ce0be05c02dc1640a6cbe1c504801072f871412004101077033c17c0b00578298109ac438a17c0bc03c41c20d4068028010007f03e81e40d006402a00f0071ac418008003f81b80c805e02a01040780370187141fc0fd07d03e41e20ee070835019e09004265f0e28240102041d006783141600a00488233b818a0be05d82c015e0ad01d5d004c00dc0440170050013a01760b805682a4148091,0x1789173216db1684162d15d6157f152614cf1479143013e4139b1351130712be1275123911fd11cb119b1176112c105e0fd10f7a0f570f0b0e9c0e380dd40d950d3f0d000c9c0be80bb80b540b0b0ac20a790a1309a008d20889084007dd0777069c062b05ec057904ec04880456041703c102d9023f01a70168011200af00560000) else (0x6001600a004902080f8060019008803b000fe07103581780a004101f00c00416e09e02f010407803701780a803e011c003f81e40dc05e02080f006e020aa811104280ec06e02d0148090023f40e204f02480c005e0290130023e00fa07903081780b805702800df601a00cd050027c1320910440212000fa07a03081780a003b00f8077c81c40dc06102f01400920300106801c00c005a02a014809803a011aa81c402b80b404001f00e80640290007d03c81c40ce0570278134071c50a082d80f205702080ec06e019aa81c40a080f006002f010007c0090007f83f41f20ee06f035c18a0a9d005001800a404801f00c804401d840b805702800e004001f00c8052000fe07d03c81d80d603b01780b6000fe07d03d01e40b004f01f00dff81d80e206e036018409e03e0184001c40d004d01e00c005a029008eb10b002000fa06102f0140092020ca03c01d80dc06002f01680a401d4104001f40f204902280c0052024fa079038813408a04101f00a40410007f03e81d00e203b01780b4049fc0c205b01f00ec05402000e8066600b004f02080dc03e01a00c8052000fa07a036013406002d0120076aa05040d003b01c00dc05a029008fd03c819407003001680a8052026dc05001f00c005e02d0100044017fc0fa07903b01780b004101f00eeb80d003b01b80c005e02d014803be81e40e204901c00800320160045701fc0f207101f00dc05e0290075f810007f03c81b80c203700fc780bc04f02080dc03e011003fe83841ae0d4068033c1920a09e04d01f00ec03e01d00c805a3c07f02780ec04001f00e80470010006802080b4052020004444180080030816009204100fee02f014808003e0190088033880fd06d82f814009f04e822ea010007902480c005202000ccd816c07f03c80f80760370134001fe0fd07703901bc0d405f4001fe0f907703901bc0d405f66830417409e04e826412208ab803c00e206e03081240820298003e81e80aa03c0100074019600a002000f806402200c003f102f0079038816008203e014d040d005801800a404001900471427406b01d80dc03e01dbc02000f207603a01840330007e83e41de0e406483078811e010007c03a011003c700c204d016808003a019f107582f81760b705782a6f007f03c81d00c205501bcb00fa04d01800b4048011,0x1a7319f6197918fc188c181917aa173a16ca165a15eb157c15091499142813b5134412d5126611f61186111710a710340fc50f540ee50e750e060d960d260cb30c440bd50b660af60a870a1709b3094f08ec088a082607c3075f06fe069a063705d3056f050b04a8044403e1037f031b02b70260020901b2015b010400ae00570000))) else (if page < 21 then (0x23805c02680ec04001d00c8046e804001820af054827c03955029006802c014009e04900880280097809b02d810007903a015c07c03801b80caaa827012001c0090042d415541200120087f83b81d40e7068033c1940bf05d02b013e09a0460213ab1c0cd6065d0e281e40e204f024810407c03c018008381839010007f03901c40c805e028013c07c02f008803aaa02000fa07903881b80a004f02681140520110045701c80dc06803200f806e02f01680a402400e0027403811abc2fc08003f81ec0ee07103201780a8037ed46af04001fc0e206e03201780a003b01800bc01d97c2c00c504001fc0fa06102a014009e04501065f0b0031410007f03081500a004f0228080033b40cc05f02e81600ac050027c138091047021f001760b704001fc0dc05e02080ec06e030017f141ec0f407203041760b805b82bc1580940425f810007f03e81b80c805e02a00dc04401f0096ae0e282d815c06e02600f806002f014809001dc08d5e11104001b80c2054027813408a020007702357871010007f03c81840b005601000640118007903401840bc05002481040700300106b12aa047810805402780f806e02000f8012aa017807c03800f806402801100700280098d015806e02680ec06002f016809804800ed621c40bf04b816e08003f81c40c8030017e781840b805802780c005202000c8050023ac0cba1c503e81e40c205e02800f003a019c0048016009e04902080f8060019008803b881780a004f01f00dc05202000f80640236c08002080f807803701900c004c01f00cd5409604a00d003b01800b405202400e8067881a00a004f01c00dc05201f00c804401d4104001840a004f026811406002000f8046aa0440108050027811406002d0100064023d58e0612e038819007c03b01b80c005e00ee046af2aa071023811803080f005201d00ceec2aa0710238118030815807802900e806758955038808003f81c40c806102a007c03b55025c12803280f807603701800bc052011dc04f01f00f007603001780b404001d005e002000f205702080f8078037010006758197438a07f03e81e40bc04101d80df8a07d03701ac07803b01b80c005e00ee282000fe07d037017807803b01b806aa00d005802800c005202000c804401d0007903401840bc05001480800320118003e81c40c205e027813406002f0105e027813407c03b018008003e01d008eb032e87140dc03e01d80dc05e02d014c001840bc04d022810407c02d01480835707140fe07d03c813c07c03b01b8066f013605b02000fa07903380f806e032e0465d0e2858010007d03081780a0020d6216004001e40e206102f014009a020e282000f2074038819c07603801b80bf57071428208003e81e407003001680a6e012e03e81c40ce04f01f00c005e0118003881b80a004d02080f807002d0104f024811406002d014808003a019008e002000c205e027812408203e01e006700100071037013c09a04101c00b40410007d038813c07c03b01800bc05a011,0x222221be216520e5205a200e1fcf1f1e1e6a1db61d0f1c6b1bc41b1d1a8319e9195218bb1823178b16f1165715bd153314a61419138c12ff127511e8115e10d5104b0fbe0f350eaa0e1d0d900d030c760be90b5c0ad30a5609d6095808da085d07e0076306e7066705ea056a04ec046c03ec036e02ee027001f3017700fa007d0000) else (if page < 22 then (0xe202000fe06102b814004001f00cf8839c1c80de068033c1940c90276b00e283781a80d006682f81600a0027012007f3a03e81e80b603e01d80a803f554180090020004802155023805b02280f004001d00c8050022006b603f81f40f207403600ec06e0269601b00d604d01d80c005a0118003fc1fa0ee072038418209fba4100070830417c0b8058028403c01cb001f40c204f024808003e019c6e1c50607283141780b00568232e016e0b00548290122087bf02000fe07d03b013c07c03beac7030b802000fe07903881b00a0030d621c40b882000fa07903880c00530007d03a01c40d006102680f0061d58e0617004001f40f207102680c005e0118003881b80a004d01e00c005a024008c001f40e8071030816009a03c0100047880cc060828013e09dc685540e204001e20c105880f8023c4070030414209e04e0262fe07f03701ac09e04d01d80b78814002080c00411802a80e006e029010007c0320118e00ec04001f00e804400b1801c00dc04001f00c805001155010006102a81400780370100074032011aa81c40940460070030014808003200a0036b032e83681a80cc050027c13a099bf00a804801040637401fe0d4067830413a08400f00735807141ca0ce02765d0e283940ab2e037010407c02f013007c023c80cf05f02dc1600af0424700b804d01d808003e01d008f6b0e203c40f8078bf04b81760b704001fc0dc03e01d80dc06002f00765d0e2839419c04eb405602a00cc02400a0030013b502700fa06102e81580a9ac42f00e106c835013208003f81a00a9abc2c00fe04001840b005002781140410007f83b81c80de06a033c18e0bec6c0fe07802d815c07002080fc05ff80f0070030010207f02073831818a0a904b024411c08a043e002d815004001c8067f01800ac04e010007bd00b00548298111ce0e406782c015e0ad054822fb81c80c105802bc15209f04702133413e09d048e5e05d02b008203da002000c204101f00f0060019ed4741357f16358197438a0e4be02000fa07902f816c07803baa811e02f00ec06e02000f803800955023c05e02780ec06e02000f80440097003c81c40dc06c028013c09a030,0x18bc184b17db174116dd169116041594153014cc144c13e813c3137a132412c0124011cd115d10d010530fd60f8c0f190ec20e5e0e210db00d590cf50c680bdb0b680b290ab60a770a4509e1098b092708e80843080407a2074906c9064905d80565050f049f0456040d03d1036e02fe02cf0290022c020701c8016400f100710000) else (0xe20274132091da06c83241338d0aa81c408882b00e203c017808003e011e203341920a004e82678806e03400c005e02d014de025007903881840700300148098033ac42f012807c03800e203801800a404c019e046af2aa071025e06101e00a403a019eac6b10e205e01f007d03c81c40c803801800bc03e019ff07083781a80bb04f824411c084ba05540e204a023811804e026007803801800ac05202000cf1018008003c81600820270100066bf071023c03e010007c03200e00300135899742e00cc06402000f2071037019009e030cbc63605d02b813c04101fd5409701c80dc06402780f806e03001780b4024004cbc6362fc82e816c08003d010406002a0107402c0152097043f141ca0c005802b815a0a904881f40f207102000831b174415c0a803880c77819e0ca064824411c087027702357955038808003c81840b805001e00bc04001f00ec001e40c205c02a814007602000f8077a01600ad0548264123ca0c905c02c015a0a904ce5e0e283c01980c806002b8158031e046af0e201f40f205601f00a803e01d00cf902c015c07c03701900980320140047101e00c005601e00e0031017f8030015807001880bc023c405802a414808003c816008202000ce8033c19a0b005482801237004001e40e206e03601840937401800be05b82700c202100ec001fe0fd07c83901c20cf064f142000ff07e83e41ca0e18003f41f40f9072838418b7401a80cf05f028010801e00e6082b4152041cbc0ba05b0240066010f00700338190070028813c023e20ee073834019a0b005682a6000f2061028013407802000e806402800cfe078038015c08103f010405dc507802d812005102780dbe016c09802080e78a0f007002400e005102780438019c0cc038814409c011ba011805e028013409804600e004001900b00238a0e505e02e01600ad054dc02dc1600ad054824411b9781740ae04f010407e01fff06c035c17c0b805b82641100368003881b009e03e01800bc04c0110075d004f026006e017e0465d0e281680ad97438a170078038019c06802080bc00b8d815c09e048010406201ec6c0b60570240082036018e3605702400e2041018dfa05602400e2041018c001fa0f907b03ac19a0b804cfb02f81700b705802a414c0a104c80da000f907b0354170099,0x1a3c1a0c19dd1950190618af183117a4172416701600153f14ce144e13b4135b12b4122711eb114610fa10970fe30f660f1d0ec70e540dc70d4b0ce70c910c130bbd0b590af30a8f0a3809e1097b094c0900089d083a07b0074d06f606ba065606000566050f04b9046003f00373033402f50275021c01c30177012b00c7004a0000)))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then (0x7f03c81c40c205801f00dc06202000ff102c208003c81600aa02000ceb10e205e010007903401840a802000e806758871018008003e81c409a0410105d82c015e0ad04e8217ab1ac438817e0bc02000fe079038808003e01de203fc1f80f007202c015a0a904f0270133ac438817902d0160070031014808003a01a00ceb10e202000fe07903881840b00500100076000fa074036013407602000f8074023c407e83041600af056f101d80c105802bc15b8d038807101880b0023c0c38811f04001fc0f207102f75638185f010007d03d01e40e2066020d540b081600a004901800bc05a02000c80470013809804801840800218e00f005a02000e80680320119600f006002d01180740232803c81c4070030014808fb5871010207e03881878807f030816c05402000e8067fc1d60e406b833c17c0bb05bf141ae0be05c02dc1640a601b6af07001f40ba05602a00772f17e418a0af055829c08a03a01b76b0a003040e204e02080f807803801000471b174415e0a702080e79f83f81dc0e4068033416008103f01c0083d58d621c40be05e027408003c81d00e005802a00e2aa071025c12808800c005e0290100044019c407882bc153c406002000fe07102f010405fac4ba009e04c02000c205e02d014006e02000f805358871028207d0388134082020b002000fa0710308154040019008f503841a00cd06482dc15a0a904471007bfe0fd05f02ec15a0a004f82741151801c00dc03e01900a00440117807c03801b80a403e01a00c8050023ac438817904001fc0e205001800bf880af05682a6fc08003f81e80f207101f00dc05fc408003f41f20f706082f015bc408003f41f20e806082778810007e83e41ee0c104ef102020fd06082b414009f04ee801f00dc06002f01500a404801f008f9038818407a037014808003e019e2030415e0a9f806e03001780a805202000f806802c011e203f41820bc05682741337e03f81e80f206101f00dc03fdac3880fd06002f015e0ad04e8264109c406002c015e04001600a00213605b01e40ae03b01c00dc03fac423c05402780ec06e02000f803af012804001e40ec07102080a404dda8afc110078030009e04001800b40400190088026000fc07b83841ba0d4068027757033813c011007c4009e04d01800b404001100771419e0c105d82bc15a0a9,0x1a8b1a0f19ab191e18ab186217c8173d16a316161599154f150514b9145313d3134612f0128c123511de1192112e10cb1067100e0f9b0f0e0ec20e350d8e0d010cd10c6d0bc60b600aef0a7f0a6909f90995091908a60876080507a1074a06f3068f061305a4057404ec0495043103b1034d02e902760205015e00fa00bb00570000) else (0x1fa0f907883501a00cf06282c0109c407882bc15b0007883b81a80d006282c0152084f105f02dc15e0aa054f1013e09d04cf101c209f04cc001f20f606f03681a80b805b82b815009901b7101f20e10600047880e104e82679019e0b005782b414c08bee07202f81760b00578238109de0e406082e016c0ae05682ac153dc0e406082f815e0a90470212000e106f03601ac0c104ef2033c17c0bb05802bc109c407e83e41e3c80cf05f02bc1540a604272033c17c0af055029813fd5cd0e17e06702000fe03ee203f41f20e1e106e835813bc405782b4123c407f83e41c3c20de06b033c1920c504e826408bc4070827c13b0007c83841a00cd05c0280133f20bb05b827c13a099d5e07203501980c80220050018009e20e405f02bc15208e0426e035019a09f04e826412e084ff070837c1a90007883b81c80d006682c0153fe0ef07202bfc41de0e4057f5639683d81dc0ea074039018c0a6e406f034019e0ca06302bc109a80cf05f028013e09d04270837c1a80cfe8210106081f80e4070f1077839019fd5c0e5fe0f10778393fc1be0d4067ff837c1a809fff077839019fc5073033415e0ab0437e83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea07303938810007f83e41e80ee0700292f008003e81e40de06701c00df880710188046e81550388098010007c03a011ba01c407f830413a01e00e7a03700f807803b01800bc05a02600d71028208003881940c2038018005002355022007103080c005202000f8044019da0e7fdac3880ff07e82b406202c01070235783000f2061027813408203e01e00832f87102f816007c82000d8061028013c082020e203e01e00b005682a4132085,0x135512e512b5124411fb11cb119b110310c6109610400fdd0f6d0f0a0eb30e5d0e2d0dd70d810d280cf80cc90c990c690bf90bc90b650b1c0aa90a5309f009c1095d092e08ff088c082907d307a407580729071106e206b306840655060b05dc05ad057e055c053a04d60472044203dc038303070289020901f1018b00fe00640000)) else (if page < 26 then (0x6b10b882000fe07903881b80c203e01bff83501820a004f826411c084ff07083701a80d006082835784b80e406e03200f806002f01680a404400e0024001f40f207102c013c07002d014e703141600ae0500278122085f9072838418a0c105c0267fc1a80c105f028013e09d0470213b583901c20de06082f815e07d03d80efc41c20de06a03241820a004ef0232e83841a80c1057828013e09d020f0837817c0bc05b828013e09d045e5d0e282140cb6c079037019c07c03801b80c806002f0076f035017c0a004f826411c084d6065d0e284001c20d40678304133c20df060827f8a0d406082ec16e0a004e82678a0d406082ec16e0a004e8264075fe0d405f02f01760b805b828013a09901d00db8a0ff07c83901a80c105b828013a099d6217806282000fe079035015408a038d6217c04001fc0fa07a03c81840ac03cf807703a41c80da068033c1980c8054023811a04ee2833019009c00e00175884d816c05a02c811407c03801b80ca000f907883841bc0cf04f8276000ff07203841bc0cf064031414009d0424001fe0fd07c83b81d60d706a033e800c002080f80600250107141f80f806a02f01700b2042d54027807c01e004d625d22aa8240021c5070035412005102780438a051020003f8a13a01f00f0076032015006bf41e20e106f035c1920a08003e41e20e106f0324141c406f035c19e0af04f826b5885c010007903881b80c805001800b65807102680f006002d01200478818409a03b01800a404001d00c80474014007003001680a404001d0088023880c10578247b5871019a0c1050027413208c0107102000ff07e833c19a0beaa807401e00ec070037012008003a01a00c8047c419a0b00578280132091ba00ce04f02640c2022010f703501a00cf05f028013e084e283f81fa0f9064830413e099e406782f81600af05682139019e0bb05802bc13e084e203fc1fa0f1fd07c8384140099048f101fe0f9060f0835818209d04a0232000f107703501a00c506082a4109fa0f907883901a80cf0628300160084008f141fe0f907203781a80c105bf503241700b70548298148088da06a033c14c09f04e826411c0880426d035019e09f04e826411c08604276b08003fc1fa0fa07c83b81bc0ad,0x1993191318b0185a17b3174316e0168a161a159a153714b714471415138b132812b51286122211b1111a109c101c0f9c0ef80eae0e2e0dca0d3f0cce0c770c130bd40b950b3e0b0e0aaa0a5409fd09a6092608c2084607ca079a072706d0063605e00587052404c0046a041403e4039b036b032202b1022701c3016000e300730000) else (if page < 27 then (0x197438a0d5067013afc0304120041018c001fe0fc07b03b81d40be05d7383041600af0548290111c403880c405fac40c205f02a007f5885f810007f03d01e40c205401f00df2f87141e20ef02057e07402e01520a404c80c405e02de2047410007f03080ac04001f00ef101fe0c1050027c13b7403880e100f00737615503880c101800bc05a02000c804401c00aba01c404f026006002d0148088040011002d540e204bc0600290100074032011ba01c40bc838413209001800b4023d00dda5540e204b825803001780b4023c08d5e17004001c40cc06402800c005e02d011002800c00488014006002f016808002200beac7030b802000e2066032014006002f016d7e0e205e40e205001800bc04001f008f101fa0c10500274132090d625d02aae360e2030416202e01600a2f808003e81e40e206101e00b403b7e83880c105880b0050010e045fa0e203040c002c0140084023ac42e008003f81e40e206a02800c004bda8d5e5d02aaf6a32e95fc38809d026012008001c00c7102f207903080c005202000c8046f807d03d01e40c203c00eeb032e871014009d04c8130091c407e03c012007c03800840237403880e10480084023da8aaa06a033019004400a0030012aa047807c03b010007c02c0110058013ab1c0caa81c40bc81c406002d014f5638185f010007d03881980c203b00edd20e2030415e09f0480070021c40bf02000fe07903881ac07d8d038812c05702b009a02f014cb007603001680a402200be203c4182091de06e83641a80cf05f028013e091e203741aa0c1050027413208ac204901c00c0032014008803ae807c03b01800bc05a02000e8068023820ba05b82c015e0ac047022810ff20d506082a4082030b601f00e006e03201800b405202600b00238a0e406082ec1600af056823b8a0c805e02e014009d04c824410bae0c505c0280132085d506282f01700a004e8264123bc0d405f028013e09d0470213c41c80d4062830414009d04882381090007083501a00cf064828013bac425c06e03200f806002f01680a401dd58e066b032e87142e008003c81c40dc04f01800bfab1c0caa808003f81b80ce06402f00f806e030017803800955016c08003881b80ce05001f00e006e03001780a404c004d5c1c50b802000e206e0358140082030014f103701ac07c03c01b80bc05a029,0x1ab11a721a3319cf19791949190a188a184b17d81767171d16de164415b7154414d114511390132c129f121f11c811a3114a10d91080100d0f8d0f5b0edb0e6a0e130dad0d490cfd0c8a0c0a0b970b170ab10a4d09e70990096008f0088c082a07ad073d06f4066a06060595054c04e90486040903a50325027e01bd00fc006f0000) else (0x3b81c80be05d82c015e09f0426b10bf047810007f03701640a804f02080f804001f0076b132e85c01980c804001e40e206e0278114061dc0eb06f03581a00cf06402381176c04f01f00ec070037013008003e01d00b4001f00f107703ac1c80c805802b4151ac410007d03c81840a804f02480a4041abc1e00e004081fc0a8013d6065d0e2833c1820be05782a757071419e0c105f02bc153c507e03e41e00cf06081063005502280e004001900b5540a082d80a004101d80dc06002000880380150007f83b81bc0d7068033c17c08e02765c05d02a010007a02080f807803201800800350007883b81ca0d0062d5408f016c07c03b01b807c0320110027083781820be04f826810f6a038a0cc064027813801c009004401e004cb80ba05702b00f406c02080f80780320124001fa0f907883841820bbba010007f83f41dc0e406a030403d97038a10007f83f41dc0d406082b815802b8003f41e20ee072032418a0c1048c001fa0f1077032418a0c1056dc0280134076030017808003e01d008c001fa0f107083781920c505076b07e03e01020418003f41f20f107482ee000fd07c83841b20bbee06f034019e0c9062823c1120840277142000fd07883901a80cf06482c2000fd07883901a80cf06483141600848003f41f20ef072033418a0c1e284001fa0f1070833819a0c1d6216007c02000c205e0268080023c506603201820bb05b828013a099db060828013a0940467702f81760b705802bc11c084cb80ba04f010407fc80cf065830417c0b005782381098e0b6054029fb81bc0c105802bc14009f0426b107f02000f207103201840a805002680c0052020bf45d105602a0100079038818409a03c0180032000f2061028013407802000e8064019c80c105d82dc15e08404001fc0dc05e02080f807803801b00c32e03901820b0057823808203dcb85f805782ac08203df907883b81a00c906082c38a04e018d8010007d03881840bc04d0106b104001fc0fa07903701900c205402080f8079a00c506082c013e0910446082b8120041018e282e016e0b005782a410b0007883901c20d406283041600af0568212fd02b015009002080c6000fe07703901c20cf062828013c08e042013a000fe07c835418a0b805b02a6000fd07883901a80cc06283041600af0548213a01920b005782ac15208fbf00ff072030415e08402080c744197438a10007e83c41dc0cd05e02c01000790308178070020,0x1bce1b6b1ab71a1d19ad192318a5182517cc1766170d16b6165f15c5154714ad146313e3138d13001273121c11a9111c10ab10470fcb0f670f280ede0e940e170da60d280cc40c600bed0b7c0b330ad00a910a2109f2098f08e8084e07d1070606a0065405fe05db057704dd0487044b03f5036a031e02860222018a013400ce0000)))) else (if page < 31 then (if page < 29 then (0xcba1c5070014409e0118003841820bb05b82c013b40040010407c03c01800800337e018204101600a3880c10585d00e204a023e05002780c005e029010007c024011e8017007002000e206c030013c060029008f02357871023c06102a008003e00ed621c40bc03f81e00e004001fc0f2071030814006002000ff403811abc38817c0bc02000fa079030c001fe0ee072037817c0bb05beaf07f017c0a804f00fff03e81840bc05002780ec05e02000ee5c2fc04b81740ae05601b807c02f008803aaa011402e00a004e3408003fc1c80de06a02f81740b0057820008203e01d80c00419c09e048023c10bc506a83041640b105602a0083c507d02f81780bb059026a20045018008002200e002d8010006102f016009e020008e5d0e285381c00ce03701800bc050027812401dab8ba41c506702b813c090042013c01f0007c83c41c80e106f035018a0a00424001e20ee07603901a80c505802441093a05d01fc0d603e01d80bc035c0c2fc08003f81c80dc06402f00f8076037e4067830416e0b005782138a14008f010407c03c01c008003e013ba00da064830413a0290088027b51bb42020c103e01e00e40708003f41f20e706c0306000c205e028013404001d00d00478812801800b405202000e8064023ac4388178078038010007f03c81c40a002000eeb10e202000fa07903881b80a0030e2046410007d03c818407002000e80538808003f81840ae02000e8064023c0c2e008003f81e40e407103501900a0030e046af0e205f02f008003e81e40c2054be02000fa079030816c077550047da8aaa09000846006e01f00c8044010005aa8110038818406002000f806402200a0027100e2031014f101c20ce060013808001e00c6d833417609d04a0217880ff07c83981920b804e826412df20c905c026412c085e801c409704a01c006001800bc052011e820fe07001f80c1ac438811e07083000f2041010007c03397038810007883401800ae05602a0041fe0e7072036c1a80cf05f02ec16fac438808103e01e40c36007e03e01980c804001840bc05002400832e833019008003e81e40c204f022808003a019d601c5066032000bac41f80f807803901820ae040014008a04101f00f3b583f01f0050026811408203e01e00c00400110077141aa0c104e012008202c01400732e87141980c8032eb103f817c0a804f,0x1adc1a901a3919d51996197318cc183f17cc170b168b162715db155f14d2149313c51389132512ce12771213117910f9107b0ffd0f990f0c0eb60e380dd20d6c0d220cb20c410ba70b340ab60a4509b8093808e108c90897084007b30783071f06d60665061c059c055d04dd045d03ed03a10316027c023d019600ef007e003f0000) else (if page < 30 then (0x1c507f03801980c803f018358858010007f03081500a004d01000672f18d438a0fe05d021408203fba05550e283f817408502080ff5807142020f1072830413e06102080fc06dabc38a0fe070033019009e02fdfa056027008203df807783a41c80c80544001fa0f107703901a80cd06282c0122084ff07c03b81c80d4062830417c0af04e82641080418003fc1e20ee07403341610007f83b81bc0d405f02ec16fac438807d03c81c40dc06101800478a0ff07e83801820be05d8278139ac410007903881900c205802a014009203001780835887102f008003e81e407802000e80672e04001fe0ee072037817c09e02080fef808003e81e40d605c02080f3381980c10270133ab1ac42f810007f83901bc0be04001f40f2071035811408203ceac6b10bc05c02000ff07e03c01c80de06a02f810007d03c81c40a004502080c0033d58d6214107e03c01c808003e81e40e205002281040610007c83d81b00d406603141820b804201040617e0aa812c088030409a04101d80c00320110074001e20e406a033c1920c5058023810804ed406082ec16e09e0208078038018e2830416e0a004f826411dc506082f81760b7057827c10a03a01b7883901c20cf06082bc13f8d838a09e02700b803c0108003c81d80e206e03081600920308003fc1f40f1072035019c0c105f02e016c0b005782a6000ff07c83c41dc0e4070035019c0c105c02c01538d8bf210007f83e41dc0e406a030417c036c6c5f908003fc1f20ee06f83501820be01b4001fa0f907883b81a00b0bf02000fe06b02f013c07c03b8003c41c80e106a03141820af05482138a13a03f816c07c03c01d80dc03f74038a0d406082ec13e09d04764830415a0a004e824411d9c03de406f835018a0c10500274132084ba00e406a03141820bc05b02b413a03e01c00dc06402f013008003e014007ea03141820bc056827413209104702139f84041e20c103f01f3b818a0c105d82bc15a03aed465d0e281fc0f6066032015b1b17441dc0c506082ec07402e0166b032e871422004f01800a4040019008803ae807141bc0c105e02ec13a01e00e63407603041760ad05200b80590007f03b013c07c030017809803fb20d705f02e016e0b204c80dbf41f20ea06c03141820b8ed61c506a030417c0bb04e01f80f803ac6c5d105b02b815008003f81e40e80710180093401900c506082b415009d04c0246000ff07e83841a80cc062830417809d8003f41c20de06a033018a0c105e0276e807141c20c105e02ec14001e00e7141bc0c105e02ec14009f04ee362fc87141ae0c105f02ec14c036bf45d10608104058028,0x1dd91d821d021c9c1c361ba91b431b041abb1a30198c193518d1185e17ed174616c6164615e215a614d813c91315127d11e3115810e8109110130fbd0f640ef40e420d9d0d100c830c2c0bc80b4a0ad90a730a1d0a08099808a3082607da0784071e06ab061e05ab054504d50472041c039c0302029202140196012300bf004c0000) else (0x2e8027013004f01f80dc06002d014808003a01100765c05d02d80fe03fe283f81740b604f021407f97838a0cc06402e816c09e03f80ffac18a0c105802b4152085e2835410b7803c81d80e807103080e00537804001f40f207603880e00530007d03d01c40b803c01680a8053f00cc06402000c205e02800e005a02000e806402df80e006a03301820bc050027412808ccba0cc06403140aa045c506082bc15a0aa042ff83581a80cf05f02ec16c09f047021bfc1ee0e405f02ec16e0af04700df0415e08502080fe000ff07703901bc0d405f02df2f02e816c09e02080ffb583fc1dc0e406f03501820be03f01f3ab1c0ccba1c5067033019007d03c81c40c806101c00c00418207f02080fee807141820b70470078031978bf21c506082f815e09f01d00db581978ba21c5060823807402e0165d00b0814009e04501e00c005a02000e8046e807141820bb04700e803c01caa816106702100dc05e028013c08a03001000472e174038a0d406082f813e09d01d00d805dc505d82dc13a099048c001f80f907883b81ce0cc05802b2fe07f03381780b0057027805a000fd07c83c41d20d405802b6000fd07c83c41720a802080c75881fc0de064027d380dc05e02781280920450070027901a80cf066832c17c0b704200dbc41dc0e406f034019e0be05782441099e0ca05d82bc13408c045fe83c41a00cf066827411808bdc055828013a094045f141f40be05e02ec16408b01d7141f40e503e018009804801d7141f40f607383041780bb05b8210075fa0e106a03401820bc04ec201fc0fa07b03c81dc06dc0838a08503501980c805a02b6b032e87140e406a03301680adac40fa06102e815808b4104001fc0fa074035817807c03cbf40c104f024008203100f75635781cf6014009a03c01800b4052020008803bab1c0c38814104001f40f207101800b7e81e80f207603881a0078038016f5638185f82580e405d82000fe07101f00f007603701800b404800c8c00dc05202000f80640280118e00f005a02000e804c023c408003fc1bc0d705f027c11dbc0d406782b814009f047021008203fff07703501820be057828013e084020eb00e2833810a04ee283b01820bb05802bc15a08ee283a816e0af053822b8a0e006603200c0055,0x19ce192718e81891181e17c817a5174116dd166d15c9154c150014b7143a13ca138e132a12de125e119d116e111510a2102f0fa20f3c0ea20e150dcb0d5a0cf60c920c2e0bef0b7e0b0e0a910a3b09d8098f092b08c7084907f3079d073706d10685061405bb0596051a049a042b035002ec0295023101b4013700f80094004a0000))) else (if page < 32 then (0x3b51abcbf017006082000e206e028012408a0410187141f20f0067833409df00e4067830410807802080e405c02c8003881b809204101f00e006002901000465007102480e006002d01480478a0f9078038419e0cc064013a000fd07c83941c20c5060f141820b705782a411d97438a0d4067833019007c02700fee883b818a0c1057810407b0007c83c01be0d406082e008203001076a3579748aaa09800c40011408203b01c00bc05a020002f1413e04eaa812c088013408a03001780b4040019008803b589748aaa09c00e6382d81300979d02e807c03c01d80dc05e02d00d5d0096030413409902080c005a02a0120047ab1c0caa812e08801b80c804501f00c005e02d010004401d8209d04c823c1097402300de06a02f814009f04c02381080380100022000c205e028012408203e01e00c0040019ed60df06a030417007c03c7703901820be05782a413e0849b04a016c06f03380f807003701800a73c18a0b0050024410b97838a0fe05d02b810a04101fc041f20c102080c0041abc2c00fe07c03c010007003081500a004d0228083981900c704bf5033019609bf1072833c18a0c105f81075019e0c704f8274136084aa813609704a016c06e02280f807003701800bc05355026c12e09402d80dc03e01c00dc06002f01480131a04d825c12805b02b815006e02280f807003001780a758850410006102a0124040019008ca00ca04501c00c0052008aa8110028011408203001780a4040019008df82aa0504182050026810406002900c8047e41e20e406803341820afb002000c205e0248080032011e283fc1bc0c105f02dc15c0a8050027c13208f0427f03e41aa0c506082e016c0410186b132e85801980c804001fc0c205e02a0140040019b0033019008003081780a80500100074033840a004d01e00c004001d00a00440117e815009802080e7901980c80628304140099048821c109c5072833c1820af04f821009e011bf45d12d402b015009c040014008a04101f00c004001200880238a0cf06082bc15009f04882138a0cf05f02c015e0a604702100fc0709b02d807c03801b80c8052019003ff835018209f04e8238109de0c104001c409a04101800b402300071037013406002d010004401d7401aa0cc064030412004100e00635707141980c8fe06603200fc0510278047f41c20c105f02e0132040e283e41d40e405f02e016e0b2057822bc01980c8038014409e011,0x1bae1b071abd1a4019b6195218ee1897184d17da1781170316b716471624158a154b151c14ab141e135d1321127a11f01197113410b6106d10070fbd0f160ee70eb80e620e0c0d650cbe0c0a0b970b400ab30a2609d0096c08c7085707b0072506a9066a05ed057c04ae044a03cc035b03050295022501b20180012a00d400560000) else (if page < 33 then (0x4001fa0f4076038413b0007883b01a00c506082bf4013c09203801800a4048020008803aaa044009e04d01800b40400110025d008f027813005702780f80440200074001fa0f1067831415a091eac70331a155018a0b605702b015009803f81b00cc04f02280f80780388003f41e20e106682ec140091e806b034383f41e20e105d81fc07c03c01d80e006e03201800bc05a029012008403a00e8003f41e20e605d82c015a09101df100d806502080bc05a020e204001fa0f107082bc14e0910467883a81c80b805b82c01520a48003f41e20e105d827412203be2024010207f020dd02aa071023c11c08c04401c209d01f00e0060020008d540e204a023003801800a40400190056340e20240082031c6c0ae0540240082031008ff03f41f20f107083241200780380182000fd07c83c41c80d40688314182084ed66b032e87142000fd07c83bc18207c03c4001fa0e106f034019e0cd04cf883841820bc05d82e015e0a0ed46b02aa87141cb0007c83941c20c504cf142000fd07c83c41c20cdd5c1c508003e41e20e106a03301820418003e41e20e4070835015e0910426af09701c80dc06402780f806002f01680a404401f0027083401980c905802801380990488213579740aaa0e00307141fa0f907883901a008102080c7c41dc0e706803301600ac054fc83b81600af05682a411c087ff07883b81c20d406803141600a90427563819abc2fc0e004001fc0fa06402a013c08203b8003fc1e20e406a033c18a0b00568212fc85001800ba05b0200082030e283301900ba04e010407babc2e00f80660320100071037014009e04101800a75785801f00e006782000e206f03301900a004f024808300100071027813408a04101f00c005e020008eb032e83f41a80cc050027c13a099fc07c030010207103081038809103c019c080027cb81c4048810004f55038817f010007c03a014008de010007f03c819406e029bf45d109402b01500380180098011a00cd06082bc1400990488213901a00cf06082f81600af042013b8a04e024f6a357955010007f03701900bc05401f00ec06002f0070013b51bb404755022206e02f010407c030017808003e0110024001fc0dc06702f010407c03c01b80c00417809402000f204902280f4070030014c001f20f106a033c18a0c1054e783301900c506082e0152099048fe83c01c00cd06081f00e006002080f6000f907883b81c80cd06082a6000ff07703901a80cf060827808203ff206102f014009204101f00f0060020,0x1c9f1c551bfe1b821b0f1a8f1a38195018ec17d0175f17081697163415d0159314df145f142013c7134a12cc123f11db1178113910ef109810180fa70ef30e760e370dc60d630d000c830bdc0b5e0af80aa109fa094608af083c07e6079c075d06f706a0062d05ca055a05370476045103b7032d02af024b01db015e00fa007c0000) else (0x1c40bc02000fe079030808003e019c681c40a00240082020e046af06002000fe06e03081780a004101f00c0041abc2c00fe04001840b805002781140418d816c0a802080e6000fd07c83a81cc0e006c832018a0c105e5801fa0f9062830417008003081780a0020e203e41980900308147880fd07c83c019e0c906002f016209f04c8240109f20f107203401920c1057e362fc84b81a80c105f02ec16e06e01f00d806002f0076b12aa071425c06e01f00c005e02d014803b811abcaa81c408f04600c202000f8064023740afc5540e204782300f906c832413c09000f8046000fa06102f014007802000e8068029ac438811f04001f40f2070030815788061010807fc419e0b0054828013a091f106482e01600a905202475887102f008003c81b40b004d02480b7880e005c02a414009d04c8217ab1c0c25007903881bc06e03001780a6000fa079030816009a049014807f880c1050027c1339703880c0010f4131a03901800bb05b82b812004001880bc0237f066032018007d03c810004001d00c8046fc07102501180540260120058020f6b0bc03f81f008003a016006f7e01500980480026bf155038805001c00c004001d00c805002200e0027e83c41c20d006682ec1611803c812407002000c80500238d03880f1057024006202fd6265e0e284b81fa0f906603201800a404a019009e04001f00c005e0110070012e807142200cc064030009e040018008003a01100765c0e283f81fa0f9057021408203fe284041f20f7070833c17e09fe283e41c20c004f82778a0e106f02f81780b704f827411df20f1070833c13e09de106e835c1a80d006783301920a004e70834419e0cc026012002197c38a17004001f40e206402000c2000e206e0278134078030016809003bc407c83641820a004e8267ab1c0c38808003f81f40e206102780c005e00ee283fc1dc0de068032818c0bf04f8212000ff07e83e41e20e406c035018a084e046b034387142000ff07e83e41c80d403081740a801da003c01800b404602000e804401d740aaa13a05d01e807c03c01df1018008003f81e40b0041010007c0330007c83901c20d4067831413a099c680f9077033c13a0900420104063f80f907803041020410104081fc083d00d5c5540e285381c00ce03701800bc050027803a000f906c035c1920c7062eae2aa071418004f02080f80780300100064023c507c83c01a20ce0608240082030e283c01a20cf04881c00c10007e83e41ce0e105682a41298d01fa0f90720240082031,0x1cad1c3c1bf01b491ac91a8a19ff1974192a1885182f177b16ee166115ba153d14ca149a144413ee136e130a128a121a11dd11ab1111108610130fad0f6e0ec70e710e0d0db40cb20c0b0b980b340aea0a790a3009b3095d08ea086d0816077c06fe068005cc055d04f7047904080395033f031d0276021f0185011400bd00590000))))) else (if page < 40 then (if page < 37 then (if page < 35 then (0x990488228113fa0f807883841760ad054028013209101dfe038415a09e04881f0052021e106482c015a0a004c8247401600ad050026412208ee204001fe0e106b82b4140099048e002f015a08c04001c40ce04101f00f007603701800bc053c407f83c41c20d0067831811d0007883401600ad03f81f40f207601f00f0076038f106782c015a0a004c824411dac4cbc5d106082fc15008003f81f40e206e03201780a8050eac7032aa02d80dc06401f00dc06002f014809802c00e0040012000e106f034019a0a004cf5638195500dc06402f00f806002f014807c03401600700131b17e41fc0c005d02b813c04001fdd004f02600c2021ff07203781b00d4068033c18c096047022f8a0ce010f2035019e0cc062828012208e04602281097809402000f207102c00e006002901372033c1920b705802bc13208e046821357955438a0e006603200c155419809e026007b9418a0b705802bc15355419809802600633c1980c506082e01600a904c824411dc507f83b81760b005782b72e87141980c8002f141980c8048013c03e00fff077039017c0b005782b415208eeac7030b803301900ac04001f40e206e032014009e030e283f01980c8056010407b7003c81c40dc06b02781340617e8ba21c409603b817c0b0057829809a030c681c407880b8059c407e03e41c00c005781f00c002d0100046aa04a007003701800a4048011005001376071023c05e02a00f804001f00774107c03800f0060d5e5d00e203c4102041008f10082031008f101fa0f005802b415209f04ceed0e203e01e00e505b8204083f00b704e01e008203e00e0047811974aa81c50a701b80a004f00f806c02e00ed6065d2aa071422004f0180080036017008d540e2047823011002800c004001f00c80473c1920b7057826411c087ff06782f815e0aa053027fb51abcaa81c409704a018007202080f806002f0148080023ca0c905c02dc1520a60447f833c17c0bb057829813e09601df203841bc0d006783301920c6050027413209604270835c14009f04c82238419e0c506002b814009f04e826c132084022eb032e87141c20cf050027c13a09904270833c18a0bb050027c13a0990426b00e283e01c20d7067828013e09d04c821005dab838a0e1067828013e09d0420063a01c5c1800b604001fc0bc04f02080f80760370186f02b414009f04e826813208e0424a00ca03801b80c005e0290047101e20c1057dd00e2030403c018,0x1be81bb91b2f1acc1a761a2019af18f1188d17e8178516c415f6159f14de146b142c13a2137f12f5127711fa11a11162111910da105d10060fc70f700f000e4c0df50d910d040cc50c3a0bba0b470b080aaf0a7f0a1b09b5095208b8082b079e074806f2063105db056b04c7047e03e7036702f7025d01ea014300d3006f003f0000) else (if page < 36 then (0x2aa04e817409f04e826c10803e01d80c805a004f907702c015e0ad054827411c084d6065d0e2833c0fe07d03c813c08203b01bc001fe0e407083781a80cf062828013a084e283f01f00a004f8274132085e283fc19e0af050027c13a099e283841bc0be050027c13a0990476d033c18a0bc05d828013e09d04cfe838419e0c506002b814009f04e826408bfe0fd07c83c019e0c5050027c13a0990487f837819e0af050027c108031c6c09d048022c0e2041018df810007f038816c09e04101dee03141780a004e82178a10007e83d01e20d505002741280900427e833c14009f04e826410c084e2836014009f04e826410bc20d706783141760a004f8267c41c20de06a8314141dacd121c40bf03c41c20d505002000f807901f7f83c41a80be05d82dc13e09701bf6b0e203c4120081020eb109703c00c803e01d80dc06002f0074001fe0f1070834017c0bb05b828013e09101d80dfc41d40b705802a4122085ed61c407c03c4102041eac70331b174425c0ae05601c80c804f01f00dc06001200700135787102820e004001b40cc064030010406002f016e5c0e284e81740b603d00f807801ae203701b00d506603201780a504a0213781b00d706703201700b705802b814e0a404b021806f97038a13605d02d80ec04100b6b832418c0a604f824411c087cbc6362e884b01740ae05602a001997438a17e07e03e01a80cc06402000fe06e032013c07db00a004f826412208a0426362e8871426c0ba05b02b815004100b65e31b17442740ba05b02b815803e01e006b3c18a0b8050027c13409904b023a5807b03580f006002d0126002000ee06702080f8078030014809358033019005102780475887142020fe078839418009002080f8041ac42fc16006a02000fe079032018409e04501f00838a0f107282bc15009e0480104063c506702a013e09002080c6fd15541e00a80480104063dc0e406082bc15a09f0427503a01c80b805b82c0152088f606082ec16e0a601b7883a01920a90530247b587102820fe07c02000dc03e01800bc04d8d03880f105882a012204d01480238185f01f808003c81c80d806603200ee020fe07d03e01e80f107003701800bbd621c409782000fa07903801840ab55038811e03f818404001f0088013880ff078834019e0c904f8258109ac438817e04001fc0f207003481900c205e01f7101fa0e4066832415a0a90520230111c40bc8104040011e2038018009e04e010004201ce106482e014009904a0247f41c20ad04f0244052021,0x1caa1c101ba01b131a881a2419c0194f18df185517cb1768170f16ab166215d71574151d14ba147113d71367131b129b11f611a0115410860fdf0f6c0eee0e3d0dd70d740d010c4d0bf70b770aea0a7a0a2309a6095a08cd082607b5075e070506af064c060305ba052d04ba043a03bc034902d6026501cb014d011000ac00560000) else (0xe046b032e87142c0080030814009e02000cc7009a03b010007c03a019d6065d0e2839019e0b0048823011197438a078030817c09c01fcba5d00e2827003e01b00c805c025c508003fc1dc0de05f02ec16f97438a0e002f813c03fabc1c005f02b015009e01fcf06282dc1600af05682a41232c08e00f006002d012008003a014005cb0078030016809003600bbf45d10e284b02500ac05400f0070030011ff03d01b80bc04101f00f007003001065d0e284d816c05a01f00e006e02300fd5408c00e005202000f806402800a0027102680f006002d014808003a01a00a6b10e283c018008102080a72e974038a01f00e806c03201700965c06783141600af0548210074036aa811801f80e005202000f8074036019cba5d00e2816803e01900b804801400482021d621c4078838417c0b70580280132091042820009e04d02480fbc41a00b705802a414009904880df4487101e20e106602dc1600af056028013a091cba1c5078834419e060e106803301920b80580280138099048f6b0e205e01e20e105b82801320910428202000f1070833c18a0a004e826409ffe0f907883901a80cf05b82bf58197438a0f1072033c16e0af056828013c09d04ceb032e87141c20cf05b82bc14009d04ceb132e87142fc0cc06402000fe07d037013c07dac42e008003881b80a004501800b4053c00c803881a80d206403000a7601900c505b82a014009904a0243ab1c0ccba1700660320100071037019009e04101800a78419e0c906282dc14009d04c811758197438a0e1067833016e0a004e826758197438a0e1067832014009d04c821b8a0d504f013009001ed6265d0e285c010a08003c81c40dc04f0186b10e2050416e08003c81c406002f014f882f816e0af055024410e084c6c5d109704b02500f1068032416e0ae056028012203e01e00ec06e030016c041f00f107203801a80d006783341900c005782a414009d04c8213581974bf41c5070835019e0c8057828013a0990480210082031fd07203781a80d006783301920af056028013a0990480212000ff07883901a80cf06282bc15a0848003c41dc0e4068033415e0a9f106482d815e0a9050027813a099d6065d0e2838415a0a905002741330007203841a80cf062828013a099042013f8419a0ad04e8267681a80c9050026410f00070834019e0c5050027413204fed66b032e87142820fc07c020007803001680a758197438a17004001e40e204f01800bc05b700b60500278132085dc06682b414009d04a7883b81c20d0067833418a0b005782a414009f04d826412c0860426b032e87141fc0fc077038419e0c805d028013e09a04c82139019e0cb05d02c015e0ac0548238109da8cba5fa0e283e01c20cf05f82d815e0ad050027c13a0980480210082031,0x1f941f071eb01e3d1de41d711d0d1cc11c681c051b871b301aa31a2719a7192718ab185217df176c16ec166c1658158a151a1480143413b7132a12b9125611af112f109510150fb20f420e8e0e1e0d9e0d1e0cd40c470bc70b640a6f099608c8080a078c072806b8064505ba057e053504c4042a039d0354030b0233017200f50000))) else (if page < 38 then (0x580100061027813404001f00ed782b4152099044021e5807102680c005a02900ee483141700b005482981320960447141ae0be05b82c815c0a804c821806d8d01a80af050027c11c08701b4001840bc05002680f004001d00c80332e035019e0ba050021008203fcb813605d02d813c098020809b2e974038a16007c038013c09804001840a004f0105f025808003e81d009a04501e00c005a029f907803541820410186a83141820ba050027813a091eac7032aa04b025007103780f007003001680a72e87141a80cf04881c40de04e017e282f01740a004f027410bc80d406783141600ad05002441091802280e004001900b001758197438a14104001c40dc06102f0140060020d625d008f027813005402780f80760200077c83c01c20d406803041400410186b10bf035010007f03c81900a803e017807f401920c1056828013a091ff07083501a00c9060828013bc506f835017c0bc05d82e016fac42c008003081600a004f0228083b587141fe0d406082f81760b703f01f38a0e106782f81760a004f8247fc1ce0e406a033c18e0be05d82dfe41ca0e006a032018a0c104c0104061ac4cba1c50b003801a808003f81e40dc06402f010407c03c0187141fc0f003801bc09e02fed60fe07c03000dc05e02080f006fac4ba011e08c0278130084027811407c03801b80831a87141fc0e505d010407fc507f03941740b602080fefc039019e0be0578238108041018df90e283f81c80ba05782ac14e04101fdf807202bc1560a701600a32e02e816c04101fff839017c0b705802bc11c084e283f81ca0ba04f010407f97817409e04c010407e018e046af0b002000c2054028013c04001d00cd550e28214098048ee072033c17c0af05482441090007f83901a80cf05f02eef81760b2057827411603acbc5f905d02b808203fcb80ba057010407fc5066032015c0a804f010407e028e283fc1c80d4068033c17c0bb05b82b413a08e0426102f015c0a004d01b808003a0198003fc1dc0e406f03501740b605802bc13e08ecb811f06783141800b0057820008203e00f8064011c507f833c15e0ad054827c11c031bf01c507f833c15e09f04700c4058028e406782dc1600af04f8212fc07141fe0ee05f02c015e08e01600a3fc1c80cf05b82c015e0848003fc1f20ee07203781a80af04fd5408f02100c204f01f00ec04001f00c8012aa047810c08402f013c07602000f8064009c08d5e06102d016408a019,0x1be71b831b3a1ae31a7319f5198f191218ac1846179f171416cb166815ce155b15051495143e13a4131712a7121a11c4116110fd108a100a0fa60f360eb90deb0d940d210c7a0c210bca0b570ad70a7e0a3f09dc0985092c089f086007fd07a60750070406c5065405af054004a804010390031002ba023a01e4017300e600590000) else (if page < 39 then (0x8003f41e20cf06282b0152091aa810007883b81a00c0040017808a04101f00e006002d014807c01dac0cba1c5078833c16e09d04c8247b51abccba5d00e283e01c009e04c02000a004f01f008003fac0d5e65d2e807141c00d4060027813008003e81e408203e00ff6b3581974bf45d10e285041f80f805602a010003c0185f025808003e81e409a04501e00c005a029e046af2aa04780bc05402780f804001f00c8038009c507f02b813c08502080ff1b02d813c09802080fc031c507f834019e0cd05f02ec16e09904778836019e0b705802b4132094048823811bc80b405602a00d803c017009001bc41c80c105b82bc11c084d5e17e07002000fe07903201800bc04f01f00df2e87142f00fe06002a0100079026010407803701800a4033c5078833c1920b005682a412208eba055509b037816c0a004f823807c03801b806ee8155023009c04c00e006e0290100028009abcba057e2aa84601c007901c0080033978cba5f92aa071425c0fe06a03381820ae01f00c005a00eaa812c09404001e20ee06802c007803801800b405201daa80c0040019408a04101f00c005a029ff07883841a00cf06282c0152084aa811e02f013c07c037010007c014004cba57e0e2816806e01f00b802b2e87141fc05f027807ffc1e20e4070833c18a0b005682135787101f00f004e82000f2070020807c033c40388104063740aaa073e7e1c407e83c01c20af03f01f00e17443880e005401e40e206a0300104061ac438814104001e40e206a03301840a804801800b805a004d621c407803840f207102080c005b8d8ba25540e204b8250118054013c07c03801800bc0400199401e40e203701800bc052024e0614103c81c40d406402080dc060029d5e17807002000f2071030016809203801bf6a357871010007f032010406002fe203fc1fa0e507082df941920b805b82a414c091ed61c407283840fc07ced66ed0e203e01e009d04081072f8580100071030813c08201feac6af0a083800fa07903881800b405401d80e006fd58e0617007202000fa07903881a80cc04f0187101fe0e4070834019e0c9047021009ddac3880e4070833c0fc07ceac7030a083fc1dc0e406f02f816e08003e81e40e206601e00e3fc1c80e1068033c1920a004e823809d1802480dc04001f00e80678185e02e008003c81c40c204901c00dc061ac438814107f83c01c208003881075019e0bb057828013e09904768030415a0a004c824411dfe0e106a034019a0c10500266000fd07c83901a80cd05c02dc152099e283e41c80cf05f02ec1700b705782981096006002000c204f024811408202d014807f2f17e41c80d4068033c1920af04c823810804101f807efc871415e0ab053810407e01fbf014006002b015008002080c3fc1c80cf05d82c015e084,0x1fc41f601e851e121d511c831bcf1b441a9d1a4619ed196f18e518761820178616c5165415ba152d14ad13ec133812b8124811c81162111610a610190fe90fc40f510ed10e100d9d0cdc0c780bf80b6b0af80aae0a580a0c09a60940089907ff07810728065a05dd058604f90486042303cd036a02ec026101d6012200bc00560000) else (0x9b01e40ae03e01c00dc06402f003dd02aa871025803c01800b403a0119b01d80ae03e01c00dc064029003c88107b59d0438817e0be04e81f00f107002000f206002d80f80557e09d02000fe07902d80f807803b01b80ab841a00c905802b413e091e106803341760b00578274123280340124070037014809000fe20e106802dc15209904880def012805b82000f207403400e006e030014809388100078834019a0ad048f101e20e1056827813a091e203fc1e20ee068033415a091ec068033c19a0c4048822fc41dc0e506803341920b08003fc1e20e406f02f81760b7e203c41a20c505802a41220848003c41c80cd06482dc1600a9048f101e20cd06482c015a091f107583701a00cd048822f880f107703341920b00568247c41dc0e4066832416e0b00548247141580a8052ff83c41c80e106a033c1760b7ed617807e03e00ec058020f6b0bc03f81f008003a01a006fabc3880fe07e02000f2061024810406002fed617c07e03e010007a02e00f3fc1dc0e406a034019e0cd047013bc41c80e106a034019e0c9047013b8810007f83c41c80e106a7141f20f407883801a80cc064030415e0a004f8238108041d5e10107f03e01e20ce066032018208003c01900c205e02a013c08a03e010003bfc1e20e506283041600afff07883a01a00c105802b72e871419c0c80274001f20e5070032018a0c104c01172e8330190061028813fe41e20e106a833c18a09e04e82478a0fd07883901c20d4068033c1760b00424001fa0f907883b81d00e406802dfb583e41e20ee07203781a80be03f01e3fc1f20f1077035019e0be05d82dfe41e20e106e036019e099048813f2e871425006a01c00c0052024002fc83c41a00cf064826410fc08dda65d0e285801c008002780800330007f83e41e20ee07683a01c80de06602dc1592e09601ac07c03c01800bc05a02900776a357974023c09e04c01840a804f02080f8009ac42fc08003f81f40c805e02a013c07dabc2fc0e407002000fe07d03201800a804f01f4b007803001780b404801d005eb10e284b81f206401f00c005e02d014803b2f03c41c80c105802bc13c08e02080ffb81c80c105d82c015e08e0426af32e03801800ba05b0278130080027811408203e01c7f03e01e20ee07403801a80d006783141800b00426b10b003e010007d03081780a0020e046ed358197438a141070020009e03e010007c01d8d815c09e04e010407e01cd6265d0b0033019008003c81840bc054027808003fac42fc0d404001fc0f206402f015009e03e,0x1cdc1c6b1bf81b871b721ab11a2619d0196d190918a6180e17b7176016fc16a6165015ec1588151714c0146a140613961367130412ab124511b8115210e21072101b0f5c0e5a0e040dae0d6f0cfe0cb20c420bb70b460ac60a5609e60973091d089d0805078706ed066d05d3056f04e2046203ff034b02a70234018d0134008d0000)))) else (if page < 43 then (if page < 41 then (0x155438a14107f03f0180098040010407c03c01d80dc030011e283c01c0051027804758197438a0ff07e03c01800be05b82c415209f04c80db9f83f81f80c003f01e0023c5078833c15e0ac04f810406c031008eb032e87141e20c805c02dc1600ad054821b58197438a0cf05f02c015e0add6065d0e283c419e0af05682a413397438a0fe07e03c41c00c005802bc15a08002080f807803b008eb107f03f01f00c0040013c08a04101f00f0077ac0cba1c507f038419e0ba05b02c015e0ad04f82675885041fc0fc040013c08a03e01e00ee7413607f83b819e0ba05b02c015e09f02080f807803b01beaf07f030017e06102f813c083c20c005b82bc13e099d6065d0e283c419e0c805782b415208ee283c419e0b705782b413f2c078833c18a0b805b82bc15208801e00c005a00cf1067831416e0af054827f58197438a0f105b82b415208b0267283141700b605802b81520a4eac7032aa04b80c804f01f00ec06002f0070012fd174418204101880478a0c105b82bc15209fbf21c506082bc13e09802080e7b51abcba455504f007b2e87141e00d506081e0082030cb81c506082e813204101fd550e2833818204e0264001fe0f9067831417c0b704ceb032e87141fe0fd0788304082031ff07e83c41c80d406283041600af0548213819ac0cba1c508f838019c08003f81c80c005e028013c07c022009003bb59abccba1c507e83c4180080030010407c03c01d80c40238d038a0fd078826408203101600a357997438a17e072038010007f03c81900c005402780f8077d00e046af0bf03c010007f03201780a804f01f00efb587142800fd078830010006102080f8078031008f141fa0f90788354170041018c001fe0e406f035016e0af8003fc1fa0f1072035017c0b805b82bc06d97438a0ce0608138099c507e83c41c20cf02080c4023fa0f1070833c13e099bf014004001e40c204101f00f3880ff07c83341800af056827c133abc38814104001f40f206603200f80440130050013579748aaa1c40a0826010007f038818407c0380180088030011e061c40bf05e025c0fe04001e40e203e01c00c005fac438817007f02000e2061024810405bc407f83f41920c005782b413e099d6214107e01e40c204101d80de580c905c02dc1520a604401c40d603b01800b7b5174438807002080c6e8871015a07001700b0051c0c38817e0bc04b810007f03c81c407c03801800beaa071015a04101e00ec05e029008d540e204b81ec0cd05c02b41520a704f80f806002f008802b880f907803801800ae04c82400c004801700a357871028208003081680a004101e008f880fd066832415a0a90460223811abc2f008003c81d00c205a02a00e006f7e04001fc0f206102d80ec06f740aaa005,0x1f4d1e8c1e421d8e1d351cb71c2a1bc41b511a8319e9194218c21803179d175416d4167d15d81582150f14ac141213c6137c131612ca1264120b11bf115b10e8105e0f760eb50e420d810cda0c330bcf0b780aed0aa10a3d09f4098e091d087607a807010681061005aa051204c6046d03c60353029201fa017a0116008900250000) else (if page < 42 then (0xe066362fc85f81c80e005f82bc13e08003901900a804f01f00ef5807142800c0050020008203c01d80e2aa0478108061027810407601f00c80123806102680f004001d00a0047b587141e20e106082bc132081020eb02fc87141e20e006082e016e0af0408107589974aa81c5072035410808003f81780a804f01f00dc04001fe283e01c00b8050026410b6004001840aa04f022808003b7e8ba214007883901c20d4062830415e084040010407c03ce2830413204101f80ec021c20d406082bc13e09904276b31b17441fe0be05c02bc12c04101c80dae887142800f106002dc15e09f04001040790007f83901bc0d406782e816c0b0057827f1b17e41c80cf05802bc10804101f80ef5818d8bf21c507f83f419e0be057827c132036ed60f907883b81c80de06a02bc13e07ed621c50b003f41f20c105c02000c2050027808358197438a0f10708378182099d6065d0e284001c20d4060826409dc08d6065d0e2838018008003e810407c030d6065d0e283f41f20f106f033c13208ed6065d0e283fc1e20e406782c015a0a904ce5d0e283c01aa0c104081078a10007883901c00d5067030415e09f0484001fe0f907703901c20c104fc001fa0f906a83141830007f83f41c80e106a030415fc507c83c01c20d406703041400410187142000f0070835419c0c10500242000ff07e83e41c80de06a03141820be04201078a0d505c02a01400990484001e20c105e02bc13e0998003f41f20f1070033818a0c10578242000fd07883b81c80d4062830415a0848003f41f20f1072035018a0c10578212000fe07e83e41e20e406a03141820b805b02a4109c507e833c1600af05682a4133ac0cba1c507c83b81bc0d006782c015e0ad054826758197438a10007f83c419e0af02080c40230007883501a00cf06282bc152084fe04f01f809e011007801358197438a10007e83e41c20de06782dc153ac0cba1c508003fc1fa0cf057827f5883f01e0081020c001f20e4070833c18a09f04c813f58197438a100070833c13e0998003ec1f20f607883841bc0d406802dc15c09901b7c83c41c20de068027c1330007f83b81c80de06a02dc13f0007f83f41f20f106d03141330007f83f41f20f106782dc133c507f83f41e20cf05b827f5807141e20e10608210082031008c001fe0fc07703a81c80be05d02df8a0f1072830415e09c04801f807fac0cba1c5078830415e0a904feb032e87141e20c10578138083c506783241820b705802bf58197438a0c105b82c015e04ee2830416e0af04f8267c419e0c505b82c015e0ad054eb12e91554130018,0x1d7c1cae1c2e1bae1b4a1ad71a4a197c192518c1180017a9175316c6163915ae152e14941414137a131412a112141194110710ae10230fbf0f750f110e930e220d8a0d330cdc0c5e0be00b620abd0a5909b2092508b4085e07d1075e071f06ae064805a3054d04e90485042103ca035702e60275020f01a9015200ec00a2003f0000) else (0xd6265d0e285f82000fd06a82ec10007f02780fbb51abc18008003f81900a804f02080f807803001680a4049ac038a16007f03f01c008003f013c082010fd07703901bc0d4068033c17c0bb05b827c10803a01b75638197e8ba255409703c416206e032013c08203e01800bc009e20ee05f02ec15e0ad01d7142000fd078834019e0af05482701210007e83e41e20e406a033c18a0bb05782132e83f81e20ee06782c015e0ad054810407e03ae2837c1a80c105c02b813c04101ff6b2e803c41ca0e10628104073dacba00f1072038419e0c504f813c082039d6065d0e283c41dc0e106782f813e099e106a033c17c0bb04f8264109cfc1fc0f107703901a00c005d82dc0fc078008eb10bf04001ca0e106a031418208003f815009e03ed6265d0e283c41aa0ce06082a410007f02780c38a0f1072038419e0c10428106e803841a80c105d821009e011007f883901c20d406883141098d8bf20f10720304176084027804401f7e41dc0cf02080e806c031008e7831417c0b705802bc153ac42fc17804001fc0fa07903b013c08a03e01c65e2fc839019e0b004f821007402ed621c50a083c41c20de06a830010007f02080f8023ac438a0fe07e03901a80c0040010407c030008e5d0e282140980488003c41c80d406783141820ad0426b10a083f01c008003f81e408203cd601c506a81300910007e83c41dc0e406803301600ac054eb00e28214098048cba1c508003f41e20e406782c00e004c0246b00e282140a204f008eb10e283fc1e00e50708204083c507f83c01c80e105d020408203fd601c507f83c01dc0de06a82e810204101feb107f83c01c80e106782f81020418003fc1f20e106482d81600ae05482939f997438a0fe078834019e0b004081c00837e038a0ff06782bc13e03101600a32e87141fe0f007082e815e09c04c0204082031ee07083041600af04f82139f83fc1e00ee07203841bc0d406782f81020418003fc1dc0e407083501a00cf05d02bc13f97438a0d50260123a01c08d5e17e04001fc0dc06402a013c07c03bcba1c506782f816e0af04f8104062011f907883b81c80e10680334161c506a82400980480087c83c41c20cf05782b402374038a13605b02600fe07902080f80760370050012aa87141ca04c0245550e28354098048d6065d0e284001f20f107083781a80a0ed61c407f83f41f00f0070837817dcf8b4f7e09f0274001fe0fd07c83c41dc0de06282f808bbb4d601c507f83801740af04f820408203fff07203501820be05d02bc13e084020eb0078830415e09f02080c78198d8bf217e07203801a80d006782bc14009f04202000e406402a013c07c03b,0x1e2c1d921cd11c441b931ac51a6f19f1196618cc185b17f5176816e8168515eb154414aa144613d3137d12fd1297124111a71134108d0ff30fb40f430ed00e910e130dd40d470cfb0c950c240b970b240aa60a1909a6090c08b6081c0791075206b8063805d5058b0535048e044f04100390031d030502e3026501d8015b01020000))) else (if page < 44 then (0x30010005002080c00320160088038011dac1e20ee07203781a80be03f01e358174038a0ff07883901a80c104f810407fa80cf05f02ec13e09d04b02132e98d8ba01c507883901c00d4066830413a08003f01e409e04901c00c005c02000c804401dc08cba1c50b0038010004f010006758174038a0d506082b813e04101feb032e87142c00fd078838019e0be04001f809e02000ceb00e284001fa0f106a8274059dc0e406a034019e0c9062830414009d04c821009de20ec072035019e0c906282b4152084d605fa2e8955038a110078827409e04c01800800237401fa0c104e823011001c00c55408f017808a03e010007c01c00d004eb034307141b40d4067827c13a09902601238a140040013c08203e01c00c3811ac0cba1c50b002000f20610278082000fd07883941c20bb04ef102000ff078838419e0a404ed5408c033c17c0b704f827413409501c00dc040019008ec03241700a904e826412dc408003fc1e20e4070827eaa04400c204901800b404001f008f02357871023c06102a013c04001f008df825c0bb05b82000fe04f01f00ec06e030017803ae807102820e102080c005e011e7e1c407f03f01f00c003c008002355023c05e01d80dc04001f0088013880ee06a034019e0be04f82741090403b0007f83f41ee0e407083501760b005682a78a0ff07e03c01c80be05d82dc1600ad0548213c41ca0c806283041520980480213b51abcbf055409703c41d80c1052019009e03e01800bc01c004e006f835419c09eed46af09604a00de06401e00e006002d0148093b587142000ff078838018209c03e01e009e0418003fc1fa0e006a030417609c01d4001fe0f107203501a00c506082b41090007883b81c80d4067831415a0a90424780ae04f01f00dc04001f008dd02aa830013c04f02080f8078038018008bfc1e20e406f03501820be05deb12fc05c018208003c81c40dc064028010406197438a0d5028813c023c507f83501820be05d82dc13e036ff07c83b81c80de05f02ec16e0a901b7141fe0d705f02ec16e09f04cff83c41c80e1067831417c0bbff07e83c41c80cf06282f8177c506082ec15e09e04c0104073820be05d82dc15e0a904c82100740368003f41f20e106f03401760b7d6065e31a83901820b00578138075c20d406082ec15e09f0426b00e2833818204e0266b10e283000fe07102080c005fac418008003701b40d2064027810407c0300178047f41f20e406782ec16e0af04200ebf81f20c005d82dc148094008eb10bf039010007f03201780a804f01f00df58197438a0fd07883b41d20e407083381838d8bf21c508f03901820bc05d82a40bc03e01b008003e00eed66b02fd17442820fc07c03c41dc0e405f02ec15e08e04000f0074030,0x1f3a1ebd1e4a1dbd1d5a1c311bbe1b4b1a971a31198d191018691803178316f61692161215bb155714a3144d13f613831303125e11f81185111210a1108d10020f6a0efa0e2c0df00d560cbc0c4b0bcd0b4f0aeb0a5e09fb0961091508a4082707c3076006fd0699061c05b8054504ef04a3043d0396032602c3023601a900e80000) else (if page < 45 then (0xcba5d007883801820a90400138082030008e3406783141600af054827808203fcba1c5078833c17c0af0548130091974bf05d008803c41c00c0054820008203001600a00238d8bf20cf06282c015e0a902080fc03fe20cf06282ec15e0a904f81171b17e4aa814105d02d80a004101d80c002200e006f703901820af054827c109c08d5c5d00e284781e20e006783301780b005682a409e04101b80478119742c00f107002000f2041e203c4100041e204001fe0f1070835015fda8d5e5d00a080f007603801b80c005a029008df010007d03c81ac09a03c01dd540e204a009e04101680a40480110057882b8100041e283c41a80cf06482f01600ad054827f8a0f106a03301900bc05c02c015c0ad054f141a80cc06402c015a0a904f8274133c5078837819e0c905e02c015a0a904ff703a01ce0de068033c1920bc05802b415208e0427883841aa0cf062827c13be20e405b82c015a0a904e8264109ac42c00cc06402000c205e02a014009e0450208064021b80d805682a413e09d04c825358850410006102f01500a004f01f008003e0110076e03601700ad04f8274132094cba1c50a083541000610278080032011aa8141037017807c030017808003e00e0027142000e106a830413c09d040013c08203e018004401dac0cba1c507883841bc0d406082775807141e20e106a830414004eba01c5078838418209f04e8062aa033c180080037813c08a04101f00c003e011d6265d2fc07141fc0f1070830010004c02080f806001f008e5d2aa07141aa0c0040017809804101f00c003e011bc02000f206502c0114083ac438a14107883841bc0d5060027010004c02080f8023ac438a0f1070830013e09d040010407c030008eb10a084001c20d0067827c13a07d03c8107b51abcba011e02a013c08a03e010007c01c00d004f6b07e03e010006c02e010407c030fd07883b81c20d006682a7b583f81f80c004202000f206e02f010407c030008fe83c41c20de068027c13bfe0f107203841a80cf062828013a084e283f81c20c0057027c13a0990426b10b003e010007f03081780a004d01076b0e2830415c04101f80432e87142c00e004001840aa04f0106b12e807141c00c104f020009a0410180046e815502200e006a03040a004d02080c002200e8003c41a80cf062830415a084ed65d10e283c41a80cf060821008203dcba0f1068833c098048d406782f813e09d04c82132e87141c00c004001840aa04101f00c358997438a16006a82000f20610278130041ac4ba016004f827411808003c81840bc0590280082fc04401c00d4060813c09a041018003bb51abcbf01c507003501920c104001500a004f026810407c03000880138a080027812408203e01800a402200eed616007c831418208003081780a004d01076b32e974038a0f907883901c00d4060817c0a804f,0x20601fd31f601eed1e391db91d561caf1c591b7e1b181ae81a9119f71993191318e4186617db175d16df163b15e5157514c1145e13b7135412d412471195112210bc10560fbc0efb0e540dfd0d490caf0c220b7b0b080ab20a0b09b5093808c7084707ee077b06ee065405f00570052404ce044e03c1031a029a01b2013400a70000) else (0x1ac4ba455506082200b201c00c5540a083c41c00800270104060011d62160062830410006102f0134040011aa81100280134060029010004401d41078838010004c02080c00232c09403b81820b0057827c07803801800b4052011007f883901820be05782b411c084e283c41c00c105802b414009d042df80e284401c00c10280104060029008803a820f107003001000410180046e8155438a0fe0788300160084037017809804802080f807803701800472e07142740f106782fc15e0ad04f810405401aaa814107882f81760b7057827411c08402500f0074030016809002200e0025f82aa04b025011e056027810005e02080f8060029008803800941078838010004101800a0023c507883b81ca0e00670320160090e283c41820b705782a41119e0c505d82dc1600af054fc83c419e0c505802a4023ac42820e003e81e408203b01bfe83c41600ad0520232e807141e20e4070030415e0a904f8106e815502820c1028011407c030016808003e011,0xb8d0b270ab40a3409c1095d08ab084807d7074a06e605fe0564046f03a1033d02cc0275021f01c90163011a009a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2903 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10883 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000004000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000010000000000020000000000000011000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10884 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10884 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10884 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10884 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10884 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10884 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10884 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10884 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10884 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10884 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10884 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10884 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10884 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10884 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10884 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10884 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10884 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10884 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10884 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10884 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10884 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10884 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10884 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10884 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10884 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10884 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10884 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10884 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10884 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10884 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10884 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10884 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10884 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10884 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10884 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10884 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10884 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10884 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10884 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10884 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10884 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10884 ∧ rawSeed (2624+i.val)=rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val)<10884 ∧ rawSeed (2688+i.val)=rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val)<10884 ∧ rawSeed (2752+i.val)=rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val)<10884 ∧ rawSeed (2816+i.val)=rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 23, refAt (2880+i.val)<10884 ∧ rawSeed (2880+i.val)=rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2903) : refAt i<10884 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_23 : i<1472
  · by_cases he0_11 : i<704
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
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases he17_20 : i<1280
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
  · by_cases he23_34 : i<2176
    · by_cases he23_28 : i<1792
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
          · by_cases he26_27 : i<1728
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
      · by_cases he28_31 : i<1984
        · by_cases he28_29 : i<1856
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
    · by_cases he34_40 : i<2560
      · by_cases he34_37 : i<2368
        · by_cases he34_35 : i<2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
        · by_cases he37_38 : i<2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases he40_43 : i<2752
        · by_cases he40_41 : i<2624
          · have h := seedPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := seedPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases he43_44 : i<2816
          · have h := seedPg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases he44_45 : i<2880
            · have h := seedPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := seedPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10884, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2903) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10884, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2903
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7501c1c339c0707154901c1c3da40707068301c1c0334070700cf01c1c1b74070703830395c4b340e5701350395c3cec0e57050f0395c57f40e5703b5052941c5e2cc2071789fc81c5e24aa07178b3581c5e12260717825d81c5e096e071782ab81c5e099e0717826981c5e09320717818481c5e04860717815a81c5e066a0717825081c5e0a4a0717895981c5e260a0717838b81cae103e072b827981cae09ea072b8aa981cae03d61032838bc14ac0e2f065f038bc1b140e2f166b038bc133c0e2f00fb038bc49540e2f05a3038bc16840e2f0309038bc59840e2f04d3038bc0ad40e2f13f9038bc244c0e2f0335038bc0ccc0e2f05b9038bc18140e2f0555038bc3dd40e2f0ce7038bc55240e2f0f69038bc307c0e2f0683038bc03340e2f00cf038bc1b740e2f0383038bc4b340e2f0135038bc3cec0e2f050f038bc57f40e2f03b50529416e6097605b98180816e629c2154e82abc07fc0aaf0203030b4090e0d46024383d78090e0e9a024384708090e188e0243830b8090e03fe0c98806bc59ac01af0335006bc0ccc01af1661006bc571401af1255006bc02bc01af00b5006bc02dc01af1691006bc0ec401af169b006bc5a9401af030b006bc222c01af0243006bc0cdc01af0675006bc03d401af0ead006bc035c0aaf055702dcc12e40b7304b502dcc12c40b73169d02dcc20740b73104102dcc005c0b7307b702dcc2e140b7308f502dc4155e0d62055781998155e066a0557819b8155e1d5a055781028155e0762055789fc8155e24aa055784898155e09760557825b8155e096605578ae28155e097a055783d78155e10ca055783e58155e097e0557861e8155e0a22055782778155e0e120557840b8155e0e560557824d8155e002e055784118155e2d46055788d0823ca093706b1024dc1684093705a3024dc3a74093702e7024dc0b8c09370717024dc074409370429024dc155c09370db505be4035e2d3600d78b358035e066600d7819a8035e048600d7819b8035e1d5a00d78b528035e01ea00d780608035e091600d781858035e2cc200d781028035e2d2200d781d88035e02ce00d780998035e016e00d7805a8035e015e00d78ae28035e27f200d7892a8035e147600d7806b8126e0972049b825a8126e0962049b8b4e8126e103a049b840f8126e11ea049b81748126e0b72049b83db8126e093a049b89dd8126e08fe049b81298126e04aa049b823e8126e08f6049b82ae8126e12d6049b89df8126e09360763816b8383a0b73022b02dcc0ba40b73020502dcc30f40b7316a302dcc18a40b73169f0b504035e24aa00d78b358035e066a00d781998035e018200d783428035e066e00d787568035e01ea00d784458035e0cea00d781858035e2cc200d784328035e081e00d7806b816e6023205b9806c816e60e7605b9831e816e612fa05b982d0816e605d205b88342c1b742d5105b9861e816e627f205b9892a816e6122605b9825d816e6096e05b9819a816e62b8a05b983d7816e60f9605b982dc81a162d42068588d081a16048e068586e7823e20b7304f502dcc20ac0b73082502dcc20740b73082102dcc257c1c89040f861e8103e097a040f825f8103e0666040f82488103e21f2040f818c8103e0dba040f831f8103e059a040f81168103e0efe040f832f8103e133a040f84cf8103e0aca040f819584f1a048716a50121c0c2c048716610121c5a6c048702050121c59ac048703350121c5aac048716ad0121c0ba4048702430207c1ac4081f148b0207c12e4081f04b50207c12c4081f10410207c1edc081f07d10207c18c4081f0f890207c1894081f05290207c3b3c081f0247080c4090e2d5602438b358090e1fca0243819a8090e066602438b528090e0182024382458090e061602438b308090e2d36024381028090e0266024389fc8090e24aa024384898090e09760243825b8090e0966024380808090e1aea024381218103e0f6e040f824e8103e2776040f855d8103e08fa040f823d8103e1dea040f815a8103e0be6040f84358103e05ae0e0e8121c57140487166b0121c5a6c048716610121c4954048703350121c4fe4048709130121c12ec048704b70121c12cc048701330121c5a94048703330121c030404870fe50121c5aac04870d750121c522c048704b90121c12d4048704b10121c2074048701010121c5ab4048702e90121c0814048716910121c059c048700b90121c02dc048700af0121c3684048702430207c0044081f073b0207c25f4081f05990207c035c081f08210207c0b8c081f05b90207c0c4c0aad02438b308090e187a02438ae28090e2cd602438a458090e09720243825a8090e09620243840e8090e1fca024382458090e0616024381028090e066a024383148090e1a32024383108090e081e024381168090e048a0243812181a16048e0685811481a162d3e068583b181a1608ca06858aa381a162972068583eb81a160c4a0685847881a160642068586a381a160d0a04c283b1c59ac0ec7033503b1c0ccc0ec7125503b1c1f440ec7024d03b1c57bc0ec70fa703b1c3bd41c1d040f81028103e1a32040f861e8103e2b8a040f825c8103e096a040f82588103e103a040f822e8103e066a040f8b508103e0942040f83b18103e081e12ef897084bbe05f212ef878184bbe03a212ee86bac1b041aeb06c306bac5aa41aeb08e306bac35d42d5f0815025745ab62d5616ad8b5285ab6061616ad8b3085ab62d3616ad810285ab62d2216ad805785ab62cd616ad819a85ab62d5a16af835885abe291616af825c85abe096a16af825885abe2d3a16af882085abe061a16af83db85abe0fa216af831885abe1f1216af831285abe203216af847085abe048e0ece8b56c5aac2d5b16a50b56c5a6c2d5b16910b56c04cc2d5b00af0b56c4fe42d5b12550b56c59ac2d5b09130b56c12ec2d5b04b70b56c12cc2d5b03330b56c59842d5b15c50b56c04042d5b169d0b56c16842d5b05a30b56c12d42d5b00d90b56c0b8c2d5b00050b56c12e42d5b05b90b56c5ab42915) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c30135c0c2404d704bb0135c12dc04d704f50135c2a3c04d70ef30135c208404d7159d0135c584404d704c50135c0224103d0243892a8090e0932024381848090e2cd6024382698090e099e024389fc8090e12260243825d8090e096e02438b308090e2b8a02438121809ae0a56026b832f809ae04d60383838b80e0e078a038383a680e0e014e03838b3d80e0e2a4603838aa480e0e076a038387cf80e0e21ee0383827980e0e09ae0383840e80e0e248a03838b0880e0e098a038380448207a04d7052b0135c197c04d706c50135c59ac04d704cf0135c03ec04d712550135c168c04d705a10135c598404d704d30135c0ad404d703350135c0ccc04d708e10135c09ac0707060501c1c15540707) (ReplayFast.packedGroup 2 0x90e2cd6024382678090e01f60243892a8090e0932024381848090e09a6024389fc8090e12260243819a8090e2cc2024382d18090e0486038381d880e0e0de6038383a580e0e11320383800280e0e014e03838a9180e0e2a920383829580e0e0cbe0383813580e0e03fe0c988135c0f1c04d7))))
def a0 : List (Nat × Nat) := [(107,0x5041e20e00400104060011), (289,0xcba5540a004401e20e406002000c204c02080c002200e), (309,0xed665e07883901a80cf06282b010804101f80f4058018), (519,0x32e87142f816007883901820af04001840b8054028013c078020), (589,0x32e955438a110070032418209d030014009e030014808002200e), (683,0xbf40f105882bc058028), (732,0xcbc5f9072033c1600af04f821008203f), (834,0x1ac42c00c506082000c20540278134040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x627028dc13cc0a370f9f028dc20740a371611028dc4c1c103d0243892a8090e0932024381848090e2cc202438b358090e09a60243815a8090e066a024381998090e09720243825a8090e019e024383138090e2606024381d88090e03fe024380538090e077a0243848281882019f04b90067c0c24019f02030067c554c019f167d0067c59d4256100bd892a802f6093200bd8184802f62cd600bd8269802f6099e00bd89fc802f6122600bd825d802f6096e00bd8259802f6066a00bd8199802f62b8a00bd805e8033e002e00cf80728033e019e0243824f8090e093a024384328090e04a60243812a8090e0c56024388a48090e09b6024383408090e1fc2024388a98090e2c22024388a78090e0766024383f38090e074200a68067c02f4019f12550067c1264019f03090067c5984019f166b0067c134c019f02b50067c133c019f13f90067c244c019f04bb0067c12dc019f00cf0121c0ec4048700a70121c0ef4048703c50121c090c0a37051b0327c354c0c9f04b10327c13d40c9f04b50327c55d409e1051b82958146e0cbe051b800a8146e0026051b807d8146e27f2051b892a8146e2cd6051b84898146e066a051b81998146e2cc2051b83a28146e0a36064f80958193e0c6a12cc8121c0e84048700e50121c12f4048704bf0121c0c24048713f90121c49540487166b0121c244c048703350121c5984048707b50121c1a8c0487077f0121c1ebc048706810121c1f9c048702430327c07fc1931024381e28090e09760243825b8090e09ea024381358351a019f166b0067c133c019f00bd0067c005c019f12550067c1264019f03090067c134c019f13f90067c244c019f04bb0067c12dc019f04b30067c0cd4019f03330067c5984019f07170067c0e7c019f012b0067c1b04019f06c30067c1d14019f08e30067c354c019f04af0067c12c4019f04f30067c2054019f02030067c554c019f16750819402f62cd600bd8269802f6099e00bd89fc802f624aa00bd8489802f6097600bd825b802f6066a00bd8199802f62cc200bd8121802f6017a00cf84328033e157200cf8a8a8033e0a5600cf86a98033e019e064f832f8193e09ae064f84ac8193e0be6064f80ff8193e0406064f827a8193e09e6064f81e28193e076200a6805ec090c017b1255005ec1264017b0309005ec59ac017b04d3005ec4fe4017b0913005ec12ec017b04b7005ec12cc017b1661005ec5714017b00bd0327c0ec40c9f00a70327c0ef40c9f03c50327c193c0e4b0d530392c3f840e4b04b10392c13d40e4b04b50392c07fc0e4b0c990392c2fdc09e1064f8b358193e099e064f892a8193e0d46064f832781bca017b0243005ec4954017b0499005ec0c24017b166b005ec134c017b04cf005ec4fe4017b0913005ec12ec017b04b7005ec0cd4017b0333005ec5984017b039f005ec14ac017b0d53005ec197c017b04f3005ec080c017b167b005ec5a24017b00bd0392c033c09ad039f892a80e7e0932039f818480e7e2cd6039f826980e7e27f2039f848980e7e0976039f825b80e7e2cc2039f81c180e7e0e56039f81e28029a0487166b0121c133c048700fb0121c134c048703350121c0ccc048712550121c090c073f049f01cfc1274073f086501cfc2ae4073f062b01cfc14ac073f04db01cfc197c073f00cf01cfc135c073f095901cfc17cc073f072501cfc0ec4073f06f301cfc029c073f012b01cfc0e7c104b12cd0412c032c20f507258b3081c9604060725829581c960cbe07258b3581c96099e0725807d81c9624aa0725824c81c9609a6072589fc81c9612260725825d81c96096e0725819981c960aae072581e281c960e9a0725805381c960256072583b181c96062612cc8067c1b74019f00fb0067c4954019f03b50067c1eac019f0a530067c04ac019f00cf02d14090e2cd6024382678090e01f60243892a8090e0932024382698090e27f2024384898090e066a024381998090e2cc20243812181c9602560725838b81c9607620725805381c96073e0725832781c960a560725896681c960cbe0725831a81c962a9207258065841ea0c6b0309031ac18d40e4b01ff064c418d6078e06358261818d60626063581e2818d6077a06358184818d609760635825b818d609ea06358314818d6151e06358779818d62b3a06358262818d6011206358042818d6103e0635827b818d60c6a07258ac581c961042072580868135a0c9f03c50327c0e840c9f039f0327c0ec40c9f04bd0327c59ac0c9f04d30327c133c0c9f13f90327c49540c9f09130327c12ec0c9f04b70327c0ccc0c9f16610327c1a8c0c9f04e30327c41ec0c9f0d230327c0c740c9f00cb0327c193c0e4b09a90392c13d40e4b0a8f0392c3bcc0e4b081f0392c1c94104107178b3581c5e099e0717807d81c5e24aa0717824c81c5e06120717826981c5e27f20717848981c5e09760717825b81c5e066a0717819981c5e2cc20717838b82096078a0825805382096076a08258395820960a5608258966820960cbe082581898209609ae082584ac820960ec60825810185a220ec703b503b1c135c0ec7030903b1c4fe40ec7125503b1c244c0ec704bb03b1c12dc0ec7033503b1c57140ec704f303b1c3e7c0ec710f703b1c20740ec7063503b1c51140ec7081f03b1c02240989072b81da81cae097a072b825f81cae0a22072b834581cae0612072b826981cae056a072b89fc81cae24aa072b848981cae0976072b825b81cae2b8a072b827181cae0efe072b83d781cae04e2072b847081cae188e072b831381cae09e6072b87cf81cae21ee072b825a81cae103a072b8b0881cae103e072b803f81cae0112072b827881cae26d61562838bc0ccc0e2f076b038bc0cd40e2f0557038bc0e0c0e2f052b038bc1b740e2f065f038bc1a0c0e2f0789038bc10540e2f0413038bc55240e2f07ab038bc274c0e2f04d7038bc130c0e2f067f038bc5a140c2d068382ab81a0e11c20683862381a0e1932061681c1c155c070707af01c1c51cc070708e101c1c311c0c2d) (ReplayFast.packedGroup 3 0x7630327c2e0c0c9f14450327c0c4c0c9f012b055240d5e06160357828d80d5e0a560357832f80d5e2cd60357819a80d5e06660357806080d5e099e0357836e80d5e09160357892a80d5e09320357818480d5e09a6035789fc80d5e12260357825d80d5e096e03578b3080d5e014e035783ae80d5e078a0357826180d5e0aae0357834180d5e0aaa035783c480d5e082a03578b4280d5e0c52035781ab8193e09ea064f85478193e2cee064f8b3a8207a0a370243028dc49540a370499028dc0c240a37166b028dc134c0a3713f9028dc244c0a3704bb028dc12dc0a370335028dc59840a3715c5028dc1dfc0a3707af028dc1f2c0a370383028dc14a40a3708e1028dc0f140a370c47028dc029c0a37))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7178ae281c5e2d120717831381c5e09e6071787cf81c5e21ee0717825a81c5e103a0717821481c5e156a07178a2281c5e083207178ac483bea0c9f03b50327c135c0c9f09590327c03ec0c9f03090327c4fe40c9f12550327c59ac0c9f09130327c12ec0c9f04b70327c0cd40c9f03330327c59840c9f02030327c155c0c9f0f9f0327c43dc0c9f) (ReplayFast.packedGroup 1 0x1c5e12b20717818481c5e09a6071789fc81c5e24aa0717848981c5e09760717825b81c5e066a))))
def a1 : List (Nat × Nat) := [(94,0xcba14007883001000610260104060011), (103,0x65c078833c18a0af054811408203f), (289,0x19702800f10600200082030), (427,0xa003c41c80c004001840a004d02080e0060028), (449,0x1ac0cba5fa0e283c41c80cf05f02bc058028), (463,0x35819742800f1072030010004c02080c0050011), (653,0xd6014007883901980c00400104060028), (794,0x76b32f03c41c80cf06282bc10806102c810407e03d), (807,0x3b59abc1e20cf05882000c204f026810407e03901800a002200e), (833,0x5fa078839019e0be0578210058028), (907,0xe283e41e20e406002c015e04101f80e4050011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166b00cdc1a8c033700bd00cdc0ccc0337033500cdc59840337148b00cdc0cdc03370ead00cdc03ec033707af00cdc1dfc03370c3d00cdc0814033700d700cdc4fe40337125500cdc244c033704bb00cdc12dc033700ad00cdc0c2403370f5700cdc066c074304c501d0c0b3407430eeb01d0c0c740743037701d0c12c4074304f301d0c59c40743044901d0c3afc0743144101d0c135c074304c301d0c042c0743040901d0c1bf40743031901d0c50c4074315ab01d0c25b409ed0377805e80dde059a0377818480dde2cd6037783bf80dde2cc203778a4580dde040a03778ae280dde24aa0377840e80dde2bf6037782a080dde103e0377841080dde24e6037783a180dde02560faa80cdc0c24033704bd00cdc138c0337166b00cdc1a8c033707af00cdc598403370c3d00cdc02f4033713f900cdc49540337091300cdc12ec033704b700cdc57140337065f00cdc0d5c03370e7900cdc3a040337026b00cdc12d40337081d00cdc46840337019b01bbc164c06ef081f01bbc07ac06ef007f027840d5e27f20357892a80d5e2cd60357848980d5e09760357825b80d5e09660357825e80d5e097e0357833380d5e102e03578b3080d5e2916035783c780d5e0cbe0357831f80d5e0cca0357819980d5e066a0357819b80d5e0f5e0357861e80d5e2b8a035781ab80dde09e60377863380dde05d20377806480dde10c2037783a680dde1fd20377847180dde1fae04ec8064c03ec019303330064c03b40193012b0064c193401930e570064c124401930b110064c032406ef03e1007540d5e097a0357825f80d5e06ee0357878d80d5e0cbe0357807d80d5e0a2203578b3080d5e040a03578b3580d5e064a03578ae280d5e24aa0357840e80d5e1a8e035783a680d5e0256035784bf80d5e0b960357850980d5e1c86035782a08208204d7166b0135c1ebc04d700bd0135c598404d7148b0135c30f404d713f90135c495404d709130135c12ec04d704b70135c571404d70e810135c185c04d7081d0135c319c04d716710135c3f5c04d7081f0135c208404d707430135c04ac2be900bd806b802f627f200bd892a802f62cd600bd8489802f6097600bd825b802f6066a00bd8b30802f6099e00bd8269802f6093200bd8184802f6048600bd825e802f6097e00bd8288802f6017a026b873f809ae09de026b8358809ae0cbe026b83da809ae0efe026b83d7809ae10ca026b81ab809ae0762026b8053809ae078e026b81e2809ae0986026b81cf809ae11e6026b827a809ae1de6026b8547809ae04d603a1834080e862b3a03a1800280e862bfe03a1826280e8605da03a1804480e862bf2081e81cfc07fc28e5035781cf80d5e0616051a805ec035c017b0243005ec4954017b0499005ec0c24017b1661005ec59ac017b04d3005ec0ad4017b04cf005ec4fe4017b0913005ec12ec017b04b7005ec0cd4017b0333005ec03ec017b00bd01abc222c06af00c101abc0d5c074303b101d0c029c0743030701d0c0f1c074303bd01d0c0f14074303a102acc21940ab3052b02acc1b740ab3065f02acc130c0ab30559031ac04ac0c6b0675031ac354c0c6b04b1031ac13d40c6b04b5031ac55d409e105598248815661b720559818b8156612b2088e81d0c4954074300d701d0c0d5c074303b101d0c029c074303c701d0c0c1c0743024301d0c02f40743049901d0c0c240743166b01d0c134c074304cf01d0c0cd40743166101d0c0e840ab3052b02acc197c0ab304c302acc18d40ab301ff02acc0ac40ab30c9902acc10540ab3041902ac418d6078e06358295818d60cbe06358261818d62cd60635819a818d6066606358060818d60dba063581e2818d611160635807d818d60612063589fc818d624aa06358489818d609760635825b818d60c520635827a818d61de606358547818d61aa606358ace818d60cea06358262818d6025606358044818d6010a06358b10818d61dfa0635840f818d609ee0635862582082074300d701d0c090c0743125501d0c12640743030901d0c59ac074304d301d0c5984074303a1031ac07fc28e503a18b3580e8609a603a1806b80e86048603a183d780e86066a03a183bf80e860a5203a1805e80e86061603a183e580e8624aa03a181ab80e86076203a1805380e86078a03a181d0818d6099e0635807d818d6097a0635825f818d60932063589fc818d612260635825d818d6096e06358199818d62cc206358314818d609ea06358779818d60c9e06358410818d6000a0635838b818d612fa06358431818d601b2063586a3818d60c6a0a48838bc0e840e2f04bd038bc12fc0e2f0511038bc4fe40e2f1255038bc59ac0e2f0913038bc0cd40e2f1661038bc007c0e2f012b038bc167c0e2f13a1038bc18d40cbd064f84708193e0612064f89838193e2c22081e81abc59ac06af00d701abc090c06af00bd01abc222c06af04bd01abc12fc06af125501abc126406af04d301abc133c06af13f901abc244c06af04bb01abc12dc06af033501abc598406af03570327c21940c9f052b0327c197c0c9f07170327c0ed40c9f04d70327c25640c9f05f30327c080c0c9f064f0392c13cc0e4b0d53034041c5e01ae0717812181c5e2cd6071781ab81c5e10ca0717829581c5e0cbe0717826981c5e2cc20717819a81c5e06660717812a81c5e11c20717805e81c5e01820717826781c5e0dba0717807d81c5e24aa0717824c81c5e06120717815a81c5e27f20717848981c5e09760717825b81c5e014e071783ae81c5e077a071781e281c5e0986071782ab81c5e0be60717848881c5e0a4a071784ac81c5e057e071786dc81c5e098a0717809581c5e010a071785e681c5e096207178b3c8189a06af166b01abc090c06af00bd01abc222c06af030b01abc133c06af00fb01abc12f406af04bf01abc495406af049901abc134c06af13f901abc244c06af04bb01abc12dc06af166101abc146c06af052b01abc197c06af0357038bc0ed40e2f04d7038bc1c5c0e4b02030392c193c0e4b04f30392c354c0d01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd58b3580356017a00d58b3080356291600d583c7803560cbe00d5831f80356033600d58185803560f9600d5807d80356066600d5819a80356066e00d58544803560f5e00d583bf803560f6a00d5861e80356040a00d589fc8035624aa00d5848980356097600d5825b80356061200d58132803561d0200d5827980356002200d5863380356055600d58174803561b0a00d585c1803560c8e00d582b78035601da00d5852b8035601aa00eb80f2803ae01d6026781fd813a204cb00bd0132c3d5c04cb03090132c197c04cb00fb0132c12f404cb04bf0132c144404cb16610132c081404cb166b0132c571404cb12550132c207404cb0d470132c1a0404cb16190132c04ac04cb13a10132c59b404cb0a130132c208404cb048f02a04066e097a019b8b308066e187a019b805e8066e27f2019b892a8066e2cd6019b84898066e0976019b825b8066e066a019b8ae28066e09c6019b80cd80996076a026581d980996048e026581358099609ae026587e3809961f5a026588028099604ca0267813380d5e09e608308123c0ecc048f03a90123c30f4048f15c50123c091c06af022901abc43dc06af04f701abc487406af04b101abc099406af02670418409ae0cbe026b80cd809ae0766026b8b35809ae0d46026b83d7809ae017a026b89fc809ae24aa026b8489809ae0976026b825b809ae2cc2026b8ae2809ae06ae026b8740809ae04d603a1840e80e86104203a187eb85a82033704bd00cdc138c0337) (ReplayFast.packedGroup 0 0xd5825e80356097e00d585458035606ea))))
def a2 : List (Nat × Nat) := [(94,0x3c41c00c00400104060011), (100,0x70232e87142220ce04001840bc04f024808002200e), (106,0x76a35819741e20e407002000c204101f80c0050011), (205,0x35819741e20e407002000c204c02080c0050011), (291,0xc6c0f1072033418a0c105f82bc082039), (306,0x3b51974ba00f1070035010006102f013c09a04101f80c0022004), (443,0xd6065d2e803fc1e20e407002000c204902080fc060011), (463,0x358197438a0f106782f815e0ad)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19b82248066e03360357805680d5e1cf6035781d480d5e048e0357841080d5e11ee0357830f80d5e29e2035787eb84d92033704b900cdc12d4033704b100cdc207c0337044900cdc57140337081d00cdc0814033713f900cdc49540337091300cdc0c2403370f6100cdc4e4403370db100cdc20bc0337008300cdc3f5c0337043500cdc5a34033701e100cdc2f4403370839010f403562cc200d5861e80356017a00d581028035601ae00d589fc8035624aa00d58b3580356122600d5825d80356096e00d5819a80356066600d581928035601aa019b82958066e0cbe019b81ce8066e03360357808080d5e07420357874080d5e1fda0357827980d5e05fe0357805680d5e0612035787b080d5e1eae0357812e80d5e18ce035787e780d5e10660357826280d5e05d2035781ab80f86110203e18a2080f860e9e04c281d0c59ac0743033501d0c0ccc0743166101d0c4fe40743125501d0c244c074304bb01d0c02f4074300d501d0c14ac0743065f01d0c0e740743019b01d0c03040743088b01d0c30f4074300d701d0c12dc0743161b01d0c354c07430fe501d0c5a0c074315e101d0c1a1407430f6101d0c04ac074311a101d0c41e40c2d039d861e80e76096e039d81d480e76076a039d826b80e76048e039d825880e7609e6039d827b80e760a4e05ee8123c4954048f0fc70123c0ecc048f03050123c0814048f15c50123c2074048f08210123c23dc048f045d0123c52f4048f05410123c08b4048f02230123c08a4048f024701cec3e9c073b12e101cec43dc073b121b02324066e01aa019b82958066e0cbe019b83628066e2cc2019b861e8066e017a019b81028066e01ae019b89fc8066e24aa019b8b358066e1226019b825d8066e096e019b819a8066e0666019b81928066e0336039d825880e761d02039d87f680e7609e6039d817f80e76015a039d822480e760612039d87b080e761eae039d812e80e7618ce039d87e780e761066039d826280e76285a039d807d80e7606ae039d864680e761d7e039d8a2080e7609ae039d826180e76118a039d860d80e76073a03a1808680e86259a03a180ad80e86279a03a183d480e862c6e03a181fb81d82073b0f6101cec0c24073b04bb01cec0e7407430fd701d0c4aac0743098509b640e761ec2039d818480e76096a039d825d80e76096e039d825980e762b8a039d838980e760e2a039d804180e7600fe039d827b80e762b3204f081abc081406af13f901abc119c06af025101abc093406af0d1d01abc56ec06af055d01abc159c06af107d01abc40f406af052702ec4066e01aa019b82958066e0cbe019b8b308066e187a019b805e8066e040a019b89fc8066e24aa019b8b358066e1226019b825d8066e064a019b8ae28066e103a019b822e8066e03360357818480d5e1ec2035787ab80d5e10660357826280d5e0a820357841080d5e04ba03578a1680d5e01f60357812f80d5e04d60357831380d5e096a0357815c80d5e103e0357804180d5e00fe0357827b80d5e09e20357822080d5e259e0f5e815cc23bc1f21026b8410809ae0a56026b832f809ae2cc2026b861e809ae040a026b8b35809ae066a026b8199809ae24aa026b8b38809ae1666026b8224809ae1d7e026b8a20809ae191a026b8462809ae09ae026b8976809ae0986026b860d809ae021a026b80ad809ae063e026b8b1b809ae279a026b83d4809ae07ee06ca812fc59ac04bf00bd012fc50b404bf1661012fc4fe404bf1255012fc533404bf1523012fc154404bf081f012fc1d0c04bf012b07d5409761ec2025d81848097627f2025d892a809761226025d819a809760666025d819b8097618c6025d8724809761fca0f5c80cdc02f4033700d700cdc4fe40337125500cdc59ac0337091300cdc12ec033704b700cdc0cd4033715e100cdc02b40337101700cdc59fc0337142d00cdc0f1c033703c500cdc548c0337154900cdc185c033704c300cdc0b5c2c2d00d58b3080356187a00d5805e8035601ae00d589fc8035624aa00d58b3580356122600d5825d80356096e00d5819a80356066600d58a45803560f1e00d583bf803560f5e00d5819b8035601f600d5875680356033600d58185803560f9600d5806a8097604d6025d8af080976106a025d818280976073a025d826b809761f8e025d8a5b8097621da025d845c8097610d6025d82618097604be025d812e80ae6064202b9808c80ae60ad202b9828a80ae6087e02b980b480ae60cfe02b9824880ae609e616008135c035404d7166b0135c066c04d7030b0135c1f2c04d700bd0135c0ccc04d703350135c598404d7148b0135c0cdc04d707af0135c1dfc04d70c3d0135c081404d713f90135c495404d709130135c12ec04d704b70135c0c2404d70f570135c131404d702cd0135c1f5c04d702670135c12c404d70e810135c13cc04d702ff0135c59c404d704490135c149c04d714410135c156c04d704f70135c25b404d702b907604099e2cc20267805e8099e040a02678b358099e066a0267861e8099e0616026783e58099e1eae026782628099e059a026783eb8099e0642026781848099e29160267807d8099e0efe026789fc8099e24aa026784898099e2b8a0267840e8099e2bf6026782a08099e27220267840f8099e05d2026789398099e01060267803f8099e04ce026b8b0184bb204cf04c50133c4fe404cf12550133c244c04cf04bb0133c0ccc04cf012b0133c05a404cf16090133c168404cf04b50133c3af404cf04f70133c036404cf04f10133c135c04cf09670965403562cd600d580cd80356061600d583e580356017a00d5819980356066a00d58b3080356291600d5819b803561d5a00d5807d803560f5e00d583bf803560f1e00d583da80356097a00d5825f80356040a00d5806b8035627f200d5892a80356122600d5825d80356096e00d58ae28035601aa02678b038099e2bc2026785468099e07520267827b8099e0452026789b28099e01d6026782798099e0556026786c2831e201d7081d0075c3f5c1041) (ReplayFast.packedGroup 3 0x13ab01bbc3c841fa103578b3580d5e017a03578b3080d5e040a0357806a80d5e0762035780cd80d5e04ba03578a1680d5e1eae0357825e80d5e097e0357892a80d5e0f6a035783c780d5e0d46035781bb80d5e098a035784b580d5e0cbe035786a380d5e113203578340803220337166100cdc02f40337020500cdc035c0337166b00cdc0c940337125500cdc02b4033715e100cdc3ab4033703c700cdc3f940337101700cdc522c0337052b00cdc586c0337065f00cdc130c033702d70a9e40356017a00d5806b8035627f200d5892a803562cd600d5848980356097600d5819a803562cc200d58ae28035601aa019b825c8066e096a019b82588066e1cf2019b83138066e103a019b81e28066e2d06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf61012fc0c2404bf15c5012fc207404bf0c3d012fc0ccc04bf0325012fc495404bf142d012fc03ec04bf0357012fc14ac04bf0d53012fc20cc04bf065f012fc150404bf04c5012fc208404bf0005012fc097c06ef070301bbc0ae406ef001f01bbc04ac06ef016501bbc1b6c06ef12cd01bbc4bb406ef040f01bbc041406ef010d01bbc113406ef) (ReplayFast.packedGroup 1 0x13b1661004ec59ac013b00bd004ec0814013b00d5004ec0ec4013b019b004ec0974013b009d012fc3d5c04bf))))
def a3 : List (Nat × Nat) := [(78,0x1974ba00f107203801000610260104060011), (106,0xf1072038010006102080c0050011), (117,0xba00c10478210038018), (205,0x1974ba00f1072038010004101f00e0060011), (291,0x18d8ba00f9078839018a0c10578104072030), (302,0xe2839019e0c105802bc08203f), (307,0xed66b032e97401e20e407002000c204d02080fc060011), (309,0x3589974ba010007f83c41c80e006a03381820a904c0210100061028013c082038), (348,0x3fc1a80c1057827c13a084), (462,0x1dacc6c0f107203141820af02080e4060028)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x478b358011e0d6200478b308011e29160047806b8011e066a004789fc8011e24aa004784898011e09760047832f8011e01a600478af08011e1eae004786198011e1c32004781848011e185e0047873f8011e06660047819b8011e0f5e004783bf8011e0f76004782608011e187a004781028011e096e00478ae28011e01d2004782588011e1d02004782798011e0336004781338011e05fe004782248011e191a0047875f8011e2882004784118011e0692004781a78011e1dda004781a88011e118a004781a38011e0ec20047851c8011e008e00c780688031e000e00c783518031e09b600c784c08031e05ee07a08003c001c018f010f0063c031c0203013702de403a6017a00e9800f803a6097a00e9825f803a612b600e98192803a60a2200e98277803a60a9a00e98b35803a60d6200e98b30803a6291600e9806b803a6066a00e989fc803a624aa00e98489803a6097600e9832f803a601a600e98af0803a61eae00e98619803a61c3200e98184803a61cfe00e98199803a6066e00e983d7803a60efe00e983da803a6187a00e98102803a6060200e98ae2803a6103a00e98820803a62bf600e982a0803a60d0200e9840f803a6104200e98133803a61cf200e98313803a6147200e98224803a6191a00e9875f803a6288200e98023803a609ae00e98261803a601aa00e98185803a6130200e983e5803a605ee07a0806ac1dfc01ab04bd006ac1a8c01ab15f702714034e0762039c800fc5984003f00bd000fc0814003f00d7000fc4fe4003f1255000fc59ac003f0913000fc0cd4003f15c5000fc0354003f03b1000fc007c01a704b90069c12d401a704b10069c207401a7009d0069c02b401a703090069c3d8401a700c90069c207c01a713910069c36c401a7082f0069c01fc01a704350069c4a8401a708df0069c107c01a701e702fe403261ec200c9818480326187a00c981028032611de00c986ff8032626ca12b0804ec12e4013b04b5004ec3ab4013b03c5004ec3684013b0d9f004ec18a4013b0f6704704007e01aa001f81d88007e2cc2001f861e8007e017a001f81028007e01ae001f89fc8007e24aa001f8b358007e1226001f825d8007e096e001f819a8007e0666001f81928007e013a001f82588007e1fda001f80568007e0612001f87b08007e1eae001f812e8007e003e00c9818580326020200c980648034e0a5600d384198034e0cbe00d3812f8034e098a00d389c88034e04ca00d381748034e08ca00d383eb8034e064200d3878c8034e09ea00d38a5c8034e055e00d388a58034e29220f5c8064c04040193030b0064c3d5c019316610064c3d84019303090064c59ac019303350064c30f401930fed0064c12c4019302050064c4fe4019312550064c244c019304bb0064c12dc0193077f0064c1f2c0193019b0064c4e44019302e90064c032401a704c50069c0b3401a707d70069c0c8401a70f190069c13d401a714b90069c0abc01a7114b0069c52441eb900c98b3080326040a00c989fc8032624aa00c98b3580326122600c9861e80326096200c983bf80326033600c989c88032605d200c98185803260f9600c98a4580326097a00c9825f803260a2200c982988032609ca00c9808080326066a00c9819980326018200c9812e803261eae00c987b080326061200c987f6803260d1600c9860480326097600c9825b803260cbe00c98545803260c7e00c980648034e0fae00d381908034e1e3200d3827a8034e297200d381578034e09be00d38069803a6095a00e988a5803a629220f5c8069c034c01d304bd0074c12fc01d303350074c0ccc01d300c10074c18fc01d301190074c284c01d301350074c05a401d300e90082c100c0af100c9808080326097a00c9825f803260a2200c9834580326181200c98b3580326066600c9892a803261f8e00c98166803261d4a00c9826c80326023200c9820480326142600c983238032602d20644800fc5984003f166b000fc02f4003f0205000fc0354003f03b1000fc035c003f1255000fc0cd4003f0c3d000fc0274003f0fed000fc02b4003f025d000fc3d5c003f0f61000fc0c24003f04b1000fc4fe4003f0913000fc12ec003f04b7000fc12cc003f0333000fc0c94003f15c5000fc50b4003f00fb000fc0324003f052b000fc20cc003f065f000fc1314003f025f000fc4e44003f02e9000fc0994003f0267000fc1c54003f0fd7000fc1c64003f0005000fc168c003f001f0082c04ac020b01650082c1b6c020b12cd0082c103c020b010501abc043406af0f2101abc135c06af14bb02614099e06120267825a8099e27f20267892a8099e12260267825d8099e01060267803f8099e09ee026782788099e0882026787748099e08aa12ce8132c094404cb024d0132c56ec04cb055d0132c159404cb05670132c15b404cb056b0132c120c04cb0487060d4097e040a025f812e8097e187a025f89fc8097e299a019a8064c59ac019316610064c08140193025d0064c50b401930f570064c3d84019304b10064c12f4019303b10064c0bec01930c3d0064c4fe4019312550064c244c019304bb0064c12dc019303350064c1e3c0193077f0064c1a8c019304e30064c066c019313910064c0ba4019306f30064c032404bf065f012fc131404bf02cd012fc3bac04bf031d012fc41ec04bf02f7012fc22d404bf045b012fc1e942b6500c9825e80326097e00c9831f8032203370f6100cdc0c24033708ef00cdc37fc0337089d00cdc128403371505095a4027601aa009d81d8802762cc2009d861e80276017a009d8102802762cd6009d8192802762b8a009d89fc80276103a009d80cd802761ec2009d87ab8027604ba009d804e8097e04be02658295809962c3602658419809960cbe0265817a80996037e02658a6680996098a026583d6836aa04bf166b012fc0cd404bf0333012fc027404bf00c1012fc222c04bf00d5012fc0ec404bf019b012fc12f404bf04bf012fc02f404bf1661012fc522c04bf077f012fc099c04bf065f012fc18fc04c9) (ReplayFast.packedGroup 3 0xc781028031e060200c78ae28031e103a00c788208031e2bf600c782a08031e0d0200c7840f8031e104200c780418031e00fe00c789398031e04ce00c7806380346061600d183e5803460fae00d18190803461e3200d1831480346297200d1815780346229600d18a4880d9a018f06b10063c12f4018f04bf0063c4104018f08990063c03b4018f00450063c1ed4018f06810063c256c018f03250063c1444018f04ef0063c1534018f0c330063c3864018f0c2f0063c39fc018f07bb0063c1a8c018f04e30063c0354018f0e550063c3bac018f11330063c0c74018f02a10063c1954018f03fd03b04011e017a0047800f8011e097a0047825f8011e12b6004781928011e0a22004782778011e0a9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7825e8031e097e00c784ad8031e064a00c782888031e09de00c782a68031e2cd600c783588031e2cc200c78a458031e01ae00c7819a8031e27f200c7892a8031e122600c7825d8031e0cbe00c780698031e2bc200c787ab8031e186600c7870c8031e061200c781998031e066e00c787568031e1cfe00c783d78031e0efe00c783da8031e187a) (ReplayFast.packedGroup 0 0x31e008e00c7805e8031e003e))))
def a4 : List (Nat × Nat) := [(3,0xa401e40ce0500278124032011), (15,0x7883901c00800308104060011), (35,0x65d07883901c008002080c0050011), (78,0x32e039018a0c105802bc08203d), (99,0x65d2e803c41c80e00400104060011), (100,0x32e03c41c80c1057827c08203f), (105,0xed6636078839018a0c10578104072030), (205,0x17e438a0ee07203501820b0057827c08203f), (303,0x17e438a10007883901c00c1057827c08203f), (306,0x2000ff07883b81c80e006a833818a0be0580278120045), (307,0xbf21c508003fc1dc0d4060810407e01f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23f0022c0c0c008b0c970022c4a34008b08e10022c5714008b081d0022c12f4008b04bf0022c366c008b0e7f0022c0ad4008b03330022c0c04008b14650022c395c008b04910022c0114018f03070063c0e5c018f03bd0063c2a3c018f04f10063c553c018f10930063c187c018f0abf0063c176c018f00bd0063c3334018f0db90063c0f8c018f036d0063c229406d500bd83bf802f62cbe14608022c59ac008b001f0022c366c008b0e7f0022c04cc008b12550022c5984008b13f90022c244c008b04bb0022c12dc008b00610022c134c008b00670022c1a0c008b023f0022c12f4008b04bf0022c5194008b04910022c0c5c008b0e570022c2174008b03030022c325c008b128d0022c5714008b081d0022c0cd4008b03330022c0c04008b0045005ec14ac017b065f005ec1314017b00bd0063c031c01a309430068c2afc01a304610068c597c01a305db02324031e017600c7805c8031e097600c78aa78031e09ee00c781ca8031e0ca60ccc805ec4954017b0133005ec59ac017b0d9b005ec395c017b0313005ec05bc017b15c5005ec2074017b0067005ec0cd4017b0333005ec5984017b046f005ec0944017b024d005ec5924017b0e03005ec2084017b1587005ec51dc017b164f02f4401162cd60045800f801161b360045873f8011602660045892a801162cc2004589fc8011612260045825d80116096e004580308011609a600458033801160d060045811f80116097a0045825f8011628ca0045824880116062e0045872b8011606260045842e8011602de00458ae280116103a0045818180116066a004583dd801160efe00458022802f6061600bd808c802f6022600bd8232802f6017a00c7832c8031e018e00d184a180346157e00d182308597a018f016f0063c02e4018f128d0063c12ec018f03010063c553c018f04f70063c0e54018f14ff0063c2c44018f03db0063c0f7400dd00bd8288802f60d1600bd8604802f624aa00bd8262802f6095a00bd832f802f6191600bd860281362008b077f0022c5714008b081d0022c12f4008b0d9b0022c4fe4008b12550022c244c008b04bb0022c12dc008b06a30022c138c008b0a050022c2084008b04290022c06f4008b0c450022c4824008b05090022c113c10bd001f8b358007e066a001f81998007e2cc2001f8ae28007e24aa001f806b8007e017a001f81028007e003e0045823b8011608f20045824e8011627760045823f801160902004581298011604aa004580228031e097200c7825a8031e096200c7840e8031e018e00d1806480346015a00d181848034601a200d5840f803561b6200d5841780356010600d5803f80356086a00d5895080356092600d58220803561e0600d5821480356233a00d585e880356258a05008068c0cd401a302050068c4eec01a30f570068c131401a3065f0068c14ac01a3049f0068c127401a30eff0068c571401a304b90068c12d401a304b10068c207401a303330068c095401a302530068c4fe401a30fe50068c23bc01a30f9b0068c3ac401a3055d0068c188401a307c30068c01f41ded00c9825a80326075200c981d8803260c3e00c982a48189a018f04b90063c12d4018f03010063c3ab4018f03bd0063c0f14018f02b50063c3efc018f08e10063c19dc0c5100458b3580116066a0045800f8011608f6004581998011604aa004581298011609020045805e801162cc2004581028011627760045824e8011601ae004589fc8011624aa0045848980116097600458432801160a560045832f80116098a004587ab80116008a00c780238031e2bc200c780568031e2c2a13b68023c12dc008f03050023c0ec4008f0bc90023c157c09e50045800f801162cd600458432801160d620045855c80116066a0045805e801162cc20045810280116277600458295801160cbe00458262801160c920045824e80116093e004588a4801160636004581998011624aa004586a980116008a0047840f8011e2c36004782a98011e0c560047826d8011e202e0047819b8011e1e7a07748022c007c008b166b0022c2194008b0d530022c5714008b081d0022c1ac4008b0ab90022c0cd4008b00bd0022c5984008b02050022c4eec008b052b0022c197c008b04c50022c1924008b0f570022c0ccc008b02550022c094c008b047f0022c1274008b049f0022c0c6c008b12550022c3f94008b08ef0022c06fc008b0f9b0022c03ec008b0f3d0022c4efc008b0ead0022c3d2c008b12c3026b4007e2cc2001f805e8007e040a001f806b8007e27f2001f892a8007e2cd6001f84898007e066a001f8ae28007e003e0045825c80116013a0045825a8011609620045840e80116008a004781848011e1ec2004780648011e103e004789c88011e1b62004784178011e00fe0047821a8011e25420047846f8011e083e004780f3817f2008b15c50022c12d4008b04b10022c2074008b13f90022c4954008b166b0022c244c008b04bb0022c0cd4008b16610022c02b4008b0e7b0022c0c14008b03a90022c091c008b08210022c23dc008b061f0022c53c4008b0fd709b24007e003e00458358801162cc20045861e80116017a004581028011601ae004589fc8011624aa00458b358011612260045825d80116096e0045819a80116066600458192801162b8a0045825e801162916004583bf801160f5e0045825f80116066e0045873f801160a22004584ad801161d5a00458277801160a9a0045832f8011601a600458af0801160612004587ab801161c320045861980116008e00458063801160962004580cd8011604ce004589c8801161046004581a48011605d2004587eb801161132004581a380116008a00d1806880356061600d583e5803560fae00d58190803561e3200d5827a80356297200d5815780356229600d58a4883d7201a302fb0068c12f401a304bf0068c256c01a30c2f0068c144401a304ef0068c1ac401a3077f0068c1eec01a306a30068c138c01a309a30068c3bac01a3034f0068c3af401a302a10068c195c0ec1) (ReplayFast.packedGroup 3 0x6b10063c197c018f14650063c1314018f04c30063c135c018f143b0063c053c018f08210063c04340ba500458b308011627f20045892a801162cd6004584898011609760045825b80116003e004580308011609a600458033801160d060045811f8011606060045864b80116251a0045825e80116097e00458288801161b360045819a8011602de004580228031e0d6200c782778031e0f1e00c783dd8031e0efe00c782a68031e0cbe00c7870c8031e272e00c783568031e098600c786458031e226600c789b18031e287203668022c05bc008b01330022c02e4008b16610022c4fe4008b12550022c59ac008b09130022c12ec008b04b70022c007c008b00610022c134c008b00670022c1a0c008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4bb0022c12dc008b001f0022c0184008b00670022c1a0c008b15c50022c2074008b04bd0022c12fc008b0d9b0022c39fc008b02b50022c0c0c008b03010022c4a34008b0c970022c08fc008b00450063c02a4018f03070063c0e8c018f03c70063c0ef4018f0a8f0063c13c4018f154f0063c424c018f061f0063c2afc018f00bd0063c14ac018f) (ReplayFast.packedGroup 0 0x22c59ac008b04d30022c5984008b08e10022c4fe4008b12550022c244c008b))))
def a5 : List (Nat × Nat) := [(15,0x1e20e00400104060011), (34,0x65d2e803c41c80e0060027c10808002080f8070011), (35,0x31b17441d00b00578290082039), (94,0x358197438a0f106782f01600af05682a413e08e), (100,0xc680f107282bc082039)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1018030804060606010189fc8040624aa010184898040609760101825b804060a1e0101806880406078e010181de80406098601018b428040610be01018547804060c520101833f804062cea01018aaa8040609ae0101840f80406136a010180b984e0a01a306dd0068c495401a300a90068c1e7c01a301330068c05bc01a312cd0068c124401a305a90068c0f6c01a303e3032540116097a0045825f801160a2200458b358011609a60045800f8011600ce00458030801161b36004581818011627f20045892a8011612260045825d80116096e00458b30801160d060045802280346103e00d1800b8034624e600d18068804060d6201018277804062082010183da804060efe0101832f8040602020105826280416295e010584ac80416057e0105826b804160986010581e38041626ee010580548041601660105806b80416128601058a6882afa020304bd0080c12fc020305110080c13bc0203065f0080c256c02030c2f0080c59ac020306b10080c1dfc020307bb0080c1e3c020307b50080c134c0203124d0080c007c02030d9b0080c49cc020300170080c5984020308e10080c0ad4020303030080c0cd4020313f90080c49540203050f0080c03b4020300a90080c236c020303a30080c0f1c020304c30080c31fc0203088d0080c135c0203031d0080c2244020315550080c250c02030abf0080c0aac28c100ed84ad803b6185e00ed8288803b609de00ed8287803b624aa00ed8059803b602de00ed82d2803b6108e00ed84a9803b607ce06708068c59ac01a3001f0068c366c01a300450068c207c01a312730068c005c01a316610068c4fe401a312550068c244c01a304bb0068c12dc01a300610068c134c01a300670068c1a0c01a315c50068c207401a30e7f0068c0c0c01a303350068c217401a300d10076c14ac01db0d530076c593401db065f0076c02a401db03970076c0e8c01db03c70076c0ef401db04c30076c03b4020302370080c0afc020304f10080c2a3c0203143b0080c40d40203057d0080c11bc0203046d08f1403b62cc200ed89fc803b624aa00ed8b35803b6122600ed825d803b6096e00ed8030803b609a600ed8033803b60d0600ed8181803b6066a00ed80768040612860101855f80406056201018a41804060bba058c8076c14ac01db065f0076c131401db166b0076c134c01db16610076c238401db02b50076c366c01db03030076c4fe401db12550076c244c01db03350076c12d401db15550076c13c401db05450076c53cc01db04a30076c14a401db0c8b0076c0be401db088d0076c135c01db031d0076c053c01db13cb0076c055c00e100d1802280346103e00d18b308034627f200d1892a803462cd600d1848980346097600d1825b80346003e00d180308034609a600d18033803460d0600d1825e80346097e00d186cd803461cfe00d1806380346015200d181e380346077a00d18068803b6295e00ed811b803b612b200ed815f803b6151e00ed8261803b606b600ed8a3884de201a3166b0068c134c01a303350068c1dfc01a305290068c598401a308e10068c571401a3081d0068c0ad401a3001f0068c0c0c01a313f90068c034401db09430076c2afc01db11fd0076c518401db02ab09c54034624aa00d1802280346018e00d1805480346077a00d181e380346074600d181cb803462cd600d1826980346066a00d183bf803460a5200d183dd80346151200d1840f803462cc200d1847080346056a00d1800f80346060600d189fc80346122600d1825a803462aaa00d18278803460a8a00d182518034605f200d18068803b601da0101832f8040609860101864580406111a0101826b80406063a010180a7804062796010180ab801c201db166b0076c134c01db03350076c14a401db001f0076c366c01db12730076c39fc01db16610076c0ad401db03030076c03a401db04c30076c322c01db088d0076c135c01db031d0076c59b401db015b09e5403a6002e00e9825e803a6097e00e98288803a624aa00e98545803a61a8e00e98339803a601aa00e980b6803a602e200e98399803a6224e07e0806ac12f401ab04bf006ac144401ab0a8b006ac19cc01ab0847006ac16ac01ab0155006ac054c1d4100d1817c803462cd600d182a28034609a600d1819a803460a5200d1825e80346097e00d18288803460d1600d18604803462cc200d1815a80346003e00d1818180346098a00d18256803460cbe00d1854580346191600d184468034606ea00d1826c80346090a00d18274803462cda00d180a880346025e00708063c59ac018f077f0063c1eec018f07b50063c5984018f13f90063c4954018f09130063c12ec018f04b70063c007c018f00610063c134c018f00670063c1a0c018f085d0063c366c018f081f0063c49cc018f00170063c12f4018f04bf0063c1444018f0e7f0063c0c0c018f03350063c02cc018f01330063c05bc018f13870063c1f54018f07e10063c1c24018f065f0063c139c018f08190063c12bc018f08e30063c0354018f00d70063c1314018f00d10063c1964018f00c70074c0f1c01d30c2f0074c130c01d3050f0074c322c01d309b5026b4035e096a00d7825d8035e046e00d7811e8035e09e200d78542813da01a304e70068c197c01a307090068c598401a313f90068c495401a3166b0068c244c01a304bb0068c12dc01a300610068c134c01a300670068c1a0c01a30d9b0068c0c0c01a304c50068c196401a300c70068c30bc01a3050f0068403562cc200d58470803562b8a00d5840e80356056a00d58b35803561b3600d581818035627f200d5892a80356128600d5855f8035623fa00d58a3884bb2018f13f90063c4954018f166b0063c244c018f04bb0063c031c09ed00d18262803462cd600d1826980346066a00d1852d80346257e00d186458130a018f166b0063c366c018f06590063c30bc018f16610063c2384018f02b50063c0c0c018f05450063c07a4018f15550063c15c4018f0eb70063c008c018f04e10063c07d409b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x45840e801162cd60045800f801161b360045873f801162cc20045826980116056a004581818011627f20045892a8011612260045819a801160666004580228040605c201018302804060aaa010187ba804060f5e0101867380406082a0101820c804060826010187b4804060a5601018358804061aa60101832f804060d020101808080416098a0105861580416020a010f80548043e078e010f82618043e057e010f8b428043e133e010f811b82a3a020b052b0082c197c020b04c50082c1b74020b01330082c5934020b12cd0082c207c020b023f0082c582c2bf901018295804060cbe01018b35804061b360101819a804060666010187b4804060dba01018362804062cc20101826980406056a) (ReplayFast.packedGroup 2 0x44e27f2011384a18044e28e20abe8087c005c021f016d0087c05c4021f07330087c449c0fc1010586048041609b201058645851e2020308e10080c0ea4020303030080c4fe4020312550080c244c020304bb0080c4a34020314770080c43dc02030461005e401162b8a))))
def a6 : List (Nat × Nat) := [(34,0x1974ba00f1072038018008002080f8070011), (99,0x1ac0cba5d00a083c41c80e00600278108080030810407c011), (104,0xd620c004001fc0dc06102a014009e04502080f8078038), (106,0x76a32e87142fc08003f81900bc04f02080f806e01f), (107,0x32f17e4aa811e07f82fc15e05e010007c01c004), (116,0x76a3811974ba01c504001fc0c806102f014009e04101f00dc03e011), (118,0xd5e5540a083901c008404001fc0c806002f015009e04101f007c01c004), (128,0xd6065d0e283c41c80cf057827c13a08402080e4062011), (130,0x73f07f03c41c80d406783141800b004201f80f0011), (135,0x70232e955038a17f03701840a004f01f008003e011), (137,0xd6065d2fc07141e20cf0578264082031)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6830063c1634018f05db0063c1184018f0d9b0063c031c026b04ef009ac14442cdd011382178044e0e5a011382518044e03c608de8063c59ac018f001f0063c366c018f00fb0063c5984018f13f90063c4954018f09130063c12ec018f04b70063c0184018f04d30063c019c018f06830063c0114018f04b90063c0cd4018f03030063c12d4018f09430063c2afc018f14830063c187c018f03a90063c5714018f04b10063c2074018f05db0063c0ccc018f00cf0063c5a24018f04610063c0c04018f0c970063c215c018f03bd0063c0e54018f00a90063c02cc018f00bb0063c04cc018f166f0063c43e4018f0aa50063c1444018f14650063c0c5c018f03130063c1a2c018f0c090063c031c022704d90089c194c022712810089c2084022704290b274031e2b8a00c7840e8031e09a600c7892a8031e180a00c784bf8031e0c7600c780868031e09c600c78aa18031e062a00c78af182082008b16610022c59ac008b04d30022c0ad4008b001f0022c019c008b00610022c366c008b03030022c4fe4008b12550022c244c008b04bb0022c12dc008b03350022c0ccc008b0e7f0022c0114018f02550063c17cc018f07a30063c2194018f0ab90063c2384018f09590063c4934018f052b0063c1b74018f065f0063c04bc018f03090063c2444018f05250063c031c0227128b0089c4c1402270113009ac13d4026b08e502794044e096a0113815a8044e0606011389fc8044e24aa011384898044e09760113825b8044e066a011381998044e02260135840f804d600fa01358278804d60d5201358b3a8217a018f02b50063c1314018f00c7009ac0214026b0081009ac55540961012f8295804be0cbe012f826b804be076a012f8b35804be27f2012f892a804be2356012f815f804be0986012f81e3804be2712012f8099802a2008b166b0022c134c008b001f0022c019c008b00610022c0c0c008b13f90022c4954008b09130022c12ec008b04b70022c0cd4008b16610022c0114025f03090097c0e0c025f06830097c14ac025f04150097c1064025f065f0097c0404025f04b10097c13d4025f04f30097c12d4025f09310097c520c025f0f5d0097c3bec025f01a7094840406066a0101820c80406082a0101815a8040600ce01018030804060606010189fc8040624aa0101848980406018e01018080804be0226012f84a1804be157e012f8a96804be1262012f8a4183d72022703090089c4fe4022712550089c244c022704bb0089c5554022704f70089c01fc0227151f040f404062b8a0101840e8040600ce01018030804060606010189fc8040624aa010184898040609760101825b80406066a010181998040600fa0101804180406103e010180d380406251e0101825a8040609e2010185fb804062cea085e8063c0ad4018f03030063c4fe4018f04c50063c0224018f00850063c0204018f081f0063c5554018f14770063c55bc157d00458b358011609a60045800f8011600ce00458030801160606004589fc8011624aa004584898011609760045825b80116066a00458b3080116008a00c782588031e09ea00c782798031e096a00c78a418031e2d1200c782178031e09ee00c781d48031e018e01018295804060cbe0101826b8040602020113820a8044e2d0a011384988044e0986011382788044e078e01138b43802a20203166b0080c0cd40203001f0080c0c0c020304d30080c4fe4020312550080c244c020304bb0080c12dc020300670080c0114020304f30080c5a24020316610080c0184020304f50080c031c0203052b0080c197c020304d70080c1ac4020304b10080c520c020304f70080c0ea4020304b50080c366c020303250080c1a0c0203085d0080c1b74020301010089c4c04022704f10089c0ef4022700a90089c04cc022714190089c36e4022707ab0089c0afc2a7901018295804060cbe0101835880406085e0101819a8040609a601018b4480406056a01018262804060202011382948044e2b62011389c58044e0afe011381528044e12c20c1a8080c1b740203052b0080c197c020304d70080c0cd4020303330080c09440203024d0080c380c020315870080c05cc02030db90b064031e09a600c7815a8031e066a00c781c18031e0efe00c783d78031e0a5200c784708031e2b6200c78a308031e2bd600c781558031e055e00c789c58031e183600c7815d8258a008b166b0022c134c008b001f0022c0c0c008b13f90022c4954008b09130022c12ec008b04b70022c0cd4008b16610022c0114018f03b50063c031c02030f750080c1ebc020304150080c10640203052b0080c197c020304d70080c5a2402030d8d0080c43dc020316850080c4914103500c780228031e076a00c781d48031e073600c781828031e2cc200c78b358031e09a600c7815a8031e003e00c780338031e060600c789fc8031e24aa00c784898031e097600c7825b8031e066a00c78063804060a560101832f8040609ae01018b44804061b1a010183138040621ee01018aaa80406251201018a378040628660c8a8063c0114018f03b30063c2084018f03a90063c59ac018f04d30063c007c018f03030063c4fe4018f12550063c244c018f04bb0063c5984018f01130063c13dc018f12890063c59ac018f04d30063c5984018f02b50063c007c018f00450063c0ea4018f03b30063c2084018f01130063c5554018f03b50063c0e6c018f04bd0063c12fc018f05110063c031c020304ef0080c15340203065f0080c44cc0203143d040d4031e2cd600c7819a8031e003e00c781818031e09a600c7825e8031e097e00c782888031e0d1600c780228031e076a00c783bf8031e020a00c78b308031e056a00c781d48031e076600c784108031e022600c78aaa8031e2b8a00c7840e8031e020200c7840f8031e0f7600c783c78031e073600c786cd8031e1cfe00c7892a8031e018e012f8095804be09ae012f8a1a8206a025704bd0095c12fc025705110095c197c02570a8b0095c351c025706730095c043c2a41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc781998031e019e00c78b448031e2b8a00c782588031e103a00c7815a8031e1b3600c7892a8031e11c200c780898031e0c4200c781de8031e015200c780ac8031e02de00c78063804d60cbe0135826b804d6098a013580a7804d60cb201358452804d615c60135844d804d6185e013580b0804d6098601358273804d612c204e08063c5984018f166b0063c0ccc018f03350063c134c018f00450063c007c018f13f90063c12e4018f04b50063c2afc018f00cf0063c0c0c018f09430063c520c018f061f0063c0ea4018f12550063c0ad4018f15c50063c12c4018f081d0063c2384018f01130063c1884018f03bd0063c02a4018f00b30063c244c018f04bb0063c12dc018f00610063c019c018f) (ReplayFast.packedGroup 2 0x26b042f009ac1054026b0413009ac1654026b08ad009ac4acc026b0c1b009ac0a94152d00c780228031e097200c78b358031e066a00c78b308031e003e00c781818031e27f200c7825a8031e128600c782698031e157e00c78a418031e0c3e00c781d48031e085e))))
def a7 : List (Nat × Nat) := [(34,0x19741e20e00600200082011), (99,0xd600fe07883901c00c00420200082011), (128,0x3b59974ba01c5078833c15e08502080fc062011), (137,0xee05d82c015e0ad054827411c084), (149,0x3b51974ba01c504001fc0c806102a014009e03e01d808003e011), (151,0x35884041f00f1072830010006102f014008203e), (154,0x2fc03c41c80c505e02c015e0ad0548214058028)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa30063c031c02a704d700a9c0b7402a714bb00a9c130c02a7015d00a9c284c02a7012d00a9c04c402a710990541403a600f200e98b35803a6003e00e989fc803a6008a00e986be803a6096a00e9825c803a61b3600e9892a803a6122600e9825d803a6096e00e98b30803a62a0600e9878e803a624e600e983bf803a60f7600e983da803a6187a00e9825e803a6097e00e98288803a60d1600e98604803a61cfe00e98a29803a6014200e9819a803a60cbe00e986a3803a601d2015385418054e025a01538b368054e1426015382478054e297204ac803cc59ac00f3001f003cc4fe400f30045003cc35f400f304b5003cc12e400f30d9b003cc495400f30913003cc12ec00f304b7003cc598400f31503003cc3c7400f31273003cc005c00f3077f003cc30f400f304bd003cc12fc00f30e7f003cc571400f31453003cc207400f30333003cc0cd400f30337003cc028400f30061003cc0c0c00f3085f003cc112400f30137003cc13dc00f3007900a9c0b3402a7022d00a9c510402a70c8d00a9c3afc02a7054100a9c3b0402a708c500a9c208402a7137900a9c306c02a7073100a9c135c02a7048700a9c04b402a7094900a9c1f5c02a712ed01b0404de0452013789b2804de2d1a0137863c804de0836013782138237a00f313f9003cc495400f3166b003cc244c00f304bb003cc12dc00f3001f003cc217c00f30045003cc35f400f304b5003cc12e400f30d9b003cc598400f31503003cc3c7400f31273003cc005c00f307bb003cc30f400f304bd003cc12fc00f30e7f003cc571400f31453003cc207400f30333003cc0cd400f30337003cc028400f30303003cc151400f300fb003cc01e4026f04f1009bc4e3c026f00eb009bc3f5c026f0731009bc4de4026f012d009bc05b4026f04c5009bc135c026f12ed09b1401e627f200798b30801e62cd60079800f801e6060600798022801e61b3600798199801e6066a0079819b801e61afa0079825a801e609720079892a801e612260079825d801e6096e0079842f801e60a8a0079807d801e62a060079878e801e624e60079800b801e60f6a0079825e801e6097e00798288801e61cfe00798a29801e6014200798030801e600f201378277804de2082013784ad804de06aa013781a2804de06ca01378a1f82a0a00f3166b003cc007c00f313f9003cc011400f30d7d003cc12d400f304b9003cc366c00f31255003cc244c00f304bb003cc12dc00f31661003cc540c00f30f1d003cc49cc00f3077f003cc130400f30c3d003cc571400f31453003cc207400f3045d003cc029400f30303003cc0cd400f30079009bc1314026f04d7009bc28a4026f04c3009bc0b5c026f0d8106c3403ee089200fb83bf803ee187a00fb819a803ee05ba00fb8a5d803ee055200fb8802803ee1e8a00fb8646803ee0f9600fb843e803ee087e07a08063c007c018f13f90063c0114018f0d7d0063c12d4018f04b90063c12f4018f04bf0063c198c018f166b0063c366c018f12550063c244c018f04bb0063c12dc018f16610063c540c018f0f1d0063c49cc018f00170063c39fc018f03330063c0cd4018f03370063c0284018f166d0063c053c018f012d0063c05cc018f06ff0063c153c018f15af0063c3adc1e4500798b35801e60a8a00798022801e608920079800f801e627f2007986be801e6096a0079825c801e61b360079892a801e612260079825d801e6096e00798b30801e62a060079878e801e624e6007983bf801e60f76007983da801e6097a0079825f801e60a2200798345801e618120079873f801e628a600798050801e6066a0079832f801e61a8e00798074801e6150600798096801e62cda00798509801e6091e0079826c801e6296a04ac8022c007c008b00610022c59ac008b0d9b0022c0c0c008b03350022c0ccc008b16610022c0c04008b15c50022c4fe4008b12550022c134c008b02b50022c011400f304b9003cc12d400f304b1003cc250c00f30abf003cc207400f30461003cc520c00f31689003cc033c00f3061f003cc0ea400f300c7003cc1edc00f3047f003cc095400f3047d003cc11ec00f305f3003cc1e8c00f30679003cc227c00f30b1d003cc2b9c00f308e1003cc239400f3069d003cc09a400f302fd003cc367c00f301ed003cc113c00f30395003cc02a400f308df003cc4e3400f300bb003cc2d7400f3023f003cc5a5c00f30079007dc15fc01f702f1007dc0cac01f70611007dc06e40ac500c780228031e097200c78b358031e066a00c78b308031e003e00c781818031e27f200c7825a8031e128600c782698031e157e00c78a418031e0c3e00c781d48031e066600c780678031e2d1200c78ae28031e096200c7840e8031e08c200c7815a8031e00ce00c780308031e1b3600c7892a8031e026a00c784708031e018e00fb8089803ee0a5600fb8358803ee0c4200fb832f803ee01f6013781de804de09ae01378054804de026601378a0c804de259a01378a59804de021a08208063c59ac018f04d30063c5984018f03350063c007c018f03030063c0184018f00670063c0114018f04b90063c12d4018f13f90063c250c018f0abf0063c5714018f04b10063c2074018f04610063c04d4018f08e10063c4954018f09130063c12ec018f04b70063c1a0c018f14830063c187c018f03a90063c176c018f03330063c033c018f02b50063c366c018f00c7009bc08fc026f0237009bc207c026f0621009bc005c026f03bd009bc02a4026f0841009bc02cc026f15af009bc1904026f013700a9c1c2402a7081900a9c12bc02a708e300a9c054c02af015500abc2a1402af031900abc055c02b7138d00adc19c402b7070f07804055e066a015783e88055e1f12015782948055e2bd6015781558055e2cae015781578306a02ab033500aac0ccc02ab078100aac030c0ce10153840f8054e0242015383998054e1506015385898054e0e1e0e0a809bc1fbc026f15c5009bc2074026f05db009bc1184026f04d3009bc59bc026f04ef009bc21740c29) (ReplayFast.packedGroup 3 0xc7861e8031e003e00c789fc8031e1afa00c7825a8031e097200c783bf8031e00f200c780a98031e1b3600c7892a8031e122600c7825d8031e096e00c78a818031e1e3a00c789398031e0f7600c783da8031e097a00c781998031e066e00c78a298031e014200c780748031e098a00c782618031e018e015b83848056e1032015b82578056e02ae015b80b68056e18b6095080abc005c02af07d500abc238c15050153816b852e2018f166b0063c14f4018f001f0063c4fe4018f00450063c35f4018f04b50063c12e4018f0d9b0063c4954018f09130063c12ec018f04b70063c5984018f15030063c3c74018f12730063c1ed4018f0e7f0063c0ccc018f03350063c0cdc018f14530063c0284018f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7825c8031e1b3600c7825d8031e096e00c78a818031e1e3a00c789398031e002e00c783da8031e097a00c7825f8031e0a2200c7873f8031e066600c7819b8031e28a600c780508031e00ce00c780638056e09de015b81ae8056e2082015b81a18056e06be015b81a98056e287e0a828074c3a8c09e100c78b358031e066a00c780228031e2cc2) (ReplayFast.packedGroup 1 0xc78b308031e2cd600c7819a8031e27f200c7892a8031e122600c780228031e003e00c786be8031e096a00c7861e8031e00f200c780748031e1666))))
def a8 : List (Nat × Nat) := [(34,0x1e20e00600200082011), (60,0x6b007883901c00ac0420200082011), (99,0xd600fe07883901c0084040010406e011), (116,0x32f18d41dc0c506082bc15a03a), (125,0x6b032e87141fc0f907883901c00ce06082d81600af05602a4120084), (155,0xe283c41c80c105b82bc152084), (169,0xfd07883b81c80d4062830415a084), (170,0x38a0e003001680ac005), (171,0x15f823c05e02780f8076037010007c022004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d861e804b627f2012d892a804b61226012d825d804b6096e012d819a804b60f72012d83bf804b6186a012d80b2804b60932012d8096805c6015e01718165805c62c4a01718a92805c612aa01718a56805c6243e017180e9805c6103e01718189805c610420171800b805c613fe0171874e805c60d46017185c18185a02cb15c500b2c207402cb030900b2c01fc02cb0b3500b2c0704103d012d825e804b6097e012d8b35804b60f6a012d829e804b6077a012d8ae2804b6103a012d8267804b6003e012d892a804b60932012d8057804b60166012d805d804b6025a0165840f80596002e016589a5805960c82016582d2805960b4e016583ea8059605e20165801180596224a0165892b8059601460165846482082025b04d30096c1dfc025b0c350096c12f4025b04bf0096c14f4025b02790096c133c025b03330096c0704025b16270096c4444025b00a30096c2084025b07450096c1a54025b066f03514030e072a00c3805d8030e015e00c381de8030e24aa00c3833e8030e0e8a00c3842c8379a01470d470051c4264014704c50051c0574098500a18057802860a7a00a189fc8028624aa00a1848980286097600a18199802860cfa00a183a2859ca00f308e1003cc080c2405004587de801161fbe0562800fc4fe4003f1255000fc59ac003f0913000fc12ec003f04b7000fc0cd4003f0333000fc5984003f0325000fc007c008b03030022c366c008b0045003cc028c00f30d7d003cc028400f31453003cc0cdc00f304b5003cc12e400f304bd003cc12fc00f300790061c0c6c0187049f0061c1274018713bb0061c11f4018708650061c2ae4018711490061c5a3c0187055d0061c41f40187052b0061c1ac401870d530061c1b74018706810061c0c8c018709590061c0b5c018708330061c4ef40187065f0061c365c098500798022801e62b8a007989fc801e624aa00798b35801e612260079825d801e6096e0079800f801e628a60079840e801e608ba007986cd801e606660079819a801e6066e00798181801e62cc20079861e801e602ca0079803c8030e0c0a00c382aa8030e1eea00c3820b8030e082a00c3872f8030e0aba00c380528030e2d3e00c387b58030e10be00c3816b85502014b0c3d0052c0924014b02450052c15b4014b056b0052c1284014b05250052c1214014b0489060d401e62cd60079800f801e627f200798022801e61afa0079825a801e60972007986cd801e624aa00798489801e609760079825b801e62cc200798a29801e602ca0079878e801e624e60079800b801e6187a0079873f801e62b8a0079840e801e606660079819a801e6066e00798052801e6014200798181801e600f200c382958030e0d6200c3832f8030e02e200c381668030e045a00c381328030e0a8200c384108030e04d600c386c68030e01d200c38a5c8030e02c200c38061804b60986012d875e804b6025a138880b8c01e402e3052b00b8c197c02e306b100b8c59ac02e3001f00b8c4fe402e3004500b8c35f402e304b500b8c12e402e30d9b00b8c495402e3091300b8c12ec02e304b700b8c598402e3145300b8c059402e30f1d00b8c49cc02e3001700b8c30f402e304bd00b8c12fc02e30e7f00b8c0ccc02e3033500b8c0cdc02e3006100b8c0c0c02e315c500b8c131402e3017100b9c13c402e700e900b9c4e3c02e7085f00b9c03ac02e7013700b9c13dc02e7073100b9c152c02e7012d00b9c135c02e710f900b9c5aa402e7068d00b9c0b7402e714bb00b9c401402e70f2101b1405c600f201718295805c60cbe01718262805c627f20171892a805c62cd601718489805c609760171825b805c6003e01718022805c628a601718361805c6103201718257805c60d62017186cd805c62cc2017180b2805c61e3a0171800b805c61afa0171825a805c609720171825e805c6097e0171873f805c62b8a0171840e805c606660171819a805c6066e01718052805c6014201718051805c602a60171827b805c626ca01718075805c61fae01718061805c6025a0171887c805c60d1a01718976805c61e420171816e805c6297604c28061c354c018703350061c0ccc018712550061c53ec018700c3096c405961b360165819980596066a0165819b8059627f201658b418469202a7039500a9c151402a7052b00a9c197c02a704c500a9c12f402a704bf00a9c0ccc02a700c700a9c01d402a7007b00a9c04b402a70eb300a9c3334154900c7800b8031e0c8200c783998031e0fc200c7801184d3200f31661003cc30f400f3001f003cc4fe400f30045003cc35f400f304b5003cc12e400f315c5003cc495400f3166b003cc244c00f304bb003cc12dc00f31453003cc207400f30d9b003cc0c0c00f30335003cc1dfc00f31503003cc3c7400f30017003cc49cc00f300790063c2ccc018f01530063c03a4018f053d0063c031c02cb02cd00b2c08b402cb054100b2c058402cb04f700b2c3af402cb149100b2c0abc02cb07d706fa4058610420161829e805860a8a01618589805860e620161803a805860e7e0161839a8058605f201618193805860ade016180f7835ea02b7125500adc171c02b70aeb03514031e2cc200c78b358031e066a00c789fc8031e24aa00c784898031e008a00c7800f8031e1afa00c7825a8031e187a00c7803c8031e01d200c7825c8031e0efe00c780a98031e166600c786cd8031e097600c7825b8031e2a0600c7878e8031e24e600c7800b8031e0f1e00c7825e8031e097e00c782888031e1cfe00c78ae28031e28a600c7840e8031e066600c7819b8031e014200c780518031e00ce00c780638056e09ee015b89b28056e01d6015b87eb8056e02b6016182778058606ba016181a18058606be016181a980586287e0161883b805860c82067080adc14f402b7078f00adc1ed402b7125500adc056c02c304c500b0c130c02c3015d00b0c04c402c305c700b0c2bac0d4501318096804c602620161884c84a1202b704bd00adc12fc02b7125500adc197c02b7139b00adc04b42be9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1718061805c601be01718070805c6257e017180b8807b603fe01ed80b9807b60c4e01ed80dc807b6104201ed8862807b61f2601ed831e807b610b2052280dcc0a64037301c100dcc441c0373110d00dcc06c4183901738230805ce066a017382ed805ce2cb2046480b8c0e5402e303a900b8c0a6402e315c500b8c207402e301c100b8c02ec02e300b900b8c0ef402e308e100b8c09e402e30c3d00b8c18a402e311ff00b8c599c02e3056300b8c189c02e302ed00b8c080c02e3007900b8c1cfc02e308b700b8c180c02e302f900b8c3f7c02e3047300b8c237c02e3057100b8c10a402e30c570798404b62cd6012d829e804b62b8a012d840e804b6003e012d8269804b604f2012d8267804b62cc2) (ReplayFast.packedGroup 2 0x5c6072a017181d4805c62b8a0171840e805c609a60171819a805c62caa017180e0805c6186e0171811d805c62c4a0171813c805c6053201718b13805c6215e0171805d805c6017201718057805c60a7a017181de805c611c201718267805c6066601718180805c627f20171892a805c60146))))
def a9 : List (Nat × Nat) := [(15,0xf10700200082011), (34,0x3781a80cf06382d814009f04e826011c084), (60,0xf1072033c1960ba05782b0152084), (80,0x17e4aa81c50a082d80a004f02080ec060011), (81,0xd5e5d02aa84e81fc0fc05d00f807803b), (82,0xf107203401820b0057828411c041), (97,0x5540a082e816c050027811408203e01d80dc060011), (99,0x32e95f838a11e030813c07c03b01b808003e011), (150,0x3581974ba00f1072030010808002080ec060011), (152,0xba016105d02100f406102780f807803b010007c032004), (169,0x6b132e95f838a0fe04001840a004f01f00f007603801b808003e011), (173,0xd6065d0e285800fa061027810403e019), (176,0xba01c508003fc1f80ee05f02c015e0ad04f02600bc04101d80dc03e00e), (178,0x2e803841a80cf042010407e03b), (184,0x3581abcbf05d00e285041e20e4070830015e09f042010407c03b01b80c0022004), (185,0xe283c41c80de06a033c1600ad054827c13a084), (220,0x6b00e283e01c20d406782b413e09d04c823810802e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a50157c189c055f10c50157c1d44055f070d0157c1a8c055f01ed0154c381c055303c7026140a9611c202a5813c80a96040602a5862380a9626a2058c8134c12f404d304bf0134c207c04d315c50134c207404d304d30134c133c04d313f90134c495404d309130134c12ec04d303350134c116404d3021f0134c091c04d30e690134c08dc2b3d0247840f8091e2b8a0247840e8091e27f20247892a8091e0b4a024782d38091e05e2024783038091e0852024785898091e09ee10c4810fc134c043f08e1010fc09e4043f04cf010fc30f4043f0335010fc080c043f1351010fc128c043f134b010fc0794043f01e3010fc1694043f0c1b010fc237c043f02f1010fc098c1e6901f58171807d60efe01f58269807d627f201f5892a807d6122601f580fa8087e09e2021f825a8087e043e024788628091e03a61240810fc0cd4043f0203010fc520c043f01e1010fc149c043f0079010fc2a5c043f0691010fc0aac0f9501f582a2807d609a601f58267807d608b201f58117807d6086a01f589e7807d6254201f589a5807d611be01f582d2807d60b4e01f580f3807d605e201f58176807d60c0e01f5821d8087a03df001500f7c59ac03df04d300f7c598403df08e100f7c571403df081d00f7c007c03df027900f7c133c03df0c3d00f7c4fe403df125500f7c244c03df033500f7c42bc03df01c100f7c1a4c03df029900f7c595403df0c3700f7c188403df04f100f7c0c2403df023b00f7c444403df04b500f7c126403df082100f7c2c9403df004500f7c02bc03df00b100f7c02d403df08b700f7c04b403df062700f7c431403df089900f7c1a5c03df068900f7c238c03df08190257404b60406012d80b9801e2002b15c5000ac2074002b001f000ac59ac002b04d3000ac09e4002b0335000ac5984002b13f9000ac4954002b012d000ac12e4002b0243000ac12d4002b00b1000ac005403df081f00f7c07bc03eb02cb00fac0a5c03eb05f100fac589403eb095500fac50c403eb14ad00fac074c03eb031300fac187c03eb082100fac43140bf501ef8b35807be099e01ef892a807be025a01ef829e807be002a01ef86d8807be048601ef8059807be103e01ef800b807be0c8201ef805d807be016e01ef805a807be015e01ef825c807be096a01ef81de807be2b8a01ef840e807be09a601ef8b30807be187a01ef800f807be066a01ef8199807be27f201ef8134807be0c3e01ef80b8807be103601ef80fa807be0c4e01ef81d8807be2c0a01ef8123807be186a01ef80f780a96268602a5805180a962b5a02a5825f80a960c5e02a583df80a960fa602a5835080a9607d202a581f580a960d2e02a5830d80a961c0e02a5832880a96218a02a581888314203df125500f7c59ac03df033300f7c133c03df001700f7c396403df04d300f7c598403df08e100f7c30f403df02a100f7c07fc03df0ab500f7c07a403df057100f7c31b403df01ef0152c237c054b04dd0152c306c054b00230152c34dc054b025b0152c1694054b02ed0152c1584054b00df0152c0b8c117d02a1892a80a860c5202a18b4980a8601be074a80fac14f403eb04d300fac238403eb027900fac133c03eb0c3d00fac0cd403eb020300fac520c03eb01e100fac149c03eb044300fac18a403eb007900fac15c403eb05eb00fac142c03eb0b8300fac0aac03eb0c1b00fac07d4054308df0150c0a84054b0c350152c1194054b026d0152c0a4c054b066b0152c1074054b02e70a2e40a860a7a02a183e880a862a8602a1805181d3202e300af00b8c495402e3166b00b8c0ccc02e304cf00b8c207c02e3001700b8c396402e300b700b8c02d402e300b300b8c571402e3081d00b8c007c02e304d300b8c09e402e3166100b8c4fe402e302d500b8c0a5402e3026b00b8c189c02e303b100b8c581402e301710150c30d4054309550150c162c054303130150c074c054308210150c4314054308bf0150c1a5c054309910150c037c054315ad0150c0c74054305ed0b49409ae0a4e05328134c59ac04d304cf0134c495404d3012d0134c14f404d300150134c36c404d302430134c02cc04d3081f0134c005c04d306410134c02ec04d300b10134c02bc04d304b90134c12d404d303bd0134c134c04d316610134c238404d3001f0134c0ccc04d305450134c0ea404d315af0134c163404d307ef0134c311c04d306270134c581404d301ed0134c206c04d302490134c028c04d315ad0134c1f4c04d306a10134c381c2025024980578092624aa0249800b809261cb2024980598092601860249806f85722048f053d0123c0cd4048f03330123c1f44048f02510123c0934048f15430123c028c048f11ad0b53407b6099e01ed800b807b62b8a01ed840e807b609a601ed813c807b627f201ed892a807b605aa01ed814a807b602e201ed861a807b612aa01ed82c5807b6062601ed80e9807b6104201ed8862817ea02e3154300b8c2e0c2bdd001580968005604860015805d8005601720015805780056097200158b35800560a7a001581de8005609a600158b308005611c200158ae280056103a0015800f8005604f20015826780056066a001581998005624aa001588578005603820015814c800562c4e00158b2a800562c4a0015861b8005625e20015811d800560c3e001581d480056072a001580b88005600260015800a807b601ca01ed8073807b60e8a01ed895f807b6280201ed884c807b6014601ed89ae807b60c5e01ed8885807b6197201ed843a807b605de01ed8202807b6120601ed869c807b60e7e01ed81ff81cd202e3012d00b8c12e402e3166100b8c571402e3081d00b8c59ac02e304d300b8c007c02e3033500b8c595402e301c100b8c30dc02e3023b00b8c187c02e3053d00b8c4bc402e3029900b8c090c02e300af00b8c12d402e308e100b8c09e402e304cf00b8c30f402e3033300b8c4fe402e3125500b8c396402e3017100f6c1f4c03db110b00f6c22fc03db02ef00f6c011403db10c500f6c22dc03db020300f6c05cc00f1) (ReplayFast.packedGroup 3 0x27900f9c133c03e713f900f9c495403e7091300f9c12ec03e7033500f9c567c03e704c500f9c351c03e701e700f9c13dc03e7035900f9c4c0c03e700af044c4079e08b201e7821a8079e254201e7846f8079e03ce01f3862f807ce03e6025b860d8096e04b60269861c809a61e72026987e0809a60a060269823a8396a03eb04bd00fac12fc03eb166b00fac133c03eb07b900fac1e3c03eb01ef00fac207c03eb001700fac005403eb15c500fac207403eb04d300fac007c03eb13f900fac495403eb091300fac0cd403eb033300fac598403eb049900fac22fc03eb00af00fac02c403eb00b300fac0b8c03eb05a100fac0b9c03eb162f00fac07d404d302690157c13c4055f04b50157c187c055f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f381cf807ce188e01f380f98096e09e2025b825a8096e2606025b83148096e0c4e025b80578096e1706025b83a881a8a03e7166100f9c59ac03e704d300f9c238403e701f500f9c0c2403e70c4700f9c0e7c03e701ef00f9c207c03e7008900f9c020c03e7001f00f9c1dfc03e70c3500f9c12f403e704bf00f9c005403e715c500f9c207403e7) (ReplayFast.packedGroup 1 0x1f38b35807ce099e01f380f7807ce103e01f3800b807ce002a01f38269807ce2cc201f38470807ce27f201f3892a807ce122601f380fa807ce0612))))
def a10 : List (Nat × Nat) := [(10,0x1ac0ba00f1072030010808002080ec060011), (150,0x1c507883901bc0d4067832c1740af054827c13a084), (184,0x35817e0ba014107e83c41dc0c005b827810004101f00f0060011), (243,0x38a0e406f03501a00cf05f02ec16e0af04e8210074036), (246,0x6b02fc174038a11808803f41e20e106002a009004101b80c003e011), (247,0x1ac0ba00f1072030013e0840400104060011), (249,0x1ac0cba5d007883901800840400104060011), (271,0x32e871423c0f107203841800bb05782a411808401f008003e00e), (291,0xc6c5d008f03841780b6054027811805e02080f801c009), (292,0xaa814106782e816c04f022810407c03b01b80c003e011), (309,0x4001e20ee06802dc15e0a9), (336,0xbf055409604a023c11006782b013c080027810407c030014804401c004), (338,0x7883901c20cf06283001740b605782a413c084), (340,0x3b583f01f0050026811408203e018008002200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b58059806d6097201b58269806d61eea01b5861a806d60c6201b58267806d6066a01b58199806d624aa01b58101806d6019e01b580da807a6103e01e9800b807a60c8201e980f1807a60c3e01e98061807a6075201e98ad7807a62b5a01e981f4807a607d601e9838483c9203c7044306c8406d6040601b581de806d6017601b5805c806d62b8a01b5840e806d604f201b58b13806d628b601b5830f806d6018601b58a338028a00e707af0039c12e400e704b50039c0cd400e704150039c105c00e704cf0039c54ec00e70f750039c155400e706310039c571400e7081d0039c134c00e713f90039c495400e709130039c12ec00e703330039c116400e706930039c08dc00e706070039c207c00e701b50039c005c00e70c1d0039c168c00e7007300f1c189c03c710c500f1c1d4403c701d300f1c0a3403c7153f00f1c48e403c700c100f1c20bc03c70e690123401ce2b8a0073840e801ce082e0073820a801ce08b200738303801ce05e200738349801ce103e0073825c801ce24aa00738101801ce019e00738b45801ce092e0073830f801ce1626007380e9801ce089e120a800ac5714002b081d000ac59ac002b04d3000ac5984002b0c3d000ac007c002b0335000ac4fe4002b08e1000ac005400e703030039c01cc03c704b900f1c12d403c7094300f1c2afc03c7148300f1c044c03c702a500f1c0a6403c7165500b9401ce2cc2007389fc801ce24aa00738b35801ce12260073825d801ce096e00738269801ce002a00738030801ce00ce00738341801ce060600738ae2801ce103a0073800f801ce03d2007380398078e09e201e380f08078e096a0abe8039c07a400e704bd0039c12fc00e7166b0039c1e3c00e716610039c4fe400e712550039c244c00e704bb0039c12dc00e704d30039c005400e700610039c019c00e706830039c0c2400e703030039c238400e715c50039c207400e7001f0039c09e400e704cf0039c30f400e703350039c08d400e702370039c128c00e7022f0039c207c00e702f90039c39a400e701990039c363400e70abf0039c36b400e710f70039c555400e701b30039c196c00e700b30039c01d400e700a90039c0e5c00e501b383bf806ce186a01b38ae2806ce103a01b389fc806ce24aa01b38489806ce097601b3825b806ce05da01b38589806ce03a601b3890a806ce222e122280ccc30f4033308e100ccc128c0333077f00ccc30d40333027900ccc0794033301e300ccc306c033308df00ccc06cc0333026300ccc3cd40333026d00ccc066403df07cb00f7c0aac03df025700f7c1e9c03df0c5700f7c307403df048702bb407a6097a01e9825f807a62cd601e983c7807a60f6a01e98b30807a627f201e9892a807a6122601e9825d807a6096e01e98269807a6002a01e98030807a600ce01e98341807a6061201e9800f807a6285601e98181807a62b8a01e9840e807a6099e01e9819a807a6077a01e9829e807a603c201e986c6807a6157e01e98a8c807a6269201e980f6807a6103e01e982c6807a6002e01e98734807a603d201ef8636807be03de01f38054807ce1f3e01f380e98490203df00b300f7c02ec03df05a500f7c028c03df0023026e407b60a7a01ed8181807b609a601ed8267807b627f201ed892a807b6122601ed825d807b6096e01ed80e0807b6251a01ed8a35807b609ee01ed8900807b6098a01ed826b807b623f604c280f0c134c03c3077f00f0c30d403c308e100f0c09e403c30c3d00f0c0cd403c3168900f0c4d4403c300dd00f0c163403c3148300f0c078403db052700f6c110c03db007900f6c15c403db05eb00f6c142c03db026d00f6c0aac03db0fc300f6c1f2c03db0c2500f6c107403db025900f6c24cc03db086d00f6c10dc112500dd83bf80376186a00dd84708037604f200dd861e80376038200dd894680376025a00dd888880376008a08b6800ac59ac002b04d3000ac5984002b08e1000ac5714002b081d000ac133c002b0c3d000ac007c002b0335000ac0ccc002b0301000ac4954002b0015006ec07bc01bb081f006ec005c01bb01f3006ec12e401bb0243006ec188401bb04b5006ec02bc01bb0e59006ec08dc01bb01ed006ec0c2401bb00cf006ec022401bb082f006ec19dc01bb0627006ec0a4c01bb04c5006ec18a401bb07d3006ec037404d30d470134c0f1404d303910b4a407b62cc201ed8b35807b6066a01ed800f807b609a601ed800a807b603e601ed8310807b6046e01ed8267807b603de01ed840f807b6002e01ed892a807b6066601ed8121807b6015e01ed872c807b6016601ed8058807b6097201ed825a807b62b8a01ed840e807b603ea01ed8313807b6052601ed83a8807b604b601ed830f807b603da0268811bc08dc2b3d0293822c80a4e27f20293892a80a4e0b42029382d180a4e05ce0293886280a4e0bca029380e980a4e0e220293821480a4e124e0293833680a4e08ca029389098237a04d315c50134c207404d304590134c133c04d300170134c134c04d303350134c495404d307d30134c03d404d300df0134c038404d315430134c253c04d309b30134c1cc404d308690134c0bc404d308210134c351c04d301d30134c1c4404d307f10134c12ac04d312130134c0a4c08c9025b892a8096e2cd6025b81998096e0486025b80578096e1cb2025b805b8096e016a025b80598096e0972025b825a8096e0c42025b82698096e2cc2025b84708096e003e025b813c8096e099e025b861e8096e0602025b82a28096e045e025b833b8096e0c52025b81508096e1706025b8a898096e186a01e680fac133c03eb001700fac495403eb033300fac396403eb04b900fac12d403eb062100fac134c03eb08e100fac571403eb081d00fac09e403eb0c3d00fac0cd403eb020300fac044c03eb135100fac496c03eb04a300fac18a403eb01e500fac078c03eb03c500fac2e0c03eb0c1b00fac237c03eb02e500fac06cc03eb026300fac3cd403eb02e700fac17d403eb05a100fac037c03eb00e100fac5a64269d) (ReplayFast.packedGroup 3 0x1e98ad7807a607d201e981f5807a60e120f2480d8c30d40363027900d8c30f40363162700d8c028c036302cb0a92405c62cd6017183d7805c609720171825a805c62cc20171800f805c6099e01718a9d805c60f0a01718121805c6036a01718313805c60c42017181de805c6016601718057805c6066a01718209805c61eea01718318805c62b8a0171840e805c609a601718199805c627f20171892a805c6035a0171840f805c61b620171800b805c60ea2017180b8806c60b4201b182d1806c62a7e01b18862806c6018201b1806c806c601b601b18386806c62c5a162e80d6c30d4035b030100d6c0704035b01a700d6c228c035b023b00d6c06c4035b084500d6c06b4183901b58310806d6077a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7383c2801ce099e00738a9d801ce1eea00738318801ce2b8a0073840e801ce09a600738b30801ce187a0073800f801ce06660073892a801ce048600738057801ce01660073805d801ce00e601718310805c6077a017180da805c60c4e017181d8805c602e201b18958806c60c3e01b18061806c6036201e9840f807a62b5a01e9800b807a60c82) (ReplayFast.packedGroup 0 0x1ce2cd60073800a801ce0f5e0073825c801ce096a))))
def a11 : List (Nat × Nat) := [(10,0x6b02e803c41c80c00420200082011), (57,0x6b02e803c41c80c00400104060011), (110,0xd6065d0e283c41c80e106782e81600af054827c13a084), (204,0x6b032e87141e20e4070833c1760b005782a413a084), (214,0x634070835019e0b7057827c13a01c), (217,0x6b032e974038a0e4070834019e0c605782b413c08402080dc062017), (240,0x1ac0cba1c507883901c20c005f82e81600af0548274108011), (241,0x18a0b705802bc152085), (246,0x1ac0cba5f90e283f81f80f807203841800bf05782b413e09d0420104076031), (250,0xcb85d00e284782200f107203841800af054821008203e01d00c003e011), (283,0x7f83c41c80e106783141760af), (301,0x65c07883901800b704f0274108080024010407c03a01800a402200e), (329,0xbf0110072038418a0bb054027410805002080c002200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61e8039c005400e715c50039c207400e7166b0039c134c00e716610039c30f400e7001f0039c0cd400e713f90039c238400e700730077c12e401df04b50077c06d401df03030077c50ac01df09430077c2afc01df12b70077c520c01df13490077c044c01df00ef02c6406d600e601b5800a806d60a5601b5832f806d62b8a01b5840e806d62cd601b58269806d6003e01b5819a806d602e201b5840f806d6036a01e98184807a61b6201e98044807a62b3e04c480dac59ac036b04cf00dac0054036b0d5300dac4954036b033300dac01cc036b024300dac02bc036b074500dac3964036b15c500dac2074036b017100dac207c036b04b900dac134c036b001f00dac0cd4036b166100dac06d403d3062100f4c0ef403d3012900f4c0b2c03d3029700f4c17c403d3143100f4c09240c3d01298059804a60a560129832f804a61aa601298262804a628d201298094807a60b9a01e9814a807a608c601e98377807a605e201e98011807a60fe201e98291807a60036082080dac59ac036b04d300dac0054036b0d5300dac133c036b033300dac5714036b081d00dac05c4036b081f00dac58f4036b125500dac01cc036b024300dac02bc036b074500dac3964036b00b700dac02d4036b00b300dac12e4036b04b500dac14ac036b065f00dac007c036b033500dac5984036b053d00dac08dc036b01f500dac1314036b062700dac04a4036b08a100dac1d44036b025b00dac0a84036b061f00dac5464036b014f026b401ce002a0073800f801ce2cd600738269801ce04f200738b30801ce187a007389fc801ce24aa00738489801ce09760073825b801ce066a00738039806d6060601b58030806d600ce01b58a15806d60d0601b58184806d601de01b5840f806d6036201b582f8806d6207201b589a483632036304cf00d8c005c0363052b00d8c197c036304c300d8c0f1c0363033500d8c0ccc0363125500d8c13140363134b00d8c206c036304d700d8c0ed40363040900d8c02a4036300b300d8c05640363016700d8c05bc03630f1f00d8c169c0363079b00d8c3354036305c900d8c1b2c0363064b00d8c0fc412c900ef8295803be0cbe00ef8261803be078e00ef8184803be2b8a00ef840e803be2cd600ef8269803be099e00ef89fc803be24aa00ef8489803be066a00ef8199803be2cc200ef8857803be0d2600ef8ab4803be251a00ef811f803be09ae00ef8054803be098a00ef8a36803be02b200ef80b7803be09e200ef8aa8803be029e061e8039c005400e7052b0039c197c00e715c50039c207400e7166b0039c134c00e7001f0039c4fe400e712550039c244c00e703350039c598400e701710039c207c00e701b10039c01cc01df00890077c3d7401df04c50077c0b2c01df02970077c17c42861007380d8801ce2cd600738267801ce2b8a0073840e801ce002a007380b8801ce103e0073800b801ce00e600ef86a9803be09a600ef800f803be27f200ef892a803be122600ef819a803be066600ef8b30803be093200ef8057803be016600ef805a803be016e00ef872c803be01de01b58278806d6096a01b58313806d60cea01b58150806d62c7601b580ff84d2201df00ef00dac59ac036b001500dac354c036b15c500dac2074036b017100dac207c036b01b500f4c133c03d3001700f4c495403d3033300f4c126403d300af00f4c396403d300b700f4c02d403d300b300f4c06c403d3007300f4c134c03d3001f00f4c4fe403d3091300f4c12ec03d3033500f4c598403d303bd00f4c092403d301e900f9c13dc03e702cb00f9c189c03e7121f0150403be2cd600ef8269803be003e00ef800a803be1aa600ef8ae2803be103a00ef80b8803be103e00ef80da803be186a00ef8267803be002e00ef892a803be066600ef824c803be015e00ef872c803be02de00ef8077807ce016601f38b1e807ce036201f38295807ce0cbe01f3813c807ce27f201f38489807ce066a01f38b30807ce03de01f38262807ce269601f38aa5807ce0b5201f382e6807ce0b4e01f38353807ce05aa01f3814a807ce08c601f38195807ce05e201f38176807ce2c7601f384aa807ce0aea01f38385807ce0fe201f3825a807ce0a7201f38410807ce09e201f38130807ce0e82128280f7c0b2c286101e98059807a6002e01e98320807a60a5601e9832f807a60d8201e98199807a6098a01e989a5807a628d201e982e6807a60dde01e9814a807a608c601e98178807a6004601e983f8807a624ae082080dac133c036b001700dac4954036b033300dac1264036b00af00dac3964036b00ef00dac134c036b163d00dac0c3c036b077d00dac1a9c2c7101b18b35806c6099e01b18ae2806c6103a01b1800a806c602e201b1840f806c6002e01b18295806c60cbe01b186a9806c6003e01b18269806c604f201b18b30806c6187a01b189fc806c624aa01b18489806c6097601b1819a806c6066601b1829e806c6046e01b18262806c6269601b18044806c6093201b18b1e806c6015e01b18059806c601de01b180ac806c602de01b18450806c60b5201b1872c806c60b9a01b182d3806c607be01b18195806c607ce01b18353806c60c9601b18b1d806c62c7201b181e9806c607ae01b1861a806c62a9601b18485806c6218e01b1827b806c6045e01e680b8c59ac02e304d300b8c007c02e3033500b8c070402e3163300b8c595402e30309061b401ce2cd600738269801ce2cc200738470801ce002a00738295801ce0cbe007386a9801ce2b8a0073840e801ce003e0073813c801ce099e0073819a801ce06660073892a801ce040600738b44801ce26a200738623801ce09ae00738184801ce093200738b19801ce015e00738077801ce103e007383a2801ce269600738b1e801ce1cb200738b14801ce0d4e0073816a801ce2c7214ac800ac5714002b081d000ac59ac002b0335000ac5984002b13f9000ac005400e707af0039c12e400e704b50039c01cc02e3030300b8c018402e3006700b8c250c02e30abf00b8c11840269) (ReplayFast.packedGroup 3 0x68100dac14ac036b065f00dac5714036b081d00dac09e4036b033500dac4954036b10af00dac0704036b162700dac47dc036b156900dac130c036b082100dac0f1c036b00a700dac02bc036b069500dac19bc2a9100ef8b35803be00e600ef82aa803be0c0a00ef819a803be066600ef87b4803be09a600ef800f803be1eea00ef861a803be099e00ef800a803be1aa600ef8170803be0d0200ef8209803be082a00ef820b803be2b8a00ef840e803be27f200ef892a803be122600ef8b30803be093200ef8b19803be016600ef840f803be0efa00ef82d2803be0b4e00ef8178803be05da00ef8303803be087200ef8231803be08b200ef82c7803be036200ef896c803be162600ef80f7803be09e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef8269803be003e00ef8039803be1eea00ef861a803be002a00ef8295803be0cbe00ef89fc803be24aa00ef8489803be066a00ef8b30803be01de01b58184806d6036a01e9840f807a6011201e98262807a62b3e01e980f783d72036b166b00dac134c036b001f00dac01cc036b0f7500dac30d4036b04cf00dac0054036b0d5300dac0b84036b) (ReplayFast.packedGroup 0 0x3be2cd6))))
def a12 : List (Nat × Nat) := [(10,0x35817401e20e40600200082011), (57,0x2e803c41c80c00420200082011), (119,0x65d2e803c41c80c00400104060011), (148,0x6b12e805041fc0e104e820009e04501f00f007602000f804401c004), (184,0xd620f1060027c13a0840400104060011), (216,0x1ac4cba1c507f03f018008002080f803e011), (247,0x7f83c41c80e106f035016e0af)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b58262806d628f201b58391806d6151601b5849e806d626c201b58b32814b200e7166b0039c134c00e716610039c005400e704b10039c12d400e704b90039c1ebc00e708e10039c133c00e70c3d0039c007c00e713f90039c495400e709130039c12ec00e704b70039c12cc00e715c50039c01cc036b030900dac0e7c036b0c4700dac3bcc036b04f500dac13cc036b03b100dac029c036b00af00dac02c4036b00b500dac02dc036b089900dac49a4036b081700dac13b4036b08e300dac06bc036b071300dac559c036b071500dac005c036b075100dac2e0c0d4501af800281a2200e7166b0039c134c00e7001f0039c005400e704b10039c12d400e704b90039c1dfc00e70c350039c1ebc00e704cf0039c1ee400e702790039c4fe400e712550039c244c00e704bb0039c12dc00e704b30039c0cd400e716610039c571400e704990039c02bc00e700b30039c02d400e700b70039c02ec00e7016f0039c01cc035f071500d7c005c035f07d500d7c1684035f05a300d7c06d4035f04f100d7c0ef4035f01af00fac0b2c03eb01ef00fac487c03eb14ad00fac028403eb10f700fac49a403eb08e300fac205c09d901af892a806be0c8201af83ea806be2cd601af83dd806be0f1e01af825e806be097e01af89fc806be122601af825d806be096e01af8259806be066601af8ae2806be269601af8af2806be11c601af8416806be09da01af832c806be020201af875b806be102e01af81c6806be071e01af81f4806be0e1201af84a2806be1e4601af8309806be098601af837c806be184601af816a806be0e2601af82c5806be035e058880dac4954036b04cf00dac12c4036b04b500dac12e4036b07b900dac005c036b05a100dac0b9c036b05a300dac1f54036b07af00dac1dfc036b04bd00dac12fc036b04d300dac09e4036b13f900dac244c036b04bb00dac12dc036b04b300dac0cd4036b033300dac5714036b023700dac087c036b134b00dac13cc036b15e500dac1d44036b08e300dac1a8c036b04ed00dac2e0c036b081700dac13d4036b066700dac07fc036b151900dac4ebc05510073892a801ce0932007380b7801ce016e0073805a801ce016200738057801ce2cd60073800a801ce09620073825a801ce0972007383bf801ce003e00738269801ce04f200738267801ce2cc20073861e801ce27f200738489801ce097600738ae2801ce00e601b58278806d601de01b580da807d609ee01f580fa8095e105a025781658549203eb001f00fac59ac03eb04b100fac12d403eb04b900fac1dfc03eb0c3500fac1eec03eb078f00fac12f403eb04bf00fac09e403eb13f900fac495403eb091300fac12ec03eb04b700fac12cc03eb166100fac571403eb010100fac07d404af04f3012bc004c04af0713012bc527404af1429012bc135c04af11fb02614004e0f720013892a8004e0cc20013832c8004e0752001381de8004e0f76001383da8004e1d3a001380028004e0026025780728095e01ce0257834b8095e0d120257875b8095e201e04fe80fac1ebc03eb077f00fac09e403eb033500fac080c03eb168900fac52b403eb04d700fac0b5403eb11fb0261406d6077a01b58267806d6096201b5825a806d6097201b583dc806d60f6a01b58269806d627f201b5892a806d6122601b5825d806d6096e01b58259806d6066a01b58180806d62b8a01b582a2806d628b601b58a2f806d628c601b58279806d6116a01b5827a806d61f3e01b58389806d60eaa01b58002806d60cc201b58376806d60b6201b58934806d607f201b582ef806d60d1204fc8080c14440203065f0080c2a2c020306730a90403be015e00ef8258803be096a00ef825c803be0f7200ef89fc803be24aa00ef8489803be097600ef825b803be066a00ef844c803be014200ef8a2d813ca00e712550039c126400e700b70039c02d400e700b10039c59ac00e700150039c12c400e704b50039c12e400e707af0039c1dfc00e704cf0039c1ee400e704d30039c007c00e713f90039c244c00e704bb0039c12dc00e704b30039c0cd400e703330039c598400e715c50039c325c00e716750039c08d400e715650039c07fc00e704f30039c3e7c00e707130039c3bcc00e700050039c49a400e706890039c205c1f3100158b3580056066a00158b30800562b8a001589fc80056103a001580398005601de001581818005600c20015803380056002a0101825c80406096a010184a180406157e01018230804d2002b00150080c14ac0203065f0080c5984020313f90080c49540203166b0080c244c020304bb0080c12dc0203001f0080c134c020300ef0080c07cc020304d70080c0ed40203142b0080c130c020303c70080c0c0c020300730080c3dd4020305550080c1814020302790080c30f4020303350080c0ccc02030ce70080c0404036b0f6900dac06d403eb081f00fac06c403eb02cb00fac15b403eb056b00fac0c8403eb031d00fac235c015101f38a8c807ce0d0e085e80dac0f1c036b052b00dac197c036b15c500dac2074036b166b00dac134c036b027900dac133c036b033500dac4954036b10af00dac55a4036b04d700dac02a4036b163100dac05bc036b02cb00dac2334098900ef8b35803be00e600ef87ba803be002a00ef8295803be0cbe00ef8ae2803be103a00ef8269803be003e00ef819a803be2cc200ef8077806d6036a01f3840f807ce03e601f586d8807d6011201f5811b8131203e715c500f9c207403e7001500f9c59ac03e7007300f9c3dd403e700ef00f9c06d403e7081f00f9c090c03e700b300f9c12e403e704d300f9c007c03e70c3500f9c133c03e70d5300f9c0b8403e7068100f9c0cd403e7041500f9c105c03e7052b00f9c197c03e7033300f9c598403e7125500f9c07a403e7062100f9c0ef403e7012900f9c07bc03e70249030f407a608b201e9811b807a60c0e01e98262807a605e205cc80dac12e4036b166b00dac134c036b001f00dac5984036b15c500dac1a4c036b163300dac06b42561) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b90077c1ebc01df07b90077c0ccc01df15e90077c226401df067d0077c004401df04f30077c155c0331001380398004e2cd6001382698004e2cc20013800a8004e09620013825a8004e0972001383d78004e11c20013800f8004e0efe0013861a8004e0f760013825e8004e097e001382888004e0d160013813c8004e099e0013861e8004e27f20013892a8004e12260013825d8004e096e0013819a8004e215e001380e08004e0d2600138b138004e2c4a0013861b8004e2222001382788004e06120013811d8004e164a001381de8004e29fa001380778004e09ee001380228004e015e001380588004e016a001380ac8004e02ce001380b78004e28fe0013845b8004e025a001382798004e0026) (ReplayFast.packedGroup 2 0xfac1ee403eb078f00fac12f403eb04bf00fac197c03eb066700fac513403eb066500fac1f8c03eb081700fac005c03eb08e300fac169403eb05a100fac3a7403eb04eb00fac0bc403eb02e700fac074c03eb042902c1406d60f5e01b581018066201df04b10077c12d401df))))
def a13 : List (Nat × Nat) := [(9,0x6b0078839018009f0400104060011), (10,0x17401e20e40600200082011), (57,0x6b0078839018009c0400104060011), (119,0x6b02fd1744aa81c508803c41c80e106782ec15e09d02780c0040011), (128,0xed46af0bf02000fe06402a013c07c03b), (215,0x4600700290100064026011), (218,0x1ac0cba1c507883901c20cf05d82bc15209d), (244,0x76b08f03c41c80e106783141760af04e825011804f01f008003e011), (249,0x5fa07c83c41c20cf0578104062011), (250,0xed46b032e9748aaa1c508f04401c20bc04f027409e03e01800a4040011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f4806dc134c01b70279006dc133c01b70333006dc036c01df026b0077c0b2c28d100e5825a8039627f200e5892a80396122600e5827880396097600e5819980396049204f6806dc09e401b702d50ab94036600e600d9892a80366093200d98057803662cd600d9819980366099e00d980098036627f200d9848980366097600d9825b80366096600d98ae2803661fc200d983a2803661cb200d98295803660cbe00d9800a80366096200d9800f8036609a600d9813c803662cc200d9861e80366053200d9806c8036e09e600db833a8036e2c6a00db806d8039605961524806dc59ac01b704cf006dc004c01b713f9006dc495401b70913006dc12ec01b704b7006dc12cc01b715c5006dc3f8401b70333006dc126401b700af006dc1d1401b70015006dc598401b70c3d006dc12c401b7052b006dc197c01b70073006dc036401b704f3006dc1bcc01b70e59006dc19d401b703b1006dc12d401b704f1006dc0ef401b7016f006dc02d401b704b9006dc134c01b7001f006dc0c9401b704c5006dc51a401b702d5006dc50a401b7153d006dc1c4c01b701ff006dc001401b708b5006dc22f401b70fb3006dc407401b705b1006dc037c01b703f9006dc3adc0d9500d9825a8036627f200d9892a80366122600d9827880366077a00d9805d80366017200d9826980366099e00d9825d80366066a00d98101803662d1200d98a2d80366014200d9827b8036601be00d980708036628ce12be8039c495400e704990039c02bc00e7166b0039c0ccc00e704cf0039c004c00e713f90039c244c00e704bb0039c12dc00e704b30039c571400e70fe10039c1d1400e70e590039c005400e704b10039c12d400e704b90039c007c00e704d30039c09e400e716610039c30f400e703350039c0c9400e702370039c01cc01b30715006cc4d2c01b301b1006cc0b5401b31573006cc13cc01b303b1006cc19d401b306f3006cc4df401b3153d006cc07fc09e900738009801ce0a560073832f801ce2cc200738b35801ce066a0073800f801ce09a60073811b801ce098a0073829e801ce24aa0073824c801ce015e00738199801ce099e007389fc801ce12260073825d801ce096e00738259801ce2b8a007387f0801ce0e8a0073872c801ce002a00738258801ce096a0073825c801ce04f20073861e801ce053200738b3a801ce046a00738aa6801ce09e600738aba801ce2a960073833a801ce0de600738779801ce09ea0073816a801ce2a92007389a9801ce0e9600738ab8801ce1e7a0073806f801ce257e00738abc813da002700150009c12c4002704b50009c12e40027166b0009c134c002704cf0009c007c002713f90009c4954002709130009c12ec002704b70009c59840027077f0009c1ebc00270c350009c2384002700730009c004c01b300d9006dc0c2401b7039f006dc311c01b704f5006dc13cc01b703c5006dc0ec401b700a7006dc02bc01b70899006dc036c01cb04f10072c3d7401cb007f0072c020401cb01ef04134036e186a00db813c8036e27f200db892a8036e122600db825d8036e066a00db811b8036e043e00db827b8036e010a00db80418209a01b30013006cc01cc01b3166b006cc005401b304b1006cc12d401b304b9006cc1dfc01b304cf006cc1ee401b304c1006cc134c01b3001f006cc4fe401b31255006cc244c01b304bb006cc12dc01b30333006cc598401b30499006cc02bc01b300b3006cc03bc01b301e1006cc13cc01b301e9006cc039401b30017006cc1d4401b305a1006cc1a8c01b304db006cc036401b700db00a6c2e0c029b04f500a6c07fc029b151900a6c58b4029b02d506e04039624aa00e58b358039627f200e5848980396097600e5825b80396003e00e5826780396002a00e5803980396002600e5824c80396015e00e58059803962cc200e5825880396096a00e5825c8039601de00e580f08039609e600e580f480396113200e581d88039609e200e581de80396016e00e5805a80396016200e58269803960efe00e5861a803960f5e00e5813c80396187a00e5825980396066a00e5812b8039601ca014d8165805362c4a014d890f8053612aa014d80e98053624d2014d8189805360e32014d840a805360d1e014d82578238a01cb166b0072c134c01cb04cf0072c039c01cb00e500a6c4954029b049900a6c05bc029b07af00a6c1dfc029b07b500a6c007c029b13f900a6c52ac029b065900a6c3adc029b08a100a6c16a4029b073700a6c0cac029b016300a6c130c029b090b00a6c135c029b014d00fac052c1e4501e98258807a6096a01e9825c807a6113201e983dc807a6097a01e9825f807a6096601e98a26807a603ea01e9800b807a60ea201e98230807a60b4201e98351807a6002204f480f0c134c03c307af00f0c238403c3020300f0c0784188d00ef892a803be093200ef8059803be015e00ef8009803be00e600ef8b35803be099e00ef800a803be096200ef825a803be097200ef83dc803be09a600ef800f803be27f200ef8489803be097600ef825b803be096600ef819a803be2cc200ef822c803be01de01e980da807a609e601e980fa807a604b201e982d0807a60de601e9812b807a605ce01e98351807a603d2025b80088096e087a025b827a8096e03fe0930812cc4fe404b31255012cc59ac04b30913012cc12ec04b30015012cc12c404b31661012cc134c04b3001f012cc09e404b304b5012cc12e404b3077f012cc1ebc04b30c35012cc01cc04b3021f012cc13dc04b30335012cc08dc04b304b7012cc12cc04b304cf012cc004c04b30499012cc02bc04b300b3012cc116404b300ef012cc06d404b304f3012cc07d404b304c5012cc039404b300e7012cc228404b30869012cc053c04b302d5012cc55c409ad025783bf8095e186a025783dc8095e09820257819a8095e06660257892a8095e0b460257874e8095e0de6025781718095e0e36025783518095e09b6025780e98095e0e1a025781548095e196e0c50810fc14f4043f0545010fc08bc03cd) (ReplayFast.packedGroup 3 0x14e50006c518c001b04f30006c02bc001b00b50006c1c4c001b0f9f0006c19a4001b074d0006c1a54001b00050006c5524001b063d0006c4074001b000d006cc0be401b304dd006cc07c418b900738009801ce27f20073892a801ce2cd600738489801ce09760073825b801ce096600738ae2801ce1fc20073800a801ce09620073825a801ce09720073800f801ce09a60073813c801ce099e00738b30801ce187a00738199801ce064a0073824c801ce015e007383a2801ce1cb2007380398036609e200d981de8036601b200db838a8036e01ca00db806d803be09e600ef81d8803be0cea00ef8379803be2a4600ef861a803be03de00ef8a34803be269600ef816a803be26fa00ef8a9e803be03fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12550006c59ac001b09130006c12ec001b04b70006c12cc001b15c50006c3f84001b052b0006c197c001b00150006c12c4001b04b50006c12e4001b04d30006c133c001b16610006c30f4001b001f0006c0cd4001b03330006c14f4001b02370006c55d4001b04c50006c3bcc001b04f50006c0224001b00850006c1c54001b04f70006c59d4001b) (ReplayFast.packedGroup 0 0x1b00730006c0c24001b00130006c4fe4001b))))
def a14 : List (Nat × Nat) := [(6,0xf1072030017609c0400104060011), (9,0x35803c41c80c00400104060011), (57,0xf1072030013808002080f8060011), (114,0x5f92aa07142820cf05d02d809e04101f00c003e011), (240,0x358197438a0f107203841800ba05782a413a011), (244,0x3b51ac0bf45d10e284782200e104f027409e03e01800a4040011), (271,0x7141c80de06a034019e0bb05b82bc13a084)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b82798006e2906001b827b8006e0026001b82788006e00fa001b8b308006e2cd6001b800f8006e002a001b82588006e096a001b825c8006e001a001b81818006e27f2001b892a8006e1226001b825d8006e096e001b80308006e09ea001b80338006e09e6001b800d8008e066a002382698008e0026002382788008e077a00238a418008e09ee002381d48008e03e600238a158008e099e002381998008e01520023805c8008e02b2002380b38008e28da002381658008e0be20022800dc0cd4003704d3000dc004c00371483000dc09e400370c3d000dc1ebc003708e1000dc0a9400371461000dc02f4003702ab000dc10e4003707c7000dc220c003701e5060d4004e085e0013861e8004e03d60013822b8004e0a8e001382ca8004e1836001384708004e03ca04a28006c0054001b04b10006c12d4001b166b0006c134c001b001f0006c4fe4001b12550006c244c001b04bb0006c0cd4001b16610006c004c001b052b0006c197c001b001b0006c003401bf04f1006fc01f401bf0081006fc13dc01bf04c5006fc0b2c01bf0297006fc17c42861000d800d800360612000d80068037e002600df82958037e0cbe00df83618037e0d8200df800a8037e096200df825a8037e097200df800f8037e2cd600df82698037e04f200df82678037e2cc200df861e8037e27f200df892a8037e122600df825d8037e096e00df82598037e066a00df81998037e0a7a00df83498037e046e00df8aba8037e098a00df827a8037e011200df80428037e078a00df840a8037e09ee00df82578037e11c600df80398037e09e600df81d88037e014e00df80578037e0cd200df83a68037e0cea00df89178037e2a9200df861a8079a00e702030b454006e001a001b80098006e0d86001b83608006e002a001b82588006e096a001b825c8006e2cd6001b82698006e099e001b800f8006e27f2001b892a8006e1226001b825d8006e096e001b82598006e066a001b81998006e2cc2001b824c8006e2c66001b80578006e0166001b805c8006e02b2001b80b38006e00e6001b82788006e077a001b800d8037e059600df814b8037e0be200df8a188037e09ee00df81d48037e072a00df80118037e09e600df80218037e11c600df82578037e102a00df800b8037e0ea200df85c68037e07b200df81eb8037e018200df827c8037e254e00df890f822d2008713f90021c4954008709130021c12ec008704b70021c13cc008704b10021c13dc008703a90021c02dc008700b50021c02bc008704b50021c12e4008703350021c0ccc008707450021c028400870e590021c1bcc008700f50021c55240087121f0021c13d4008708b50021c34ac226d002381ca8008e0a560023832f8008e10020023813c8008e187a0023819a8008e040600238b448008e0a660023806d8008e295a0023826b8008e0642002382618008e19ce0023850a8465200370015000dc12c4003704b5000dc4fe400371255000dc59ac00370913000dc01cc003704f1000dc0ef400370499000dc02cc003700b1000dc004c0037000d000dc007c00371633000dc14ac0037065f000dc2004003706c3000dc1b04003704b9000dc134c00370279000dc133c003704bb000dc12dc003704b3000dc0ccc00371661000dc131400371469000dc036c003704f3000dc0ec400370043000dc238c003704af000dc205400370017000dc19040037134b000dc1734003705a7000dc0bc400370023000dc232400371481000dc1be400370005000dc006c01bf064b006fc1bdc01bf03d302cf4010e27f20043892a8010e2cd6004384898010e09760043825b8010e002a00438b308010e003e004382698010e04f2004382588010e096a004380398010e09e2004381de8010e0666004382678010e00260043824c8010e28d20043806d8010e09e6004381d88010e05aa004382958010e0cbe004382628010e02de0043805b8010e016a004380578010e0972004381928010e0e8a0043872c8010e0de60043833a8010e2a7a004380ff8010e09ea004389a98010e125a004386958010e0e96004382918010e01be00438021803be1d6e06ca806dc0b5401b70c3d006dc080c01b7162b006cc550401b302b10299401ce24aa0073824c801ce02de00738059801ce2cd600738009801ce001a0073800f801ce2c66007389fc801ce12260073825d801ce096e00738259801ce0d860073840b801ce0a560073832f801ce0d820073800a801ce09620073825a801ce097200738269801ce04f200738267801ce066a00738b30801ce08b20073811b801ce098a007380398036611c600d9825780366102a00d9800b80366269600d980d8803660b9a00d9816a80366052a00d98abf8036605e200d9861a80366119200d982cb80366043e00d98275803660e6204f68039c4fe400e712550039c59ac00e709130039c12ec00e704b70039c005400e700130039c126400e701590039c05bc00e70073006cc13cc01b303b1006cc14ac01b3065f006cc598401b30335006cc007c01b304d3006cc08dc01b304c5006cc02bc01b3000d006cc12c401b304b5006cc12e401b30279006cc133c01b30333006cc1d1401b30e59006cc1bcc01b30675006cc548c01b31549006cc30d401b3154b006cc087c01b302d5006cc55c401b304f7006cc135c01b3014f006cc407c01b3060b0465401ce0a560073832f801ce2cc200738b35801ce066a0073800f801ce09a60073811b801ce098a0073800a801ce096200738267801ce27f20073892a801ce12260073825d801ce066600738101801ce2d1200738b45801ce09ae0073827b801ce076a007380a7801ce0c160073844d801ce1c0215868006c004c001b052b0006c197c001b00150006c12c4001b04b50006c007c001b166b0006c134c001b02790006c5984001b0c3d0006c4fe4001b12550006c244c001b04bb0006c12dc001b04b30006c0cd4001b15c50006c01cc001b000d006cc13c401b3007f006cc020401b30715006cc131401b302cb006cc17c42a49) (ReplayFast.packedGroup 3 0x7d8ae2801f60892007d8405801f60496007d8371801f62b36007d8576801f6103a007d8389801f6015a007d8258801f6015e007d825a801f60972007d800d801f61fc2007d8011801f60e86007d834a801f62a92007d8a91801f62ab20c8c8011c0cd4004710170011c1adc00470d7f0011c4edc00470555063d4006e05be001b819a8006e0efe001b83d783ad2002b0205000ac0b7c002b0c3d000ac0cd4002b0333000ac0cdc002b0279000ac3b1c002b155d000ac4064002b08e1000ac08b4002b024506c54003627f2000d892a800362cd6000d8489800360976000d825b80036066a000d8b308003609a6000d800a800360962000d825a80036001a001b81818006e00c2001b80338006e09ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xea3005ec088c017b0ead005ec0ccc017b0f07005ec5644017b1595005ec31ac017b04b5005ec0ba4017b0629005ec189c017b07970440401f6001a007d800f801f605be007d8b30801f60446007d8102801f608aa007d8252801f62cd6007d800a801f61d5a007d861e801f627f2007d892a801f61226007d825d801f6096e007d8259801f6066a) (ReplayFast.packedGroup 0 0x17b0335005ec14f4017b))))
def a15 : List (Nat × Nat) := [(6,0x1e20e40600200082011), (9,0xf1072033c18a0bb05802bc15a0a9), (10,0xe283c41c80e1067830415e041), (13,0x6b032e87141e20e4070830415e0a9), (17,0xcba1c508003c41dc0e106702c015204e), (33,0xba25540e285042000ff07883901a80cf05b02bc15004f02080ec060011), (57,0x3c419e0c505d82dc15e0a9), (62,0xf107202ec15208002080f8060011), (94,0x6b032f0714258110077039019c0c105d82c015e0a802700c0040011), (108,0x10007e83c41dc0e406803301600a9), (109,0x3f41e20e4070834015e0a9)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3330004c57140013081d0004c1174001301d70004c002401bf0605006fc155401bf0417006fc105401bf12e1006fc479401bf0f69006fc323c01bf022b006fc0c5c01bf0295006fc18b401bf080d006fc4f1c01bf015f0261400262cc200098b3580026003e0009800680026002a000987568002624aa0009819a8002627f20009848980026097600098002800260a560009832f8002601a60009805680026015e0009819980026097200098060800261aa6000983a2800261cb200098ae280026103a000980eb8002600fa0009827880026040a0009816f80026187a00098a9480026103e00098b2280026025200098aac80026188600098a6380026045a0009867d80026170e05668002c008c000b007d0002c5984000b166b0002c007c000b000d0002c0054000b0ead0002c0814000b02df0002c0cd4000b03330002c5714000b12550002c0024000b04b50002c12c4000b06270002c2074000b03b10002c1174000b01d70002c02b4000b00af0002c02dc000b00bb0002c037c000b00ef0002c18c4000b0f750002c1ebc000b153b0002c4b84000b11e50002c1884000b022b0002c337c000b163f0002c0a54000b0e610002c0014029b00a300a6c1d140b4500ef8b30803be2cd600ef800f803be001a00ef800a803be001200ef825a803be004600ef8313803be2b8a00ef8258803be103a00ef80eb803be1d5a00ef892a803be076200ef8056803be016e00ef806f803be017600ef805a803be015e00ef822e803be00fa00ef8102803be05be00ef861e803be066a00ef8180803be2a5200ef840f803be002e00ef83a8803be2c8a00ef86c7803be2ab200ef8314803be0ad600ef8794803be072200ef85c1803be063a00ef807a803be0d4600ef8350803be045a00ef83e0803be0c4200ef80518270a01bf0ead006fc081401bf02df006fc0cd401bf0f07006fc564401bf1641006fc556401bf0d8f006fc41f401bf0629006fc0c8401bf0391034c4002600460009803e800262cc200098b3580026003e0009800680026002a0009875680026040a0009816f80026187a000989fc8002624aa000984898002609760009825b80026066a00098ae280026097200098278800262916000983bf800260f5e000986c7800262a5200098aac8002620fa000982b580026064200098ac280026063a000980048037e015a00df873d8037e29da00df87cf8037e11ee00df840e8037e1d5614d88004c4fe4001312550004c244c001304bb0004c12dc001300b50004c02dc001300df0004c13d4001304f30004c22d4001303b10004c1cec001305b10004c00240d4500df805d8037e016600df80578037e097a00df825f8037e0efe00df83dc8037e066600df8ae28037e24aa00df840e8037e103e00df8b218037e002e00df818c8037e188600df82d18037e0b4200df8051857920047007d0011c59840047166b0011c007c0047000d0011c005400470ead0011c0814004713f90011c4954004709130011c12ec004703350011c1124004700bd0011c12c4004704b50011c12e4004704f10011c006c0047052b0011c1b140047065f0011c034c004700ad0011c02e400470023006fc106401bf0413006fc339c01bf01e3006fc225c01bf0d79006fc19fc01bf04f7006fc0be401bf0761006fc135c01bf0395006fc054400e100238b308008e2cd60023800f8008e001a0023825a8008e09720023800d8008e0a560023832f8008e187a0023816f8008e040a0023800a8008e004600df82248037e27f200df892a8037e122600df825d8037e096e00df82598037e066a00df8ae28037e026e00df875a8037e2b4e00df8aaf8037e014200df82628037e1fc200df811681b8a017b0b33005ec0b7c017b0335005ec5714017b13f9005ec2074017b0a7d005ec1174017b01d7005ec20dc017b12e1075a401f62cc2007d8b35801f6003e007d8006801f6002a007d8756801f6040a007d816f801f6187a007d89fc801f624aa007d8489801f60976007d825b801f60966007d819a801f60602007d829e801f60446007d822a801f61d46007d8252801f600fa00bd87cf802f6015a00bd8057802f6016200bd8059802f6016a00bd805b802f601de00bd825a802f6097200bd805e8037e018200df806f805361d3e014d827980536116a014d807a80536061a014d8140805360e96014d8a4080536000a014d84be805360b46014d800880536002e014d8b518454a01eb0205007ac41f401eb056b007ac0c8401eb031d007ac16d401eb05b7007ac0bf401eb02f902b74037e096a00df825c8037e08aa00df89fc8037e24aa00df84898037e097600df81998037e2b8a00df840e8037e104200df86a98037e03ae00df873e8037e0e8a00df834a8037e1d0e00df827b8037e0cde00df817a8037e2a9212bc8060c14ac0183065f0060c0054018302050060c0b7c01830c3d0060c0cd4018303330060c405c018306b70060c4edc0183142d0060c41f40183056b0060c3674018302a30060c030401bf0321006fc0c7401bf04d7006fc306c01bf08d7006fc0ab4098500bd800a802f6040a00bd861e802f627f200bd892a802f6122600bd806f802f201df02df0077c088c01df02050077c115401df04a50077c4fe401df12550077c244c01df04bb0077c12dc01df0f9f0077c0cd401df0c3d0077c14f401df0ea30077c005401df15c50077c12c401df06290077c189c01df10c50077c207401df03910077c16c401df05af0077c075c01df031d0077c0be401df0e870077c20dc01df056b0077c128c01df02f50077c397c2ab100df829e8037e040a00df861e8037e27f200df892a8037e122600df825d8037e096e00df819a8037e060200df825a8037e097200df83dc8037e0efe00df83d78037e2b2600df8aab8037e0b4200df82d18037e05ce00df806f803be1d3e00ef8279803be170600ef837981a8a01bf077f006fc115401bf02df006fc4fe401bf1255006fc244c01bf04bb006fc571401bf081d006fc39f401bf1643006fc0c64048d) (ReplayFast.packedGroup 3 0x12982d8804a628d20129835d804a61e520fe08077c0cd401df03330077c4fe401df04670077c11ac01df04690077c11bc01df02510077c037c01df045d0077c075c01df0c8f0077c319401df06df0077c179c01df019703ec4037e066a00df81998037e04a200df81268037e229200df8ad38037e27f200df892a8037e122600df825d8037e096e00df82598037e0d8600df840b8037e0d8200df8ae28037e0e2a00df87f08037e1bb600df83a88037e2d4e15228004c01f4001313f90004c49540013166b0004c244c001304f10004c12e4001316610004c007c0013000d0004c005400130ead0004c0cd4001304bb0004c00140013052b0004c197c001300d30004c02b4001301670004c08140013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef832f803be01a600ef8056803be097200ef8060803be00fa00ef8278803be016e00ef805a803be015e00ef8102803be05be00ef861e803be096600ef8199803be2b8a00ef8a94803be01de012986c7804a62ab20129827a804a6116a0129883e804a60ad601298695804a601ea01298190804a6063a01298116804a60482012983b7804a60b6e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xef892a803be2cd600ef8489803be097600ef825b803be004600ef8004803be09e600ef8b30803be003e00ef8006803be002a00ef8756803be066a00ef8002803be0a56) (ReplayFast.packedGroup 0 0x3be27f2))))))
def a16 : List (Nat × Nat) := [(2,0x35803c41c808002080f8060011), (4,0x6352e803c41c808002080f8060011), (17,0x78839015208002080f8060011), (62,0x78839017608002080f8060011), (94,0xba01c507883901c20c105d02bc152041), (96,0x1ac4cba1c50a083c41c80e106082bc09c041), (111,0x358997438a11006a827813804f02080c0052011), (119,0x635078839010808002080f8060011), (122,0x9604a02000f1077034018a0c105f02bc07803801800b4052024)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f80b28027e103e009f834981882002f1255000bc0224002f0017004fc1d44013f0f87004fc220406e1007d8006801f62cd6007d8002801f6093e007d824e801f6066a007d823e801f62cc2007d800f801f609a6007d813c801f608f6007d828f801f6056a007d86f0801f605aa007d88a0801f60bd6007d8101801f60606007d833d801f60e52007d8267801f60666007d812a801f627f2007d892a801f61226007d825d801f6096e007d8432801f62292007d8295801f60cbe007d8262801f609ae007d8261801f60112007d81da801f60812007d8053801f6015e007d805b801f602ce007d800a801f602e2007d840f801f609ea007d845a801f609e6007d8975801f6139e034c800ac12cc002b15c5000ac4954002b081d000ac3f84002b04f5000ac41e4002b074d01a5400362cd6000d800280036093e000d824e80036066a000d823e800362cc2000d800f8003609a6000d813c8003608f6000d828f80036056a000d86f08003605aa000d88a0800360bd6000d8101800360606000d833d800360e52000d8267800360666000d89fc8003624aa000d824c800362356000d805780036016e000d80b38003610ca000d88d6800360972000d825a800360c52000d8313800360722000d83a580036209e000d826b800360986000d84e78003626e615148002c007c000b13f90002c4954000b166b0002c244c000b04bb0002c12dc000b03350002c5984000b15c50002c30f4000b000d0002c0b7c000b02050002c0054000b0005003ec514c00fb081d003ec117400fb01d7003ec01f4013f00bd004fc3634013f11a5004fc4b84013f00ef06c7401f62b8a007d89fc801f624aa007d8489801f60976007d825b801f628a6007d840e801f603ae007d822e801f6066a007d829e801f61d46007d8828801f60892085e8002c5984000b000d0002c0814000b001f0002c0b7c000b0c3d0002c4fe4000b12550002c59ac000b09130002c0cd4000b15c50002c001400fb0309003ec3d8400fb0f57003ec54a400fb007d004fc14ac013f065f004fc1314013f009f0060c12c40183081d0060c207c018301d70060c1b8c0183007f0060c11040183082f0060c3d74018300e90060c20dc01830c430ad54027e040a009f861e8027e1ec2009f8a948027e0612009f816f8027e27f2009f892a8027e1226009f825d8027e096e009f82598027e2b8a009f825a8027e013e00c187ae8030609e200c182208030600fe00c1837181c52013f0205004fc30f4013f0f61004fc54a4013f0309004fc0cd4013f053d004fc3a8c013f009f0060c4f44018300c100a6c310c2b5500c189fc8030624aa00c1848980306097600c1825b80306096600c1819a803062b8a00c182378030608da00c182498030609ee00c18041803060e2a00c180eb820da013f0455004fc3d84013f0309004fc0814013f02df004fc4fe4013f1255004fc244c013f04bb004fc12dc013f04b3004fc5714013f0449004fc04dc013f1051004fc13dc013f00830576401f605be007d8102801f6187a007d87b0801f62a52007d8004801f627f2007d892a801f61226007d89c8801f605d2007d804f801f6002a007d8756801f60976007d825b801f6066a007d8ae2801f60036007d8a45801f60f72007d83bf801f61b1e007d8aac801f620fa007d82b5801f60642007d818e801f600fa00c1840f8030601d600c18011803060c4e00c1831480306072209de8011c207c0047007f0011c12ec004704b50011c008c09e1007d83dc801f609e6007d827a801f6116a007d878c801f620f606a28011c57140047081d0011c207c00470e7d0011c020c09ed00098ae2800260972000986d880026096a000984178002609620009873e82072000b16610002c59ac000b001f0002c0034000b00150002c3ab4000b02050002c0b7c000b13f90002c4954000b09130002c12ec000b03350002c0ccc000b15c50002c01f4000b00230002c00140013052b0004c197c001300d30004c02b4001300af0004c059c001300090060c12d4018304b10060c189c0183081d0060c354c0183045d0060c075c018300c100a6c1d14029b0e5900a6c1bcc029b067500a6c0544029b060500a6c1554029b0f7500a6c105c029b041500a6c4b84029b014d01b4405462cc201518b3580546003e0151800680546002a015187568054624aa0151819a8054627f20151848980546097601518002805460a560151832f8054601a60151805680546015e015181998054600120151825a805460962015186a98054600fa01518011805460c4e01518060805460e8a0151872c805462b8a0151840e8054608ba015180b380546016e0151805a805460166015181028054605be0151861e805462a520151840f8054601de015186c7805462ab201518b498054620fa01518794805460efa01518190805460986015181ea8054607ae05148060c5714018304b10060c2074018301d70060c117401830d530060c02dc018300b50060c0cd4018313f90060c4954018309130060c12ec0183052b0060c197c018300d30060c0814018302df0060c30f401830fe50060c030402a312e100a8c188402a300ef00a8c363c02a3155900a8c18a402a3056b00a8c0e4402a30d2b00a8c0c7402a306af02d8403be03ae00ef822e803be066a00ef841b803be124e00ef82f3803be23b600ef80cb81f62001316610004c59ac0013001f0004c0034001300150004c3ab4001312550004c0cd4001313f90004c244c001304bb0004c00140013052b0004c197c001300d30004c02b4001301670004c02bc001300230004c01f4001302050004c0b7c001304b70004c12cc001315c50004c12e4001304f10004c0304001300090077c13cc01df00ef00a8c181402a30f7500a8c105c02a3041500a8c04a402a30fe100a8c117402a3014d00a8c075c1155014d822e805360456014d866f80536039a014d82c280536101a014d874480536062e014d82618053619de13c68094c0b84025303330094c1d14025306750094c1bcc2a91) (ReplayFast.packedGroup 3 0x11822a800460cf200118ac980046094a00118adf800462b360011805680046015e001180b780046002e0011825c80046096a00118258800460c520011886280046103e001182d1800460b3200118b40800462ab6001180088511a002f0335000bc0ccc002f0253000bc2ab4002f0865000bc2ae4002f052b000bc5584002f04c5032f400362cd6000d819a80036000a000d823d8003608fa000d81998003604aa000d812980036093a000d824f80036003e000d8b30800362b8a000d82678003609a6000d815a8003604f2000d828f800360e52000d82f5800360606000d810180036001a0017803e8005e0972001781218005e096a001780578005e0962001783148005e0c4e0017840e8005e002e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1255003ec244c00fb04bb003ec219400fb0017003ec14ac00fb016f003ec197c00fb00ad003ec011c2ad50011800280046003e001180068004605be00118b3580046066a00118b3080046040a001182f9800461d5a0011823d8004608fa0011828c80046061a001189dd8004606660011812a8004604a60011824e8004627f20011892a800460446) (ReplayFast.packedGroup 1 0xfb0005003ec007c00fb000d003ec0b7c00fb166b003ec0cd400fb1661003ec081400fb05f3003ec3ab400fb13bb003ec11ec00fb0481003ec4fe400fb))))
def a17 : List (Nat × Nat) := [(2,0xf10720200082011), (4,0x32e04001c20c1058027808203f), (6,0xf10600200082011), (8,0x3c417608002080f8060011), (10,0x35897e82200cc06402b013804f02080c0022004), (11,0x197438a17e08003f81ca0e1067030410003e), (17,0xcbc5f92e804001c20c1058027808203f), (62,0x19741e208002080f8060011), (119,0x1c507883841aa0c105d027813a090), (148,0xcba5540e2844010a04f01800a4040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x218036802b2003b0395000ec0eb4003b008d000ec0084003b002d000ec0074005304970014c0e2c005303c10014c1334005303330014c01ec005308750014c26bc005308950014c1a84005300750014c15140053006f0014c37dc005303ff0014c00ac0053060f0014c00a400ef0ac7003bc0dec00ef0859003bc263c00ef007700b4c101c02d3037f00b4c312402d303f500b4c0fcc09f5011980c38046602320169807f805a60922016980b481cba03430c2b04384064e05b6019386e38064e1b8a063280b6c34a402db033500b6c4fe402db04d500b6c086402db05f300b6c09ec02db01c900b6c068402db08e900b6c1fdc02db045f00b6c45dc02db044b00b6c241c02db0d9500b6c45fc02db042500b6c46cc02db060900b6c06ec02db01a900b6c064c02db0c3100b6c37e402db055b02b64057627f207788024c4954009300a70024c012401510123892a8048e00c6012381d48048e078a01238041802b20237018f008dc495402370069008dc0ec4015900e188478038624aa00e181d480386010a00ac8049c024c01c300210070c00c401c315c50070c1af401c304d10070c05e401c301230070c135401c3015d0070c27bc01c300e1008dc129c0237016d008dc32ec0fc1000f808d8003e001e01ab801e81e42032f01dd00cbc1f34032f033500cbc0ccc032f026f00cbc459c032f0251061a405c602ea090e80b1c0e941165015181e782482029b08ff030e403060d3e092a805ec1c240f3900af89fc802be000a00af8414802be096200af825a802be24aa00af8b35802be122600af8008802be09e200af8269802be099e00af824c802be026600af8004802be183e00af8b30802be034e00af825d802be096e00af80ff802be09ea00af81e2802be040600af8279802be097200af825e802be097e00af8288802be2b8a00af8259802be0e4200af800f802be057e00af811f802be058a00af8b08802be241e00af838e802be0cbe13a0800fc4fe4003f0005000fc20a4003f04b1000fc12d4003f04b9000fc59ac003f07bb000fc1e3c003f1255000fc244c003f04bb000fc12dc003f1661000fc07fc003f04f5000fc0f14003f0203000fc13cc003f08b5000fc1264003f016f000fc133c003f04bd000fc12fc003f001f0057c1314015f06ad0057c1964015f0eb70057c30bc015f007d0057c2214015f050f0057c46bc1141007d892a801f60932007d8099801f62cd6007d8269801f6099e007d89fc801f6000a007d8414801f60962007d825a801f60972007d8489801f60976007d825b801f60966007d8a6a801f62bea007d8b36801f60986007d838e801f629a604d6800fc4fe4003f0005000fc20a4003f04b1000fc12d4003f04b9000fc59ac003f07bb000fc1e3c003f1255000fc244c003f04bb000fc12dc003f1661000fc07fc003f04f5000fc0f14003f0203000fc13cc003f08b5000fc1264003f0133000fc134c003f04cf000fc12f4003f04bf000fc12cc003f065f000fc55f4003f15f5000fc59b4003f157b000fc0d04003f14d3038e400462cd60011826980046099e0011892a800460932001180998004600120011860f80046066a001182948004627f2001184898004609760011825b80046000a00118414800462cc2001181018004609e6001181d88004603fe0011827a80046078a0011845a8004602de0011805b80046016a0011805880046056a0011825880046096a0011825c80046097a0011825f800460a2200118ae2800460966001183908004606660011811a800462bf20011810f800462c2200118176800460a860011838e8004625ba001186f4800460e7a001189d0800460cbe001180088007e197e001f89a98007e0956001f80068007e0356001f8afe8007e145606188008c49540023166b0008c133c002304990008c04cc002313f90008c0014002308290008c12c4002304b50008c12e4002304bd0008c12fc002305110008c4e840023065f0008c5984002302350008c14f4002304d30008c307c002301a70008c244c002304bb0008c12dc002302030008c13cc002303b10008c07fc002304f50008c0f14002308b50008c05bc002300b70008c0ad4002307bb0008c0034002314dd0008c57c42b01000d81e28003624aa000d8356800360cb2000d8617800360a1e000d88078003624ce000d88d88144a001316610004c080c001301ff0004c4fe4001300050004c20a4001304b10004c12d4001304b90004c5714001312550004c59ac001309130004c12ec001304b70004c12cc001307210004c0cd4001303330004c0c3c0013046f0004c09440013024d0004c1dfc00130cbd0004c1ac4001305510004c59440013071d0004c06f4001314bf0004c10e40f91000589fc8001624aa00058b358001612260005825d80016096e0005819a80016066600058b30800162b8a0005800f80016000a0009824f80026093a000981298002604aa000980068002605be00098102800262776000982f980026001200118008801f61b36007d86be801f628a6007d8a49801f6096a007d840e801f61aa6007d825c801f6013e007d855c801f62292007d800b801f61e3a007d88d3801f602da007d88a8801f614a204f68004c0cd4001302050004c4eec001302df0004c0ccc001302550004c094c001313f90004c3d5c0013148f0004c13140013009f0004c197c00130009003ec14ac10c90011800280046003e001180068004605be00118b3580046066a00118b3080046040a001182f9800461d5a0011823d8004608fa0011828c80046061a001182f5800462776001181998004604aa001181298004608fe001183db800462b8a001189fc8004624aa00118008801f600fa00af825c802be0c4200af825a802be019200af8258802be015a00af840e802be015e00bd805d802f608ba00bd883f802f6014600bd804f802f6103e00bd8b40802f60c5200bd8599802f6113e00bd8573802f603ee00bd8173802f60a8200bd886281662013f01d7004fc08ac013f0cdf004fc23bc1a21) (ReplayFast.packedGroup 3 0x2b184ae82a62055f125507e340ab627f20b068151c019417cd02a180df82b5205330481049440a56086609348146c0ce414ed026d80ed8324a04d713f90461409a627f208b08131c4fe4115d026189fc8235204b7044904434096627f20968812bc4fe40fc9024b859981e52048f13f903744091618a606cc8121c4fe40e4d024189fc8178a045b125502f04088e166604a8810cc2ccc0b2101f7876d80dba03eb125508c3407c6038a10d080f5c4fe420c501e589fc8408a039b13f9082e4072600520d7080ddc4fe41b2501b189fc835f2035713f9055f406a624aa0acc80b4c21941511007b892a8247200ef13f904a1401d627f2093e8037c4fe41211002b8240821fa005313f9048a4008624aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x13f906c640bf606760af6817bc0ecc153502f189fc82c2203f701fb05f540ba603f60be88173c0bac1a7502e580bf82f5a05c7049505bc40aee08a60b008105c082c16a1) (ReplayFast.packedGroup 0 0x31581678371a062302d106e240c3e05a60e408185c114c1c39030780c1838420607))))
def a18 : List (Nat × Nat) := [(2,0x788200082011), (4,0x2c00f1070035416209f042020009e041), (6,0xe066af0bf04b01c80e004001fc0c8054027810407c03801b80c005a024), (7,0x2380610268074034011), (8,0x7883901c00c005d82c413e084040010407c030), (14,0x2e809e03b01b807c03a019), (15,0xd600fe07883901c00de06002c411c08002080f8076030), (16,0xa002000e204101f00f0070011), (20,0x197c38a041), (21,0x6282b01500a5), (36,0x50018008002080f007002f), (55,0x32f8714102041), (58,0x31a02b8082031), (59,0x2fc02b0082031), (61,0x3588710102041), (62,0x3b59c08d600f1070037818008e040010407c030), (73,0xfe07d03080ec03e01d), (79,0x3841a80c1057827c13a084), (87,0x6b008083c41c80e006002c413e084040010407c030), (94,0x1c0c2fc17c0bc03900fe07d03c81c80c805e02a010407c012), (96,0x15500fe07d03c81c80dc06402f015005e02d014808803e004), (112,0x28007f02080f006e030), (140,0x1f40f4071030817809a020), (141,0x5000e206102080f8078029), (145,0x50010007102080dc05a01f), (166,0x31a15f826c12e09402d815c0a804201b809e04501f00e006e030), (168,0x3ab1c0cd5e0e407002d810007f032015c09e03e01c00dc064016), (174,0x2000e106082f815e091), (177,0x702357871023a08003e81e40e406d03501840b805a02b0094044020), (180,0x38b1ac0cba1c5), (182,0x2000f1060827c132091), (184,0x6b10e285f02f00f107083501a00a003f81f40f20680320150078038), (201,0x1fa0f907883841760b8), (203,0x2000e10678334182099), (208,0x4001fe0fa077035019e0b7), (212,0xe20500082030), (213,0x2fc02a0082031), (216,0x2fc0304082031), (221,0x6082b8082031), (228,0x32f87141e20ef), (230,0x31a0710082031), (242,0x32e0710122027), (245,0xe202040fe041), (248,0xe2030413e099), (250,0xe205e4082011), (251,0xce0660138098040), (253,0x1c407e830415e0ad), (261,0xe805682a4132091), (268,0xe106082f815a0a9), (273,0x10006082b41520a0), (278,0x14005d820008203b), (288,0xc105f02a413a091), (289,0xc105f02b4132091), (290,0x1c407f83f41f209c), (291,0xfc05d010407a010), (293,0x10006082f815a0a9), (299,0x10006082a413a091), (300,0xff070830415e091), (301,0xc105682a414c088), (304,0xba056010407a010), (305,0xf005702a0082031), (308,0xf005702b0082031), (309,0x10006082b4132091), (310,0xfd07c8384132091), (326,0x55504e0240038010), (330,0xbb05782b4122085), (332,0xc506082c415e0a5), (336,0x1c4066030413e09d), (337,0x6340e201c4062011), (342,0x5fa05601c4082031), (343,0x10107c8304082030), (344,0xfc06002b013803d), (349,0x10007c83d81aa099), (369,0xcd064828013a099), (370,0x76b0e202040e2061), (371,0x5d00e20384042011), (372,0x1c4076030415e0ad), (376,0x63605701c4082031), (379,0xc005b02a0072019), (382,0x5550600240080010), (385,0x5fa05602a0082031), (387,0x6b10e202040f2061), (389,0xf9064826412c085), (391,0xfd07c839c1b00c1), (392,0xfd07c83841b20bb), (394,0xfd07c83c41d20bb)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f07d541ba61dea0f888373c0b5420c90271813883cca0dc702d5083841b86059e0f3e836fc3e5c195106db816e8402a0daf02dd080241b56059e0f408367c3ff41fe906cd816d8332a045f022f06d941b2603a20cdc8360c08cc1cd501c580e2833f20d7b02d306de41aee05ae0dce835bc02441c9906a38351834fa0d6b0e5d030041ace1a5a061c811ac08d41bfd06af868c839da0d5702d506e541aa604ea0d0c8353c075c19d906a580e8834920d430fcb067a41a7602f60d2e834cc013c1ab506978654834c20d2b0def05cd41a461b0601ba8347c11441b1101cf80e78344a0d1b02eb069e41a2e1eea0cc28344c36ec09a5068782678388a0d03018706cc419fe00ca0cae833ec49541cf5015f80af82be20cf7093906004042602120bfc833cc0ebc182d0677801a82baa0ceb003b05ea419ce005e0c128338c00e417b9066f81d782e3a0cdb02f3059e419ae07860a868334c03f4165d066786bb82d1a010f0087055b41996211e0bbe8331c39dc172106618629830620cbb01f9054a4196e005e0ab2832bc0b0415dd0655828b8390a0ca7040b059d4067e033e0b568328c05ec17c9064f810682cb207130389055541936075a0ac68323c0eb41761064585d081f320c8302d305d3418fe211e0b28831ec151417a1063b80c482cfa0c6b009905ca418ce05fe0c068318c114c1609062f811982f4a0c5b147d05914051e028e0ace809dc04ec15e1062b892a82eea0c530d1504924189e193601f08310c423c1245061b8233826c20c330447048b4185e176a092e830ac00e414fd0613892a824da0c23017d04da4183e24aa08a88305c495411b506098017826b2082f0417045540726039208d28303c322419210603892a821ca0bff125504d5417f608860c8682fdc00cc134d05f98429826920bef1255041a417d605f609a282f8c495410dd05ef88478211a0bdb125503f5417ae08a607da82f4c023c134105e7822281ec20bcb044703c64178e1522099a82f0c49540f9d05df822881db20bbb044903b84176e088e077682ecc11440ecd05d3892a81b9a0b9b0bb5036b4172e176a06d482e4c0c94133105c7822881b820b8b0d7703674170e2b8a06c882e0c2ed40d4905bf886f81aaa0b7b03cd04cb416de0d660e7682dac49540cb905b18229831320b530e2503a44168e24aa074682d0c00cc1329059f82978264a0a3b1255028e4148624aa052082cdc35dc0de90507892a8141a0a0b12550282402ae24aa00aa8054c4954015100a7892a8029a015b125500564027e101e009e80d7c0edc035d05998b468440a0b2f02cb0b34416560502162a82c9c587c0a5d0591816a857720b1f044f0aeb41636059615d482c5c203c2b2505898a81806ea0b0b14eb02974160e101e14e882bfc08142775057d802f84bea0af71489073b415e604ee13a282bbc51240a5d020f810784ee20aeb145f063e415c6050e13f282b7c533c0c01056d89b7814ba04ff027f09f0415ae092a13d882b4c0a1427d10567801684c620acb02ff0a094158e0886132c82b0c0b2c2781055f8ae284e120abb028509eb409ce04e613e282adc076426210559899584c7a0aa31495064a4153e005a127c82a6c4fe42345054b80a284b020a9312bb02664151e257204c882a0c45541f11053980e8842920a6702810860414b624be007a8293c469409a9051f89fc847a20a37021708e74146612ae12aa828ac4ab40a5d050d811f8447a0a17026f08554049e024e12708284c0c042179050382218446a0a0301db08bc413fe03b61182827ec085c21b504fb80de8477a034b01a50890413e6042e10dc8276c4504176904e98898859aa02430121093c41396189e13e68271c070c237104e181e483c3a09bf103105da4137601fa0f80826dc3f941d8904d9892a841aa09830f7b0264412a605b20ff28104c08241eed04a7822583e12094b044d07494126605aa104a824bc053c1e4d047182388422a092701d5075741246059e0eb88247c3b2c03e1048987aa84402090f02eb082d4121627f210808241c4fe41e39047f892a8424208fb027b0842411e6031e1026823bc112c19e503d181e8837c2040f02070650411d605b60cb48001c000c1c510473802e834aa08df01d106aa411b605b20dd68235c060c1c5d04698100835e208cb03cd06a04118e19be0ddc814ec0a7419650461892a8331208bf0d4d073b411761bda0b9a822dc213c1949045780ea84b4a08ab0deb0300410fe193e1160821dc35441ced043981dc82f62086f095705b1410d612ae0b188219c00bc1591042b892a82f7a022b011505544109e01fa0b208212c016c1689041f802582dda083b13f905854106e08860ae4820cc110c16350415816882cda081f02f306084102e16720c528203c2c9c098d0405884782a7a023b011d05e74100e04e60b4081ffc4fe4161903fd8568815ea07f7044f05a740fe617020b9a81fbc0b4c174503f581e482f6a07e302d305d240fae11ba0c6081f4c0b4c131503e78228821e207c3002f04c440f7e0076098681edc102c130503d982288201a07af0449040140f5610260bb481e9c113c101103cf89fc81fda0783045303ff40ece27f207bc81d4c11140f0503a5822981e2a0747125504bd40e86085e090081cec0f2c12f10395892a823f2071f044304bb40e3600be097481c1c4fe40dd5037f889d81ad206f7004f04b940dde27f206f081bac0c0412e10371892a817fa06df032d04b740db627f205f881b5c4fe40bed036989fc8143206cf125502e240d9624aa05c281b1c49540b810361892a816fa06bf125502cd40d7624aa049881adc564409a5035981698532206af146301aac521403e103538a238134a06a3142d026740646032212fc81a7c51441735034d89a2850520697132f026440d2627f210fc8155c0aac2335034780e384452068b06d9087840d0e239a166a819dc47542cd5033984ab84a7a066f10b3062740cae1e8e0b7e8191c4fe42049032184ab83d7206370ff105cd40c6608560e20818bc06fc1ad5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x123a83a3c08cc24e9074581d5844120e87112b026441d062b8a11288206c10342451073f813c845c20e7b021108b641cee24aa1184839bc0a7c23d5073588c0845ea0e670c21095241cc6047a12ae8397c075425cd01d780eb84b420e5b01bd08f041cae037a11f68394c06f423e90727803283fda0e4b0033078841c8e005e1020838dc0ee41ee1071981dc83dca0e2f01d9080d40496024a0f428174c3c1405d10715829e83d320e2701bf074241c4604660ee88387c1ecc1df5070d83d983f220457022b07e741c2e1df204cc8381c0bfc1d3106ff80c283b720dfb0f2d026541be604de1052837bc3cbc099506f580fc840ea0de702d1084141bc6088610668377c11141d2906ed842983c320dd7) (ReplayFast.packedGroup 2 0x1dd6291604ce83b8c0634284d076f811984f7a0edb0c3d090e41d9e238204c8809fc04fc227d01cb80e584b220ec709390896407f603fa126e83b0c0eec217d075588478479a0ea3044308cf41d3e216a085283a6c0674237d074b80e3847720e930c6f086b404e60272))))
def a19 : List (Nat × Nat) := [(1,0x23003700f8064022005), (67,0x4b80dc041017809803e011), (79,0x1c20c1057827c13a084), (83,0x50018008002080f0070030), (84,0x50018008002080f8078038), (85,0x50018004101f00f0070030), (86,0x50010004101f00f0070030), (132,0x7102c208003c8154040019), (138,0xed409c03e81840ba056), (142,0xd5e0e003e81740ac01d), (144,0xcba1c503c01840be01f), (146,0x5fc0fe06702c015c09e016), (147,0xd5e0e002f815009e01f), (156,0x38019007103501a40c0029), (157,0x4b00d604d01d80c005a011), (159,0x5c00f2071035813c09a030), (163,0x5fc0fe06b027813407602d), (175,0x4e80fa05b01f00ec05401f), (200,0xaf05682a4132087), (207,0x37819e0ca064824410e04e), (210,0x19e0c905b82bc132087), (215,0x2300290100064026011), (226,0x3fc1a80c104f826411c084), (228,0x197c38a10007e83c419e0b0), (229,0x7141c20cf05f02ec13e091), (231,0x35418a0bc05c0274132091), (235,0x3fc1c20d4068032418209d), (254,0x33c18a0b705782b4152091), (259,0x1e20cd0578280132091), (260,0x1d60c506082b4152085), (263,0x1fe0f107403401820ad), (277,0x3b81c80c105782a413e084), (279,0x3b81760b705802bc11c084), (282,0x3b81c80bb05802bc13e084), (312,0x3f41e20cf066827411808b), (313,0x1d80cf066831012208b), (319,0x1e20ee07283341920b0), (334,0x3880d706782bc13e09a), (341,0xf106482a414c091), (372,0x3b01820bb05802bc15a08e), (395,0x1c407f830413e09d), (396,0xdb06682ec13a085), (397,0xc105b82bc15208e), (400,0xba05b027808203f), (401,0x1c404881e00ce027), (405,0xbb05b8274132091), (411,0xf9070830013e09d), (412,0x5f905d02b808203f), (413,0x76b0e203c4120041), (417,0x76b0e203e01e2041), (418,0x1c407c83300c2051), (419,0xe106b827c132088), (420,0x6340e20500082020), (421,0x1c407f83f41ca0e1), (422,0x76a2e88710082031), (423,0xc105b82bc15209f), (424,0x65d0e2833809c04c), (425,0x5550e2833809c04c), (426,0xc105b82bc13e099), (427,0xe105b82bc13e099), (428,0xfd07c835418a0c1), (429,0x6b00e2833809c04c), (430,0x2800c0040010407c030), (431,0x2400600108078038010), (432,0x2400600108078030010), (433,0x2400600108070030010), (434,0x2400600108078038018), (435,0x24002100f0070030010), (436,0x2000c105f02f0170091), (437,0x1820be05d82a4140091), (438,0x1820be05d82a4132091), (439,0x1fa0cd06082b413a041), (440,0x28007d038810407c029), (442,0x38816101780b4052011), (443,0x1820be05c02bc13a091), (445,0xaa81c401780b4052011), (447,0xc681c407e02a405c02c), (449,0x1fc0ae04f010407e010), (452,0x1680ac054019802800c004), (454,0x25007102480b4052019), (455,0x38a0f605d82dc15e0a9), (458,0x1f80f90780304082030), (462,0x25807d03880b4054029), (464,0x1d00bb05c02b4152091), (465,0x38807f03c8194082014), (466,0x1f20d7050027c132094), (468,0x1ae0c905b8280132094), (473,0x2000c105e02a4140091), (480,0x2000f907a03c4192099), (487,0x2000c105e02c0132091), (488,0xd5e0f007002040fe013), (489,0x1b00a90500264128091), (490,0x1f80cc064027008203d), (491,0x1e80c105902b4152094), (492,0x2000f907a03c41b00a9), (493,0x2f007f03c81840aa037), (495,0x23806102680b403a019), (496,0x38811e00f8074022007), (499,0x1f20f106a83141820a9), (500,0x1fa0f907783901920c1), (501,0xcbe0fd07c83c419e0b0), (504,0x3880fd07c83a018209d), (506,0x258030016808c03a011), (507,0x3880fd07c83dc18209d), (508,0x19e0c105d82bc15a0a9), (509,0x1ca0c905802b4152099), (510,0x3880e00508278138098), (511,0xc6c0ae04f010406201e), (513,0x19e0cd05802a4140091), (514,0x1f80f0070030010207f), (515,0x1e00b6048014409e036), (517,0x2000ff07e83e41ca0e1), (518,0x3c417c0b705782a8122087), (519,0xba01c407f830413a01e), (522,0x1fa0fa07c83941c20c5), (523,0x3141780ba050027813a085), (524,0x16e0b005682a412208d), (525,0x16e0b00548290122087), (526,0xc6c0b6057010406c031), (527,0x38806e03400bc05a029), (530,0x1e00c005600c405e011), (531,0x1c00ce06601c40a2011), (533,0x18009c04c02400c2021), (537,0x23803b00f8074022005), (538,0x1740ae04f010407e01f), (539,0xc6c0ba057027808203f), (540,0x25007903880c0052023), (541,0xc6c1c406080b8058028), (543,0xba00ce04f0184044021), (554,0x1f80f9078033c182041), (555,0x1a00c906082b413a091), (557,0x38810007f83f419e0cd), (558,0xd5c0cf06082f815e0a9), (559,0xbf41c406080b0050010), (560,0x2800c002080f8060025), (561,0x1c20c105f027c134087), (562,0x2f807d03d01e40c201d), (564,0x1ce0c105782a4148088), (565,0x2f807d03c81840b603b), (566,0x1fa0f907883841820bb), (567,0x3880fd0608274132090), (568,0x2000f906b832418e0c5), (569,0x25803b01680a402200b), (570,0x1f20f107083781920a0), (571,0x1f20e50708314182099), (572,0x1f80f806002040e2061), (574,0x38a0d106782440e0060), (575,0x1f80f90780304102041), (577,0xbf40c104f010406201e), (578,0xc680fd07c8390082031), (579,0xc6c0ae0540104062011), (580,0xba00c105b823803c018), (583,0x1820b7050027c13208e), (584,0x1fa0f907883b81a00b0), (585,0x1920c1056827412208e), (587,0x10807f03e81ec0f2077), (588,0x38a0fd07c83c41c20cd), (594,0x1fa0f9075036018a0c1), (595,0x1fa0e106082f8132040), (596,0x1fa0f9072838418a0c1), (608,0x1fc0ba05b027810a03f), (620,0x38806c032810405e02d), (621,0xc6c1c502700b803c010), (622,0x1e00cc064014409e011), (623,0x1980c805d027008203d), (624,0x23802d0100074026011), (625,0x1b009f04c8244114084), (626,0x3880f107082b413a091), (628,0xd5e5d00e203c4082011), (630,0x1f80cc06402b008203d), (636,0x1e20cf054828013a091), (637,0x38a0d804f8274132085), (638,0x1e20c905c02a4148091), (639,0x1c20c905c0264128091), (640,0x1c20c905802b4132091), (641,0x1ca0c905b82a414c088), (642,0x50018008002080f006e01f), (643,0x50018008003f8104078037), (644,0xc681c4078824006202f), (645,0x1c20d10678130090010), (646,0x1fe0cf05782a814c09f), (650,0x1fc0e505d027808203f), (652,0x17409e04c010407e018), (653,0x1e20ea05b82a4122085), (654,0x50018007102080f8078038), (655,0xc6c09d04581c4082031), (656,0x71009e0410180044018008), (659,0x38a0ce054027c120031), (662,0xd620f00600204082029), (665,0x1fa0f107083341760b0), (668,0x3880f906c830413a099), (672,0xaaa1c50700330190060), (675,0x1fc0e505d02d808203f), (676,0xc6a0fe07282e808203f), (677,0x38a0fe07801bc09e02f), (678,0xbf455507802a0082031), (679,0x23804d01d807c03a019), (680,0x1fe0fd078833c16e09f), (684,0xed61c4070833c0fc07c), (685,0x1a00c1056826412208e), (686,0x1e20eb06e033412208b), (687,0xc6c0ae04f027008203f), (688,0x3880ff07883901c20d4), (689,0x1ca0c905b82a414c091), (690,0xba21c405681c005c028), (691,0x23004901b807c03a019), (692,0x388100078833415a091), (693,0x1e20cd06482c015a091), (694,0x1fc0ae04f021408203f), (695,0xcba0f006a8304102041), (696,0x1c20c905802b413e091), (698,0x1e20cf05b82bc15a09f), (699,0xcb80c105d026408203f), (700,0x1f20f10678324132087), (701,0x19e0c906082dc1600af), (702,0x25807102680b405201d), (703,0x1fe0f107283141820af), (705,0x1c20c1057827c132084), (706,0x18209902080fc076010), (708,0xd600f1060827c082031), (709,0x1c20c105d82bc13e084), (710,0x3880ff07883901c209f), (711,0x1b00c90548274132096), (712,0x1fa0f1072838417609d), (713,0xed60c1057010407e010), (714,0x1fa0f1077038419a0a9), (715,0x3880ff07883841a80af), (716,0x1e20c105b82bc152088), (717,0x7101c0080038818005e01f), (719,0x7102f00790388160082029), (720,0x1600a001f00c8044018007), (721,0x44009e04902080a402200e), (724,0x7100fe07103380a4048016), (728,0x4001f20e10680334140099), (730,0x50018007f02080f0070030), (731,0x7102020f90748304152094), (734,0x2000fa07a02a808003a00c), (735,0x71022208003f81840b601f), (736,0x155038801f00e8064022009), (737,0x30015009e04c00a004201d), (738,0x71028208003f81c405e017), (739,0x4001f20f607402c0152088), (740,0x5c00e206e0308124082029), (741,0x7100fe05b015008003e019), (742,0x7100e806102a809003e019), (745,0x5000fa07102080f8070011), (748,0x3e41ca0c505b02c015c0a9), (749,0x3fc1f20be05b82c812c036), (750,0x3a01cc0c105b02b815a0a9), (751,0x4001f20f606483141600a9), (752,0x50018004101f00f006e030), (753,0x3341820ba04e826412208a), (754,0x4001f20e806b82f816e036), (755,0x3fc1ae0be05b82c8132036), (756,0x4d816c07f03c80ec06e026), (757,0x4001f20e80648280132091), (758,0x500180079030810407c03c), (759,0x5f80fe07a037013c08201f), (760,0x50018007d0388104070030), (762,0x2000f204901800a4040019), (763,0x5000f206102080f8078030), (764,0x7101fa0db050027c13a08b), (765,0xdc05e02900f806402200c), (766,0x3a81920b70548298148088), (767,0x30010006802080b4052008), (769,0x3000d804101d80bc05a029), (771,0x3fc1f20e406f03501820b7), (772,0x4780fe04f01d807c03a011), (773,0x50018008003f8104076038), (775,0x4400a004902080a402200e), (776,0x5f80fe079037018406e01f), (777,0x7101000790340160082019), (778,0x4700b804d01d8074032011), (779,0x155038801f00e8064022004), (780,0x7141f20e705f02dc1640a6), (781,0x3f41c20d7068033c1920a0), (784,0x174c1f80f006002e00fe041), (787,0x3f81fa0f9064830413e099), (788,0x3141700b60500278132085), (789,0x1ac438814103e81c409a041), (790,0x7141e00e004801c00a204f), (791,0x3fc1d60e406b833c1760b7), (792,0x4001fa0f907b03ac19a099), (793,0x1dac3880ff07e82b4062020), (794,0x5f80fe07a03c818406e01f), (797,0x5c00f207103701b00c2049), (798,0x7141ae0be05c02dc1640a6), (799,0x3f81e00e0057020408202e), (800,0x7101fa0f907b83041780ad), (802,0x7101fa0c1056828013e09d), (803,0x46006e01f00c8050022008), (806,0x46006e02000f8064028008), (807,0x3c41dc0e7068033415a0a9), (808,0x1c0c38811f03f81e40e205e), (809,0x4001fe0fd07c838419e0c9), (810,0x1bb42020c103e01e00e4070), (811,0x3fc1fa0ee072038418209f), (813,0x4700b804d01d807c03a011), (814,0x39c1c80cf05782b415208b), (816,0x7102000ff07c83d01dc0a4), (817,0x7101600af02000b0050010), (818,0x71018007f038817808202f), (819,0x7101e00c005601e006202f), (820,0x3c01c00ce064014409e011), (821,0x5f010007d03c817c0b603b), (822,0x17401800be05b818404201d), (823,0x4d816c07902b80ec06e01f), (824,0x47007802d00e8068032011), (825,0x1740aa81c404c007c03a011), (826,0x7100fe06102d80a803a019), (827,0x5800fa061027812403e019), (828,0x5e010007d03c81bc0ce037), (829,0x7101f00b005682a4132085), (830,0x50010004101f00f0060019), (831,0x4b00e204d01e00b4048011), (832,0x5800fa071030817809a020), (835,0x38419c0c0027010003c018), (836,0x7142000fd078838419c0cd), (837,0x7141f80f805e02e0164085), (838,0x7101f80f003e01c0042011), (839,0x4001fc0f906a831416c0a9), (840,0x17e01fe0e40608210082031), (842,0x1ac0cba0cf06082f815e0a9), (843,0x17483880c1057827c038010), (844,0x4400a002f016808002200b), (846,0x7102fc07f03c81c40d603e), (848,0x3141600ae0500278122085), (849,0x1ac0cba0a004e8264098048), (850,0x7101ba0d5060827413208a), (851,0x3c41c20de06a032418209d), (852,0x4001c20d4067832414009d), (853,0x3f41e20e106f032418a0a0), (855,0x3901820bb05802bc15a08e), (857,0x18d038812c05702b009a029), (858,0x3541820b205882b0150041), (859,0x4e817407f03580ec05e01a), (861,0x3f41e20ee06483141820ad), (862,0x3f41f20ef072033418a0c1), (864,0x4001fe0ee07203781760b7), (868,0x7141a80c105d82dc13a099), (870,0x3e41e20e106f033c13e09d), (871,0x7141f20f0070833c19004e), (874,0x3f41f20f107483501600ad), (875,0x3e41e20ee07203341820a9), (877,0x3e41e20d406783141820a9), (879,0x33c1820af054027c122084), (880,0x3f41f20f105c82a0082031), (881,0x3f41e20e106682ec140091), (883,0x3f41e20e105d827412203b), (884,0x7141fc0e0066032013c05f), (885,0x58010006102f0124032011), (886,0x7102000ff06f035c13e08e), (887,0x3641ae0be05b82c8132036), (888,0x3c41d40e405b82c01520a4), (889,0x3f41f20e707082b4152094), (890,0x3e41dc0af05682a411c087), (891,0x3e817c0bc05d82c811603a), (892,0x4001fa0e106f033c19a099), (894,0x3e81ca07c030013009003a), (895,0x5f00fa079035817008203c), (897,0x18d01d80c105d82b414802e), (901,0x1740aaa0fe05d021408203f), (902,0x7141fc0ba057021408203f), (903,0x18d438a0fe05d021408203f), (904,0x4001fe0ee06f03501760b7), (905,0x7141bc0c105e02ec13e09d), (906,0x174038a0c105d823803c01c), (907,0x34019a0c10578264122084), (908,0x5e00f207603a01c40c2029), (909,0x5e010007d03c81d80e2029), (913,0x155038817f00f8074028011), (914,0x46006e02900f8064028011), (915,0x4a00e204901c00b4052011), (916,0x7141fe0cf057827c13a099), (917,0x7141f80f804f8274132085), (918,0x3f419e09f04e826410c084), (919,0x35418a0c105d027813a091), (920,0x3fc1c80b705802bc11c084), (921,0x39019e0be05782a4122084), (922,0x38415a09e04881f0052021), (923,0x3fc19e0af050027c108031), (925,0x7101c00c004f027004201c), (926,0x3c419e0ad050026412208e), (927,0x7101fe0f1070833c18c08e), (928,0x3e016e09c03c010407c011), (929,0x1bb43880f80780394102041), (930,0x4a00ca03701800bc052008), (931,0x7142000ff07703781760b7), (932,0x7101700a90500274132085), (933,0x3841ae0cf06282ec13e099), (934,0x35c1920c6053027c122087), (935,0x4041f20f7070833c17e09f), (936,0x3a81d00e405b82c0152088), (938,0x5f80fe07102d813c08203b), (944,0x4600f20490100064028011), (945,0x7101fa0b005682a413e099), (947,0x197026c0ba05b01d8082016), (950,0x4001e20e4068033415e0a9), (951,0x4001fe0f107203781760b7), (952,0x17e0280079030810407c03c), (954,0x1ac0cba1c507882bc09c041)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4280efc077c15d904d585878135213e70187056b427c600320b1484f7c30541819028f814782a9a13db0b9705c94019600ca0ad884f5c110c160509e980bd82b8213cf002f05f64279607860a2684f1c0f0c144900f9807c829ea13c31255051540bee05f60a2284efc00fc144109dd80c38287a117f1255045f4276e005e0a1c8424c30c41091083d892a820f213b308eb06424215624aa085484ebc022c143508a1892a82282108312550420420fe24aa083e8426c4954109909d5892a8286213a7008f050b41fe61efa07f883bdc53bc0ef500ff807f8284213a303af05074273e07720a0c802dc016c141509cd892a828220ebf125503af4272e00ba0a0683aec49540eb909c9892a8280a138f0065050041c1624aa07048380c49540e01075b892a81d6a138b125504fe4174624aa05d08407c0bd413f50205892a8499a01df080f00774006e003611028009c07e4002500a5810280292022701f900894270e093a168e84e0c59ec1781020d81068594a137f077f0b21426f61b92162c84ddc57cc0a5d09b9801b8574a1037081b0ae54214e10a615c684dbc0b0c2b6909b58112856921367156d0297426c6211e1544806cc310401b109af8a9b814ba135b07c10a99426ae18a6150e84d4c53dc0c0109a781de8503a134b027909e14268e298604d28159c0acc275109a180f885092133f14d7026742676262a06d084cdc510c1929099988268528a132f038509b34265628b2093884c9c0eac27f5099181d784ffa131f027f09e940656032a12f884c5c309c2789098980f88506a049f024f09da4261e04f2135084c2c51c4127107c583e284f6a0727039309d240cb6065a13408148c0a44274d098389af824e2130310af09d8425fe059e13ac8031c018c2675097d81e484ff212f7108f099841326238e04c884bcc060c21c1097780c18464212eb02330963425ce021610d284b8c00dc231d096f80e98484212d703c9084d425a6209a109484b3c42dc0a5d096580fc847f212c7017d087f425860382110e84afc4fe42191095d8014842a2042f021708cb4256e028a12e284acc21dc226909578432849ea12ab12e9096b4254e2536052e84a7c0e1424b9038781c3849da12930c3f08a242516042e125084a1c06f4220d093f80ed845d2127b003b094b424de046611d6849ac30a4250d093380e9848d2126301d30923409de04ee118c8497c08e42231092d825d846f2125712190637424a626f60b7e8493c42c4189d076983b48458a124b08e1095b4248e22160c4e8490c06f423e1091f80e0847ca123b1623063b4246e25220baa848bc115c1d190915808583b0a122715c50766424461d0e0d688487c0bcc1d35090b80de840a21213006d07c74241e1ea604c68113c089c1dc90903892a83f9a12030fef09db423fe01360e96847ec421c09a508fb89fc83e2a05ab02d50834423e607960f6e847bc30541dcd08f581e583c5211e70e830263423c601160fdc8477c01941f1908e981d683e4a11cb003f07da4132e1ea204ca8471c08f41ec5084b842583de211bf008f0759423760422106c846dc0b6c208d044b82258402211b3103f06304235e03a20eaa846ac00e41ac508d3801c838d2119b01d106534232e03a20db68464c06fc19e108c580e0833a21187053d066d4230603060d4e845cc1dfc19c108b7801c838f2116702bd0663422c605860dd48457c0b5c1ba108ad870281802089f044f06b7422ae11c20dae8454c08cc1c25041182088347a114b0c1f06934228e093a0dc0844fc114c1c3d089d886f839c21137005f069a4226600620d6c844bc352c08bd089582aa8345a112702eb06b042246007e0d4280a0c05041a01088f80c0838e2111b0181067b4222e007a0e3e8443c495416d10885801f82ee2110703b7056542206006a0afe843fc00d41739087d818082a8210f7009705d4421e61aee0bac8100c08041525087587e584b7a10e70411054e421c605e60abc8437c30a416d90409820482bca10db018b05c5409f604fa0bb68435c09dc15f9021b810d82b4a10d301bd05604218e04720bb28430c1114162d085f871282b7a10bb0c2705514216610960b4c842bc061c15b90847803d82fe2108b039104fb4070e038609f0841cc246c18b1083780298247a106b005504fa420ce065209f28418c495413f1082f807982a020207010304f6420b600ba09ea8153c0a9c11b1082b822782302104f002d04f442096030209e68411c151413c9082185da8278a103f0443043d42076057a09e0840cc23ac19050813815e83202101b003504ee4202e02ea09da83f4c49540fd107df80ba827620f93045303ef41e1e24aa078680a1c050c13ad042d821681f221013006b04ea4201e077e09d08401c4954139904498224831a20fff017704e54114608a208fa8369c2ed40da507f7801d827220feb02ef04e341afe21be06be809ec04f4138907f181d58270a0eb3108f03ac41fbe077209c083f5c013c137d07e78040826f20df7108f037d41f96009609ba83f0c0eec137107db8180826da0eaf125503ab4173e24aa05ce83a9c49540ea501ef8621807ba026f013708814001e01f2000681cfc0e7c18f907d981e185992085304290b2741f5e0852164a83eac58fc189d07d381798579a059702cb0aed41f4600ae15cc83e7c089c2b5507cd8119856820f8f159b030040b4605a2159683e1c01642b1d07c18a9c801ea050302810a8e41efe007a14f883dec085c27b907b9801884bfa034701a3097a41ede1852149a83d9c0afc292d07b18a438133a0f5b03ab09f741eae0792139483d4c07e4296507a78a25818020f4b144f030041e860fea130283cfc528418e9079d802a84cda0f371305043b41e5e058e14ca83cac0af429310495824a8501a0f23021109ea40a16050a13e48218c10c428ad0283814184fc20f1b148d088141e2e051613ec83c4c05f4280501dd80ee84c3a0f0b01a7098941e0e20ea137e83c0c0b04298d077d8a19831820ef3142b089741dde031e132681a1c0d0c2651) (ReplayFast.packedGroup 3 0xa5780c1837ca14a701d1066b429261ca60624851cc0b6c1ca10a2b829b8393a14530053070d4289e05e60d448512c013c1a41018780c3834ca14470183073642886219e0e148209c104c1b850a1f8402832c202eb017506694287600ba0caa850dc013c1abd0a19892a8391a142f0c1506ab428560be60dbe816fc0b7c1d690a1380c1838c214230601070b4283e011a0dde8506c00ec1b490a0b80c1838da1413017d06b94047e023e0e668017c00bc1b9901d580ea8343a140f004b068542816007e0cac8501c01ac18150a0185da82dc20133009905ff4041e020e0b48808bc045c16a509ff81db82dd213fb087705b3427ee07560bae80c2c061417c509f981df8303a13ef005305cf427d624aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3ab07e642a0e1fae0ea6813dc09ec1e6d069b834d83bf2150305f3081a429fe05ba1056853ec49541fd5029b814d8379214f7017b06a4429de02fa0cfe80dfc06fc19d5) (ReplayFast.packedGroup 0 0x2d9816c83a22151f03b7082f42a36209206008545c0a1c20850a89819284162150f))))
def a20 : List (Nat × Nat) := [(3,0x5200f20670278124032011), (9,0x78839019e0c505d82bc15a0a9), (13,0x35819741e20e4070830415e0a9), (23,0x5c0280134076030017807c03a011), (45,0x17009701f40e206702780f805e011), (49,0x35887101e00e103c81c408202d), (50,0x8003881b80a004d01e00b4048011), (76,0x7f03c81c40c205801b80c404001f), (82,0x7883901a00c1057828411c041), (108,0x8003f41e20ee07203401600a9), (119,0xe283c41c20d506082e813a090), (124,0x5540a401a00b004f0248044014004), (127,0x6b10b002000f2071030817809a020), (129,0x3c81c40dc06102f0124060020), (131,0x7902b80f806e0320130064028008), (137,0x7702ec15e0ad054827411c084), (139,0x8003c81840aa05001d808003e01d), (143,0x7f03e81840a004f01d80bc04001d), (155,0x3c41c80c105b82bc152084), (158,0x4001f40f404d01800b404801d), (160,0x3881ac07c03c01b80bc05a029), (161,0x3f81d80e206c030813c07c030), (186,0x6b10be01fc0fa07a03c81840ac03c), (194,0x75638185f00fa07a03c81c40cc041), (195,0x75638185f00fa071033018407601d), (202,0x6483141700b00548298132096), (209,0x18d01a80af050027c10e036), (223,0x70232e83841a80c1057827c13a041), (225,0x6c034019a09f04c8244110084), (234,0xf1072035018a0c104e824411c084), (238,0x3fc1c20d40680334182099), (239,0x5d2070830417c0b8058028403c01c), (247,0x3fc1e20e4070835016e0af), (256,0x7703901820af054827c11c084), (258,0x7f03d01b80bc04101f00f0070030), (262,0x78839016e0ad0548274132084), (267,0x31a07101e20b10488134052008), (269,0x31a15503880f106082c407c011), (275,0xe283fc1fa0e006082ec13c09c), (295,0x8003e41ca0e00628304130045), (315,0xe203fc1e20cf064827c12c084), (317,0xf107703901bc0cf05f02bc122084), (318,0x75038419a0c905b82b4152088), (320,0x3e41e20ee072038419a0b0), (321,0x38419a0bb05802bc13a091), (322,0x7101fe0f1077033415a091), (327,0x6b10bc03841b209904001fc0d0054), (328,0x7c83c41c20dc067826412204f), (333,0x10007f83b81ae0d006782f811c04e), (339,0x7f83e41e20c90500278132094), (345,0x7f83e41e20d406782f81760b7), (357,0x7101fe0f1070833c14809d), (360,0x3f41f20e106f03401760b7), (362,0xe203f41e20e1057829c12208c), (364,0xfd07083781a80cc062830417809d), (367,0xf107203841a80c506082bc152084), (381,0x6802c0140060029010006402200e), (406,0x39f87101fa0f007082bc0fc070), (417,0x1dacdda1c407c0274102041), (451,0x32e974038a09c00f806c032017), (457,0x32e871425006a01c00c0052005), (463,0x1ac0cba0f106782f815e0ad), (516,0x5b01fc0fa07903600ec06e026), (520,0x6082e816e0b005782b011c087), (521,0xee06f034019e0c9062823c11204e), (532,0x3701b00ad054827c13a099), (534,0xe283541780ac0500274120084), (536,0x39418a0b805b02c015c0a9), (548,0x7783901820b605702b41560a9), (549,0x6783301900c506082a4132091), (551,0x2bf03a01520a404c80c405e02d), (552,0x7c83241760b005682a413a084), (586,0x3f419a0c905682a4118088), (612,0x32e04e81740b603d00f807801a), (613,0x3581978ba20c104700e805c02c), (618,0x65d0e285c01e00e006701a005e005), (743,0x6001b008203b01c00bc05a024), (744,0xc004001840bc05c028010407c030), (845,0x6b10b002000fe0610280134040019), (863,0x358871023c06102a007c034016), (873,0xe201fc0ca06102a809003e01d), (893,0xe205f826c07f03d019c082016), (896,0xc004001b808203e01800bc04c00e), (898,0x7903881b00c205002080f8078029), (937,0x40010407603801780b404800c), (939,0x5b817808203701800bc03e00e), (940,0x5b81fc0d604101d80dc06002f), (941,0xc003f81c40ce05e028010407c030), (942,0xc003e81840bc0500268104070030), (943,0xc003e81840bc050026810407c038), (948,0x31b17e41fc0c005d02b813c03f), (955,0x197c2c0071030813c08201f), (956,0x3f41e20e10678104062011), (957,0x6b10b002000c204f024811404001d), (958,0x3f41f20f106a82e0082031), (960,0x3fc1fa0e407083501820af), (961,0x4001fa0f10678314152091), (962,0x35019e0bb057828013e099), (963,0xb882000f206802c010407c030), (964,0x5f80fe079030816c076037), (965,0x3c41c20b70548264122037), (966,0x1ac0cba0f106082bc15209f), (968,0x7101e20ee066832415a091), (970,0x3fc1fa0f9078836818a099), (971,0x3fc1f20ee072038418209f), (973,0x17e415e0ab053810407e01f), (974,0x4a00f207101b80bc052024), (975,0x1ac0cba100070833c13e099), (976,0x17e02800c005602a0100041), (978,0x17e41820af04f8260082039), (979,0x19741e00d506081e0082030), (980,0x7141fa0cf05782b4152099), (981,0x4b006002f016809003a00b), (982,0x4a00d004901b80a4048007), (984,0x1ac0cba1c505b82c015e04e), (985,0x3fc1fa0f9078833c16e099), (987,0x4001fe0ee072035016e09f), (988,0x580100061027813403e01d), (990,0x7101e20d106282a4122084), (991,0x4700c204d01e0074028011), (992,0x1ac41fe0f00728384102041), (993,0x1ac438a0c003f81c408202f), (994,0x8003c419a0c905b82c0152091), (995,0x3041760af04f0260082039), (996,0x8003e41e80c90628280132094), (998,0x7141fe0d705d82dc13e099), (999,0x3fc1e20e406f03501820bb), (1000,0x1740388141070810405e011), (1001,0x17401fa0c104e8230110018), (1002,0x17401e20e1060827c13a018), (1003,0x3701b00b8056827c13a099), (1004,0x5f010007d03c81ac09a03b), (1005,0x3f81e40e203e01b80bc05200e), (1007,0x3f81f40f407902c013c07c037), (1008,0x3e81e40e2049010006402c008), (1010,0x5701a007603701780b405200e), (1011,0x3f81f40f207602f016008203b), (1012,0xa001fc0e204101f00f0070011), (1013,0x37014007c02f016808002200b), (1015,0x3e81e40ca03001680a8052026), (1016,0x2aa05040d003b01b80b4052011), (1018,0x2c013c08203700f8068032014), (1019,0x3f81840b603e01d80a803a019), (1020,0x65c05d02d810007f03c81b80bc016), (1023,0x3f81f40e807101d80bc05a024), (1025,0x3e81e40e204d022810407c029), (1027,0x3280ec06e03001780b405200e), (1028,0x4001c40d004d01e00b4052011), (1029,0x3f81f40f207603580ec05e02d), (1030,0x3081700ae05001c007c032014), (1031,0xb702f010407803701780a803e011), (1033,0x3b583fc1fa0fa07c83b81bc0ad), (1036,0x6d035019e09f04e826410c084), (1037,0x39f87101fc0fc06001e0040011), (1038,0x7f83f41f20ee06f035c18a0a9), (1039,0x5f02dc1640b0054829010e036), (1040,0x2aa0710282030017808003e004), (1041,0xe285040f205702080ec06e019), (1042,0x3e81e40e206702b813c09a038), (1043,0x2aa07100ae02d00f8074032014), (1045,0x6482d81600ae05682a4132086), (1046,0x3400e005a02a014809803a011), (1047,0xb801e40e206e036013c09a030), (1048,0x6001fc0f206e02f0104078037), (1049,0x3e81e40c205e02e015c0a0037), (1050,0x3e81c409e04901780a404c008), (1051,0x9701b80ce04f01f00bc052011), (1052,0x32f83f41f20f1070833c118088), (1054,0xc002080f807803801800bc04600e), (1055,0xc0027810407c03c01c00c003e013), (1056,0xc0040013c08203e01e00e003e013), (1058,0x2aa044410a03b01b80b4052011), (1059,0x358871018007d0388134082020), (1060,0xf107603a01c80d40678314160084), (1061,0xe283301900ba05b02780fe03f), (1062,0x7903081780b005002080f8078030), (1065,0xe203b81a80d0067827c13a084), (1066,0xc004001840aa050022810407c030), (1067,0x3e81d00e20680308134078030), (1068,0xe283c01980c806002b8158031), (1070,0x8003fc1c80de06a033c18e0be), (1071,0x35887102e208003e81e40e2029), (1072,0x7f83601ae0be05b8264110036), (1073,0x7f83f41760ad050027c13a08a), (1076,0x35819741b40d4066027c13a099), (1077,0x78839c1c80de067832819204e), (1078,0xbc04a00f20760388104052026), (1079,0x7f83841a80bb04f824411c084), (1080,0x2e803fc1a80cf060827410801e), (1081,0x73831818a0a904b024411c087), (1082,0x72035019e0c505802b4140091), (1084,0x35887102f208003f81c40a002f), (1085,0xbf02000fe07a03c81c406e02f), (1086,0x31b03f81e00b6038010407e02f), (1087,0x3c81c40c203d01b80a403e019), (1088,0xe202000fe06102b814003e019), (1089,0x8c015406e029010007c032011), (1090,0xb002000fa0710308154032011), (1091,0xe2030010007902c010404e019), (1093,0x4001840bc0500268074034011), (1094,0x3e81e40e205802780e005a029), (1095,0x35887100fa07903881b80a0030), (1096,0xe205e40f206101800a4032011), (1097,0x2e807102f20e104c80c005a011), (1098,0xe282f01700a004e8264122085), (1099,0x38117e83880c103000b0050021), (1100,0xe2047410007f03080ac03e01d), (1101,0x3ab1c0caa81c40bc81c405a029), (1102,0x3811abc38811e030815003e00e), (1103,0xe203fc1f20e60648274132096), (1104,0xc004001fc0ec06e02f010407c030), (1105,0xe284001fa0f106a033c1920b0), (1106,0x6e83641a80cf05f028013e091), (1108,0x7f839c1c80db06a033c1760b7), (1109,0x72033c1960c105f02c015e084), (1110,0x6a830413804802080b005001c), (1111,0x7e83c41dc0e40648314182091), (1112,0x2e803fc1fa0ee072035018201e), (1113,0x7f83f41f20ee075835c1a80cf), (1115,0xe204a006002d0148074032011), (1116,0x358197438a100070833c182099), (1119,0xc0040014008203e018004401c008), (1120,0xbe01f40f207103080f005a01d), (1121,0xe283501820bb05b828013a099), (1122,0x70837817c0bc05b827c13a08b), (1124,0x7f83501820be04f827411c084), (1125,0xe283301900c105d82dc13a099), (1126,0x3b5871019a0c104e8264118020), (1129,0xe202000fe06102b8074032011), (1130,0x2aa071025e0300148074032011), (1131,0x72037c1a80c50608274132084), (1132,0x7e83e41e20e40680204082031), (1133,0x7c83c41c80e106a02bc122084), (1134,0x8003f41e20e605d82b412203b), (1135,0xe284e80fe05b01e00ec06e01f), (1137,0x7f83dc1c80bb05b82bc11c037), (1138,0x358850410006102a0124032011), (1140,0x9b02d807c03701900a4032007), (1143,0x4001c40dc04d016808002200e), (1144,0x9d02e807803b01b80bc05a01a), (1145,0x31b17e41ae0c105f02ec14c036), (1146,0x3e81e80f207603881a007002d), (1147,0x35887100fa07903881b80c2011), (1148,0x4001f40f407102e00b4054029), (1149,0x2e803541980c80608104038018), (1150,0xe283e41e00d10670240082030), (1151,0x4001fc0ec04f01800bc04c01f), (1152,0x32e87141a80cc06401f009c03f), (1153,0x40011408203b01c00bc05a005), (1155,0x32f17e41820be057827c074036), (1156,0x778304100071026810405a011), (1157,0x35819741fa0d4066027c13a099), (1159,0x2e807141bc0c105e02ec13a01e), (1160,0x2e803841820bc05d828003c01c), (1161,0x6a03041760b704f010403c018), (1162,0x4001e40ec0710370184092030), (1163,0x6803141820ad0540274130091), (1165,0x7f833c15e0ad054827c11c031), (1166,0x7f03841800ae04f8274132084), (1167,0xe283841bc0be04f827413208e), (1168,0x6d033c18a0bc05d827c13a099), (1169,0x357038419e0a004f8274108018), (1170,0x2fc039019e0be0578210082031), (1171,0x70837817c0bc05b827c13a08e), (1172,0x35819741e20cf05b8274132091), (1173,0x35819741c20ad054828013a099), (1174,0x32f17442580ba05702b015000c), (1175,0x7f833c1760af053027c12c03b), (1176,0x8003c41c20cf062827413204f), (1177,0x70833c1920c505b8274132045), (1178,0x8003fc1f20ee072035015e09f), (1179,0x7f83c41a80bb05b827c12e037), (1182,0x3081780ae05002680dc03a019), (1183,0xe204001fe0e106b82b4132091), (1185,0x6f02b413e09d04d026411c084), (1186,0x78834016e0a90500264122037), (1188,0x7f839017c0b005782b415208e), (1191,0x32e974038a01f00e806c032017), (1193,0x66032015c0a804f010407e028), (1194,0x7c83c01c20d00608280082030), (1195,0x358197438a0cf0580244118088), (1196,0x376071023c05e02a008003e00e), (1197,0x32e87141a80cf04881c40de02f), (1198,0x32f87142e008003e81c40c8030), (1199,0x2fc071025011805402600b0041), (1200,0x70833c18a0bb04f8274132084), (1201,0xe205e00fe079030808003e019), (1202,0x7c83b815e0ad054827411c084), (1203,0x32e03f81fa0f9057021408203f), (1204,0x8003e41c20d4067831413a099), (1205,0x2800c005a023010007402200e), (1207,0x8003841a00cf062827413204f), (1208,0x2aa071023c07f030807c022004), (1209,0x4001f40f2061026812405201f), (1210,0x7f839c1c80d4067831c1760b7), (1211,0x358871025e07d03c81c00c2055), (1212,0x358871023e07d03c81c00c2055), (1213,0x3b51abc38807f032010406002f), (1214,0x2e8155438812c01800b403a011), (1215,0x7e83e41e20ee07403901a00b7), (1216,0x7c83c41c20d5067831413a091), (1217,0x78833c1920b005682a412208e), (1218,0x35819741e20cf05782b4152099), (1219,0x7f83c41c20cf06282c0152084), (1220,0xe203fc1fa0c905782b413e099), (1221,0x7f83901a80d0067833411c04e), (1223,0x7883b819a0c905b82c0152091), (1224,0x9b01e40ae03e01b80c805e007), (1225,0x9b01d80ae03e01b80c8052007), (1226,0x35819741e20b705682a411604c), (1227,0x3901680ac05401b007802e006), (1228,0x8003e41c20cf062827c13204f), (1229,0x35819741fe0fd0788304082031), (1230,0x35887102820ff0780384100041), (1231,0x358197438a100070835013204e), (1232,0xe203fc1f20cd05782b413e099), (1233,0xe284001e00e106a8338140090), (1234,0x7883901c20d4067832411c04e), (1235,0x2aa071015a04101d80bc052011), (1236,0x3b583c41c20c10578264102041), (1237,0x3b587101fe0fd07803841bc0be), (1238,0x35883fc1e00e106782f8102041), (1239,0x7f83c01c80e105d020408203f), (1240,0x35885041f80e003f81e408203c), (1241,0x6f83501820b8057027808203f), (1242,0xe283fc1a80c105d82dc13e036), (1243,0x7f83f41c00d406082ec13803a), (1244,0x2aa04400c204901800b403e011), (1245,0x35817401aa0c1057027c08203f), (1246,0x3b583f01f006c02e010407c030), (1247,0x358197438a0f1070837818209d), (1248,0x32e83c419e0be05782a4098048), (1249,0xe283c41dc0e50700338160090), (1250,0xc003f81c40d605e028010407c030), (1251,0x8003e81c409e03e01d80bc05a011), (1252,0xc004001c40dc04f026810407002d), (1253,0x4f024811405a0290100074032011), (1254,0x8003881b80a004d02080f807002d), (1255,0x6ae0e2850410007d03c80c005a029), (1256,0x1c504001e40e807103380ec06e02f), (1257,0x6ae0e281fc0fa07902780ec06e019), (1258,0x80030817809a04502080f805a029), (1259,0x6b032e87140dc03b01b80bc05a029), (1260,0xda06a033c14c09f04e8264110084), (1261,0x5e027813407c03b018007c03a011), (1262,0x7d03881840bc04f02680c005e020), (1263,0x8003c81a00c205e02800a4032011), (1264,0xc004001e40ae04101f00f006e019), (1265,0x1c504001fc0fa06e02f00ec06e01a), (1266,0x1c503e81b80d603b01b80c005e00e), (1267,0x8003e81d00d804d01d807c03a011), (1268,0x75638185c00fe07903881b00a0030), (1269,0xf605f02dc1600a90530284132036), (1270,0x76b0e203f41780af0568274132084), (1271,0x1c40a082000e206503080e0028011), (1272,0x8003881b009e03e01800bc04c011), (1273,0x7d03a01c40c205802680f0040011), (1274,0x1c405802a414808003c8160082019), (1275,0x6801f00dc05e02a014809003e011), (1276,0x7a03700f807603001780b404c01a), (1277,0x5e01f00dc05201f00d0064028011), (1278,0x57e0e2047804001f00c803800c004), (1279,0x17809401e40e206101800a404c019), (1280,0x702357955038812f03080a403a019), (1281,0x55408801c40c2029010007c02200c), (1282,0x7103081340760300148074032011), (1283,0x6b109701b80c803e01780b405200e), (1284,0x6b10bf01fc0f4079030815007c037), (1285,0x1c408c81f40f206101c008003a014), (1286,0x8003c81840a004d01e007403200c), (1287,0x55408f016c07603700f8064022004), (1288,0x6b10e204781c2079020808003e019), (1289,0x70235787102f817803e81e40c2054), (1290,0x10007e83c41a80cf0648314160084), (1291,0x57e0e205e40e2050017808003e011), (1292,0x1c50a0047808203e01e00e003e013), (1293,0x740376955038812e09600bc05a011), (1294,0x6802800e005a0290100074022008), (1295,0x6b10b802000f2071037014006002d), (1296,0x65c0e204001e20d006002b81580a8), (1297,0x7403811abc38817c0bc01f40f2061), (1298,0xba01f00ec05e02d0100074034011), (1299,0x76a32e95fc38809d0260120080018), (1300,0x7400e204b82500e003000bc052011), (1301,0x10007883b81d80d406282c0122084), (1308,0xf907883901c20de06a0314140084), (1316,0x6ae2e9071419c0ae04f024010800f), (1321,0x1c507f83e41c80d406082dc13a099), (1323,0x6b103e81e40c20540278124052020), (1339,0x6b10b881fc0f2071037018407c037), (1341,0x6b10b801fc0f20710350140060025), (1342,0x10007c83c01be0d406082e0082030), (1343,0xfd07c83c41c80d40688314182084), (1344,0x10007f83c41a80cf06282c015a084), (1345,0xd406283041780ad04e8264122084), (1347,0x13609402d80de06701f00dc060029), (1348,0xfe07e83e41e20e106482400f0060), (1349,0xe106603241600a004e0264122084), (1350,0x6ae08003e41e20e106a0330182041), (1351,0x5540e204a0230030014808003200a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x102c8539c49541bf90a7186bb82dba0063003105aa424ee1c5a093a811cc08e414e50a6f85388405a003300190537404460222160a80e8c07442bd90bdf80478573a07db03ed0ac642f760a8a151683f1c1f8c26e102db816d8527a03f301f90a584190e0c86143685edc35dc28210bd986bb8507a075f03af099240de606f2142281e1c0f0c22dd0bd78ae2842e200730039086142f5603e210ee85e9c43940d7101d380e98445a0517028b08e842f46211e11088119c08cc2531004d802684722179f057509214188e2526062285e6c30fc1dd90bcb87d48123a05e702f307bf42f1e00d2102e81d5c0eac1f750625884681892178b01b107ff41dae0ed60fc4810ac08541d7d0bc3867183f52177b03ab07dc4042e02160ee2801dc00ec1ed90649832483e921713108f081b42d861de20cd080a2c05141a1100538029839d216b714a5070442abe00960cf88536c06241b51000b800582e2205eb02f505de429ae0d8a0bc4834fc1a7c16c10a69804782aba111313f905ad403ce01e60a6c801fc00fc11110a678180829aa0f330c2f03cc405ae02d60a6883b2c1d9414cd013580fc804d2178303ab0b3342efe046615c085ddc0e442b710bb980c5856a2099b152b026642ede184e1526828bc145c2b6d023f811f8537a176b03590a6042ece185a139e8221c110c282d044d82268536a176307730a2a42ebe075e13ea836cc1b6428150bad80c084c8a17570c3f094a42ac623b20ab083e5c48fc0f950ba9818084332004f0027089342e9e02ee10a285d2c3154249d005f802f84b921297094b096d42e8e060e118a85d0c070422250b5985ac83a3a173f004f07f1401b600da102a85cec0abc1da50b9b892a8422200af0057080842e6603620ed085cbc00e419450b95892a8379a1727004f06b342e4604060d8685c7c060c1c190b8b892a8378a10230dfb040842d9603120da6858fc38ec0da10afb811983362055312550154429961caa101681dbc0edc17e10a6385b28204214c3002906014297e202e0afa852ec0bbc163d017b80bd82fd202f30179053242436211e090c852cc1dac14c508d184688405a117708bb062c40676033a0a608246c123414bd044182208297214ab0301052c4114e08a60c7280bec05f414a90017800b8134a008b0c1f0022424e62cba093885c3c14fc2c8d02c181608570a170b0e010ac340b3e059e15708297c54d40a5d03258192854ba056f02b70a9242e0e2a0e052e85c0c53d42205030581828539a053f029f0a7142dfe011e13f481e5c0f2c26e50b7d81d584d6a16f71475049c408f6047a142e85bcc012c27250b778b3584d1a16eb0189098b42dce075e13328108c084426d10b7181e584baa16db03af0a0242da61c02138080c6c063427910447822384c2a16cf14a9062c42d8e040614408019c00cc224502d38169843d216bf004b087442d7618e21138804dc026c25a90b5780288483216a7026d08be42d462b8a10ca85a7c48b40f5d08678433844f20e730739095442d36089a10f285a5c076c24910b4984a684662052f029708fc42d1e0a56127e801ac00d425090b45801a8439a16870c2b08af4239e11ce115a825dc12ec236901bd80de847b2168301d3090b4071e038e11ee859fc0f241e9d0b3d80d883eba16770f4902634019e00ce0ff8859cc415409850061803083f6a166f005307d842cd624aa0fd28599c00ec1f450537829b83bba059302c9075d42cbe199e0dda8596c00d41c4d005d802e83592165700690681418de0c6e0e4a8161c0b0c1ba5006b8035839ca1653129d06ec42c9e03fe0d8e8592c0a5c19910b2381d783392011b008d06fb42c8607560d1a858ec01441ab10b1b80bd838ca16330301073242c5e076e0b728561c0edc1585038b81c582caa162b1255060242c4e009e0be08588c014c17850af5804a82e6215b70bb505bd42b1607160af4843bc21dc16950a79825d82d7a149f108f05e34293612720bf28525c495417950a47801d82fea148b003905624290e02fa0bee8520c060415b50919802582462147f03af053c4233e1e7a08ce845ec4954117908a7892a8229a0aa70553052740bfe05fe0a4c851ec35dc149503cd81e68291a0fbb045303ee40bae05d60a44807ec03f414850a3b804182902146f0391051f428d607560a3c8078c03c41475008b8045828da14670bb5051a428c6176a0a3280bfc05fc14610a2f8045828ba11db150b0476428b607920a2c8383c423c0e0d053b892a814ea0bab125502ea42c3e072216628586c597c12710b0b8b2d831da161301b10b04400de006e15d08583c30c42b610b0581198568a045302290acc40b1e058e15308581c0b6c2a2102bf815f854221603023f0a8240eee077613588166c0b342b650aff89d58135a15fb02cf0a5d42be60096139c857bc30f429b90af385da8502215e30453098642bbe0a8a12f680c7c063c28390aed801d84bca15d70069099a42b9e268a133e8572c380427310ae38a628134a15c3023309b54175e0bae1320813ac09d4263502dd816e852da05af02d70a5c42b7e29a60c60856ec0f2424d90ad981e484982077303b908ac42b5e0a8a1264821ec10f423890ad580e9848c215a703c9085342b4600be123c8567c0af4213d0acd88478425a159703cd08714015600aa122a8564c0eac226d0ac781db8498a005b002d092c4119e08ce10ac81c2c0e1424ad042f821784622050f028709254084e0426114c82c0c464c0b010ac184708455a157f01d309194213e2142084e855ec015421a90abb80458474a156f11b7026642ace034e128e8245c122c21b10aad811984b2a155708e1090142aa6038211108553c06041e2d039b81cd8403203b301d907ce414f60a7a0f2a8552c14f41d210aa3818483b7a11d708eb078540896044a0ec88550c08fc1e110373880380dca076b03b507fd40cbe065e0f5a854fc309c20050a9d81e683b821537005d078c42a66088e0f82854bc23841f29003d801e83e82152b1255080042a4e04720f648548c0b041d15) (ReplayFast.packedGroup 3 0x1db80ed8494a0083004108b442fbe185e11ca80c5c062c1db1061f88478368a029b014d030f406260312133c85f6c4d5c09a5094d84a684ce20653032909fb42fae129a140c829fc14fc22c9060183008447202ef017708b542fa6240a0c7485f3c0b8c24410059802c845ca098f158302634013e009e0fd88048c024420290be588ae83d62012f0097068342dae00820d048028c01441ab906d1873781b4205df02ef05b5403061c5a00c081d6c0eb42bb102318118855e2079303c909aa415160a8a147a8034c01a4246d02bd815e84272100b080508a140876043a11c285f1c380c237502218110843aa0097004b0822418761f6e061c85f0c1b141da90b6f81738418216ab02030760403de01ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x95075440efe0ff6107281c8c48940ed9026f81378481a030703bf07894058e03060162807ac0e4401e9077383b9856f2108708430abb406060302131c85f8c30542841) (ReplayFast.packedGroup 0 0x8f8047841ba0ff714a5076b40cc6066213bc8268c42ec09a1028981448489a012b))))
def a21 : List (Nat × Nat) := [(5,0x3b515f82200f0060013c0800300168064022009), (11,0xcba1c50bf04001fc0e5070833810003e), (12,0x70307202000fe07203881900bc05002780f805e011), (19,0x1c08cba5540e285380dc050027807c036017), (22,0x55408c00fc07002900f8074036019), (24,0x702357955038808003c81840b805001e00bc03e01d), (25,0xaa81c408f0460220050018007c032011), (26,0xaa811e042018409e03e01d807c032004), (27,0x702357871023c06102a013c03e011), (28,0x2bf155038805001c00c003a01900a004401c004), (29,0x7c033019008003081780a00380168074032016), (30,0x61028013407803000e8050022008), (31,0x2aa07102f012c08c02000f206101800b4032011), (32,0x1d58e0655405b01b80c803e01b80c005e02900b0038010004), (34,0x1a80cf06382d814009f04e826011c084), (37,0x6af09701c80dc06402780f805e02d014808803e004), (38,0x35787102820e004001b40cc064030010405e02d), (39,0xeac7032aa04b822006e032011407c02f016808002200e), (40,0xe046af0b802000e2066032014005e02d011002800c004), (41,0x2e8071025011f028013c05e029010007c024011), (42,0x6b10e2050416e08003c81c405e029), (43,0x155022206e02f010407c02f010007c022004), (44,0x1800bc0568230100071033810407c03c01d80dc05e029), (46,0xba01c404f026005a0290110080022005), (47,0x1d58e0655409604a00e206f01e00e005a029), (48,0xba012c060826813204101680a8048011), (51,0x100071037012408203e01c00a4040011), (52,0x75638199742e00cc06402000e206e032013c082029), (53,0xe8017007002000e206c030013c052011), (54,0x300100071027813408a04101f00bc040011), (69,0xeac70309701c40c803b01b80c005e00e), (70,0x16c04f01d80e006e026010007c03a016), (71,0x7403581a1c1fa0f107082ec0fe03c01d80e006e03201800bc05a029012008403a00e), (72,0xed46af2aa02000fe06e03201780a803b01800bc01c004), (74,0xba00e406a03141820bc05b02b413a03801b80c805e026010007c02800f), (75,0xeac7032aa02000fe06e03381900bc03701800bc01c004), (77,0xd6217e06a02000fe079032015005e01f), (96,0xaa807f03e81e40e406e03201780a802f01680a403e004), (120,0x282080030813c09a045018008003e011), (121,0x2aa02000fa07903881b809e04d02280a4022008), (122,0x4b025010007883b81a00c506082f815e03c01c00c005a029), (123,0x6af0b003e01c00cf04001c40de066032013c092020), (126,0xe205e02780f806e029010007c032011), (133,0x35882000f207103201840a805002480c005e020), (136,0x35897402c009f04e82300f206102f01640a0020), (154,0x17e01e20e406282f015e0ad0548214058028), (162,0x3ab1c0cd6065d0e285c0100079038813c06002f), (166,0x18d0afc13609704a016c0ae05402100dc04f02280f8070030), (177,0x3811abc38811d03e81e40e406d03501840b805a02b0094044020), (181,0x3a01c08d5e17e03f81ec0ee07103201780a8037), (187,0xd6265e2e8830417e0a803f81f40e206e03201780a8050), (188,0x197c2c00c503f81f40c2054028013c08a020), (189,0x1d58d621c40bf05e00fe079038808003e01d), (190,0x1c08d5e1c403f81e40c205802b0080032008), (191,0xd625540e201fc0e2064030815003e01d), (192,0x1d58e0614107f83b81c80de05f02dc0fa0790388198078038), (193,0x3ab1c0c2fc12c07202ec10007f03880f807603701800b404800c), (196,0xd621c40a081e40e206a03301840a804801800b805a004), (197,0x1d58d6217c08003fc1c80de05f01f40f2071035811408203c), (198,0xd5e1c407f03f00f2061024810406002f), (199,0x6b10e205c01fc071030812408202d), (206,0x3681980be05d02c01580a004f8270122087), (222,0x1fe0fd07c83c019e0c504f8274132090), (227,0x1fa0e106783141800ae04f8274132045), (232,0x7703901a80d0067832418a0c104e826410804e), (233,0x7203841bc0d006783301920c604e826412c084), (236,0xe4066032018a0c104c824410e084), (237,0x1ac43880f107082f816e0b004c824410a080027813409203e), (252,0x358197438a0f907703781a00cf05782b4152099), (264,0x1e20d806782dc15a09904a024411c08d), (265,0xcf06603141820b8054826412208e), (266,0x8003fc1f20f107703901c00d406703041700a9), (270,0xde06c035c19c0c805b82c015c0a7052025810c037), (272,0x6362fc84b81a80c105d82dc0dc03e01b00c005e00e), (274,0x1c506082ec16e0af04f8214074036), (276,0xc105d82dc15e0a904c8210074036), (280,0xfd07703901bc0d4068033c1760b704f8210074036), (281,0xe283fc1c80d4068033c1760b7056827411c084), (284,0xff07703a81ce0d0067832817e0ac04f8268118084), (286,0x2000ff07e83c41c80d405c02dc15e036), (287,0x1ac0c6c5f90e283fc1fa0cf057827c132036), (311,0x7883b81c20cf06683141600af054828013e09b04c825810c084), (314,0xff072038419e0c9050027411c04e), (323,0xe106603241700b00500270132091), (324,0xc6c5d109704b02500f106482dc15c0ac050024407c03c01d80dc06002d), (325,0x8003fc1e20e105f02ec16e0a004f8244076037), (331,0x2000ff07203841a80cf062828013a084), (335,0x2000ff072035019e0ba05b02c015e09f), (340,0x1dac1f80f8028013408a04101f00c002200e), (347,0x2000ff07203841a80d006782e815e09f), (350,0x7023581a1c38a0ff07e83e41c80d403081740a801d), (351,0xff07e83e41e20ee06f031417c045), (352,0x1fe0fd07b83901c20d405d82c015a0a9), (353,0xcb81c507f83f41dc0d406082b815802b), (355,0xff07c83841920b605802b81520a4), (356,0xc6c5f907f83e41dc0df06a030417c036), (358,0xff07883901a80d0062830415a084), (359,0x1fa0f907883901a80cf06282ec15e084), (361,0x1fa0f907503981c00d906403141820bc), (363,0xfd07883b81c80d4062830415a084), (365,0x7d83e41ec0f107083781a80d005b82b8132036), (366,0xfd07c83c41c80d4062830415e084), (373,0x180058027812408203e018006402200e), (375,0xba05540e204a023811804e00f007003001580a4040019), (377,0x2e8026009e03f01b80c005a029010007402200e), (378,0x358974013008003081780b405001b808003e014), (383,0xc6806e02680ec06002f016809804800e), (386,0xed66362e883fc17c0af04b0104072036), (402,0xe7e65d0e283f81e20d006782c0102041), (404,0xed67410e205f82f813a0788380100079030016c07c02a), (407,0x76b07f83b81c80de06a030417c07c), (408,0x1abc2020fe07c03c419c0cc06403040f006403081780a804f02280f804000e), (441,0xf0070033418207c038018008203d), (444,0x357871028208003e81e40cc06401f004c014004), (450,0x65d2e807140b401f00c805c014004), (453,0x100079030814009a03c010007403200c), (456,0x7c03c41c80e006a034019e0cd064030015e0a90500274132084), (461,0x17809402000f204902280f4060029), (469,0x2aa04d825c12805b01b808a03e01b80c005e029), (470,0x55408c033c17c0b704f827413409501b8080032011), (471,0x3ab1abc2820e003e81e40e206002d0150076037), (474,0xf8072033c18208402080e405c02c), (475,0x1ac438817902d01600620290100074034019), (476,0x17809402000f207102c00c0052026), (477,0x6af2e815f8aaa11807001e4040019), (479,0x75638198d0aa80c505b02b81580a804c01fc0d80660278114078038), (481,0x8003c41a00b005681fc0fa07903b00f8076038), (484,0x55409604a02000f1077034016003801800b405201d), (485,0x2f812c04001f40f204d02280c005a029), (486,0xd6065d0e281f40f206102f014003a019), (502,0x358830010006e03681a409e04101f00c005e011), (535,0x1c407e839019a0c905682a4118088), (542,0x1c406e03601aa0cc06402f014a084), (544,0x7141ec0f407203041760b705782b0128084), (545,0x4b01920b7054829811007103580ec06002d), (547,0x38a0f9072033c17c0bb05b82bc14c084), (550,0x1ac438a16007e83e4182080030814009e020), (553,0x4001f20f606f03681a80b705702a0132036), (563,0xe106e835c1a00cf066032414009c), (581,0x6b10bc02000f206d02c013409202d), (582,0x2ec16e08003f81b80bc04101d80dc06002f), (605,0xcbc5d109d02e816c0ae05600f807801a), (611,0xc6c5f908f03901820bc05d82a40bc03e01b008003e00e), (614,0x19741fe0f007082e815e09c04c0204082031), (616,0x1ac4cbc1c509703f41f20cc0640300148094032010007c030017804401c004), (651,0x1dac38a0ff078838018209c03e01e009e041), (663,0xd600ff07803b81bc0d505d020408203f), (667,0x2000fd07883b81a80cd06282c0122084), (669,0x18004101f00f007003001780a804c00e), (670,0x1c507d03d81ce0c105e02ec16e084), (671,0xeac7032aa01b80c805e01f00c005e02900f806802c004), (674,0x6b032e87141fe0fc078030017c0b705882a413e099), (681,0xaa805e01f00e003e01900a0044014004), (704,0x10107f03e81f00f407003701800bb), (746,0x18005002080f80780380180044018008), (747,0x1c407f83901c20d0067832411c084), (768,0xed46af2aa071025c128039010407c03001780a4040011), (782,0x63409b04b82500b605702a00dc04501f00e0060029), (783,0x3901820bb05b82bc10807f037017808203e01e00e006c030), (785,0x32e047c19e0c506002c015e08001f007c032008), (786,0x3a01ab8aa81c50a7038019c06e03001780a000e), (795,0xe0617e04001fc0dc06402f00f8076037), (801,0x3a01c08d5e17e07802000fe06402a013c07c03b), (804,0x35899742c00cc06402000fe06102a0140040019), (847,0x2aa04b80e406e032013c07c03701800bc05a004), (872,0xd621c40bc03f81e00e004001fc0f206102800c004001f), (876,0x7101f20f0070030015c099030012005c028), (899,0x18007f03b01b80bc04101f00f0070030), (924,0xe046af0b002000c2050027808003a019), (946,0x3b51abc10007f03881900bc05001d80c005e00e), (949,0x35785801fc0f807802000e0061028013408a020), (953,0x1da8d5e5f82aa04b81e20ec06082900c804f01f00c005e004), (972,0x38185f01c808003f81f40e8072033019009a03c), (997,0x197438a17e066032010007f03e81b809e03e), (1006,0x2000ff07c83a01b00b604f0264110086), (1009,0x3811abcaa811e02a013c07c02000f806401c004), (1021,0x3ab1ac42f017008003fc1f80f007203781a80be03e81e40e20500228104060019), (1026,0x75638185c01980c805602000fa071037014009e030), (1032,0x19742e00cc06402000f2071037013c08a030), (1057,0x1d58e065fa2e8955025c0f1058819009e04101f00c005e004), (1063,0xff07703781a00ca06302fc13e084), (1075,0xbf45d10e204b01dc0b0057829809a030), (1083,0xe046af0e201f40f2056015007c03a019), (1092,0xe283941800b005702b415209103e81e40e2020), (1107,0x18007f0280104078038018004401c008), (1117,0x3f81fa0f907883b81d00e106a033c120084), (1118,0x1800800280104078038018004401c008), (1127,0xd6217e06a02000fe07d032015009e03e), (1128,0x197c38a08003c81d00d006102f0124070020), (1139,0x1c80d4067833018a0a00488230114084), (1141,0xde06a033c15c0a004f821008203f), (1142,0x1dc0de06e034019e0cd05d827c13a04e), (1158,0x1ac418007f03701900bc05402080f006e030), (1164,0xd6212e037019009e03e01780b405201f), (1180,0x1e20d406603201780b805802b815a0a9), (1181,0x5d02aa01a007603701800b40520260100074032004), (1189,0x1ac0cba1c50a082000e206e0308178060020), (1190,0xc6c5d12aa071025c12808c02a009e03801800bc040019), (1302,0xdc04f01f00ec06002f016808003a00b), (1303,0xaa812e094019407603701800bc052011), (1304,0xdd85540e2047023006102b00a403a019), (1305,0xe046af2aa071023811803080a403a019), (1306,0xe2068028013c06e02900f806402200e), (1307,0xaa812c09401a007603001680a403a019), (1309,0x16c08002080f006e032018009803e019), (1310,0xd621c40bf04b816e08003f81c40c802f), (1311,0x2f013605b02000f207402b80f806e032), (1312,0xeac7030b801f40f207102680c005e011), (1313,0xd621c403f81e40e206102c014004001d), (1314,0xaa808003081540a003c01b8074032011), (1315,0xd621c40bc02000f2068030815003a019), (1317,0xed614006081c409c04101f00f0070011), (1318,0x3880ff07e03901600ad0548278138099), (1319,0xe7e0fe07703901a00cd05802040e0041), (1322,0x1ab838a0b6037013007c03001780a404800e), (1324,0x197c2c00c504001fc0c20500278114040019), (1326,0x17402300bc0500268118038010006402c008), (1327,0x1ac038a0de06a034019a0be058028009c03f), (1328,0x197c2f816007c82000d8061028013c082020), (1329,0x19742e00cc06402000f2071037019009e030), (1330,0x197438a14e07003380dc06002f014009200e), (1331,0x3901b80d006401f00dc05e02d014804801c004), (1332,0xbf04b81760b704001fc0dc03b01b80c005e00e), (1333,0x35887102f817809d02000f207403801600a8038), (1334,0x35883f80f207103201840a805002680c0052020), (1335,0x7563819ac0cba1c503c81c409204101f00f0060020), (1336,0x75635887102f00f803e81e40e206401c00bc03e019), (1337,0x6b10bf047810007f03701640a804f02080f803e00e), (1340,0xcbc5f905d02d810007a02080c0054020), (1352,0xff07e83841a80cc062830417809d), (1353,0xff06b035019e0bb05b027c11c086), (1354,0x7903081780a004902080f8078030), (1355,0x1c506782f81600af05302100fc070), (1356,0x1c507c83a81c80be05b82c815e08a), (1357,0x6c028013407802d014808002200e), (1358,0x6b10e205e010007d03c808003a019), (1359,0x10007f83901a80cf060827808203f), (1360,0xff07703501820af050027c108041), (1361,0x65c08003fc1dc0e406f027808203f), (1362,0x76b0e283501820be05d82700fc07c), (1363,0x756381871028207d03c81c406002d), (1364,0x6b032e87141c20cf04f8274132084), (1365,0xe4067832c1740b005782b0152084), (1366,0x76b0e283fc1a80c105d82dc0fc07c), (1367,0x35784b80e406e03200f805e02d014808801c004), (1368,0x1dacd121c40bf03c41c20d505002000f803e), (1369,0x5f80e283fc19e0af04f80c4058028), (1371,0x6362e884d81740b605702a0082016), (1373,0x6b109703c00c803b01b80c005e00e), (1374,0x75638184a00f207103780dc05e029), (1375,0x6b032e87141c20cf06602dc13a099), (1376,0xe4067832416e0b0057826411a084), (1377,0xaa81c409404600600290100064014006), (1378,0xaa811c02d811407802000e8064022006), (1379,0x55408c00a404001f00c8050014004), (1380,0x55409400dc0600290120044014004), (1381,0x8003e81840bc0500100074034014), (1382,0x1c406001fc0f2058020808003e019), (1383,0xff07e83e41e20e406c035018a084), (1384,0x6b10b802000e206e028011405a029), (1385,0x8003881b809e04d01800b404801d), (1386,0x6b032e87141c20cf0640274132086), (1387,0x65d0e284d80b403e01c00dc04601f), (1388,0x7102680c005a0290100074034014), (1389,0xc685540e20444158071017808003e011), (1390,0x12c08e00c005a024010007402800b), (1391,0x6b032e83f41f20f106f033c13208e), (1392,0x1c507f834019e0cd05d82dc13208e), (1393,0x1c507c83c01c20d40670280082030), (1394,0x6b10bf02000fe07d032015009e03e), (1395,0x5d10e2038015007903881a80c0041), (1397,0x7030a081e40e206a032010406e029), (1398,0x8003081780a004d01e007403200c), (1399,0x1c506b82f816e0b205702a0132086), (1400,0x10007e83e41c80d406682dc152099), (1401,0x6af0e2050410006102d0140082023), (1402,0x6e03001780a805202000f806802c011), (1403,0x76b07c83c41c80de06a02bc13e07e), (1404,0x12e09601ac07c03c01780b405200e), (1405,0x3fc1a80bc05d82e016e0a004e8264074036), (1406,0xfd07c83c41c00ce062830415e090), (1407,0x76b07883b81c80de06a02f80fc078), (1408,0xff07203501820ba057827c108041), (1409,0x6b032e87141f20f107083781a80a0), (1410,0xff07c83b81c80de05d82dc152036), (1411,0x10007883901a80cf06282b4152084), (1412,0x5f808803801a80c1027813408200e), (1413,0xd406603201600ad054827c13a099), (1414,0xf106a033c1920bc05802b415209f), (1415,0x5540e204a009e04101680a402200a), (1416,0xaa81c409704a022002f014808002200c), (1417,0xaa816102c014009202f0168080032011), (1418,0xe046af06001e40c204f026810407c03c), (1419,0xd6217809403e01c007101800a404c019), (1420,0xcb85f809702e815806e01f00bc02200e), (1421,0xe0617003f81e40e407103501900a0030), (1422,0xeac7030b802000e2066032014005e02d), (1423,0x1ac4388178078038010007f03c814004001d), (1424,0x16c03e01b80c806002d014809802c008), (1425,0x16c079037019c07c03701900c005e00e), (1426,0x2000ff072038419e0c8062828013a084), (1427,0x2000f107203841a80c506082bc15a084), (1428,0xcb80ba05702b00f406c02080f0064024), (1429,0xd5c1c50b802000e206e0358140082029), (1430,0xaa8110038818406001f00c8044014004), (1431,0xb501c5066032013c09c00e004802200f), (1433,0x2c00cc06402000c205e02a014003a019), (1434,0x10006102f014009204101f00f0060019), (1435,0xaa8110028011408202f0148080032011), (1436,0xed66b032e87142000f907783040f8078), (1437,0xcb85d006a030417c09f04e80e806c02e), (1438,0xbf05540a083040a004d02080a4032011), (1439,0xba0161028013c08a030016808003a011), (1440,0x2000e4070835019e0c504e826410804f), (1441,0x1fe0e406c03501a00cf063025811c08b), (1442,0xe046af2aa071023c118030807c032011), (1443,0xe0465d0e28580100061028013c040019), (1444,0xed61c40a083f81f008003700c005e026), (1445,0xed61c40bc03c41c20b704c824410a080), (1446,0x2c00fd07c831418208003081780a0020), (1447,0xcba1c50b8021410007903881b809e030), (1448,0x2fe0cc06403000fa0790100074032011), (1449,0x1fa0f107082ec15a0a8050026412203b), (1450,0x10007f83e81e20e406a03381820be05c02d815e0a9), (1451,0xd6065d0e285c0100079038813c05e02d), (1452,0x18d8ba20b605702a010007f03c81d00e2024), (1453,0x35883f01f00f0072030415c050022810407c03c), (1454,0x3880fc07c830015e07c03000b4040011), (1455,0xd625540e284b80dc03e01780b405200e), (1456,0x7c03a41c80da068033c1980c8054023811a04e), (1457,0x1fe0fd07883901a80c506082bc152084), (1458,0x17e8ba20ac05401e40e206102680f006000c), (1459,0xd6065d08003f41f20e106f033c16e0a9), (1460,0xd6217e06a02000fe079032015009e03e), (1461,0xaa80b604001c40dc06702800f807003701800bc052004), (1462,0xe046af0bc02000f207403081680a8037), (1463,0x5d02aa071023c11c08c04401c209d01f00e0060011), (1464,0x2f812c04001f40e804d02280c005a029), (1465,0xd5e17807002000f20710300168092037), (1466,0xe061780b801e40e206102480e006e030), (1467,0xd5e1c407c0274100079038010403e019), (1468,0xd621c509703e40c803e01780b405200e), (1469,0xd6065d07883201700b705802b4152086), (1470,0xba055408c02701300370148080014004), (1471,0x2fc13a04001fc0f205b01e00ec06e02a), (1472,0xd605f907883801820b805b82bc102041), (1473,0xdda6b007f83801740af04f820408203f), (1474,0xd6217e07202000fe06402a013c07c037), (1475,0xaa8141037017807c030017808003e004), (1476,0x3ab1c0cd5e17e07001fc0fa06402a013c08203b), (1477,0x19701740a804001e808203e01e00c806001a), (1479,0x19741980c803e81e40c204f022808003a019), (1480,0x4001fa0f107203501980c506082bc152084), (1481,0x1bb0aa81c406080bc05a02000c804401c00a), (1482,0x15502820b60280104076037018004401c00a), (1483,0x15500e803c01d80e006e02400e8068032011), (1484,0x17e0aa812c088030409a04101d806402200e), (1485,0x1ab8aa81c5060013c08203e01e00c0032011), (1486,0x3e41ec0d806a033018a0c105c0210082030), (1487,0x1550258110026811405e02d010006402200e), (1488,0x38419e0c506002b813e09d04d8264108045), (1489,0x1ac438817e03f81e40e006903201840bc03e), (1490,0x1a243880f1070833016e0b0057828013a091), (1491,0x1d58e061c403f81f40e206102780c005e00e), (1492,0x1d04c680e406002ec16e09002000c405e011), (1493,0x4001fe0e406f03501740b605802bc13e08e), (1494,0x1d58e0617007201f40f2071035019809e030), (1495,0x5e02500b704001e40e806801b80c0052024), (1496,0x1d58e06554097019009e03e01d80c005e004), (1497,0x4001fe0f907883b41d00e406f033016e0ac), (1498,0x4001fe0fd07c83901bc0c506082f8108041), (1499,0x1cfc1fe0f007203841bc0d406782f8102041), (1500,0x1ac4bf017006081e40e206e0320140082030), (1501,0x1da8d5e12c09401bc0c803c01c00c005a029), (1502,0x2aa04d825c12805b01b807c03701800bc052004), (1503,0x7141fe0fc07803901760b705802b4152084), (1504,0x1da8d5e5d00a080f007603701800b4052011), (1505,0x2e804601bc0d405f028013e08e04200e0040008), (1506,0x3b51abcbf017006082000e206e028012408a041), (1507,0x35785c01f00cc06402000e206e028013c082029), (1509,0xe283fc1bc0c105f02dc15c0a8050027c132084), (1510,0x7f83e01c80d4062830417c0af04e8264108041), (1511,0x358197438a0f1072033c16e0af056828013a099), (1512,0x3a01c5c1800b603f817809e04101f00ec06e030), (1513,0x2e815f8aa81c408f04601f20d9064827812001f), (1514,0xe203f41f20f006783241780b104f8264120084), (1515,0x2e807142200cc064030009e030010007402200e), (1516,0x38187102fc17809703f810007903880f807002f), (1517,0x38187102fc17809702000fe07903880f807002f), (1518,0x2e8071426c09803f81e408203e01d80dc014004), (1519,0xbf04b81760b704001fc09e03b01b80c005e00e), (1520,0x6b10a083f01e00e404001f40f20710280114082030), (1521,0x65d0e285f81f80f806a033019008003f81b809e03e), (1522,0xeac70332e871419c0cc06401f40f20710320184070030), (1523,0x1fa0e406f03501a00cf06482bc1580a004e8264120084), (1524,0xd6065d07f03f01dc0e106783201740a004f8268132084), (1525,0xaa81c409703d819a0b805682a414e09f01800bc02200a), (1526,0xcbc65d2fc955038a12e07f035019c0ae01f00c005a00e), (1527,0x1c0cc6c5d109702b8158072032013c07c037018004801c004), (1528,0x1abcba45550e2050413008003f81c40c203e01c0088030011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d8259801f6019a007d838f801f60602007d8269801f62cc2007d8414801f60962007d825a801f60972007d83d7801f611c2007d83da801f60efe007d892a801f60166007d8939801f60fda007d8008801f601ce007d8262801f61856007d8398801f600fa014b827b8052e0e12014b840b8052e14ea014b866082a1201cf00050073c59ac01cf04cf0073c0d7401cf13f90073c2ba401cf04b70073c12cc01cf00cd0073c1c7c01cf03010073c20a401cf04b10073c12d401cf04b90073c1ebc01cf04d30073c0cd401cf077f0073c14a401cf07bb0073c49cc01cf00110073c05bc01cf06590073c3adc01cf00e700a5c30bc0297051300a5c143c0297095100a5c16ac029704c300a5c052c067b0c7f026b40c4e000a03138b3580c4e099e031381ae80c4e27f20313857480c4e096e0313825980c4e019a0313838f80c4e06020313841480c4e09620313825a80c4e0972031383d780c4e09a60313819a80c4e0efe0313829480c4e2cc20313847080c4e0f760313892a80c4e01660313893980c4e0fda0313809980c4e10760313800880c4e02de0313815a80c4e26020313811780c4e098a0313827b80c4e0cb20313861780c4e01ce0313838480c4e0a1e0313895f80c4e14b6031382488130a01cf04cf0073c49cc01cf035d0073c12f401cf04bf0073c144401cf04d30073c495401cf04ef0073c4e1c01cf07930073c039c21f5030189fc80c0610520301825880c06096a0301825c80c060f6a0301825e80c06097e0301828880c0624aa0301832f80c061c560301866084e1a019b00110066c0d74019b01330066c4fe4019b00050066c20a4019b04b10066c12d4019b04b90066c59ac019b0ae90066c12dc019b04b30066c134c019b00290066c133c019b16610066c0c04019b00cd0189c1ac40627160f0189c05240627154f0189c0ef4017d0149836e8052627f201498ae2805260e42014984148052609620149825a805260972014981998052624aa01498302805260aaa014989d9805260b7601498b288052606260149827d81c72017f052b005fc197c017f016f005fc0564017f00bb005fc02e4017f13f9005fc0014017f0829005fc12c4017f04b5005fc12e4017f1661005fc0ad4017f166b005fc00a4017f0335005fc0ccc017f0301005fc08d4017f128d005fc553c017f04f7005fc519c017f1469005fc1314017f0b85005fc0fbc017f0531005fc0fcc017f00bf00a4c4f2c029316130248403362cc200cd8b358033609a600cd80d380336002200cd81ae8033602de00cd809980336017600cd805c8033627f200cd800280336105200cd825880336096a00cd825c80336097a00cd825f8033615d200cd825b80336096600cd815a80336005200cd826780336060200cd83d7803360f7600cd83c7803360efe00cd811a80336251a00cd8aa780336183e00cd827b80336077a00cd8a3380336019600cd803e80336098a00cd832c803360d5a00cd875b803360c6e00cd861780336029205128065c59ac019713f90065c0014019708290065c12c4019704b50065c12e40197078f0065c1eec019704bd0065c12fc019705110065c49540197065f0065c0404019704ef0065c4e84019715df0065c55ec0197071d0065c2b7c0681001181ae8004602660011805b80046016a001189fc80046000a001184148004609620011825a80046097200118b358004615d20011825b8004609660011835c80046095e0011826780046066600118b308004624aa001181018004603fe0011845a8004609e60011827a800460762001181e28004624d20011840b80046067a0011840a80046002200cb824e8032e093e00cb84328032e157200cb83588032e0dba00cb89d98032e13aa00cb82dd8032e067e00cb80668032e019605fe819ec4fe4067b0829019ec12c4067b04b5019ec12e4067b035d019ec0ec4067b03c5019ec02bc067b00b7019ec02d4067b00b3019ec133c067b0333019ec4954067b0841019ec49cc067b0a75000f402be016e00af805a802be066600af81be802be0dca00af81c9802be080205b2800fc3304003f05a5000fc169c003f126b000fc398c003f0523000fc0e040b5d00118b358004615d20011825b8004627f20011800280046105200118b308004603fe0011827a800460406001182798004606ba00118099800462b8a00118259800460e420011825880046096a0011825c80046099e0011819a8004606660011892a800460022001f83028007e0aaa001f83d78007e1ed2001f83588007e0dba001f89d98007e13aa001f82dd8007e2ca2001f81898007e09f6033c8008c59840023166b0008c134c002301a70008c2ba4002304b70008c12cc002313f90008c0014002308290008c080c002304f30008c0ec4002301ff0008c0d74002300b70008c02d4002304f50008c0f14002312690008c205c002308b50008c05bc002301330008c02ec002300b10008c5714002307210008c12c4002304b50008c12e4002302b50008c00a4002304cf0008c0cd4002303330008c1ae4002312550008c0024002305290008c0044003f0c1f000fc13c4003f001f0057c14ac015f08010057c1ac4015f0cbf0057c197c015f160f0057c4d4c015f14ff0057c1b74015f15010057c5844015f01b70057c13ac015f05730057c0bb4015f00af01ccc2bfc0733010d01ccc1ff40733059d01ccc1b1c073303990365c49ac128d00af81d8802be06ba00af80b7802be1e7a00af8383802be1d6e00af88d781b2a003f166b000fc00a4003f13f9000fc0014003f0829000fc12c4003f04b5000fc0044003f04f1000fc134c003f04cf000fc0d74003f0133000fc0024003f0c1f000fc5984003f01a7000fc2ba4003f04b7000fc12cc003f0203000fc13cc003f03b1000fc07fc003f00b7000fc02d4003f04f5000fc0f14003f1269000fc205c003f15c5000fc1c84003f04b9000fc0ad4003f06b9000fc4954003f001f0057c02bc17e7072905f9c529c17e7093505f9c13ac17e7137505f9c197c2be9) (ReplayFast.packedGroup 3 0xcbd0073c093401cf05bb0073c451c01cf0e030073c143c14e5007d8470801f60a56007d832f801f62602007d8117801f6098a007d827b801f614a2007d806282e1200e300050038c4fe400e3166b0038c2ba400e304b70038c12cc00e300cd0038c1c7c00e300110038c0d7400e300b90038c20a400e304b10038c12d400e304b90038c598400e304d30038c0ad400e300290038c133c00e303350038c1ebc00e3077f0038c238400e303010038c01f400e304f10038c4c0400e304a30038c08bc00e303130038c131400e302f90038c2f2400e304f70038c0e5c00e303c70038c01c401cf04c30073c053c01cf02cf026b401f6000a007d8b35801f6099e007d81ae801f627f2007d8574801f6096e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc5841d8031602de00c580ac80316016600c5819a80316066600c58a3480316098a00c58073803160a5200c5863f8031609ae00c588d4803162c6e00c580628052e10a2014b8660818e201cf06b10073c1b1401cf052b0073c4fe401cf08290073c12c401cf04b50073c12e401cf12550073c49cc01cf083b0073c0cd401cf03330073c094401cf) (ReplayFast.packedGroup 1 0x3160a5600c5832f803160d6200c58b358031627f200c5800280316105200c5825880316096a00c5825c80316026600c5892a8031624e6))))
def a22 : List (Nat × Nat) := [(8,0x7883801800b1040010407c030), (15,0x55409604a023c05e027811407c03c01c00c005a029012008003e004), (56,0x6b007883901c00c0040010407c030), (62,0x6b131b17e4aa817e08f03b81c80cf06282ec1600af04202000a804f02280f804001f), (87,0xcba1c50a080f007003001680a4048005), (95,0x1ac4c6c141078839019e0b004f8210100054027810407c03c), (98,0x6b12aa05041fc0f1072038019e0b0042020009e04101f00f007601f), (101,0x3b51ac0ba417e0b003f81e20e006f033c11c080027810407c03b), (102,0xf1072038018009f040010407c030), (164,0x358974838a16004f821410006102a013c082010), (384,0x1da8d601c50a0838010004f02080f803e010)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90023c2504008f00810023c011c00e305250038c029c00e3079b0038c04cc00e308150038c594400e31611038e400262cd60009800080026093a0009826780026093e000989fc80026000a000984148002609620009825a80026097200098432800260d62000989d98002615720009836e800260d860009819a800260666000981298002604aa0009800880026061200098ae28002615d20009825b80026096600098390800260d72000982578002609a600098b308002624aa000981018002603fe000982798002609ea000981d880026078a0009805380026016e00098099800260fe600098b2880026067e0009838e80026261200098b0882052000300110000c0c24000313f90000c0014000308290000c12c4000304b50000c12e40003166b0000c2ba4000304b70000c12cc000316610000c134c000302b50000c00a4000304cf0000c0cd4000303330000c4954000300710000c14ac000306b10000c197c000300010004c1814001305550004c3dd400130f690004c4ecc001306dd0004c002400ff0081003fc020c00ff071f003fc01fc010b00890042c59dc010b04f10042c1314010b04f30042c5674010b12a30042c0b14010b03b10042c130c010b00a70042c04cc2711008389fc8020e10520083819a8020e0052008385748020e096e008380408020e09620083825a8020e0972008382aa8020e0666008383028020e1ed2008382598020e09a6008382678020e034e008380a48020e0942008380998020e179200a68040c12c4010304b50040c0ef4010303c50040c13c401030905027a400262cd60009826780026066a000989fc80026000a000984148002609620009825a800260972000982aa80026066600098302800261ed20009836e8002615d20009825b80026096600098b308002624aa000981018002603fe000982798002609ea000981d880026078a0009805380026016e00098099800260fe6000980a4800262a920009898481c7a000300110000c0c24000313f90000c0014000308290000c12c40003166b0000c2ba4000304d30000c00a4000316610000c000400130ab50004c318c001305b90004c25b409ed000189fc80006000a00018414800062cd60001857480006096e00018b30800060022000181848000609a60001847080006188e00018279800060762000182598000600e20001836180006102e00018295800060cbe0001865f800060d6200018362800062b8a000183908000609620001825a8000609720001801480006099e000181998000624aa000180ff8000609ea0001845a80006078a000180538000601620001805b800060266000180ac80006015e00018b0e800060dba000183f98000600020009838f8002600fe00098044800260106000989848002609e200098262800260a8600098a8d800262c26000986158079a000303b10000c5984000308e10000c197c000303090000c0ad40003166b0000c0cd4000303330000c4fe4000300050000c1ae4000312550000c0024000305290000c307c000316110000c3274000300250000c13ac000301b70000c57f4000305730000c0434000302ed0000c1674000305870000c231c000303a70000c0004010304e70040c2634010305ad0040c12ac010303270040c0c74010305350040c1084010304230040c0c7c187500718008801c60612007189fc801c62b8a00718002801c62cd600718574801c6096e00718259801c60e4200718414801c609620071825a801c6097200718269801c6005200718267801c6066a0071835c801c62cc20071892a801c60f5e007183bf801c6073e00718470801c6188e00718294801c609ea00718279801c6078a007181d8801c6014e0071805a801c6016e00718099801c624d20071840b801c600e20081838f8020600fe0081804480206010600818278802060a860081822c8020603ce0081861580206259e00818abd80206088a00818af8813aa00e301330038c0f1400e3166b0038c4fe400e300050038c20a400e304b10038c12d400e304b90038c1ebc00e303350038c1dfc00e305290038c0c2400e306b90038c598400e312550038c307c00e316110038c13ac00e315f50038c197c00e300250038c57c400e30af70907400960612002589fc8009610520025825880096096a0025801480096010a00258040800960a86002580f3813c2002313f90008c0014002308290008c12c4002304b50008c12e4002316610008c59ac002304d30008c0ad4002304cf0008c0cd4002312550008c0044004b00250038c219400e30ab90038c17cc00e307a30038c1ac400e311ab0038c0c3400e306dd0038c0b14025d002581ae800960266002580598009627f2002580028009610520025825880096096a0025825c800962cd60025857480096096e0025825980096099e0025892a80096019a0025838f8009624e60025841d8009600e20025835880096197e00258012802e605c200b98302802e60aaa00b98660802e6276600b982d2802e60b4e00b982dd802e60ba200b981f2802e607ba064a8012c59ac004b0ae90012c12dc004b04b30012c0014004b13f90012c01c4004b0cbf0012c20a4004b04b10012c12d4004b04b90012c0d74004b01330012c4954004b04cf0012c0334004b071f0012c49cc004b083b0012c0044004b016f0012c02cc004b16610012c134c004b02b50012c00a4004b03350012c0ccc004b007d0012c13c4004b03bd0012c59ac004b00290012c4fe4004b00050012c20a4004b04b10012c12d4004b12550012c5984004b03330012c0cd4004b04cf0012c134c004b0ae90012c0ad4004b035d0012c02cc004b016f0012c0044004b04b70012c12cc004b00cd0012c1c7c004b04b90012c04cc004b12730012c20ec004b00710012c32fc004b007d0012c13c4004b08e10012c14ac004b065f0012c1ac4004b00bb0012c02e4004b00c50012c1cc4004b085b0012c13dc004b0b310012c2e34004b00e30012c16ec004b05d10012c3334004b00250073c0f8c0c19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x98ae2800260e420009835c80026095e00098a868002618120009801480026099e0009819a8002606660009819b800260d26000980e080026155200098b138002609e20009861b800262c4a0009827580026241e0009811d8002602020009827b8002606820009825680026079613608000c4fe4000315c50000c00140003166b0000c2ba4000304b70000c12cc000307210000c20a4000304b10000c12d4000304b90000c5984000304d30000c0ad4000306b90000c12bc000300290000c133c000303350000c0ccc000300110000c0c24000300010004c11ec001304810004c09540013049d0004c127c001308650004c2ae4001302530004c2384001306c30004c1ac4001306dd0004c4ecc0013) (ReplayFast.packedGroup 2 0x26105200098b3080026040600098279800260762000980ff8002606ba0009805b80026016a0009827a80026078a0009893480026102e000980b78002602ce000980ac800260002000982698002609620009825a800260972000983bf80026186a000983c7800260f76000983d78002604f20009825e80026097e))))
def a23 : List (Nat × Nat) := [(0,0x1e20e00600200082030), (4,0x35818d8bf45d20e283c41c80c0058827c12008002080f8060010), (18,0x1c507203781a80d006782bc13a08403f810407e010), (64,0xcbc5fa2e883b818a0be05802bc08203d)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2904 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2904 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2904 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2904 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2904 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2904 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2904 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2904 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2904 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2904 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2904 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2904 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2904 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2904 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2904 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2904 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2904 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2904 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2904 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2904 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2904 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2904 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2904 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2904 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2904 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2904 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2904 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2904 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2904 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2904 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2904 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2904 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2904 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2904 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2904 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2904 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2904 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2904 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2904 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2904 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2904 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2904 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2904 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2904 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2904 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2904 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2904 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2904 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2904 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2904 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2904 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2904 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2904 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2904 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2904 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2904 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2904 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2904 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2904 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2904 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2904 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2904 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2904 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2904 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2904 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2904 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2904 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2904 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2904 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2904 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2904 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2904 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2904 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2904 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2904 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2904 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2904 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2904 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2904 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2904 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2904 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2904 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2904 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2904 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2904 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2904 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2904 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2904 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2904 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2904 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2904 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2904 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2904 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2904 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2904 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2904 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2904 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2904 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2904 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2904 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2904 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2904 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2904 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2904 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2904 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2904 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2904 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2904 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2904 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2904 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2904 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2904 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2904 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2904 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2904 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2904 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2904 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2904 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2904 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2904 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2904 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2904 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2904 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2904 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2904 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2904 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2904 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2904 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2904 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2904 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2904 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2904 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2904 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2904 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2904 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2904 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2904 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2904 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2904 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2904 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2904 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2904 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2904 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2904 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2904 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2904 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2904 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2904 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2904 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2904 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2904 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2904 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2904 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2904 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2904 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2904 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2904 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2904 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2904 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2904 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2904 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2904 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2904 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2904 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2904 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2904 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2904 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2904 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2904 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 23, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2904 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10839) : outRef i%2≠0 → outRef i/2<2904 ∧ newAt (outRef i/2)=i := by
  by_cases he0_85 : i<5440
  · by_cases he0_42 : i<2688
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
  · by_cases he85_127 : i<8128
    · by_cases he85_106 : i<6784
      · by_cases he85_95 : i<6080
        · by_cases he85_90 : i<5760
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
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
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
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
        · by_cases he95_100 : i<6400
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
          · by_cases he100_103 : i<6592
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
      · by_cases he106_116 : i<7424
        · by_cases he106_111 : i<7104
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
        · by_cases he116_121 : i<7744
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
          · by_cases he121_124 : i<7936
            · by_cases he121_122 : i<7808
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
            · by_cases he124_125 : i<8000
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
    · by_cases he127_148 : i<9472
      · by_cases he127_137 : i<8768
        · by_cases he127_132 : i<8448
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
        · by_cases he137_142 : i<9088
          · by_cases he137_139 : i<8896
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
          · by_cases he142_145 : i<9280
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
      · by_cases he148_159 : i<10176
        · by_cases he148_153 : i<9792
          · by_cases he148_150 : i<9600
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
          · by_cases he153_156 : i<9984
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
        · by_cases he159_164 : i<10496
          · by_cases he159_161 : i<10304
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
          · by_cases he164_167 : i<10688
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10839 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10839 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10839 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10839 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10839 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10839 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10839 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10839 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10839 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10839 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10839 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10839 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10839 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10839 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10839 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10839 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10839 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10839 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10839 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10839 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10839 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10839 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10839 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10839 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10839 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10839 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10839 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10839 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10839 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10839 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10839 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10839 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10839 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10839 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<10839 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<10839 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<10839 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<10839 → wantedMask (newAt (2368+i.val))=get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<10839 → wantedMask (newAt (2432+i.val))=get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<10839 → wantedMask (newAt (2496+i.val))=get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<10839 → wantedMask (newAt (2560+i.val))=get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val)<10839 → wantedMask (newAt (2624+i.val))=get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val)<10839 → wantedMask (newAt (2688+i.val))=get4 s24 (2688+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val)<10839 → wantedMask (newAt (2752+i.val))=get4 s24 (2752+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val)<10839 → wantedMask (newAt (2816+i.val))=get4 s24 (2816+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 24, newAt (2880+i.val)<10839 → wantedMask (newAt (2880+i.val))=get4 s24 (2880+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2904) : newAt i<10839 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_23 : i<1472
  · by_cases he0_11 : i<704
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
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases he17_20 : i<1280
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
  · by_cases he23_34 : i<2176
    · by_cases he23_28 : i<1792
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
          · by_cases he26_27 : i<1728
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
      · by_cases he28_31 : i<1984
        · by_cases he28_29 : i<1856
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
    · by_cases he34_40 : i<2560
      · by_cases he34_37 : i<2368
        · by_cases he34_35 : i<2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
        · by_cases he37_38 : i<2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases he40_43 : i<2752
        · by_cases he40_41 : i<2624
          · have h := newPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases he43_44 : i<2816
          · have h := newPg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases he44_45 : i<2880
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
