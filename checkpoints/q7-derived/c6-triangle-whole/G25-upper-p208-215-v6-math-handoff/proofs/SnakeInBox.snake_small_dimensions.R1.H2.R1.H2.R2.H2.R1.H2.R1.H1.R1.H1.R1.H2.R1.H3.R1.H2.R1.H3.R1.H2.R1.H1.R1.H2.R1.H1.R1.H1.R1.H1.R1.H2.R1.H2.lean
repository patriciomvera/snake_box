import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x44ea660995264598d0f9244ed13444f034e44d834b44d665f99126333f901ec3f98fdb079cfda1aa07031d306d12ae2652990e6321478bd598c49452f38bd72f4833b0ce8bcf0ce663025042bf26dc9c626e49b514981c20c58519102c1190ff83f90fe01160c183040c0c2ff0b142ba else (if page < 2 then 0x5b0266d2dbcb7f59d96722de966c21456689a2e63a141453a5cb562c9a0041658184155a3968799d1625589016905a160405915f737e527e37d928637e13d249ea6929a2267e99ce663446cbe14514bdc9a1e67d99ca66225f897f3f04fe927347e7202909199f26719986655991a635 else 0x99ea66b997a64f98fe6c49a7268f9a1667999aa65d99394ec53b94fc5f854fb54026be9ab269b9a5668e9a1267899a665c993663d624d417501d416506d7c162252984a5529647b91ec43dd10159f11049ad26999a4e68c9a0a676999e65a992e63b387172a343cd0c5afcd0e3470d0d)) else (if page < 5 then (if page < 4 then 0x543550a54555118fa9f6a4ea93a250a542650c142750adece7b962827bc5dce8c7dcd68ba22b078e9e6c7871e8e7899e5d7ed20a6828202a7e25f806e61f7d709ddbd727dd417549d49750dac66b11c94723dc8e7235c4170d1aba6ae5ab86db1b6b9b1a6c59b026b89a766979a42686 else 0x7e416c97a25e99872495976247791da5cd91ea5cf983e3f896e23aa984234395d633f98322c58b4654287d21ae86b65818516156851214e968e5c981ca53581d5f187c5a57994c655976d97497571d5a93f9cdd9529cda951dc4e71364fd93d1bbd6ef251a588161f6cb219c86554a5) else (if page < 6 then 0x29d0a7129c0a6f2990a592930a30283c9eb23588d3232460118005fc17bc5d1170459293c15f26509934646991663ed8f663858b462a18a1625988a61318015fb97e45f557c25e996ce5a59682562535e4d252b9480114d4434ff73e80f0138d4d202fa4b84275c87b14f44190d602d2 else 0x562d58a51dd47651d147151c137c4ded3774d85224488921e487117e45f517c45e917945e1170459d154416905941610564155054413504340b8f3c3cecf2135f0d7b35e8d7935dcd7635d4d7335a4d603548d4434c8d293150c533148c4f3138c4d3130c3d30bcc213050bf129dca76))) else (if page < 10 then (if page < 8 then 0x6aedac161b17a361ad8f2639114b5a556933fc4f9d5844f9c3d10be75f7cbe527509505e88d0134151e02da50ed4f38b613e7c948550d35d252d35a4d60f9305601573e38f193c6094604f494225008b10cfc11e044e7059c0a6f556ed5ba56e15b756d95ab56a959b5661597565958f else (if page < 9 then 0x9bb26eb9baa6e700c955e095028713004952ea22ff94bc9673ab0fb77d925a88bd660d895e604895651f9809f977e565b2969650a968a59e6aa232791021248c8603c81222b27cd9f588899f4f888a43290b63bc8ed9b186c5e2187d39aec7d29aeb7d1dc937241bb86dcdaca6b01abe else 0x191595c87913d32c11d1b65f5ae154bd8543c20e0e9bd897d2598eca8aadc7e2248f12004093224cc92f24b892d24b093424ac92a4f0925a4695085579d8365edd70c620586361897975e596b562698990169665642591357a970390f54bc8f253c864fd92f9bee6f49bce6f29bc26ed)) else (if page < 12 then (if page < 11 then 0x92d1fa50a197c675edbc188c658e0f7a1dc6f75bcf6f01ce16f1a3988e7239a6f89dda75e1b6389862fe747620565d0a759741b305cb1ea947e0f763dad43217b809028ba3bd545d4688cdcbaa941d05b14bd4784419efe8b256c82e9a6f84d31ab03210aad28015ac56f1f9f88dc02c else 0x7e317604cb144f341e55e6d902480a6d45d5fcd5740e396a6133ceaa5d88eb509ecf523db43cb09f545751983ed0fb956a55b447311f449613204c7137c2228e3024d23a43946c1a32391d639f91e1bde75f215f8571f75878258d7775cf8930248f8581f986cf9df674ed7e5976648e) else (if page < 13 then 0x5c356b6469d0875f6d5e94f1125c407d7d65a6947951e97805ebe44e5e2553491ee468956835973d1b32422e2e28cd1ed43ed54e124243905128fcf44a512726b093d24f0bcc26b493e2f20bc2941a23b918245753c9cad7015ba672a5bd078383da88f5c7471e5a688f12438719259c else 0x9be4f4b23882155485ed52d355ad3154fed3fb029c45190205e0c3982d498340a7972138a00b80a751f759415519bf55374a280730e45851239c0b600bc0765df037374f4f4a3ee08e19c006545575b2461357810d9572212c571e00957c9876cb7d77814f1399c200877578a57a1666)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x53f41482e51eb55ef909a9614b890a281534ff192b180c59d3005fea80d5e563d3806a298c49939a03494f854ce08bce130f54f6433ed4db49f14dd5e5048c19184a4246c47b09f8b6650610954eb021c1a7971f7c64abb26303315395e0861483d75b250a138a49883270bde0a84348 else (if page < 16 then 0x50f046851525223ebcae43f0898261d085f086c16f6cd65ab6cd0e88516220d19d03b25ea43d86a9c53c61d41d42df98f32bd92aa61c0938132a5aa386135557d809453083db5359ad13fe4dca615c8e51a08cb60ac42052c6cf5437e8ba92f6472c1fa098a32b0baf73647e9332940d else 0x3e8494724453ea3bbdd8d8b717b1081077616f465256f48ed7dad3f18e650994fb967f3aac16a1168e1234080788da13a55ea80ec03d5293869178892f25234a50b1418c95a14170aae36ccc8535f4f16684cf17348621055ac7b724058ec11188c88e4958038dc45b5d50e173442383)) else (if page < 19 then (if page < 18 then 0xc71e24606a14c037806402f59fb13747bf3b6528f37c134521203b17b10de7434228f6fec7cb5dc8ef987513f76f5d28053519ea87623946f598bd6761e875f0db4170919b497459b98f89b4266d88a566d594e05c25ae88d1715552d67055854b15110ff01344209087cd12136587b else 0x602da4b07bc48501a44bd03740d900ec9051104af31ff84ee42951ae10a426e23a8464131595e67649560c24293107c3698f764a809d03d433c83d92e34b930eacb9237b0b5833d4b832b124a12eccf5f66754590500fad265255f5c75d1e73c0e04073509883461552b75eb46d74d19) else (if page < 20 then 0x8aaa37886c257b891228696218e397c657c96b61ab965e5f02ef935f9c0deef7da1e707920ac6882cf5d427632533f474d3c797e2517d52445851198a9554712b89fc11d44592000fb9693c0f390b19790b509d15794347534cb645620ef8004df0163084cb23911764d19c080a566f7 else 0x5e718eb231c3e14a9d8257e9cb7553440eb10b60fc217159f5170e1612882a052ad13040f0cdd61c97234f8c46c2fa1b258f1e38b1e9844b15341979b9463a40a97854278b9a6d0008102fc08f61b944255e645f3bae1d59875e2a870a3198a0e4737fd5a4d15bde7f8541d147445e61))) else (if page < 24 then (if page < 22 then 0x2760b1c6d1db865168edd43e1f8108a1d617d7cefc51911213bf8ef43bfc4723bcc27364ec16d263c5cd42a054e2ae42d927ece7b50382d37dbe53d579987852f603d67b1ee80218f6f5441ed989c1e29793c5b879499445155e6801d4d0b68c4f74583820c613d7380ab0b2a4e59571 else (if page < 23 then 0x4a49ee7033ce217a6de4b792803127e944612b608d4e4ce9a038d9eb927a3ca3a09e8a39e1e9e2e39a5287180f432521a014c019012344e13878ab701504e08f59e8560c1e464701bd57c8dba56b3df30808c0854f41ae97661c5178bd9e50fadc5d7989b903de80533b809852549bd2 else 0x8a1d494013564d067423385a5afd3320e4c8c104a3207c0d392914c41bfe01440ade937be1ecf3eadc968990ed88f552be5c4c0fa134cecc897d2e56a35a7a03dde7103e1e5e3741e7479e1e9a7af99de03b80fb0391e157e8d4a08578cd167c53e83a3ccd83a35e2767b4f2c35700ed)) else (if page < 26 then (if page < 25 then 0x5419ea72834df233b51e120506df8e58b182bc41b48b1e1b67a45ee07bae59b72bd928866637d6b95e42798de7a18e5e3104b509f6e30ae51549e1d180a6c78fd077568cdd2443ca45c01b20f768f8e923a70e8e2e40b3869d0ea3960d3c99106442556e096108939a8035a2a5911a76 else 0x37d0d3111c06203d89be799911e6d6dd3e1360dfb54119431bb44e52ae8ded4d3a175762c32a0128ab5786e44f479c6bc135824e10b86b0425a2ad07cdd720a59bc9663d750787d58537a8bad8f5238a7a8dfbe23bcfa30c804d4538ccb80d160157ba5e7c5091ed18f78edc26ba06f) else (if page < 27 then 0x2c06cf3a6479636fc097017cd7252b4eae4d00eb16869fc17788084110045476cde901e8a19f5c09eb0061d040148d1ac0614df40f58c8c2d79e943fd404b24ddef957ac14655304b323a20f11e21fe77f504361e3a1255919dde77ed32a67422ae848da3a6a7c0d455212bf01fd36c else 0x27068c692b86514d5b277509b155c14d0000dde2d44ca52644cea377d0a442c110a4314fc863b941a0fa989777f90250f822ac8b7d84739fda62)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x333e74f9d3e74f0dcc79836240fb43c4e889d3cf2e0311e422b3de3a9d3cd884598f259d3dee648252e64c58ee247e4e8b37c550112909911f48cc887a9e3b361a74f3614f2402fd3132da44ec2db0de734a51b24c500004b893153a245351b95e484c45e373c892e193153106648e35 else (if page < 2 then 0x9d3d0f29d3e74f3c98e2509f8eb737d0d7b9d3c736118a74f9d3cf2f8b5a74f9d3cf378ac845c46c609425b92e3601d28d3890d519d3d2e49d3e74f9d3e1c19d3ce229d3d00043a5ecb9d3d1f87cbc97d9d3df092c04cac2df0cab03be0003ad0d873a2a74f9d3e74f9d3e74f9d3ce76 else 0x9d3e74f9d3e74f9d3c0e91cdcf441d89b081389e367884d849d3c4779d3d061362e74f3628b7811e274f1235a1a0388d822bd1fe93634e4848ccafe9d3e74f37c274f9d3e74f9d3e74f9d3cdf3469094d9d3c06b3cda74f9d3c14b9d3e74f9d3c72f869e74f2a8105530fa74f5c4674f)) else (if page < 5 then (if page < 4 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3cc2e9d3e74f9d3e74f351674f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3d07b9d3d0849d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3c4ed9d3e0bc9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3cf1c9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f) else (if page < 6 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f))) else (if page < 10 then (if page < 8 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3de979d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f28ea74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else (if page < 9 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f)) else (if page < 12 then (if page < 11 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3c49d9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f) else (if page < 13 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f129674f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else (if page < 16 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f)) else (if page < 19 then (if page < 18 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f) else (if page < 20 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f))) else (if page < 24 then (if page < 22 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else (if page < 23 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f)) else (if page < 26 then (if page < 25 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f) else (if page < 27 then 0x9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f else 0x274f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f9d3e74f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1bc06202f015cb423f2d08ecb42332d088ed01880b404bf80ec05e02bc405e02d015eb01d80bc057d80bc05600bd602f01680aef01680ac017d80bc05a02b94847e52119948447f01b80bc04f9c05e027003e701b80bc04f9c05e029013de029013801f701780a404f84042019008e101080740238404201f008c201f00e8046100f80740331f08ec7c2331f088c201f00b803ef808403e01b8e8446e808403a0158403e01d00ddb01d807c0376c07601d00ddb00e806c017d807403600bec03e01d00dfc03a01b005c642236404201900ac201900a8026c8084032017ae03700f805eb80dc032017dc03e01900bcf017807c01f3c05e00f003cf017803c0173c05e011007cd016807401b6807401a0059a02d00880366807402200db403a011006da0110068016680b401a00b9a01d006802ed00e80340176804401a00b9202900c8026480a4022009,0xa490a1b0a0509ef09d909c309950968093b090d08e008b2088508580842082c081607e907bb078d075f0732070506d706a9067b064e0621060b05f505df05b20584056e0540051304e504b70489045c042f040303ed03bf039203640336030802db02ad027f0251022301f501c8019a016c013f011200e400b60089005c002e0000) else (if page < 2 then (0x3081740b604dac8487c8164092019f206102c8067c81840b2049f205902a8127c81640ae019c205102781268813c09a011a204f02681269e12fa784469c06e02f014009e04a023003b3c0be04f007e781bc0be04fcf037813c08f4d096dd026811401bb40ba04d022d1026811401bac0b604f025db027813409749094e7027812408f5c09e049023e2819408a005c502a811400b940aa04d022e2812408a005aa04d0248117f80fc05e01ffe03f01b80bff01b80bc03ffc07e03b017fe03b017807ff80fc076037fc076037017cec26f3b097cec25b3b094cec23f3a05d01e807c03c01d80c80557607b01d806eec0f603b015dd80ec05601b9b84be6e12d9b84a66e11f9b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc064026b703b80dc04fdc07e03700be202f0148047101780b4023880bc05a0299784b65e12997847e5e11d9784665e111,0xab20a840a6e0a400a1209e409b60988095a092c08fe08e808d2086e083f081007e107cb079d076f0741071306e506cf06a106730644061505e705b8058a055c052e050104d304a60478044b0435041f040903f303dd0379034a031b02ec02d602c002aa0294023001cc01680139010b00de00b10084006e00580042002c00160000) else (0xbf84a6fe11fbf8476fe119bf8446fa179be84eefa12fbe84b6fa129be847efa11dbe8467d81ac0b603bfe07b02d80eff81ec0d603bfe07b035816fe81ec0d603bfe07d03d80eef2161bc8526f213bbc84def212fbc84b6f2129bc847ef211dbc8466f2111f207703a81a7f81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819ff81bc09e02fde06702780bf781ac09e02ffa06d02680b7681ac09a02df206902480a7c81a40ca029f20690328127c81a40ce029b0853ec213bb084dec212fb084b6c2129b0847ec211db08466c2111fe05f027807ff81840be04ffa05d0268076e815409a01dfa05d02a81370817409a01dfa05d02d8076e816c09a01d,0x850083a0824080e07f807e207cc07b607a0078a0774075e07480732070406d606a8067a064c061e060805f205dc05c605b0059a0584056e05580542052c04fe04d004a204740446041803ea03bc038e03600332030402d602a8027a024c02360220020a01f401de01c801b2019c018601700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x1f60bb04d80eeec15609b01dfd82f417603bbd05d82ac077fe0f705f82dfd817c0b805b82c814c096f605f02e016e0b204b00dbd81700b7059029812c036f705b825c06f6e0a704b80dfdc1720b701bdc82dc12e037b905b829c06fe20b10548247c41620ad048f882c415a0a9f105882bc1235e0ab053823fc41da0b1056f582ec15608beb05d82b4157e20e905882a784142099048f0828413a091a104e8264123c20a104f82468413e099048d0827c13a091a104f82741337e0bb04f826f6c13e09d04df08364142099d705b827c12fae0b704c825edc132097043eb827c1320979104782341139e09f048823ebc12208f045d0827412208dcd056827411b9a0ad04882373413a091046e6824411a0859d048823410b9a0ad046822f3412208d045d6824411a08b9d0488234117920a904c822724132091044e48244112085a9048822410b320910448216a4122089043cc8244112087bf85f6fe179bf8586fe14fbf84eefe137bf84befe12d,0xb6d0b3e0b0f0ae00ab10a820a2c09d609800951092208f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d010e00df00b0009a0084006e00580042002c00160000) else (0x43801e1400b0107e83c41c30107f83c41c30107f83f41e3fa0fb07682f6020fd07d8377fc1f60eb05dfe83ec1d60bbfd07d83ac1b7fe0fd07d82effc1fa0fb06dff83f41f60ebf7073835c16ffe0f7073835fc41da0e9058c041fa0f1076fe83c41da0adfd07883b419be20ed07582b7f41e20ed075f883a41920a9f1074839c153e20e90738327841be0d9050ff837c19e09fe106f833c13ffe0e106f833ff41ba0cd04efe83841ba09de106e833413bc20dd06a8277f41c20dd06afe83841ba0dbe106c8354133c20d906a8327841b20d704cf883841a2091f1068833c123e20e1068833fc41a20cf064f8834419e0cdee06f034019e0ca063023b3c19608f027ee833418a08dcd065831411bba0cd0658317ac19e0cb045f5836c19e0cbcf066832c117d60cf066832fa41920c5044ec832418a089e906c832418bd20c906383179c19e0c7043eb833c18e087e706b833c18faa0cd0628117541920c5022ea832418a085ff05f82ec13f7e0bb05b827fe81780bb05902a813403a,0xbdf0bca0bb50b850b550b250af60ac60a970a680a390a0a09db09ac097d094e091f08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000)) else (if page < 6 then (0x7c030013007802000638018009803001000319c0c004c0138080018cc060026009804000c6002e813004001d00630016c09802000d8031800ae04c010005c018c0054026008002800c60027813004000f0063001380980200070031f80c003e0100027c00c00300100027800ac02000b0027fc0c004801f8080010fc06002400f804000870030012006002000430017409002000e8021800ac0480100058010c0054024008002800860027812004000f00438a0c4e28113fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3ae057d502ae681372c09792049bf01fd980cec40635e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f220118f007c680362c01712009,0x92b08e208990850080707be0775072c06e3069a0651061505d9059d0554050b04c20479043003e7039e03880372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x19c0c80600138090040cc06403000980480207f030017407e02000ebf01800ba03e0100075800ba0398100075980c005d013008003ac806002e809004001d7f030016c07e02000dbf01800b603e010006dc00c005b0180080036c005d02d808003a01b7f030015c07e02000bbe01800ae03c010005d9c0c0057013808002ec806002b80900400177e030015807c02000b3e01800ac03c0100059800ac0398100059c00c0056018008002cce06002b009c04001666030015804c02000b3001740ac02000e8059800b6056010006c02cc005702b008002e0167f030015007e02000a3f01800a803e0100051f00c005401e0080028e006002a00c004001467030015004e02000a3301800a80260100051800ba0540100074028c005b02a00800360146002b815004001700a3f818007e020008ff018007c020008f00158040016008ff818009e03f010003df80c004f01f008001ef806002780f004000f6002780e604000f70030013c060020007b3818009e027010003d980c004f013008001ec8060027809004000f6002e813c04001d007b0016c09e02000d803d800ae04f010005c01ec0056027808002c00f6002a013c040014007b0013c040011807bf818009c03f0100039f80c004e01f008001cf806002700f004000e70030013806002000733818009c0270100039980c004e013008001cc8060027009004000e6002d813804001b00730015c09c02000b8039800ac04e010005801cc0054027008002800e60027813804000f0073f818009803f0100031f80c004c01f0080018,0x11e5119c1153110a10c11085103c0ff30faa0f610f180ecf0e860e3d0df40dab0d620d190cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896085a081e07e207990750070706cb0682063905f005a7055e051504cc0483043a03fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0x4a822410b16085fa075032f903a8157c81d40cbf40f2075ea073f606b015fb035812f681ac097a40ce027da065012ed03281174819404bac047ec0b601bf605f02ddd02d806ec815c02f640aa015e6055f405a01df407601df407602df203900cf901c80a7c80e406fc80dc033d404b28057a80f7a80cf300afa033ec06e033ca02d012da025002d2025002da029012ce023940475403a015e805400b54032015e806402bb009d601b005c500680162802400bda8eafd00e5bb08d5ffc0fc06001f80f8040fe07c03000fc0780207f03000fc0730207e03000f80730207c03000f00730207f038018007e0300103f01c00c003e0180081f00ce06001e009c040fe06603000fc04c0207e033018007c0260103e01980c003c0130081f00c806001e0090040,0x923090108ec08cb08aa0889086808540833081207f107d007af078e076d07590738071706f606d506b406a0068006600640061f05fe05dd05bd05a905960582056e055b05480528050704e704c704a704940481046004410420040103ef03cf03ae038d0375035d034502fc02b30277023b01ff01b6016d012400db009200490000) else (if page < 9 then (0x31a17e6fd174efc1746d315feaa02181080060025f810007f03d01d809e03e8c015409203800c805801128032812407002901300225c06e01f00bc04600e8003081780b005001f008003e01a0074e80f403e01e00ec05401afc076839c1980ace283341931e02f00f804001f00d005ac008003081780b80500104b80dc03e01800bc054026de05f028013e09a04b7e83d41abf60eb055fd83b41d7ee0e7053fb83bc1cfd20e7053f4839c18fee0e9073fb835c12fb20d704bfb83641afea0dd06aee835418bb60d5d706af203501980c80628213f417a0adfd05e82eef417609dbd05d82b6e4152099b905b8266e416e0a9f405e02e01640a404a7a8257d414b4a095bd052fa82e6f4173ea0b3bb05b82ceb414a085a90528216b41520a5d504e82567412a085d504c82566412a0859d04c8256ac11a08b9b046822f1c14e087c7044821e9411a085c5044821694112085,0xa860a6e0a560a3e0a2609e70990093908e20898081b07c407880765070e06b70660061705f505d305b1058f056d054b0529050704e504c304a1047f045d0448043303ea03c803a6038403620340031e02fc02b3029e02890274025f024a0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x118030812407001900a0047401980a004e024411c08a0440213c41c20de06e0360141fc0fa07902781340760378003c81d80c205e02800dc03e019bc05802b41540a40466803201600a8050026012208c0426803141600a00488216f808003e81d00d805c01e75638181a80cc064fc07c03d81a80cc06402d008afc08003f81f40dc05e01d807f761abe000fe07a03b01b807c03801b80c804c0168003f81e80ec05e01f008003e01a00b7003401800b004f027012208e0460083c41d80e7068033c1600a9ea06d033019608ae406a03301900b405602a00880256d03901a80cc0640117202d01580a8022009002800c004bc81d007803801900900297d03a00f007003201200526e07401e00e006402400a4bc0e803c01c00c80480149681d007803801900900292903a00f00700320120052fe07401e00e006402400a47c0e803c01c00c80480148e81d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c002070237683800c1b68d620d602b6b0343833809dcb0e2e0e603372c38183900c9c58dda0e40326da35883500a9b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dc6c5fb,0x10050fae0f3e0ef50ea00e300de70d770d2e0cd70c980c360bd20bba0b300ab30a3609e009a4093508eb087c082507ce0777072006c90672061b05c4056d053b050904d704a504730441040f03dd03ab03790347031502e302b1027f024d020e01dc019d017801550132011c010600f000da00b50090007800600048003000180000))) else (if page < 12 then (if page < 11 then (0x4001fe0fa07b03b817df00d906b03501900989401a00600290130022f008003c81d80d0058de05f027c1340960476802c012208e0460223b817c0b005782a814d0007883b81d80e80684b00d803001680a80190007083701b00d00506c02e013209604a0223401600a00488238111a00a00488238118088d0058028012208e0466802c01400910460222000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b0d805c028013209404460028413c09c04c02437814009f04d025811d8c0a604b0238110087f807483981c80c80547e03b41d40e406602b3b01780ad0550290119d80bc05802b41540a4cc056027011a08a0425c82dc0f004000c4001fa0fa07603738a0c9042eb106a81840be04f8003c41c20dc06c0280123d58e0607d036819805b0007d03a01ac07603001680925804d01e00c005a02a01271416e037b604800d802155005e01f0078013301920c0044813008002800c710167c505d80eef008003e81e40ec06801c4001fa0f4078837015b3a05d01e807c03b015006a000e106f03541a00c5e283301900c005401000518009e048013c08002f007e603201800ba02000ebab1c0c1c807903501a40530007883b81d00e10578246000f107703b01a00a9e2819409b3a05d00f8076039015006b811ac66c0b602b811c07c03801b80cbc41c80d4068833c18a084b4c09c00e5a604c0062d4027013001c00c7141c00cc06403000c0040e283f01980c806001f00810007c03841b80d40680320140098ee074039c1ae0cf05b829aaa002800c004,0x11cf1185113c10f210a8105f10160fcd0f830f390eef0ea60e5d0e140dcb0d820d380cee0ca40c5b0c120bc90b800b370aee0aa50a5c0a1309d7099a0977093808e10895083207db07b80789074a06e706d106ae0657060d05b6056c051504bf0476041d03c6037c0359030202ea02860230020b01e601a7015000f9008800320000) else (0xc8063829c12fc4067813e000f107703a01a00c005702a0120030bc02000f207602e81540717c04001f40e805b01d8076000fd07883b81d00cf066e7832414c096047022010f1802c00e003201600a00229006802c01400920460045e010007903b01d00b0038bf02000fe07a03b01b80bd7e04001fc0f407603700fa3805c01e00740340140065b00f807003681a80c804c9701b807c030017809801d6004001840bc0580280082c008003081780b805802858010006102f01700b00209401a007002901300900112803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9401a007003001480900117804001e40e806802c00e2f008003c81d80e806801c5300d805c028013408800ca601b00b805002681280197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260074b80dc03001780a804c00e9701b807c03001780a801d1002800c00400110070022000fd07883b819e0cd0584600b003801000640280088c016007002000c80580291c02e00f004001d00a0033141780a004e826810b0007e83d01d60bb056c001fa0f407883ac1770007b83c41d80e70584001fa0fa07a03b0177c20b804c8258128088e105f027c1340960477f030017e0b6057027b0017e0ba05b02b813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d0e006002841380980486e02f014009d04a0232020fe07e03e01c00c08003f41e80ec06e02f3f81800bf05d02b813dc00c00508278138098ce057027811e08a0436002c415c0ac0540243b01b80d006683281197c04001f40f406c02e4001fe0fa07b03b81bdfa0fa07a03b01b80bc,0x1444141513f21374131d12c6126f121911c2116b111410bd1066100f0fb80f610f0a0eb30e5c0e050dae0d570d000ca90c520bfb0ba40b4d0af60a9f0a4809f1099a094308ec0895083e07e70790073906e20699064f060505bb0571052804df0496044d040403ba0370032702de0294024a020101b8016f012600dd009300490000)) else (if page < 13 then (0xd120ce0276890660132fc02b00597e0150028db60da02d65c06001031a02d806d8d015c02ebf40ac05400b0051b641c00da030016b43833819804e02663506002e808003acbc0c005d0100075c08d5e05a02b0153811b0c1aa05a02b7e83e81f00f407883801b80c005df02357835c0b4054be02000fa07a03c8170079fc0fd07d03e01e80e006e03001790007e83d01c20db05dc001fa0e106f036019e0cdafc0d806282e014009904a002f8417809d04d0250119c506682165804d01e00bc05a02a014e582b81580abff07e83c41dc0e806802b6000f107583a01c20a9048cb809e03e01800bc054026be02000fa06c02d81340771c02680f004001d00d00523805c01e007c03a0140065e010007903b01d00920389781d80dc068033811804d3b03d01b80d806b02500aa5e07a03701b00d604a0155e40ec05e02c015c08c016bc81d00b805802a81100294d03a01700b00550220052fe07a02f01700b604a00d5fc0ec05e02c015c08c016be81d00b805802a81100296103d01780b805b025006a3e07a02f01700b604a00d7f83c41c20d50678317d81e20e7067832414dfa0f4078838419a0bb8003f41f40d506282eef807f03e81e40b803bbb05802b4148091045f3832416e0a90520222dc1600a9052026410f760a004e825012208bf106682b412208e04470832417009904b02465803b01780b405200ce605b02b81500a7ba05702b015608aea05d02b815608ae405602a014a084f807b83981ac0b6fe07d83a81b40bada04f027013608afc07c03d41c80d4,0x11bc11971172114d1128110310de10b91094105510160fd70f980f590f1a0edb0e6b0e2c0dd50d650d1b0cc40c5e0c150bf20b9b0b6c0b160abf0a680a1109ba0963090c08b5085e080707b00759070206ab065405fd05a6054f050604bd0474042a03e00397034e030502bc0273022a01e001a40168012c00f000b40078003c0000) else (0xeae6b1d62023d62013a0038018008003201600a004401c008be02000fa06c02a8134079e20cd05d82b4154091fa07a036015409a03c01c00c8048019d600cc06002b00fa06d02065e0e2030013804000e63405702a006e027c6c5d105702a006e027aa802700680280138d015c0ac01d80aefc03c41d80bb05500b0051b68d5e0e106c82640ac054e803c01c00c806002d015009002800ce202000fe07a037015c04c019d620e00305540148044014009d5e0e003f817c0a804fe046af03f817c0a801faa814e08802100dc05e027813408a03001000440095500320110050027a01bb40fa06d03300b758197438a04c0245f810007f03e81b80b604f01f73e376df010007d03d01a40ca03cbf02000fe07d037017807602feac7032aa04b80dc06401f00c005e0290070012000c205e028013407802000e8050019da8d5e06a0330192000c205e02c014007002000c805802955022004f0268114060029010004400955022004f02681140600200088018009d58e0655409701b80c803e01800bc05a00e0026af07001800b405602a5802780c005202000c805002200cf1075837019e0cd04676a357808e5c04f01f00ec06002f016809b811abc027da8e071e02f013c07c02000f80580237e04001fc0e604f01f7603141780ad0550217b51abc0e406a03301935881680ac0548003081780b8050018008002200e00670235781fc0be054027c780b604f01f00ec04001f00770235781840be054027d601b008803c0170050018009c08d5e07903081680b3fe0e106e03601a00a0e046af03c81680b20198003841bc0d8068030013c0980485f010007f03e81b00b803b8003c81d80c205e02a8140070020f006002000e80680280110070030011fa0e106f03601a00a0d620d702d01531b830008197c190048,0x14a4148c1474145c13e01389134012c4126b121f11e011941155111610bd10640fe80f840f5f0f200ed40e880de10da20d560d170cb30c9b0c440be00b460ac90a8a0a0d098d090d0873082707b8076f074a06e606c106a9064505fb05b20566053404b7046b040703bb0359030d02c40278020701b0014000c5007c004a00250000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x5f010007f03e81d00d803bc005a02a01000740340058f01fc09e02f010007c035e20cd05d82b4148091bc01fc0f2068030815e5006801b80bc05a029ff07883b01d00e1067c700fa05501000740352801b80bc05a0290044b006002d015007400b7803f81f40f204901bf3f07f03f00fc07ccbc0c0048010002174813c09000f0042e9027813801e00e70836c17609d04cf8832415a0a904cfe835413a09a048f03011eb12aa04781a805e02a00f804001f00e8038009780ac02000f207603a01800ac05401c0063d00f807803b01800bc05402600d003a000f207403401840bc05802800e00413a09601e807c03b01800b404800bfe07d03d01e40b804f01f00f006f0007f03e81d80d805c02780f8077780b004f01f007c03201600880238019a0be05c02b8138060020007f400f007003001680a80520260064001f40f206701b80c00520248003e81d00b603e01d80a803b7e04001fc0ec06e03580f80777e04001fc0fa06701d80dc05f7e04001fc0fa07603700f8077ac41a807f03d81e40ee06402a4780ae04f01f008003e0190074700b604d0100074034014008c780bc03e01d808003e01d0074001f40e805b01d808003a0148f017807602000f805801d2803c81240600290120022f008003e81e40ae03700cde010007f03c81d00d0037dc06c01d80dc05e02d014e3407b02f81700b204b00db7014007c030017809804001100700222004f02480c005e02000c80475881840be054027f101f2091aa81c401800bc05a01f00e80678807f03380e006002f015005a3803b016808003a019005f6a35781ec0cc06402b0150077b80bc04e8268128091d6206a0330193701b007c03001780b40540260066b103e81b40cc04de201b80d802f01680a75881fc0be05400ff1010007f03d019c09e03e014805a3e08003e81b00b803b010007c03bc404001f40ca030016806eaa00a403200a004fa03600f8076030016809003e00b,0x162715d0157c152514dc1492144813ff13b5136b132112d712981259121a11db119f11631127110f10750fea0f6e0ef10e800e110da10d320cc20c530bf00b8d0b290ac50a6109fb0997093308cf086c081507be0767071006bb066205e605820543052004ba045603ff03990350031e02af0270022601e70176010500ae006f0000) else (if page < 16 then (0x4001f40f407903b01b00d003c01c47807c02000f804c01d7804001f40f206802b80e358197438a0cc0645e025008003c81d80ce030014809a000c205e028013405a01d00ccd816c07601f00ec0700370134d816c07601f00dc04c016d6065d0e2819758197438a051027804620050018007402200e0046b032e871400b97c38a085cbe1c506aeb032e871410bac42c008003c81840a804f0248082f008003e81e40d005801c66832c18a0bc05802b41490006102f013407801d00c80463805c010007403400cd6065d0e28157700f807803701780b40540290064001fa0ec07203301900c505e02138a0c0028803f2f87140cb1802c00e004001900a001f5881e40b405900cf6b08003e81d80bb03c81d63007902a80dc04001f00ceb103f81bc0c802f9f048823c0cb6e08003c819407803701900c00520149700f807603001780b404c00ed6065d0e2835758817c0a804f00fce817406f03580f807803b01965f0628130090045aa804f017803c0090007f03e81d00dc05e02680f80772c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03bd006282c012208e042e3405b02b8150027e046af0b002000c2058028011404001feac70307303900cc0648f81d007803201880a404001900b0052d80ec05e02780f806e02900f80640238d02740ae05601fc0fa03b00f8076aa014009e03b0180074032011004e801800a404c02000880380180088003c81840bc05002480a40400198003c81d80e806801800a404c024e006682f817009c030010005e01f8003e81e80e806c01f00ec05401ad621c40bf02000fe05400f806e2004f02480c005202000f80465c06e02780f806e02f01480478808003c81d00ce03e014805a7407f03e80ec05e02d00f80767407f03580f807602d00d7e83b81d60cf05d82b411728034012406e02f01480463e08003e816c07602000ede010007f03c81d00b0037,0x15eb157b153114da149b142a13c71363130c12da128e1237120511e011bb1189111610bf106910060fbc0f8a0f1b0eaa0e7a0e550dfe0dbf0d660d0f0cd00ca10c240bc00b8e0b4f0aeb0aac0a6d09fd09a6090c08c30884080407b8073a06bd064a05d7056804f80488041803a8034202de027a021601b2015b010500ae00570000) else (0x17e8ba20ac0540096e9027813809800f00563804d01d808003e01d00a5f810007f03d01e409e03e01bdd204f0270130061010ef02dc14009f04d023bf41dc0ec07583281760aacbe1c502d015b400e0060029012008002200e0060023581974aa81c5088013c0600290100046c415007002000b8050010b603b017809e03e01b809804001f00b0046aa83f018007c0204f02480f806e02000f8068032014e283d81700b7059029812d0007f03c81d00dc06802f00f806ffa0f107703a01a00b09401e40ca03701780b40530007f03d01e40e805e02c00f806fac40f206a03481275885801f008003081780b405001071409a00588014009a030016808002200ee200fc03f7c04001f40f404d0168077ab1c0caa812e037019007c03701800bc01c004e202fc15fec0be05b829812c036cbe1c502af56381955025c06402780f805e02d0148013b51abcaa812e039019009e03e01d80c005e004ed46af037819009e02fe202fc13fac41f006102d01640a9c407f82ff2f87141980c8eac703037819009e02fba0090037014009e03e01b80bc05202000cdd00480042aa838018006002a0102aa83001500400145d004c0062e8027803d74013801caaa0c004f010003d740b4e022de06782ec14009f04d8264109748b52022ba45a704f008803db20d505e02e01640a4d5e1c40bf03f81f00d504001e00dc05e01f5d004e02600420118003e81e40ae0370100064029ac40e710027813406002000e804401d3a05d00f807803b015004ffc1fa0f1074034019e0b0c680b605701fc07f6009602000c205e026811407803001680a404110030813406002d010004401d00070835419e0c5050013f811abc0be054027807ef808003e81d00d804d00ec001e20ee076032418a0b0,0x142913ea139e134712e31297124e11f811c6114a10ca10740fea0fab0f3c0ee50e750e2c0dd50d650d260cb30c900c2c0c090bb20b180af50aac0a8709fa0960091408f108a508820850080407770752070606c706a2067d0658061905f40591056c052d04e40457041803b5039d033902e2028c024d01b5015100fa00ae00570000))) else (if page < 19 then (if page < 18 then (0x8e00ec03a019008802ff419a09d04c82475783800e60608003841bc0d80680277ab1c0caa817e08f039010808003f81900ae04f01f008003e0049701c80dc06401f00dc06002f016804801c004eac7032aa04b80dc06401f00bc0520110027101fe0f105782441092e03f813c07c03001780a801d2803c81240600290120047b587101fc0fc01071007e02f9d01ac0b603e01e00ec05401fc680ae05402400638d015c0a80188046000c205e02e014004001d00d0033f419a0ad05482465c06e02780f805e02a013007ef012804001e40ce03701800a7880f105682a7c41700a9053029011155025812801d80e005a029013004758197438a0c00308146e80278130090010ff83f41c20de06803341410007883b01c20dc06802c01520a004001fc0f207401f00df4018a0b0050027c122088bf02000fe07902f013c06e02fcbe1c50bf02000fe04f01f00efc41dc0d005f02bc14009104265f0e283f41e20e106782832f87141fa0f1070833c161a00b0056828013e0910446b10e201f00f0070bb05b82741320910427883341520a004f82476d83680af5a091046821b1415209104502267c12208f0427f83f41dc0ed07383841bc0ddcf04f823c1090007f83901a80cf05f02df3415a08d04367824411e084afc55500957824411e0848a04302132f871400bdac2000ff07d03e01dc0e606f035b8a0f605f02e016e0b205365f0e281840a204fd6217e072035010007f03c81900a804f01f6b10bc03581a808003f81e40d0054024eb10bf035010007f03c81b80c805e02a00fbf41b60be05d82c813e03abc02000f206502c01140717804001e40ce058013cb80dc03e01780a805200ed805001800b405401100700300111002800bc05202000880380116004001840bc05802800765c06702780f806002f014803b2f87140d4066,0x14ec14a21466143413ea131c128411f711ad114910f210b31090102c0fed0fae0f3e0f020e9e0e3a0e0a0dc10d4e0d020cc30c6d0bae0b580af40a8e0a2b09d20979092308e4089b0852082d07fe07c207930730070106aa067b064c062705f805d605b1053e04e704a8041b039b030e02b80261021701c0015100ed009600320000) else (0x32e87141c006a03301835019e0bb05b828013e0849701b809e03e01800bc052007e046c308f03681ac05e02780f803e01d00c803ba004780e405e02a00f806e02000f807401c004e046af08882000dc06102a013c09a045010003b58955023c08402a013c07c037010007c009c08d5e55408f01840a8037017808003e004aa806e03400f807002f01680a401c0080025e023008003c81d00920450100064029b80a003e01d80bc05a02000e804401d0007f03c813c06e02f010007c03355023e06e01f00f005e02d0150047c819c09e04901f00dc06002f007756381871010007f03e80bc05a029e806ed0e202000fe07d01800bc05ba00a00300148090040019008803a000f206803081780a002000c8022000f207603a016004001900b00536013407c03b01780b404c0110076801f00ec07002f01680a404c00ed005b827413209104702201099e0cd065831414009904882127813407c03b00f8074032016a003b0180074032011007002ec208003c81600920300148022800c005a01d00d006402200ef807802000f807402600e0066b108003fc1dc0e406f02ec16f0007f83f41dc0e406f035017d3c07603701780b405201f0047f035813c09a03b01680900190007d03d01540700320120077400f006e02f01680a805200cfe04f01800bc05402000f806b8808003f813c05e02000f806ba80c005a02a010007403400c8003f81d809e02f010007c035c409b01e40ae038013007ef008003e81e409202900ccb00d804d01800b405201dbc02000f207603a0184033c403e81e40aa01f00e8066000ff07e83901a80cf05f4e80fe06b01e00ec05e01a9401e40ce03001780a4049bc0bb05b828013e08e0427100fe07d03c81b00b0038c0052026010006402c0058003c81d80ca030014809b8813603f819c07002f00b7f83f41e20e806783375783f80c205f02a013ff419a0ad0550290119fa0f105682a812208cfe06002b807e03700fca00d002f014804400f2802480dc05e02d014ea83141760a004f8276000ff07e83d01b609d8c018409202900e8067f41e20ad0550290123e20cd05d82c015a086d0e0cc03e81740ac01d,0x188e184217ec178816ee165415ba152d14a014131395131912a9123611c7115410e1107210020f920f230eb40e510dee0d8c0d2a0cc60c640c030b9d0b390ad70a750a1209b0094e08ea0888082507ce0777072006c90672061b05c4056d051704c0046c041603bf0376032a02e10298024f020501bb0172012800de0095004c0000)) else (if page < 20 then (0x2000f107703901a00cd05802a7c41de0e4057f0837c1a809fe106f835019fd40e405b82a414fe20e406783341760ad054f883bc1c80cfeae072ff07883bc1c9fe0df06a033ff41c20dd06b6f835019e09fda06b0353a81cc0e4e204e80da06b01f006b88033ed073fe2039019e0b00578247880e705f02e01600a9052025b8419a0bc05802a413a091e106682c015e099048eb10e202000fa07900f8074033fa0e607202ec1600ad0526af09403f81f007e035019006002f0148093ab1c0caa812e062813c09204501f00bc05a029fd07d03d01b80cd05e02b78813a03f816c05401d9700f806002f011807c0232802480e0060029011eb10e201ec0e005bd6217804001f40f206802e81680717c04001f40f407902680f31b17443880f101700b2fd17442580ac05401340780300157101e20af054f1007bac423c05402780ec06e02000f803ae9035412a01c00c47807c03b010007c03a01600744009e04d01800b40400110074b80dc04f01b80c005e02a008f1025c06e01800bc05a026ff06a033c16e0a004f821358955025c06e032013c07c03701800bc0090007f83f41d80bb05cef033c17c0b704f8268114084ba012e08800f806002f0100064024011007003001574013c09801b805eaa87141aa0c00204780b604f01b808003e00bbf02000fe07d03b013c07c03bbc02000fe07902a80dc033c407f030013c03fcbc0c004f0260120021f606d033019004401200500180090007883b81ce0c905802475887100fc07c0385b01d80dc03e01c00dc064030017809801d780b003e01c008003e01a00c8058029fc0c005b02b815804001f80b38a0cd04f8244063d00b005482981114803c81840a004902300a4011da8e826af,0x13b61352132312f412c512891233120411ec11bd118e115f1130110e10ec10a2108c1074102a0fc60f700f270ec10e6b0dde0d440cee0ca40c4d0c030bc40b510afa0aae0a3b0a0b09f50982094308df087b081707c0076a06dd069306300589054a050b04b4045003f903bc0370030102aa026b01e10165010200c5008900250000) else (0x5f00fe07d03c81640abd58d5e073d5e1c404001fc0c803801800bc0540139601b007603001780b4019abc1fc0fc03e01bc0c802fd621c407f81f00c1f00f706c8350190098d6216004001fc0c205602a014009a019bf02000fe06b02f013c07c03bafc13a09702e80dc04f01f00f007602f01500a4009ac0cba1c5088013c060029010006402200e8003f41b60bc05d828013b97438a0e0028813c023c503781440817804001e40e605801c6af07f017c0a804f00feaf08f03800a804f01f00ec04001f00e803aaa011402e00a004fd037c17c0bc05d82c813c09c01d71010007f03c81740b602ac6c5d10e202c005c028d0e16007c033010006102f014004001dcba1c506603200cbac40fe05f02a013f5885f810007f03c81b80a804f01f00def017007602f010007c03a0140075d004f02700b601bc505e02e81600ae0568217e01ee0e906c82da000fd078839019e0cd0586b10b003e010006102f013404001180030817809a03000e804401dc406002b808002e00e006002174007602d0128074036006d625d02aac7807c02f010007c026011bf45d10e203c4058028d620e106c83240ac054e204b009a02f01680a6e802e813809001f00ec06002f01680800358a09d048823410dd58e065fa2aa04b81580a8037019007c030017803800974025c072037019009e03e01b80c005e02d0090012d4024009e02f009003c00997438a085032eb10bc031410007f03c81a80aa04501c6b10e201f00e003ffd07883981c20cd05ddd204f0270120061010ff83c41c20d80668283880ff07e83c7880c004f82641230007e83841a80cf0648314141c407882bc15be20e405d82dc15a0a98003f41f40f40788398177c40708274133a80cf05f02dc14009f0425d00e2007803801080038419a0bb04e8247841ba0d604eef83701ac0bc0500274119c20d605d828013a08ce2027c13a091,0x1587153d15181498144113e813a9136012e0127c11d5114810f110a51075102b0fdf0f520f130ea30e4c0e000d800d410d020c820c130bd40b7e0b420aeb0a780a1509b10958093308dc0890084407fa076d0731067d05d6057d054b04cb048c044303f703ae037e034102dd02ad0264020d01dd0187014800fe00cf007900300000)))) else (if page < 24 then (if page < 22 then (0x17403880f605f029813c017e202000f20490148080033d80bb05802b4122086b70500264128091043f6b0e203f81f007d0360160071c20ad04f0254122029010f6b0e203f81f007d0360124053c407703a01ce0d60670320132097dc06801f00c005e0290130038011a00b0056828013209104770835416e0a004c825b8415a09e04c0244043c403f81f40f206c03400e25e07d03701ac09e04d01d80ab8a0ad0488086e80278138061010dd004f0270130021dc05e01f00bc05402900f806802c00eba009e04c01840438d016c0ae05401b809e03e01c00c004801f00476b07e83d81dc0e106f02ec0fd97438a0cc06400171b04d816c0ae05602a007c03801900b002d9783880c002000b80580108003e81d00d603b01800b40539783880c00200070030010e201fc0f202f014807c03a019ba055408c0270130038010005802200aba01c40488070031c407f03f01f00c003c0100041dac2f00fe07c02000e805801bdf80540260120009fd07b03d41d40e905f02dc164096e106d0364193da8aaa0c002065d0e2833019006a0335d02aa84e817407a01f00f0077d00e1068032418c0a904cf142000fd07c03b81d20e407083501a00cf06682c41500910424001fa0f1067831415a091c6855409702b81580a803f813c07c00e00275639684b01fa0f107680f006002f0168092000fd07883981760af05580ee000fd07883901a00be05b82bc154091f1077039c1a00cc05802b0153800be05b827c1320918003f41c20de06782641239783880c005601000560280084001fa0e106f0340132091ed61c40bc03c41c20be04c824410a080d621c40bc02000f20700340160071c80d406783141600a004e8247b51abcaa812e037019007c03001780b401c0048003f81d80dc06102f01600a003e00eea033c18e09f04e826c109ac438a12c033013407603001680932e83301900c502a8116e8027013004f01c00c00400160088030011abcba057e2aa81a80cc064d6207f037819009f4e037017809e04a024811401c009bc046010007903b012408a02000cf2035019e0cd06582f816e08401b7102fc07f03e81e40bc03e,0x1865180c17b5176c172316bd166716011590152114cb1482143913e2137e134e130f12d012541215117b111510d610490ff00f8d0f340ed00e500e110dad0d470d080c980c690c370beb0b850b2f0a630a0c097f08f2088e081007ad0764070d06a7065005d0055d04fa046003e3038d031a02ce024101e801a9013800c700570000) else (if page < 23 then (0x6af07f01bc0c804f017fe83c41c20cf06282b412355038a0be05d82dc15a08400f8074036004cba1c507f017c09e01fe2038419e09f048f083681920b704c8247f41c20cf06482dc132091c6c55409702b813c06e02780f807603001780180097481c20a104880700317804001e40d005502480e3811974aa81c50b083801a806e02a014009e03e017808003e00ee282f81780bb05b82a8135fe0e406a034019e0cd06302ec16e08e04200db2e974038a16007c038013c09804001840a004f010756381955025c06e03200f806002f016807c009fe0fd07203841a80cf0628280122084ff07e83901c20d406782fb8a0df06a02f81780bb05c02df58858010006102c014009e0450107703501a00cf06282f814009f048eb132e87142fc160070035010007f03c81b80c805e01f0083901a80cf06282c01520a0048c780bc04f01f00bc04001f00d7f835019e0bb050027c109fe0e106a834018a0a0e806ed2aa04b80dc06402780f807603001780135784781c005402780f807602f010007c03b0007f83901a80cf05d827f2e974038a0e0030013c05e00faa81c508e018409a03c0100074028006cba5d00e2847813805e01f008003e01900765d2aa071425c0e003701900c003e01800bc05a00ecba1c5070017c09e01f8f013c07c03b01b80bc04001f00e806757955023c11807f013c08a03b01c008003e01900500132e955038a12e03700f806e03001780b401d0007f83901a80cf05d82df880fd078838413a091cba1c5078834419e060f1070833c15a099048e362e884b825812806802b81580a8050024407c03b01b80c005ba00b0057828013a0910447083241520a004c8253681a80c9050026410fe20cf062828012208e042ee033415a0a004e825358197438a100070837819e0a004cf5638198d0aa812e05b02b80dc06401f00c001c0048003f81f40f205802780f8076037d806b034019c0c9062024410bc4070835014009f0477083541a00ce066831011808ad506282a4140099048f883901a80cf06282a41400910426362e884b015c0ac05400ec019b00a004c825812208af106782a414009d048d4828013e09904a021e5807b03580f006002d0125d00e2030012202200b80280099783880c005600b0043dac38813607f03e007c02600b5d00e203840aa015c005c02b81580a90530290120088,0x1abf1a731a1d19901944190718be186817c11775171e165015f9156214bb142113a4134e12ea12771207114610e3107f10290fe00f460eb90e620dfc0d7c0cef0c480bfc0b7e0aca0a3d09e6099c09500907083907e3079a075106fb06b2063f0598052804c5047b041803cf035f02f902b00267021e01c70161011500af00700000) else (0x1fa0f107603901a00cf05d82b4153fa0f107203801a80cf06002ec16e09f04e024010803abf45d12aa04741580a801c00c004001900a002800997438a0d502601237014007c03801800bc04001900a004401c008003f0232e871423811803c80f007603801000740320110046b032e87141e20ee06782f814009fe283e01c00b8050026410bac0cba1c50bf05801c008003f81e409e03e01d808003bac438a17e0bc05801f00d404001fc0c204f01f00ec07002f0107f83f41e20e4067832018a0ba05802b815bc08d5e11e02a013c07c03b010007c03a00ed6212e033019009e03e01d80c005e011aa813a078839019e0cd05d02b415208401f00f007603700e801358197438a10007f83f419e0bed5e65d0e285f81c80e004001fc0f2064030015009e03e01df02358197438a16004001840bc0500100074023fa0f1070833c13e099bf01c407880b0051c4078838415e09f048f102000f1070833c15e0918003c41c20c905b82a4123a20cba1c409403c419a0ad04880e00600290137d03b81d80eb046822fe01d60e906402a3b587102020f10708083fc1e20e4070835019e0bb05be362e884b815c0ac054013c07c03b01b80c32e8330190061028813f5898d0bf412e05702b015006402780f8060004cba5540e284b80dc04f01f00c005e02d014803bc41c00cf066830015a09c04c824411c020f807483901900c70546362e884a016c0ae05602a0092030f107683501900c50568212000f106a034019e0c505802a4109ac4bf412e05602a013c06402780f806002f0026b032e87141f00f107003501800be05d82dc15209d048f5638197e8aa812e05602a00c804f01f00c005e004cf06282c015a09f04e82475899742c00cc06402000f206102f015009e02000feb032e87141fa0f106782a413a091fe07e83e01e20ec070035019e0c506002b413a091e284001fe0f8078838419e09f048c001fa0f107703901a00ac0548246000e4070835019e0c504e8244109d00e2e554097013c07c02f01680a4009da8e2e6af31a04b815c0ac054013c07c004ed46af32e98d8ba01c508f03f815c09e04c015009e03e01000138a10007c03c41c20cf04f82701300918003e01c20de06b03501a00cd0640262000fd07d03b81c20d606a034019e0c906282ec1640ae05602380750007b03b81bc0c005f82d815c09ed5e65d0e285801fc08003c81840a804f026012404001de283fc1e20cc06482f81760b70548244109abc2fc0e004001fc0f2064030017809e03e01beaf32e9740aaa1c50b0038013c08003c813c098020cba1c50b003801980c804001e409e02000eeb032e87142c008003c81840bc04f0260083c419e0ad04f8264123e20e405b82b41520910424b809e03e01800bc047abc38a0fe04f01bc09e02f00f55409701b809e03e01780b4052004,0x20111fa11ef01e491e0a1d671cb31c401be91b351a6719dd195018d01802179c16db164115f815b9156f151814c1142713de13a2135612f31266121a118010e6105c10130fa00f4a0ed90e3f0d8b0ce40c8e0be70b740ad00a5f09ee097d08fd087007a2072406a605cd055c04a8041d038302dc024f01c20179012300d900730000))) else (if page < 26 then (if page < 25 then (0xfd078838417609d04880eff41e20e106682ec140091e1067030009c04000f00627407d02d80f807602a00fdd006002f816e0610108076fe07f035813c09a03b016cb00d604d01d80c005a0118f01fc09e03b00f807402397c38a10007e83c419e0b08003c812406002901000678807f02d80a804001f00cd8028007c032011006001ff41e20ee0708334153c407f83c41c80e104ff083241600ad04f8247c419a0c905802b4123c408003c419a0ad048f101fe0f107203841a9e20eb06e033412208bed61c4070833c0fc07cff07e83c419e0b704ffe83c41c20cd05d82c3c41d40b7054824410bc20c905802b4132091f106782a414009d048f101e20e105682741231c016808003a013008f8833415e0a004c82463803b00f8074022005e201b80d002f01680a6dc1600a9052024410f1c030813405a01d00cc800c002100f0060021760b704e826412355418009002000438b1ac0cba1c58003fc1f40ee06a033c16f974aa81c5088021409e0300148080023c507883901bc0d406782c015a0a904f8274109fa0f105802b414808cbc02000f20760308124053fa0f1070835419a0bbaa811e02f00f8056027010007c01c004fd07883841bc0d004f8277fc1e20e4070835019e0c50500274109ac42c00f804001fc0c205e028013404197438a16007002000c2055027808358997438a16006a82000f2061027813004197438a11e070013c07c02f010007c035ac0cba1c50b003f41e20e006782f810007e0278080033e20ec072035019e0c906282b4152084e046b032e87142c008003c818409e020e203fc1e20e4070833f5785e01fc0f804001e40e806a0320160070037ff07883901c20cf06282f8177fe0fd078839019e0c505f02ef5885f82000fd06a831417608003f81b809e03ee284001fa0e106d82f81780bb04d70232e871423807902800f0070030014808003a019008803b58197438a10007e83c41d80e106782f81760b704c821c06dac0cba1c507883b81c20cf05f027c133e20e406a033c18a0bb05682a4132084cba1c504281300910007883b81a80d006282b4152084,0x180817b2175c170616af165615ff15a8155114f814a2144b13f613ad1363131a12d11287123d11f411a8115f111610cd1084103b0ff10fa70f5e0f140eca0e810e370ded0db10d720d400ce90c690bd10b880b310ae80a680a120995091508a20815079506e1066405e4059a0500049d043a03a0032f026e01ad012d00b000710000) else (0x1abc25c072037019009e03e01780b405202200f80131a04d825c12805b02b815006e02280f8070030014dd00e284401980c8060013c06002000e804401dc80dc06803200f806e02f01680a402400e002756381955025c06402780f80760300178013811974aa81c50a701b80a004f00f806c02fa243880f1070833016e0b0057828013a091bf04e810007f03c816c07803b01b80ab5819741e20c805c02dc1600ad054821bc41b00cf05b82b4132094048823811bac4aa81c509701b807c02f01680a401dac42fc0d404001fc0f206402a00bc03ffa0f107082ec15a0a8050026412203bed61c40bc03c41c20b704c824410a080ba0161028013c08a030016808003a011b603c81b80ce03e01b80c806002f00770235787100fa07902b00a803e01d00ceb109701b80c804f01f00bc05a02900fde026c0b604001e40e805701f00dc065e20d406783241780b005682a413fc507f834019e0cd05d82dc13208e96047006002d012008003a014005d5408c00a404001f00c8050014004aa811801f80e005201f00e806c033c20cc06482e01600a004e02641230107f03e81f00f407003701800bbd6217804001e40da058026812405b7403e01d80bc05a02000e8068023ac425c06e03200f805e02d014803bc815c07c03701900980320140046802c0140060029010006402200e8003c81a00c205e02800a4032011d6065d0e281b807603701780b40530007e83c41dc0e406802c01533603c815c07c03701900bc00fe20cf06482c015a0a9048823b1a07101e20b10488134052008d6065d0e2833c16009104602237815a09f04e826813208e0424001e20e1067831413a099027eb032e83c419e0b704e82641238d8bf20fe06002e815c09e01fc001fc0ec04f01800bc04c01f9d02e807803b01b80bc05a01aff07383901b60d406782ec16fc508003f41e20d40678324161c80d406783141600ad05002475819741b40d4066027c13a099aa81c402b80b403e01d00c8053e81e40ca03001680a8052026dc05001f00bc05a020008802eb80d003b01b80bc05a0290075f010007d03c81ac09a03bb002000c204f026807c03b2c01800bc05a02400e802f5819742000e1067827c133c407f83c41dc0cd05682478419a0bb05802bc13a091f107082dc15209904880de000fd078833c18a0a9048c001fe0f107203781760b7e1056827812207c0148086fe07f03381600ae04f00b4001fa0e106f033c19a099,0x1bc91b221a7b19e1194b18be183117a4172616a6162915a9152914ac142c13ac132f12af122f11b1114110d0105f0fec0f790f090e980e250db50d420cd30c640bf40b810b1d0ab90a5609f0098a092708c3085d07f70794073006cd0669060605a0053a04d80476041303bc0365030e02b5025e020801b2015b010400ae00570000)) else (if page < 27 then (0xd6265e072030016c08003f81900bc054027808003e0110026b107c038010005e02a014009e03e01b808003e01d008eb132e974038a16007c03c41c80e004f82000fe061028013c041ac4cbe5540e2853822008403f81780a004f0180080023d58cbe5540e284bc1c808003f818409e02f010007e5c0f1072030012006e03200f806002f00f804000997caa814e088031410806e02f014009e045018008002200e0025f907f03f41a80c0057028013c09d04c81fc07e01efd06d82f81760b204e80eb5885801f008003d81840bc0500106340e284001e20d406802b8120084018f0235807142c00fc07c030010006102f0140041c507e83c41c80d404f8274132084d6065d0e283f41e20e406a027c13a099cbe1c507e83001620ae050027c13a09904875638197e8ba255409703c416206e03200f805e00e00265d2e807141f00e004001e40c205e02780c005202000e804401dac0cba1c504001e40c205e0278130060029010004401ddc0e405f02ec16e0b0057823b880fd07883901920a904f8246c008003c81840bc0490100047f41ac0d4067833417609faaa0ce060013bc41d40e405b82a4148091aa804d016803400d8d03880f101700a2aa00ec06002f016808003e01d007eb10e202000fe07d03c80c005e02daa801d008803400dc404001fc0bc04f01800bc05a01fd1065d07e83c41dc0b004880f007003001680a80520260065d00e203f81f00c0040017809e03e01800bc05202000f80775784bc1c008003f81e409e0370178067880f107202bc13e091c681c4078839015009f048809f4407102300f106002a4122025010006402800a0027101fc0f806002000de04f01800bc052014e203c41c80cf05782460c600b004501c0080032005e8070235785f81a808003f81e40c805402780fb811974aa81c50bf81b80bc05002780f804001f0074001e40c205e02800e004001900b0052000fd070833c18a09f04eeb032e955038a11002780c005a020008f083501760b704e82675819741c20ad0548274133ac0cba5540e2844009e030010006402200ee046b032e9740aa81c504f02600dc04f01f00c005e020008f142000fd070836c17c0bb04ee8932e87142000ff07e83c41c80d406002e816e0ae04e82400980488003fc1fa0f8078838419e0c506002b815209d04c0242000ff07e83b81ce0e106f03641920c506002f015c0ac0548242000ff07e83c41d20e106783141800ae05682641200840184001fe0fd07883901a80cf06283001740b705882b813a0900427883a81c80d706782dc1620a98003f81fa0d506282e813be20ee070833c18a0be04f8274109fa0f107203841a80cf06282c010955025812808f017809e04501f00f007003001680a404802000f80135887101e20e105f02dc160099048821410004f026812407d8d0afc13609704a016c0ae05402100dc04f02280f8070030ed46af2aa02000fe06e03201780a803b01800bc01c004fd07703901bc0d4068033c1760b704f8210074036,0x22142153209f1fd11f1d1e761dd11d031c5c1c061b931b131a791a08198818fb1847177916c5166215fe159a1544151214bc147d143e13cb1358131912a811e7112610a6105c0ff60f4f0ec40e7a0e730e1c0d820cdb0c5e0c070b870b3e0ae50a5809970933085807a606da061b054f04ec0495042503b502da0219015800a40000) else (0xe204001fc0fd07883901c20c004001fc0f205402000f805e01e00c4001fa0f107203401760b0056eb12fd17443880f1058824410007f03c80bf880f10720380180080c681c4078839012202e00f71018009100f0070031d58e060e404001f40f206901d80bc05a029ba01c406000780300108e00ec05a02000f807400bc4078839018009004076b0e205f826c0fe03e81e404c02100ff1026c07902b80f804c019eac6b10e205e41fa0f1072038410007f03c80f805a02400f8077ab1c0c38817f04001fc0fa07401c00bc05a016eac7030e202000fe07d01800bc05a02100ef5635887102f00fe07202000fa07901f00bc05202100feb10e202000fe07901780b4053d58d621c40bc039010007d03c80c005a029eac7030e205e02000fd07883901c208003c81a8053ac438808003f81e406002f014f102f013604001e40e805701f00e004d97c38817807f03f41f00f1072038414008003f81e40e997c2f010007f03e01e20ee07082c010007903b01d006fd58e061c408003f41e20e403f81e40ea04f02680b4019d58e0610007e83c41c80bb03c81d40d50007e83c41c80d0067832418e0c005702b01217e82000fd07883901c20cf05800b0051c409603f41e20ed07202c015202d0150032000fd07883901c20cf05802a7e81e20ee075833c19a0aafe07883901c00c004802000c397c2c00f806282000fe07903081500a004f02280838a0fd07703901a80d005d82dc13e084,0x10b00fd70f730ee60e9c0e430df90d6c0d200cc90c7f0bff0ba80ada0a4009b308ff0899080c076506ff068105cd0519046503e5034d02cd024201de01880125007e0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1761 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9990 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000016002001200000001000000000000000182000000001000014000800041000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9991 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9991 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9991 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9991 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9991 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9991 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9991 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9991 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9991 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9991 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9991 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9991 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9991 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9991 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9991 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9991 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9991 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9991 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9991 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9991 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9991 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9991 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9991 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9991 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9991 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9991 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9991 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 33, refAt (1728+i.val)<9991 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1761) : refAt i<9991 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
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
    · by_cases he7_10 : i<640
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
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9991, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1761) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9991, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1761
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b02b2c0f7c0acb067f02b2c007c0acb08c902b2c04d40acb018302b2c061c0acb018d02b2c365c0acb0d9102b2c01bc0acb092702b2c31d40acb088b02b2c00ec0acb0a370563414d61a660535814a814d609220535809d814d604f605358150814d6046a0535824b814d6092a05358249814d60cea05358241814d609760535823f814d608f605358416814d61916053581e2814d619ce05358376814d60cf205358583814d61b4205358046814d6195604b48266c34cc099b0dbb0266c36bc099b04950266c1244099b06830266c1204099b03ab0266c1214099b04890266c1c2c099b03df0266c19fc099b001f0266c26dc099b017d046440f7e04f603df811a80f7e092e03df81e280f7e105a03df86de80f7e1b7e03df86c480f7e097e03df86d0812f2078b01d301e2c2a7c078b09f901e2c08fc078b023b02b640eae1a6603ab824880eae027603ab813d80eae054203ab842880eae079603ab811a80eae051203ab824b80eae092a03ab824980eae0cea03ab824180eae090e03ab825d80eae159a03ab823f80eae006203ab823d80eae105a03ab841280eae03a603ab864580eae153e03ab823c80eae19ce03ab837680eae0cf203ab815c80eae0cf603ab837380eae011a03ab83be80eae123a03ab82e080eae0a6a03ab853d8229201430d330050c0a84014300f50050c0a4c01430dbb0050c36bc014302890050c1254014304930050c1244014306750050c120c014305150050c1224014304850050c12ec01430acd0050c11fc014300310050c11ec0143082d0050c322c014306ed0050c19e4014300a101d5c32140757067b01d5c1b9c0757008d01d5c010c0757001f01d5c005407570c17025a402861a6600a1805080eae0a2a03ab824480eae090a03ab825d80eae08fe03ab824880eae092603ab86dd80eae1b5e03ab864580eae0cf203ab815080eae0dda03ab821980eae03a603ab824a80eae006203ab842880eae079603ab824b80eae0cea03ab824180eae090e03ab81d580f16166203c5862880f1619ce03c580a180f16096a03c5825080f1613de03c5862e80f16191e03c5840280f1616a603c5809580f16082603c5811d80f16070a03c5802480f1600ca03c582ad80f1610f603c5814080f16078a05da81d5c34cc0757051501d5c12240757048501d5c12ec0757047f01d5c12440757049301d5c322c0757067901d5c0a84075706ed01d5c074c0757049501d5c00c4075703cb01d5c08d4075709b901d5c19d40757067b01d5c1b9c0757008d01d5c1df40757004301d5c14d40757028701d5c007c0757086701d5c354c0757056501d5c27cc0757028506a14050e0922014382498050e1916014380e98050e092e0143824a8050e090e014382738050e0d96014385988050e19ce0143825a8050e127207688050c34cc014305150050c1224014304850050c12ec0143047f0050c1244014304930050c36ec01430daf0050c322c014306790050c0a84014306ed0050c1254014300310050c19d4014304830050c0a8c014301e30050c19ec014306e70050c010c0143001f0050c12d401430c170050c00540dad004382498010e08660043828a8010e0912004384288010e0922004381e58010e13720043824a8010e0906004382438010e0eaa004383df8010e0c26004381ef8010e01460043849981992002b0d33000ac1224002b0851000ac19d4002b0483000ac010c002b00150050c007c014305350050c02840969001581d9800560922001581e58005613c2001584dc800560eda001581d580056002a04cc8050c34cc0143071f0050c124c014304910050c19d401430abb0050c219c01430b050050c2dcc0143009f0050c2434094100158248800560796001584f0800561372001583b680056002a00a180508050e0e8e014380a18026a0c2702a10309c32640c2707bf0309c04ac0c2700870309c12840c2705c50309c0a2c0c2506d7869981b5e054606d7828a81b5e091206d7824281b5e097606d7823f81b5e092206d7824981b5e191606d7833c81b5e08f606d7842881b5e0e3e06d7833a81b5e090606d7824381b5e0dae0799825a81e6614c20d40836bc34cc0daf0515036bc19d40daf0483036bc121c0daf0799036bc0ae40daf06d7049bc0e5c126f027b055141e661a660799824a81e6600620799824481e66090a0799825d81e660542079980f181e660dce0799815181e6608fe0799833d81e660efa0799824881e6609260799864581e660cf2079981d981e660dda079980e981e6610a20799833a81e66126e079982e081e660a6a0799855d81e6610ce0799862c81e6616e60799809d81e6609420799809581e620b8307bf02e0c021c0b8109378699824de092a09378018824de091209378242824de097609378150824de03c609378373824de05460937823f824de0cf6093783be824de08f609378428824de092e0937833a824de090609378243824de07ee0937849b82b76002e0add800382b7609520add863e82b7610ce0add819d82b7614ee0add86a582b7616120adc807ac34cc01eb0491007ac0f2c01eb0daf007ac36ec01eb0235007ac0aec01eb0289007ac125c01eb0493007ac0b1c01eb0683007ac120401eb0db3007ac36dc01eb047b007ac11fc01eb04bb007ac121401eb0489007ac145401eb098f007ac288c01eb0a75007ac1aac01eb013b007ac123401eb027b007ac370c01eb04c1007ac36f401eb0dc1007ac315401eb0dbf007ac0eb401eb03f9007ac19f401eb04bf007ac042401eb0da1007ac12f401eb0bd5007ac1a0401eb00f506e2c03141b8b0635031f4370e1a660dc386dd8370e04f60dc386d78370e05120dc386d98370e08f60dc3823f8370e09760dc382428370e09120dc3811a8370e092e0dc3824a8370e09260dc384258370e03be0dc384fe8370e13ba0dc3869e8370e15520dc3862a8370e1ab60dc3842f8370e18f60dc381778370e15560dc3833e8370e11460dc381288370e1a0e068086e0c34cc1b830dbb06e0c09ec1b81) (ReplayFast.packedGroup 3 0x48b8245813360a2a04cd824481336090a04cd825d81336159a04cd823f813360ce204cd86a681336052204cd823d81336109604cd80ef8133613fa04cd84ee81336105a04cd86ad8133613ae04cd825a8133603a604cd821981336114604cd840281336199e04cd80ca81336082204cd8250813360ab604cd82d281336025604cd8159813360dc604cd814581336027e04cd8067813360c6e05788050c34cc014300f50050c214401430dbb0050c36bc0143071f0050c26e4014304970050c1254014304910050c1a0c014304810050c0284099b075b0266c1aac099b048d0266c286c099b027b0266c123c099b04cd02b2c0a540acb0c7d02b2c14d40acb048502b2c12240acb067d02b2c1bfc0acb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xacd0266c11fc099b06710266c00c4099b047b0266c212c099b01df0266c27f4099b0aa90266c20b4099b0d5b0266c217c099b0aab0266c0774099b0a9f0266c0a1c099b08a30266c113c099b02b90266c3394099b0aff0266c052c0b89048b86998122e1b76048b86d78122e0512048b824b8122e0926048b82488122e0cea048b82418122e090e) (ReplayFast.packedGroup 1 0x99b0d330266c36ec099b027b0266c2144099b02930266c36bc099b02350266c0a24099b04970266c1254099b04930266c12ec099b))))
def a0 : List (Nat × Nat) := [(10,0x1ac03880fe070830013209103e01e406002f01680a8052026010807c03a00f), (33,0x70232e87101c209904881e40a803001780b4054029013007c03400e), (80,0x3880f1072030010007c03c815005e018), (122,0x1c4078839018008003e01e403c018), (161,0x1ac0d0e1c407f03c41c20ad04c824410007c017808003e01a), (469,0x19783880fd078838418009104001fc0f202f011008003e018), (482,0x4001fa0e1068033c132091), (495,0xd625fa0e203f41e20e4070833c12208003f81e405e018), (581,0x1c083880f1072030010007902a00b803e018), (614,0x1daccbc1c407e83c41c80c004000b803e018), (666,0xcbc1c407e83c41c20c004882000fe079017808403e018), (736,0x17807c03b01800bc05a026010007c03400e), (777,0x1a20cba0e105c026412207902f00f807603701800bc05a029013007c03400e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78301ebc36640cc901dd823f8077611d201dd81508077607ea01dd824880776079601dd824a807760cf601dd837380776076601dd8046807760e8601dd83a280776159e01dd864e807760cca01dd836080776126601dd824780776016a078a807ec34cc01fb08e9007ec0a8401fb00a1007ec0fd401fb0491007ec0f2c01fb02d1007ec36ec01fb02bb007ec36bc01fb0289007ec125401fb0683007ec36cc01fb0db7007ec11ec01fb047f007ec12ec01fb0485007ec122401fb0515007ec1aac01fb01dd007ec0bbc01fb0c65007ec2ddc01fb01cd007ec23ac01fb048f007ec31ec01fb0c3f007ec04ec01fb04f9007ec2c7c01fb099b007ec03f407af02f901ebc061407af018d01ebc063c07af08b901ebc1bac07af0d9901ebc29fc0ead01dd86998077608f601dd823f80776097601dd824280776091201dd847480776054201dd81fa80776092201dd81e5807761b7601dd86d7807760a6201dd824b80776092a01dd8249807760d0601dd824080776143201dd80e980776191601dd821980776097a01dd837580776028601dd84f78077618ba01dd813c80776107601dd822180776082601dd811d8077615d601dd85ba807760a8201dd850e807760ab601dd81458077603de01dd834080776088e01dd819580776050201dd83c6807760afe01dd8095807760e1e01dd80fd80776100601dd82178077602da01dd814b8176a02870d3300a1c1a0c0287048100a1c12440287049300a1c322c028704bd00a1c074c02870a1900a1c11ec0287047f00a1c12ec0287048500a1c12240287051500a1c1aac028702d100a1c1c7c0287049700a1c0cdc028708eb00a1c36f402870da100a1c0c8402870af500a1c314402870af900a1c1a0402870afb00a1c0b0c15e500a18699802861b5e00a186dd80286046a00a1838f80286137200a1824b80286092a00a1824980286092200a18163802860cea00a1824180286090e00a18273802860d9600a184ef8028601420143845e8050e093e0143817f8050e09120143859a8050e14360143813d8050e1432014380e98050e1916014381e28050e153e014382428050e062e014384cb8050e072a014381998050e18fa014381a58050e19ce014381c48050e05720143825d8050e0062014381c18050e06be0143823f8050e002e014381d98050e08f60143807a8050e06ce014384258050e03be014384fe8050e1552014386ad8050e10be014382af8050e053a014385558050e03ba014381438050e089e014381618050e15fe014382ea8050e00fa05c4807ac02341a8900a18699802861b5e00a186dd80286046a00a1838f80286092e00a1824a80286092600a1824880286058e00a1834180286090200a181e58028601ea00a18428802860142014381578050e07ae014381fc8050e18ba014384f88050e028603d981d580f660a2a03d984c780f660d5603d9809d80f66091a03d9859a80f6604f603d9826680f660dae03d9824280f6608f603d984df80f66098203d9814f80f66109603d980ef80f66137603d984fe80f6613ba03d9855480f6610fe03d986ad80f6618aa03d9842f80f661b2a03d9833f80f66155603d9845180f660cfa03d9812880f661b5203d9834080f661a0e02ec81d5c34cc0757028901d5c2784075709b901d5c19d40757048301d5c12240757048501d5c12ec07570ad101d5c2b340757047f01d5c19c407570d4d01d5c0ecc075703ad01d5c11ec075701df01d5c13140757082d01d5c275c075704a901d5c04240757001703204050e1a66014386dd8050e0142014381578050e18ba014381fc8050e01ea014382488050e0796014386d78050e0e3e0143824a8050e058e014383418050e09020143823e8050e028603ab828a80eae0dfa03ab84c780eae0d5603ab809d80eae091a03ab81ef80eae075603d9824280f660cfe03d9800f80f66021e03d9846480f66031a03d982f680f661b2e03d982fc80f6607b2050b814a8142e149a0b6e81d5c14d40755014386998050e0542014381fc8050e0526014381448050e092a014382498050e09220143833a8050e0906014382448050e090a0143825d8050e159a0143823f8050e0062014381d68050e08f6014384168050e03a6014386458050e0dda0143833c8050e0a16014386428050a0a17047f0285c0a840a1704910285c0f2c0a1709e10285c26e40a1704970285c12540a1704930285c121c0a1706e70285c19ec0a17008d0285c0ecc0a1707c10285c1b840a1704cf0285c005c0a1709ad0285c12a40a170c7d053b402861a6600a1807a8028610a200a1824880286079600a186d7802861b7600a1811a80286092e00a1824a80286092600a1834180286090200a1823e802860142050b82458142e0eb6050b83558142e1042050b82468142e166a050b850d8142e04f6050b82478142e0276050b82668142e090a050b82448142e0dfe050b836b8142e08f6050b84df8142e0982050b814f8142e1096050b80ef8142e1376050b84fe8142e13ba050b85548142e10fe050b86ad8142e18aa050b828e8142e0cfe050b85558142e1146050b833e8142e04a2050b83408142e1a0e050b828581b8e1b5206e3800b81b8e1b26063e836bc34cc0daf06ab036bc13340daf0485036bc12240daf0dbb036bc09ec0daf0daf036bc2cd40daf0851036bc08d40daf071f036bc125c0daf0495036bc124c0daf0491036bc2b1c0daf082d036bc074c0daf0c8b036bc10cc0daf03c5036bc31f40daf0ce7036bc19fc0daf067d036bc15940daf06d70371c0d440dc7084b0371c077c0dc709fd0371c23140dc70ccf0371c341c0d0106d7824281b5e091206d7837f81b5e0d5606d7850d81b5e091e06d7813d81b5e10a206d781d981b5e002e06d786d481b5e1b260d9682b2c34cc0acb048502b2c19f40acb049302b2c10cc0acb049102b2c36ec0acb0daf02b2c322c0acb01d302b2c12240acb023502b2c0a240acb02c702b2c21ac0acb033f02b2c333c0acb084b02b2c27f40acb08c502b2c341c0d01) (ReplayFast.packedGroup 4 0x776091201dd824880776054201dd824980776191601dd83768077608fe01dd833c80776086601dd824a80776006201dd81498077611d201dd81e5807760e3e01dd84f080776137201dd829880776092e01dd824180776075a01dd80ee80f5e0d5603d7824780f5e02b603d7805a80f5e0f4203d7823580f5e166203d7814e80f5e096a03d7837a80f5e09f204a8805ac0b44016b08eb005ac061c016b00b506d640eb607ea03ad816880eb6090603ad824380eb6055e03ad81d680f5e0c0203d781eb80f6603c603d9821b80f6618a203d9825080f66025603d985b680f66029203d9826a80f660ee203d9814b80f6615ea042e81ebc0eb407af047f01ebc0a8407af03f501ebc19ec07af06e701ebc0ecc07af008d01ebc24fc07af04cb01ebc2b3c07af0c9d01ebc056c13a101dd824480776092201dd815080776092601dd8645807760dda01dd823f807760cf201dd80e980776052601dd81fa80776079601dd811a80776092e01dd824180776090e01dd80ee80f5e03c603d7859880f5e18a203d7857680f5e096a03d7825080f5e025603d7804e80f5e15ea03d7857c80f5e120603d7845a80f5e15f603d782c580f5e095203d782b180f5e058603d7830e80f5e050203d7840180f5e052e03d780b68176a013b0805004ec1254013b0031004ec23a4013b03f5004ec1244013b03cb004ec2d4c013b009d01ebc052c07af))
def a1 : List (Nat × Nat) := [(78,0x702357871010007d03c815009e02f013008003e01d), (80,0x7101e20e406002000f8018), (90,0x3b587102760fe03e81e404c01f), (122,0x1c404001fc0bc04f01780b405201f), (126,0x1c4078839018008003c80bc03c018), (161,0x5d10e203f81e20e1060026412208003e81e405e01e), (238,0x3581974c681c407f03c41c80e104c824410007d03c80bc03e01d), (469,0x35807101e20e106002440e805501c00b803e018), (690,0x65f0e203c41c80cc060027013208002780f805c028)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85100aec08d402bb028900aec278402bb09b900aec125c02bb04bb00aec2b4402bb047f00aec353402bb067100aec11ec02bb03b300aec212c02bb01df00aec27f402bb08c500aec356c02bb0a9d00aec065402bb041100aec0a1c02bb014b00aec135402bb055b00aec169402bb0b0300aec08ec02bb028b00aec317402bb05c500aec1c2c091d012f8699804be1b5e012f86dd804be03a6012f807e804be0076012f8050804be07ea012f8248804be0796012f811a804be0512012f833a804be0906012f8244804be0756012f8242804be0916012f825d804be15a2012f8355804be0ce2012f814f804be1096012f84fe804be1892012f8462804be0952012f8378804be153a012f80ba8200a01fb0d33007ec00ec01fb00a1007ec0fd401fb0dbb007ec36bc01fb0289007ec125c01fb0493007ec1a0c01fb0db3007ec36dc01fb0db9007ec11ec01fb09bf007ec12ec01fb04c1007ec121401fb084b007ec077c01fb09fd007ec34f401fb0489007ec356c01fb02ef007ec145401fb08a3007ec275c01fb06ab007ec2a7401fb032b007ec05d401fb012f0401400ee1a66003b8050800ee07ea003b8248800ee0796003b86d7800ee1b76003b811a800ee092e003b824a800ee058e003b8341800ee0902003b823e800ee11d2003b807e800ee03ba003b8242800ee0912003b801d80576105a015d813880576182e015d84f78057618ba015d813c805761076015d817d80576055e015d83dd8057605e2015d81768057616de015d84da805760872015d8626805760482015d850480576097e015d82b6805760e2a015d817c8057600ce015d8159805760472015d81478057603fe015d8097805760f2a015d8340805760afe015d84e28057602ba0303842c80c0e05960303835080c0e0fbe0303801280c0e019e06368178c34cc05e300fd0178c00ec05e30dbb0178c36bc05e300a10178c077405e304850178c122405e302710178c305c05e302fb0178c007c05e30c5d0178c0abc05e307bb0178c09e405e309ef0178c20b405e306ff0178c145405e302930178c23a405e303f50178c08d405e304950178c1a0c05e304810178c00c405e303030178c0bc407af03ad01ebc12fc07af01e301ebc2ba407af0c8f01ebc157c07af0b5301ebc0be407af02c301ebc05ac100503ad815080eb6092a03ad824880eb61b6a0c988181c34cc06070dbb0181c36bc060700a10181c03f4060701dd0181c1214060704890181c00ec060702710181c3174060702af0181c09e4060709ef0181c20b4060708e90181c0fd4060704910181c0f2c060702350181c1254060706830181c12040607029b0181c0794060709ff0181c146c06070a370181c1574060702f90181c0b0c060700670181c0afc060708030181c1d0c060701750181c1fec0d4102718699809c6105a0271828a809c60d560271837f809c6052602718168809c6092e0271824a809c6092202718341809c6090202718181809c611d6027186de809c6052a02718574809c6097e027184b1809c6097a0271803f809c605da0271821c809c613b202718627809c605f20271827c80bea00ff0495003fc0f5c00ff018703c5400ee1a66003b80ee800ee090a003b8244800ee01fa003b8474800ee0142003b81fa800ee0922003b81e5800ee1b76003b86d7800ee1372003b8298800ee092e003b824a800ee0926003b80e9800ee1916003b8507800ee0866003b803f800ee182e003b84f7800ee18ba003b813c800ee1076003b833f800ee0882003b8221800ee055e003b8209800ee0476003b8575800ee0a82003b83dd800ee003e003b85ba800ee0ab6003b8145800ee03de003b815b800ee088e003b8340800ee0502003b82bf800ee059e003b8138800ee03f6003b832e800ee13ca003b8217800ee02d6003b80b6800ee02ea003b8578800ee052e003b8398800ee0b8a003b831f800ee057e003b801d80eb6012a03ad82ed80c1a00ff0d33003fc36ec00ff0a0f003fc124400ff0493003fc36bc00ff0c8b003fc077400ff0485003fc122400ff0515003fc1aac00ff06ff003fc03f400ff08e9003fc0a8400ff00a1003fc0b4400ff0683003fc120400ff08eb003fc123c00ff03ad003fc2b1c00ff0307003fc1bac00ff0da3003fc01fc07b3018d01ecc0104150103ad824280eb6091203ad828a80eb60d5603ad824780eb6092203ad824980eb6191603ad81eb80eb6031a03ad81d680f660ed603d980f180f6618a2068081ebc124407af013b01ebc125407af015b01ebc23a407af03cb01ebc278407af0a8101ebc1cf407af070b01ebc1f1407af093f01ebc0fa407af03e5057340eb60a2a03ad835580eb6091e03ad816880eb611d603ad837f80eb611d203ad824a80eb6030e03ad80c680eb60f1603ad86d1819ba03bb0d3300eec03f403bb02a100eec124403bb03cb00eec028403bb0dbb00eec36bc03bb028900eec26e403bb053100eec125c03bb049500eec124c03bb067500eec12ec03bb0acd00eec11fc03bb003100eec11ec03bb082d00eec074c03bb0c8b00eec10cc03bb067900eec1bb403bb01dd01d6c01fc075b0c1701d6c27bc075b0c5d01d6c09e4075b083b01d6c1104075b044301d6c104c075b023b01d6c2bac075b054101d6c2dd4075b055b01d6c07bc075b02b701d6c111c075b028101d6c15fc075b02cf01d6c09c4075b01fb01d6c1974075b09e501d6c10bc075b016d01d6c2bc4075b029701d6c0afc0bb5007f828a801fe0d56007f837f801fe11d2007f8168801fe1372007f824a801fe0922007f8475801fe091e007f805a801fe1b46007f80ad801fe0276007f86cd801fe08d6007f80c6801fe00fe073c80eec074c03bb049500eec00c403bb08e900eec26e403bb049700eec124c03bb049100eec120c03bb01dd01d6c305c075b09ef01d6c3174075b027901d6c20ec075b04b501d6c08ec075b0aeb01d6c321c075b054101d6c007c075b028b01d6c07bc075b02b901d6c0adc075b057f01d6c1714075b02cf01d6c05ac0cb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x12f81fa804be0922012f81e5804be046a012f84dc804be0a62012f824b804be092a012f8018804be025e015d80ae805b6090a016d80ee805b605e2016d84f7805b618ba016d813c805b61076016d8221805b60826016d811d805b615d6016d85ba805b6143a016d8349805b60ab6016d8145805b603de016d8340805b60cfa016d8223805b60502016d83c6805b60afe016d8095805b60e1e016d8167805b603f6016d8401805b60ffe016d8217805b602da02f9804a80be6052e05da8178c34cc05e308510178c124405e303cb0178c0fd405e304950178c00c405e3015d0178c077405e305150178c1aac05e30daf0178c36ec05e301d30178c0a4c05e302d10178c125c05e304930178c23ac05e3048f0178c00f405e302970178c0ecc05e302710178c077c05e30a150178c277405e30c490178c0d6405e304f901ab409c61a66027180e9809c6046a027181a8809c603c602718598809c615ea02718576809c60c3a0271857c8162a007b0495001ec1454007b06ab001ec123c007b015b001ec0b44007b08eb001ec2144007b03f5001ec1244007b03cb001ec2784007b09b9001ec24fc007b070b001ec2a04007b018f001ec1324007b003d030f407761a6601dd86dd80776141e01dd824880776092601dd86d780776191601dd814480776058e01dd843580776067e01dd84eb8077613ba01dd82b280d1a02bb0d3300aec145402bb06ab00aec124c02bb043300aec36bc02bb0dbb00aec074c02bb) (ReplayFast.packedGroup 1 0x4be0926012f8219804be1b5e012f86dd804be03a6012f807e804be10a2012f801d804be0142))))
def a2 : List (Nat × Nat) := [(29,0xe203c41c80c004001e405e018), (30,0x6b10e203f810007d03c809003e01d), (63,0xd621c404001fc0fa07901780b403e01d), (126,0xe203c41c80c004001e403c018), (151,0x1c4078839018009904001e403a018), (312,0x1e20e106002ec16e0ae052027813209101700b0052021), (470,0x1d58e061c407202000fa07901780b405200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27b06df404be0ef2012f80d6804be083a04f28093c34cc024f00070093c19d4024f04830093c36ec024f0daf0093c2ddc024f04b50093c0734024f0c650093c1224024f04850093c12ec024f047f0093c00ec024f03a70093c23a4024f09b90093c125c024f04950093c1244024f04870093c139c024f06cb0093c19e4024f0bdb0093c22e4024f00670093c12a4024f00170093c0574024f02c50093c049c025f048d0097c1da4025f013b0097c04fc025f012f00a4c04240293099900a4c0524032b018d00cac179c032b00a9043c404fe18ea07408093c34cc024f00170093c36ec024f0daf0093c0734024f0c650093c20fc024f003b0093c0e9c024f04910093c0f24024f071f0093c19d4024f04830093c121c024f0d590093c1284024f00fb0093c03b4024f0127009fc0abc027f03f9009fc0424027f00c5009fc2c6c027f0633009fc18d4027f05cd009fc1f0c027f012d060a4049e1a660127801d8049e01f6012786dd8049e04f60127800b8049e092a012780338049e074e012784748049e1b5e0127811a8049e13720127824b8049e09220127833a8049e0906012782438049e024e013f8247804fe027a013f83c0804fe0292013f80c6804fe029e013f843c804fe1b16013f8054804fe119a013f815b8179a027b0495009ec019c027b0497009ec1244027b03c7009ec0fcc027b02c9009ec2504027b09f1009ec16ac027b0d91009ec2794027b069d009ec094c027b08c9009ec1584027b018106c54049e1a660127801d8049e01f6012786dd8049e04f6012781628049e002e0127824a8049e00ce012781d38049e11d2012782488049e0792012786d78049e046a012784f08049e1372012782988049e092e012782498049e0cea012782418049e090e012782738049e13020127855d8049e0736012780ca8049e024e013d80a7804f602a2013d826a804f61b16013d81dc804f6076e013d82b0804f6095e013d83da804f604a6013d82df804f600b604b28093c1aac024f05ed0093c1744024f013f0093c04f4024f012700d4c19940353071700d4c1b040353003700d4c03540353012d00d4c18ec08d50195821880656078e019581648065607ee019582d580656095e019584f28065613ee019582528065604a60195822a8065603ea019584c280656025a01958145806560502019582ea8065600f205f080aec236402bb03a700aec23a402bb023500aec26e402bb049700aec125402bb049100aec139c02bb06cb00aec2a9c02bb09e500aec0b0402bb00a100aec123402bb076900aec04bc02bb099900aec042402bb014900aec063402bb05e700aec02a410f1012f8355804be0922012f834e804be1192012f80c3804be031a012f84e5804be0d22012f8332804be0f02012f8011804be1906012f81fb81b02014302350050c09ec174d000786998001e0cea000782418001e1b76000786d78001e16ee0007825a8001e039a000786328001e0912000782428001e09760007823f8001e0076000781d38001e11d2000781508001e0e3e000784dc8001e092e0007824a8001e0922000781518001e03ca000780f18001e1a760007833c8001e0cf6000783738001e1a6e000783578001e0faa000780448001e002e00078003802860ede00a18254802860e0600a1863e8219a00770d33001dc36bc00770dbb001dc08d40077071f001dc14c400770497001dc125400770493001dc1244007700a1001dc0b440077003b0097c0bfc025f05490097c074c025f012f00aec0d9c02bb084b00aec077c02bb09fd00aec231402bb019500aec104402bb056300aec156c02bb05a500aec101402bb023b00aec07b402bb060100aec15cc02bb01f90217404be1a66012f86d7804be0e3e012f801d804be093a012f8355804be0a2a012f8244804be090a012f825d804be092a012f817f804be1432012f8199804be1b76012f8507804be062e012f8018804be10a2012f8248804be0926012f8645804be0696012f80e9804be0a92012f8050804be046a012f833a804be0906012f8243804be025e015d860b8057613de015d862e8057604f2015d841d805760712015d8157805760826015d811d8057615d6015d800f80576100a015d850e805760d26015d82ad805760516015d80f7805760706015d815b805760502015d82e2805760afe015d865b8057602d6015d8167805760abe015d816181612025f0d330097c1c7c025f0a0f0097c0c5c025f04910097c124c025f0c8b0097c0d2c025f0a190097c0ccc025f01d30097c19d4025f04830097c121c025f049d0097c2604025f02d10097c125c025f04950097c139c025f0ac50097c0e54025f00fd0097c0d7c025f01e30097c2cc4025f0af50097c0e24025f0af90097c04d4025f010f0097c240c025f0afb0097c13a4025f03830097c0b0c025f018f0097c042c0d1900fd80468258200770d33001dc028400770dbb001dc36bc00770497001dc124c00770683001dc12040077047d001dc00ec01fb00fd0097c04bc02bb02f300aec20b402bb01df00aec26ec02bb0a1500aec277402bb047b00aec21fc02bb02fb00aec11fc02bb04bb00aec121402bb048900aec0574035302ed00d4c2dbc03530c8d0679405760926015d84fe805761096015d824b8057603be015d86ad805760366015d845180576050e015d84ee80576142a015d84dd8057605a2015d811a805760e3e015d801e8057618ba015d813c805760882015d822180576055e015d828e805760abe015d815f805760586015d80ae806a6052a01a98278806a602da01a98234806a60aa601a9855e82c7202db01a9058c405760922015d81e580576092a015d84db805760f06015d80a580576138607068097c34cc025f00fd0097c2144025f003b0097c36bc025f0dbb0097c08d4025f02890097c124c025f01d30097c283c025f04330097c04bc02bb0acd00aec28fc02bb048500aec212c02bb01df00aec27f402bb09dd00aec312402bb08c500aec122402bb031300aec333c02bb031100aec341c0d01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b90093c125c024f04950093c1244024f06750093c120c024f04890093c1214024f04bb0093c11fc024f047b0093c20ac024f0c650093c2ddc024f01cd0093c12d4024f00070093c049c02bb005500aec0574032b067b00cac1b9c032b008d00cac1abc032b0d3700cac0224032b07d500cac1dbc032b028500cac0a040ac5015d802a805760536015d80e6805760912015d81e480576051a015d811a805760906015d82438057609ce015d836580576117e015d8631805760502015d82508057601f6015d809580576025e015d82548057601da015d80a480576091a015d83b4805760276015d809a805760af2015d80c680576029a015d80ab805760e82015d8238805760bde015d806881b020293) (ReplayFast.packedGroup 2 0x31601f600c581d38031607f200c5808480316133200c58062818d2004700fb0011c12440047013b0011c294400470a4f0011c061c004709cb0011c1a84004700230067c033c0c5d015d80f28057603c6066e8093c34cc024f003b0093c0e9c024f08e90093c0a84024f0daf0093c36ec024f02350093c1c7c024f))))
def a3 : List (Nat × Nat) := [(3,0x1ac03880f1072030016209f04001f005e01d), (17,0x6b10e202000fe079037015009e04901f00a803a019), (29,0x3880f10720300100018), (80,0x7e83c41dc0e407082b0152091), (98,0x8003f81e40aa04d02480dc03a019), (126,0x740376871010007f03e80bc05a029), (147,0x1ac03880f1072030010007c03c80bc03c01d), (151,0x3c41a00cd06402ec1600ad0540280130091), (158,0x1abc38810007e83c41c80d005802a410007f03c81d40a804f02680bc05a00c), (159,0x10007f03b01b80d604f02680f807602d), (164,0x7e83c41c80e106802ec1600ad), (174,0xbf40f10588244058028), (182,0xe106a834019c0cd0620244114085)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71b004dc026c0353091d00d4c061403530a7700d4c1d040d81019580468065611d20195824b80656092a0195860b8065604f20195825a8065614120195835780656095201958045828ca027b0d33009ec125c027b0495009ec36bc027b0dbb009ec029c027b0489009ec1214027b06ef009ec31fc027b048d009ec1aac027b04bb009ec11fc027b0c4d009ec19ec027b01d1009ec10e4027b003b009ec1244027b0023009ec0084027b08e9009ec0f24027b0675009ec120c027b0487009ec0794027b0c4f009ec2764027b04b5009ec12a4027b001f009ec049c027b0397009ec04ec027b010f009ec04d4027b013f009ec2324027b017d009ec0614027b05c5009ec246c027b00a9009ec00e4027b06c1009ec1a44027b03f7042d4049e092e0127824a8049e18fe012786268049e03a20127821c8049e046a012784f78049e18ba0127813c8049e1076012782ae8049e0abe012781578049e04820127820b8049e057e012782a88049e08b2012784028049e0d260127838a8049e0afe012781598049e051e012781658049e0af2012780a581712014f003b0053c1244014f00230053c0084014f08e90053c0f24014f0dbb0053c36bc014f04970053c1254014f02c70053c0e9c014f004b0053c00c4014f00a70093c1454024f098f0093c1aac024f013b0093c24e4024f0acb0093c1234024f0bcd0093c0424024f00670093c31ac024f07cb0093c262c024f095b0093c0fe40e150109869980426046a01098341804260902010980ae804260292010986c680d62014f0d330053c1254014f00230053c00c4014f003b0053c012c014f03a70053c23a4014f0dbb0053c36bc014f04930053c1244014f06750053c120c014f04870053c139c014f06cb0053c1224014f04850053c12ec014f047f0053c029c021300670084c0424024f048d0093c219c024f06ab0093c327c024f071d0093c0234024f06790093c049c027b0769009ec305c027b0279009ec12d4027b0bd5009ec21940941012780258049e074e012782488049e00420127809d8049e18d6012783488049e0cca012781fc8256a02130d330084c1224021304850084c12ec0213047f0084c1244021300210084c23a4021304970084c1254021306750084c120c02130a1b0084c033c021306790084c2b2c0213008d0084c123c02130abb038e4033e04f600cf80f28033e1b1200cf862a8033e096a00cf84a8812a2014f04890053c012c014f04910053c0084014f08e90053c08d4014f04970053c1254014f04830053c121c014f04e70053c1b2c014f0bdb0053c19ec014f0acb0053c2bf4014f01e30053c1284014f01490053c3184014f07690053c12a4014f0c170053c25440969002386998008e11d20023801d8008e1b5e002386dd8008e046a002381448008e092e0023824a8008e0926002382488008e058e002383418008e0902002380118029e141600a7823d8029e08fe00a7825d8029e090a00a782448029e0a2a00a7837f8029e131e00a783558029e027600a786de8029e091a00a7862a8029e029200a7859a8029e04f600a781888029e097e00a781828029e00ce00a786d08029e16ee00a781838029e062600a785ea8029e026a00a7809f8029e061e00a780aa8029e1b2200a7842c8029e14a208608011c34cc004708e90011c00ec00470daf0011c36ec004702350011c0aec004704970011c1254004704910011c0b1c004701270011c1454004706ff0011c263c00470a750011c1aac0047013b0011c12340047027b0011c008c014f00550053c366c014f0da10053c0a8c014f01490053c0c84014f0b770053c0d64014f00cf0053c01bc014f00a70084c36740213018d023a4033e026a00cf84748033e092200cf80aa8033e149e00cf80c28033e030e00cf86d58033e139606a08011c34cc00470dbb0011c09ec004706ff0011c1454004708e90011c00ec00470daf0011c1c7c004704970011c1254004704910011c033c004700670011c008c0213031f0084c19e402130b770084c07340213047f0084c0d1c02130c7d0084c12ec021301350084c0d14021301550084c005c02130a4f0084c364c0213018d06cb4008e1a660023824a8008e00ce002386dd8008e04f60023801d8008e1b5e0023811a8008e092e002382498008e0922002380f28008e197a002385ea8008e18aa002381628008e0046010980aa8042606520109806280caa00470d330011c23a4004704950011c019c004701090011c36bc00470dbb0011c08d4004701e50011c09ec00470cbd0011c0b14004704970011c3154004704930011c2f54004705150011c1aac0047003b0011c1c7c004704910011c19d4004704830011c121c00470a4f0011c008c027b0187009ec0634027b037d009ec272c027b0017009ec1f2c027b013d056140556039a015582488055602760155847480556092a015581578055613320155858d80556031a015580a880556050e015583e1805560e82015582df8055600b607128084c34cc02130daf0084c36ec021302350084c07940213027b0084c32f4021302c50084c125c02130c550084c124c02130bd50084c3624021304910084c04ec0213003b0084c1c7c021309b90084c1254021306750084c120c0213066b0084c0dfc021300170084c03ec021300c50084c042402ab018d00aac053c02ab015500cac33c4032b05e900cac362c032b068500cac0b3c032b09eb02a34042602760109828a804260d560109837f8042615860109866580426078e010986c8804260baa010980c081d02019f0d330067c36ec019f027b0067c1454019f06ab0067c1bfc019f08e90067c00ec019f0daf0067c08d4019f071f0067c125c019f04950067c1244019f06830067c1204019f0a370067c2f6c019f082b0067c11fc019f0b770067c0734019f04bb0067c31f4019f04850067c19f4019f067f0067c04d4019f015d0067c0524019f066f0067c3564019f06810067c03ec019f00c50067c293c019f00230067c0634019f006f0067c36441585) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2380118026e014e009b804d804f60a2a013d837f804f6131e013d8355804f60276013d8246804f6166a013d813d804f61052013d86de804f60292013d862a804f6097e013d8188804f61b42013d8183804f61b12013d8050804f617aa013d8189804f6058a013d8187804f6021e013d809f804f610b2013d86c88218201370d33004dc029c0137003b004dc124401370023004dc0084013708e9004dc0a84013703c9004dc36ec01370daf004dc278401370497004dc125401370675004dc120c01370487004dc122401370485004dc12ec013706ef004dc11fc01370c4d004dc31fc0137067b004dc1b9c0137048d004dc04f401370679004dc1bb40137008d004dc065401370397004dc04ec0137) (ReplayFast.packedGroup 2 0x4dc34cc01370675004dc120c013703a7004dc012c01370951004dc26cc013704a9004dc012401370047004dc315401370719004dc219c19a5002386998008e1b5e002386dd8008e046a0023824b8008e092a002382498008e0922002381638008e0d06002382408008e11d2))))
def a4 : List (Nat × Nat) := [(17,0xe203c41c80c004001f00f202f), (77,0xd600f107083001760b003e013c07c03b01680a403e01d00c805801c004), (103,0x1ac0d0e0fd07883901c20bb054824407c03b00f8074032016), (132,0x4001fa0f107203841800bb0488138058028), (147,0xe046af0e203fc1e20e4070833016009d04882000f204f01f007c02c00e), (170,0x6b10e2038413e09104001fc0f206e02a80bc054019), (202,0x6b034387101fe0f1072038413a09101780b4052026)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23003ac23a400eb02a1003ac000c00eb03f5003ac0b4400eb0491003ac00ec00eb03c9003ac0a3400eb0dbb003ac36bc00eb071f003ac278400eb09b9003ac125400eb0675003ac120c00eb0487003ac122400eb04b5003ac121400eb0c17003ac2ddc00eb04bb003ac1bbc00eb047f003ac074400eb0c4d003ac2c3c00eb047b003ac1b9c00eb067b003ac19e400eb06ed003ac268400eb03b3003ac023400eb078d003ac14f400eb0c9d003ac1b0400eb08eb003ac2c1400eb009f003ac134400eb002903b74008e1a66002384748008e0006002381688008e0076002381468008e1b5e002386dd8008e046a002384f08008e092e0023824a8008e09220023833a8008e0906002381d38008e00460075814d801d600aa0075803a807760a2a01dd837f8077613aa01dd83558077602c201dd847580776091e01dd814a8077612c601dd86cd80776054601dd80e98077616ee01dd81ac807760cfe01dd845f8077618c601dd814080776025e01dd825080776198a01dd848080776126201dd80ba8187a03a70d3300e9c2ba4064100758699801d60076007581d3801d6052200758001801d607ea00758168801d6051a007586dd801d61b5e0075824a801d609220075833a801d6090600758243801d609120075825a801d6090a0075860b801d616ee0075825d801d608fe0075823d801d610560075856f801d612560075840b801d60e6600758475801d60d5606648011c00ec004703a70011c23a4004700030011c0fd4004702d10011c1244004703c90011c36ec00470daf0011c1c7c004709e10011c26e4004704950011c008c00eb0515003ac1bfc00eb09d5003ac1aac00eb00c5003ac019c00eb0743003ac1f2c00eb0161003ac23ac00eb048f003ac2bdc00eb0ac3003ac369400eb0075026a405861a660161860b8058618ca032c80a3c34cc028f000300a3c36ec028f0daf00a3c0a8c028f01e500a3c3524028f031f00a3c3194069d00c58699803160d0600c5824080316146e00c585ed80316105600c5823f8031616ee00c5825d803160cfe04848011c34cc0047003b0011c0e9c004702910011c000c004702d10011c0a3400470dbb0011c36bc004704950011c1244004706750011c120c004704870011c1224004704b50011c121400470c170011c2ddc004704bb0011c11fc0047047b0011c2f6c0047082b0011c2b7c004700670011c205c004708eb0011c1aac19bd000386998000e09220003801d8000e0792000386d78000e1b760003811a8000e092e0003824a8000e0926000381638000e0d06000382408000e08fa000380118000e01360003828a8000e0dfa000384c78000e1446000383558000e091a0003859a8000e04f6000380628000e0616000384148000e0a1e000384258000e03be000384fe8000e13ba0003869e8000e15520003828e8000e1ab60003852b8000e06260003840f8000e15560003815f8000e050e000380878000e0042000384c88000e061e0003807d8000e00060147854d8051e028e016180a580586031a01618239805860f2605c48062c34cc018b0daf0062c36ec018b003b0062c008c018b009b0062c1454018b06ab0062c1234018b02c70062c288c018b098f0062c125c018b04950062c1244018b013d0062c031402c3002100b0c058403a70d4d00e9c06a403a701ad00e9c12ec03a70c5500e9c254403a7067d024240586092a01618018805860096016182488058600420161813d8058602760161837f805860a2a016181d9805861b52016184cc805861b3a016183858058602c204e280d6c34cc035b027b00d6c3534035b01a900d6c12ec035b048500d6c19fc035b0bd700d6c3624067d00c58699803161b5e00c586dd80316007600c5801180316058e00c5804d80316144600c5828a803160d5600c5824680316027a00c581d38031604f600c584c7803160dfe00c5824880316079200c584f080316137200c5824b80316092a00c586dc80316097600c5824280316029200c5833f80316018a01ad81d9806b6035a01d3862a8074e0cfa01d3800b8074e1b2601d384a08074e09aa0d9c80d6c34cc035b0daf00d6c36ec035b003b00d6c008c035b02c700d6c026c035b0a2300d6c1454035b06ab00d6c1234035b013d00d6c0314035b03b300d6c36e4035b04bb00d6c1214035b027b00d6c0524035b067f00d6c0e9c035b049100d6c263c035b013b00d6c1bfc035b03c900d6c2784035b09b900d6c125c035b049500d6c124c035b02a300d6c077c035b07c100d6c0c8c035b0a8900d6c0734035b0c7d00d6c19f4035b001700d6c04fc035b0d9300d6c13541b3900c58699803161b5e00c58011803161b7200c5825d80316090a00c586dd80316007600c5804d803160a2a00c5835580316091a00c5813d80316029200c5833f80316058e00c5851180316027a00c5824b80316014e00c5815d8031614ea00c584c7803160dfe00c5838f80316092200c5834180316035200c5852b8031618aa00c58415803160cfa00c585ec80316039a00c5800b80316067e00c586c980316014200c586ac803161b2e00c581628031606c600c580c680316018a0a4e80d4c34cc0353028900d4c0b1c035301e50435405261a66014985eb8052616ee0322809ec34cc027b0497009ec029c027b028d009ec1254027b0491009ec1a0c027b09bf009ec0d44027b01df009ec2774027b0d3d009ec3154027b0359009ec20ac027b09a1009ec254406ad00a7811a8029e03c60148804dc34cc01370235004dc1c7c01370289004dc14c401370497004dc125401370493004dc124401370675004dc120c01370489004dc1214013704bb004dc2b4401370d4d004dc36e401370671004dc214401370021004dc212c013701df004dc27f4013709dd004dc356c013704b5004dc0a1c013708a3004dc09f40137009b0053c1bbc014f04390053c0744014f0c7f0053c2cb4014f01a70053c1054014f04010053c280c014f06530053c1104014f01fd0053c1804014f05730053c079c085d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x44100f3c090403cf051b00f3c10e403cf01d100f3c079403cf043100f3c280c03cf056d00f3c0b0c03cf055d00f3c0a1403cf02b300f3c207403cf02bf00f3c0a5c03cf07df00f3c053c0ba90041824a8010600ce0041828a801060d560041837f8010611d2004181fa8010605a2004182488010611d6004182478010602b6004186d3801060e7e00418540801060a7e0041802081e5203bb0d3300eec1a0c03bb048100eec28dc03bb082900eec074403bb0c4d00eec0d6403bb0c4f03374027e1a66009f81448027e0d06009f82408027e08fa009f85058027e02c2009f823d8027e097a009f84758027e08fe009f814a8027e0976009f82428027e0cfe009f85bb8027e189e0762803ac34cc00eb) (ReplayFast.packedGroup 2 0x4fc34cc013f0075004fc1454013f06ab004fc008c013f0003004fc0b44013f0491004fc00ec013f03c9004fc36bc013f0dbb004fc08d4013f09b9004fc14c4013f0497004fc1254013f0493004fc027c03cf002100f3c077403cf006700f3c010403cf0c1700f3c27bc03cf0c5d00f3c09e403cf031300f3c0d1c03cf))))
def a5 : List (Nat × Nat) := [(1,0x7101e20e406002000f8079), (17,0x1c4078839018008003c813805e01d), (32,0x1ac43880fe04001f40f203801780b403e016), (58,0x6b00e203c41c80c004001e409c02f), (77,0xd601c407883901c20c004881f005c019), (79,0x1c4078839018008003c813805e028), (83,0x3f41e20e407082ec15a091), (98,0x1c4078838418009102700b005001e), (158,0xe203f41e20e4070830012203e01700b003a019), (163,0x35887101e20e406002c410007901780b405001e), (164,0x1c408003c41c20cf060024405c01e), (176,0xe203fc1e20e4070830009c01e), (212,0xf1058824405c028), (214,0x3880fd07883901c20c0048813805c028), (233,0x70830013c09804880b004201e), (238,0x1c4078838418009102700b005001c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c90064c0a3401930daf0064c36ec019302350064c0a24019309e10064c26e4019304970064c1254019306750064c120c01930a0b0064c20ac019303a70064c3194019301cd0064c04940193067b0064c032401db01e30076c318c01db048f0076c04bc01db04f90254403261a6600c9824480326090a00c9825d8032608fe00c9824a80326137200c984f080326092200c981e48032607ea00c984748032600aa00c98092803260cf600c980e680326053600c9814680326046a00c9824b803260cea00c9824180326090e00c981ce80326130200c9853e80326019200ed845f803b618c600ed8140803b6025e00ed8250803b6095200ed807d803b6126200ed8095803b601da012780a68049e02ea012780ab8049e08e20127864b8049e0bde0127806881a8a024b03b30092c0234024b04cf0357403261a6600c9838f803260cea00c9824180326090e00c9827380326054600c980f1803261a6e00c9833d80326188a00c9838680326024a06d0803ac34cc00eb0023003ac23a400eb0003003ac124400eb003b003ac0f2400eb028d003ac36bc00eb0dbb003ac08d400eb0531003ac125c00eb0495003ac124c00eb00750064c0324024f012700a3c0084028f001f00a3c051c029f09ef00a7c3174029f027900a7c20ec029f044100a7c0abc029f07bb00a7c02a4029f030700a7c10e4029f01d100a7c3134029f024100a7c105c029f0a0300a7c1a4c029f071500a7c069c029f01ff00a7c1824029f057f00a7c07ac103900a9841d802a613de00a98168802a6137200a9824b802a6092a00a9846c802a603ca00a9828d802a60aba00a984ff802a6058600a982a8802a608b200a9815f802a60afe00a98165802a60ffe00a98296802a60152014f80a581712028f0d3300a3c0a4c028f051500a3c1aac028f02d100a3c125c028f049500a3c1244028f068300a3c1204028f004100a3c23ac028f048f00a3c28dc028f015d00a3c2ba4028f0adf00a3c13e4028f066f00a3c10e4028f09d901ab4049e1a66012780648049e0a2a012783558049e00ea012780118049e11d2012780018049e07ea012782488049e0076012781e48049e1b5e012786dd8049e046a012781448049e1372012782988049e092e0127824a8049e0926012783418049e09020127823e8049e14160127851b8049e097a012780338049e028e012782188049e020e012782478049e13de0127862e8049e04f2012786328049e0882012785ea8049e0a36012782ae8049e0ec6012785038049e0652012781618049e057e0127821c8049e03a20127820b8049e0b2a012783498049e01f6012781428049e103a012782e88049e052e012780a781752020f09b90083c1254020f04910083c056c020f074f0083c2c7c020f0a5903e5403261a6600c9803a80326004600c9847480326000600c981fa80326092200c9801d80326079200c98146803261b5e00c986dd80326046a00c9814480326092e00c9824a80326092600c9833a80326090600c9824380326091200c9824280326097600c983778032608fe00c9850080326087200c980e880326189a00c9823d803260cf200c984d080326154200c985058032603ca00c984ec80326003e00c98254803260de200c9827c803260192010783558041e091e010784f78041e18ba0107813c8041e04820107820b8041e190e010782ae8041e0ada0107838a8041e05720107815f8041e0566010781478041e0ba2010780a5817120193001f0064c23a4019309b90064c125c019304950064c049c019300c90083c052c020f01750083c2704020f06f70083c02a4020f0a6102e24032611d200c981fa80326092200c981e480326092a00c98249803260e5a00c980818032602e200c980b98032618f200c98348803260cca00c982f680326075200c98083803260c5a00c9804a803260192016185bf8237202a7016700a9c05ac02a707c700a9c29840e61010384dc8040e092a0103837b8040e0c8a0664803ac34cc00eb0023003ac23a400eb0003003ac0fd400eb0491003ac00ec00eb03c9003ac36bc00eb0dbb003ac08d400eb09b9003ac125400eb0493003ac01d4020705150081c2754020706ab0081c027c0207048f0081c27bc020702790081c31940207031f0081c079402070bd50081c146c020709ff0081c1574020703290081c0b0c0207032b0081c0afc020700fb0081c200c0207017502e84027e02b6009f83a78027e163e009f808181f2a00eb0d33003ac00ec00eb03a7003ac0a4400eb0023003ac23a400eb0003003ac0fd400eb0491003ac0f2400eb028d003ac36bc00eb09e1003ac26e400eb0495003ac122400eb0485003ac12ec00eb047f003ac11ec00eb0679003ac2f6c00eb0067003ac1d0c00eb0075004fc20ac013f0adf004fc2cf4013f0049004fc011c013f04c7004fc36c4013f0719069c401d61a660075846c801d60076007581d3801d60006007581fa801d60922007581e4801d61b76007586d7801d60e3e007584f0801d613720075824a801d609260075833a801d6090600758243801d618ca007580e6801d6117200758254801d60de20075827c801d6100600758247801d602ea00758269801d60d560075814b801d6077200758348801d61aa2007581608305200470d330011c000c0047003b0011c36ec00470daf0011c1c7c004709b90011c125c004704950011c124400470023003ac01d4013f0515004fc1bfc013f009f00a9c058402a7002100a9c054c03cf0c1700f3c317403cf031300f3c110403cf0c4d00f3c074403cf0a0300f3c0d6403cf028500f3c019c03cf0db5049e4054e09220153802a8054e0a2a015383558054e0dfe015384748054e05a2015384758054e160a015380a98368a02c30d3300b0c027c02c3007500b0c145402c306ab00b0c008c02c3000300b0c0b4402c3003b00b0c0a3402c30dbb00b0c36bc02c3028900b0c282c02c3016100f3c11ec03cf08eb00f3c123c03cf047f00f3c368403cf04bb00f3c074c03cf048500f3c2ddc0cfd) (ReplayFast.packedGroup 3 0x3c90064c36ec01930daf0064c2784019309b90064c1254019306750064c120c019304870064c1224019304850064c12ec0193047f0064c032401db00210076c1e3401db00ed0093c1bbc024f0c4d0093c1b9c024f067b0093c0234024f01950093c2b3c024f0c9d0093c0494024f09430093c1b04024f00290475403b6092200ed8010803b6091200ed802a803b611d200ed81e4803b613c200ed84dc803b6092a00ed8241803b6074e00ed8025803b612a200ed8092803b6167a00ed8254803b60cf600ed8032803b60f4a0bd28064c34cc019304890064c1214019304bb0064c11fc0193047b0064c1244019300750064c01540193029b0064c008c019308e90064c000c019303f50064c00ec0193))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed8001803b607ea00ed801d803b6079200ed8146803b61b7600ed86d7803b613c200ed84dc803b6092a00ed81d3803b6013e00ed8092803b6091e00ed862e803b618ca00ed8157803b603a600ed840b803b60e6606a08064c34cc019304910064c01d4019300550064c008c019308e90064c0a84019300030064c0fd4019302d10064c00ec0193) (ReplayFast.packedGroup 0 0xed8064803b60a2a00ed8355803b6092200ed803a803b600aa00ed8011803b611d2))))
def a6 : List (Nat × Nat) := [(17,0xe203c41c80c004001e409c02f), (58,0xe203c41c80c004001e405e028), (79,0x35882000fe07d03c813c07c03c01d80dc03a019), (84,0x1c408003fc1e20e406802a412208003e81e40bc03e01c007c02c00e), (100,0x35807101e20e406002000f202f), (118,0x1c4078839018008003c80bc03c01d), (129,0x70235787102f808003e81b00ac04d), (131,0xd621c404001fc0fa07902780f8054019), (146,0x3a013c07c03c01d80e006402f01680a404c014), (169,0x35785f41fc07902780ec06e02000f806402c00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d00b3c053402cf030b00b3c1bbc02cf0d5b00b3c23c402cf01b300b3c059c02d70b4f00b5c05b402d7046900b5c154c02d70239058e4059e08820167814a8059e049e0167857e8059e0d020167810382c72029b01d100a6c2824029b024100a6c11a4029b069300a6c08e40aa5002981d9800a607ea00298428800a6092200298010800a60f1a0029837f800a60a2a002981e4800a613c2002984dc800a6092a00298567800a61b3e0029828f800a60e26002980a5800a6029a0029826a800a60e0a00298232800a6005205d28083c34cc020f04410083c08d4020f04970083c1a0c020f09bf0083c20a4020f04390083c0744020f0c4d0083c0904020f0a050083c0d44020f01a70462402a61a6600a980ab802a6017200a9803a802a61b7600a986d7802a60e3e00a9801d802a6000600a98428802a6092200a98010802a6014a00a9862e802a6055e00a983dd802a6092e00a98249802a604f200a98643802a6088200a984ea802a6004600a981e4802a6046a00a98341802a61a9a00a980d4802a6097600a9852b802a6090a00a98414802a6087200a980e8802a6141200a98120802a6140a00a98679802a6033e00a980d3802a6067e00a98450802a60152010780c98041e050e05688052c1454014b06ab0052c0fd4014b09b90052c125c014b04950052c1244014b048f0052c056c014b013b0052c041c014b04750052c029402cf018500b3c061c02cf018d00b3c063c02cf0b0500b3c1cac02cf077f00b3c0fac02cf06c900b3c278c0e25015786998055e0076015782488055e0172015780108055e10a2015781498055e00ea015780118055e0006015781fa8055e0792015786d78055e1b760157811a8055e0512015784f08055e13720157824b8055e092a015782498055e0cea015782448055e090a0157825d8055e15a20157823f8055e1a9a015783388055e08f6015781d98055e1096015780ef8055e13fa015786ad8055e050e015784518055e02ae016780158059e18ba016782208059e02c2016783778059e03a2016780d38280a02c303a700b0c012c02c304c704d94055e07ea015784288055e0922015780108055e0f1a015781d98055e09120157824b8055e0906015782438055e09ce015783558055e0d62015784c08055e104a015783688055e029e015782878055e03a2015785968055e191a015780d38055e0332015782548055e1406015782508055e0562015784988055e02ea010280a7c2144029f03f500a7c1244029f03c900a7c2784029f09b900a7c1254029f03a700a7c012c029f092b00a7c131c17d100b98699802e600ea00b98011802e6000600b98248802e6007600b981e4802e61b5e00b986dd802e6046a00b984f0802e6137200b9824b802e6092a00b98249802e60d0600b98240802e608fa00b986dc802e6097600b98242802e6091200b9828a802e60d5600b9805c8053e08f6014f84df8053e0982014f814f8053e03be014f84dd8053e13fa014f869e8053e10fe014f80158053e04f2014f82af8053e0aba014f81618053e057e014f80a38053e0ec6014f80e88053e191a0cf280a3c0fd4028f03a700a3c134c028f04d500a3c17dc028f09c30277400ae07ea002b8168800ae0922002b81e4800ae13c2002b84dc800ae092a002b8247800ae11d6002b84cb800ae02b6002b809d800ae163e002b823a800ae005604c8805cc34cc01730daf005cc008c01730db9005cc12ec01730485005cc122401730075005cc000c0173003b005cc36ec01730289005cc26e401730495005cc124401730a0b005cc20ac01730bd9005cc319401730369005cc02e4013d00758699801d6004600758001801d60076007586d7801d61b760075811a801d6092e00758249801d6019200758076801d613aa0075803a8051e182e014784f78051e18ba0147841d8051e06ca014781898051e0882014780ef8051e1ab6014780e88051e165a014780db8280a00eb0003003ac0fd400eb0daf003ac36ec00eb0023003ac03b400eb0851003ac00ec00eb028d003ac0b4400eb007500a3c1244028f002100a3c1e34028f029300a3c0324028f051500a3c1aac028f06ff00a3c0f24028f09e100a3c26e4028f049500a3c123c028f08eb00a3c2ba4028f012700a3c0ecc028f053f00a3c1dfc028f092100a3c00ac09a5012786998049e06a2012781ac8049e03be09dc8076c34cc01db0db90076c12ec01db04850076c19fc01db0d350076c2ddc064500c98699803260cea00c9824180326091200c9825a80326090a00c9869a8032609760670803ac34cc00eb0683003ac353400eb01a9003ac12ec00eb0a57003ac121400eb0489003ac19fc00eb0515003ac305c00eb0d35003ac2ddc00eb06ab003ac23ac00eb033f003ac0a5400eb0b0f056f4008e1a66002380018008e0076002381468008e1b5e002386dd8008e046a0023824b8008e0926002382488008e11d200238011801d600ea00c9802a80326019200ed828a803b60dfe00ed8355803b6004e00ed84f7803b618ba00ed813c803b618ca00ed8643803b6057200ed80768049e0042012784ea8049e003e012781d68049e024e014786268051e03c6014785748051e0abe0147857e8051e04b2014781878051e132209e48093c34cc024f067b0093c0c24024f047f0093c10e4024f01d10093c0904024f04170093c12ec024f06930093c1c54024f02390093c0a3c024f06810093c1714024f014b0498403b61a6600ed86dd803b6007600ed8001803b6004600ed8248803b600ea00ed802a803b6019200ed828a803b60d5600ed8013803b618ba00ed8220803b618ca00ed837f803b61b5e00ed84dc803b6092e00ed824a803b60d0600ed8240803b608fa00ed80768049e0ec6012785038049e0872012780e88049e189a0127820b8049e0b2a012781908049e050a012780338049e1b6a093c8013c23a4004f02d10013c1244004f03c90013c2784004f04950013c23ac004f048f0013c056c004f013b0013c2c7c004f01350013c009c09c9) (ReplayFast.packedGroup 4 0x3c34cc000f0daf0003c1c7c000f00030003c1274000f06ab0003c1454000f04890003c1214000f04bb0003c1254000f04970003c36ec000f06750003c120c000f04870003c139c000f06cb0003c277c000f049f0003c029c000f003b0003c026c000f02a10003c1b9c000f035f0003c286c000f03950003c2cd4000f03170003c23a4000f027b0003c2604000f039b0003c0a34000f02350003c26e4000f04930003c1244000f083f0003c2ddc000f01cd0003c001c004703890011c31f4004701350011c0e0c004700170011c1f540047034b0011c10c400470bd50011c0e04004700230014c2c6c005309fb0014c1414005302870014c1f0c005308b10014c1a1c005309eb0014c12bc0053041b0014c314c005301970014c112c005309db0014c1924005308d70014c12cc005302bf0014c0a64005301410014c03440053063d02df4008e04f60023824b8008e08760023850d8008e093a002383558008e055e0023811f8008e08ba0023834e8008e0b220023840d8008e03020d8a8001c34cc0007003b0001c36bc00070dbb0001c08d40007071f0001c125c000704930001c1244000700030011c0b44004700230014c01d4005305fd0014c02e4005308510014c0084005301570014c2754005300a50014c27bc00530c5d0014c09e40053083b0014c1104005302af0014c321c005307bb0014c02a40053029b0014c041c0053029f0014c00a402cf02a300b3c157c02cf))
def a7 : List (Nat × Nat) := [(1,0x3880f10720300100079), (3,0x7101e20e4060027c10007c), (19,0xed61c407f02000fa07902780bc04c019), (21,0x1dac3880fe060027810007d03c813c048019), (82,0x1ac43880fe07c02000fa07902780f8032016), (100,0x35807101e20e4060024409c02e), (118,0x1c407883901c20c0048813805c01e), (131,0xe203c41dc0e106f83541800be04880b805801c), (147,0x1c407883901800ac048813805c02c), (163,0x6b104001f40f206c03400f0076038019009003a019), (166,0x4001fe0fc07c03b41d20e407083541a00bb05602a013a091), (167,0x1c08d5e1c403e81e409e02400f807403200e), (176,0x3a00f807803b01c00c804801f00e806402c00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2183de8008613d2002183eb8008610620021824480086090a002183f1800860fde0021824c80086026a002185998008613e60021824180086090e002185a08008603060021869f8008617c2002181b6800861a020666800ec34cc003b06dd000ec1224003b0485000ec12ec003b0003000ec19d4003b07e3000ec1ef4003b02a1000ec126c003b001d0010c02f40043080d0010c2ff40ccd001d86998007605c2001d8047800760006001d824c800760cea001d824180076090e001d836e800760fae001d836c800761062001d824480076090a001d83f1800760f7a001d83f7800760032001d809a800760936001d85a0800760306001d85f0800761722001d83338007617fa036c8003c34cc000f06750003c1b74000f07e30003c126c000f08ad0003c1ef4000f09e90003c2ccc000f09f30003c0b5c000f01e10003c10f4000f0cd90003c1064000f025d0003c1424000f0c310003c1534000f0bff0003c1f74000f08a90003c089c000f01a50003c182c000f045b0003c08ac000f05810003c1024000f04070003c109411ad000386998000e0cea000382418000e090e000381cc8000e09260003824a8000e092e000386d78000e05120003838f8000e1b760003811a8000e0076000381468000e00060007824e8001e0d560007855d8001e0a2a000782448001e090a0007825d8001e08fe0007823d8001e000e001d816880076003a002181b380086019200218568800861a9a002186dc800861096002180ef800861376002184fe80086142a0021869e800861ab60021842880086050e002184518008600420023862e8008e04f2002382208008e0886002381578008e0a3a002382af8008e100a002380a68008e062e0023856f8008e074e0023864f8008e12f2002383c18198a00430d330010c1244004300210011c2144004703b30011c0b440047071f0011c1274004706ab0011c1454004704890011c1214004704bb0011c11fc0047047b0011c19d4004704830011c121c004709810011c0f240047028d0011c2784004709b90011c125c004704950011c139c00470ac50011c0e54004702950011c2b7c0047015b0011c043c004707090011c10e400470c8d0011c069c004704150011c1b44004703830011c280c004705950011c194c004706f30011c0adc0047028f0011c197c004705c50011c03540c51001d869980076000e001d86d7800760e3e001d800180076093a001d8355800760a2a001d824480076090a001d825d800760cea001d824180076090e001d84c0800761b76001d82488007609ce001d8150800760046001d818b80076189a001d81af80076003a003781a5800de0dda0037807e800de032a0394800ec34cc003b001d001bc36bc006f071f001bc000c006f00370025c0e240097001f0025c1274009706ab0025c1454009704890025c1214009704bb0025c1254009702a10025c36ec009700230025c0c5c00970c4d0025c1b9c0097035f0025c0744009704970025c10e40097003b0025c1244009700210025c23a4009700070025c0e3c009703c90025c08d4009709b90025c14c4009704930025c19d4009704830025c121c009701e50025c10c4009709d90025c0e0c009706f10025c012c00eb0395003ac317400eb0441003ac0abc00eb0241003ac105c00eb0a03003ac201400eb0693003ac1c5400eb0285003ac207400eb028f003ac0a5c00eb05c5003ac01f40ba9004b84748012e092a004b809a8012e021e004b83d98012e0d8e004b81fd8012e030a004b863a8012e123606a2801bc34cc006f0daf001bc1c7c006f0003001bc36ec006f0023001bc0c5c006f0c4d001bc0d7c006f01d1001bc001c006f0675001bc120c006f0487001bc1274006f0981001bc139c006f0c17001bc313c006f0395001bc03f40695002386998008e0076002382488008e003a002380108008e11d2002380038008e05a2002386d78008e0e3e002380018008e093a002383558008e0a2a0023855d8008e1b760023824a8008e0cea002382418008e090e002381d38008e0096002385628008e182e0023862e8008e04f2002381c48008e055e0023859e8008e12a2002383c18008e0952002383328008e18be0023864f80d7a003b0d33000ec23a4003b0007000ec0b44003b0daf000ec1c7c003b0003000ec1274003b06ab000ec1454003b0489000ec1214003b04bb000ec11fc003b047b000ec19d4003b0483000ec121c003b0981000ec00ec003b028d000ec36ec003b0235000ec0a24003b0531000ec125c003b0495000ec124c003b0491000ec139c003b0333000ec282c003b083f000ec3194003b0b77000ec0734003b03a7000ec0e54003b0389000ec056c003b0135000ec00740047029b0011c0154004700fd0011c1b7c0047035f0011c078c004704370011c22fc00470c630011c04bc004703830011c240400470023001bc1804006f0b1b001bc27ec006f08b1001bc06dc006f041d001bc0ffc006f04f5001bc10bc006f01fd001bc07a408bd00298037800a615ca088a8011c056c004703990011c0abc004706630011c1a74004706cd0011c00dc004700d50318400761a66001d809a80076092a001d80ad8007611d2001d838f80076093a001d8355800760a2a001d824480076090a001d825d8007608fe001d823d800761372001d8249800760922001d81a58007617b6001d846c800761172001d8033800760706001d8378800760216001d800b80076109e001d83a68007602d2001d80b78007602e2001d804a800760bce001d82ea800760b7e001d800e828f2000f0d330003c36bc000f071f0003c000c000f049d0003c1aac000f05150003c1224000f04850003c12ec000f047f0003c11ec000f0abb0003c00ec000f028d0003c36ec000f04970003c1254000f04910003c19d4000f04830003c121c000f04e70003c1b2c000f09df0003c127c000f009b0003c2cd4000f00a70003c23a4000f03170003c0d7c000f00070011c0ccc004709a10011c1c74004700cf0011c02340695) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1390010c04dc004306b70010c057c12fd001d869980076065e001d833a800760dba001d83f1800760f7a001d824d800761666001d816b8007603c2001d821e800760832001d812e800761862001d82a68007609be001d85ff800761836001d84f2800760b1e001d82848007608b6001d80d780076044e001d84e680076084a07488003c34cc000f06dd0003c1224000f04850003c12ec000f00030003c19d4000f07e30003c1ef4000f04990003c0b84000f00190003c126c000f0b330003c0a84000f09f30003c27a4000f0007000ec0d6c003b008f000ec007400430d650010c0bf4004300210011c02f4004700c10011c203400470d010333400861a66002180018008609360021833a800860dba) (ReplayFast.packedGroup 2 0x3c34cc000f00030003c1264000f06750003c120c000f04870003c3614000f038d0003c1b74000f07d70003c1b64000f08310003c23ec000f09f10003c1fa4000f07ef0003c04d4000f04e70003c12e4000f02e10003c0a84000f0007000ec0cbc003b00c3000ec00740043035b0010c023c00430b630010c060c004305c90010c171c0043))))
def a8 : List (Nat × Nat) := [(1,0x1c40788390180080), (3,0x3f81fa0f107203801800a904802000f202f), (20,0xfa06e035813c09a03e01d80bc05200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ab0054c1454015307ef0054c1ef4015307e90054c1f8c015307d70054c210401530a970054c0204015300a30054c02cc01530d270054c0a54015300510054c014c015309ab0054c2d44015303190054c0c040153036f0054c0de40153040f0054c0eec015303d10054c019c01530b0d0054c02ac01530ce10054c11dc01530cbb038b401d61a660075814f801d6000e00758150801d600060075824d801d613e60075816b801d60cea0075862b801d604ee0075801d801d6015200758522801d6197a00758637801d6166600758117801d60976007583b3801d60cce007583fc801d60dce00758047801d607a20075802d801d201530d330054c000c015302d70054c126c015300070054c00ec015302770054c315c015309f30054c1264015302a30054c0754015309190054c02a401730667005cc0ddc017302df005cc0dd401730521005cc19a40173036b005cc1214017307cf005cc227c017309f1005cc004c0173022f005cc11fc01730489005cc146c0173047b005cc1454017302c3005cc095c01730a3b005cc12c401730837005cc129c017309a9005cc01ac0173008b02b7402a61a6600a98001802a6093600a98003802a603aa00a9848c802a6054600a9816b802a6007600a9813b802a618ae00a98126802a6053e00a98169802a6054200a98166802a613e600a9824c802a605aa00a98341802a6090200a9823e802a607a200a98033802a6009600a9828a802a60df600a9837e802a60dfe00a9836e802a6104200a9802d802a600ea00a98242802a60f9e00a983f3802a6108e00a9844f802a6113200a9841c802a60cfa00a98258802a6106e00a98456802a60a2200a98390802a6145200a986c7802a60b7600a9828d802a6045600a9808e802a6011600a98161802a604ae00a98155802a614f200a98253802a601ba00a9831c802a60bbe00a980b2820f200eb0d33003ac1b7400eb06ff003ac145400eb02cd003ac000c00eb0499003ac126c00eb02d5003ac19d400eb0483003ac12ec00eb0767003ac11fc00eb0673003ac299c00eb047b003ac0f2c00eb0a3b003ac01d4015308290054c02540153082d0054c014c015300f90054c2d6c015301130054c0474015301590054c34c40153088f067b40256086a009586b380256038e0bf0803ac006400eb0051003ac338c00eb096b003ac038c14a9005b86998016e0dfe005b828a8016e0932005b816b8016e05aa005b833a8016e055e005b83f28016e133e005b82a18016e0412005b825d8016e0ece005b85e38016e15aa005b85298016e0ce6005b800c8016e106e005b867b8016e0796005b81dd8016e19c2005b80518016e0166005b80758016e1572005b80558016e07de005b80b28016e01ce005b828981a8200970d330025c019c009703d10025c0a7c009702a10025c126c009709f30025c1264009702d70025c19d4009704830025c1224009707ef0025c1ef4009707e30025c1fe4009704a90025c1214009708ad0025c144400970d8f0025c12ec009707670025c146c0097022b0025c19cc00970a670025c0064009700130025c0b0c009702ab0025c0eec0097056f0025c25640097008b0025c02c4009700df0025c0ec40097005b0025c16ec00970ca90025c02ac009705cb0025c1ee4009703dd0275400ee040a0c10801bc34cc006f0007001bc000c006f049b001bc00dc00770335001dc20ac00770321001dc09dc0077047b001dc078400770c6f001dc12ec08fd00378699800de000e00378001800de09320037824d800de0cea00378241800de090e00378126800de003a00378010800de05c6003781c5800de091a00378433800de06c2003781bc800de14ce00378355800de03c20037828a800de0912003783de800de0fc6003783eb800de090a00378619800de0d320037825d800de06320037823f800de00a2003785ef800de07a60037823d800de022600378090800de004600378416800de079e003781d3800de0fb60037827f81b3a00470d330011c0f4c004707e30011c1fa4004704190011c07840047049b0011c10d40047075f0011c1fe400470be50011c19cc004706190677400861a66002181508008600060021824d8008613e60021816b8008604ee002180108008e03c20023812e8008e10020bea8010c34cc004302770010c0a84004304990010c126c004302d70010c0b54004306830010c1204004306750010c0d6c004302dd0010c0d74004303390010c0b9c0043067b0010c12fc004303550010c299c004300190010c27c40043047f0010c2094004304bb0010c11e4004304850010c1f3c004307e70010c211c0043089f0010c31bc004308a50010c1224004307210010c0a8c004301d50010c145400430cf70010c2464004308370010c0204004300eb0010c0d5c00430d730010c2904004302950010c014c004308290010c358c1059001d8699800760936001d816b800760cea001d8102800761822001d82468007606c2001d83558007603c2001d84fa80076086e001d828a800760ff2001d83de83362000f0d330003c000c000f04990003c19d4000f04830003c121c000f04e70003c3614000f038d0003c0b84000f06dd0003c12e4000f08fb0003c0e2c000f01350003c1fbc000f07e90003c1f5c000f09f10003c20c4000f06d90003c001c003b0349000ec00740043032f0010c030c004308f30010c060c004305c90010c171c004301390010c04dc004306b70010c057c12fd001d8699800760dba001d824480076090a001d825d800760006001d833a800760fc6001d83de800760936001d8599800760542001d84f980076003a0021805e80086101a002186c08199a003b0d33000ec000c003b0499000ec19d4003b0483000ec121c003b06dd000ec1f5c003b06d9000ec20c4003b0489000ec1214003b08fb000ec27c4003b07e3000ec1fa4003b07bd000ec1fbc003b0135000ec139c003b04b9000ec126c003b0b33000ec27cc003b08f3000ec060c003b0be1000ec2e44003b0667000ec360406d9) (ReplayFast.packedGroup 3 0x131003ac038400eb098304bf400de1a6600378003800de00060037824d800de13e60037824c800de05ae00378341800de09020037801b801d600ea00a9816c802a6066a00a98413802a6105600a98198802a60a4600a98047802a604ee00a9823d802a613e200a9823f802a6097600a98242802a60f9e00a983f3802a60fca00a9844f802a618de00a98244802a60a2200a980ea802a60a2a00a9828d802a6123200a98258802a6106e00a986b0802a6058600a9812b802a6065600a98045802a6094e00a98009802a600d6056e803ac34cc00eb0007003ac000c00eb0499003ac126c00eb0675003ac120c00eb0487003ac01d4015302e30054c0e2c0153048d0054c219c015300190054c023c0153))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7586b5801d608fe007583d5801d60ce6007582fd801d60cf20075815f801d600ea00a98250802a604a200a98109802a6043200a984f2802a60c1e00a98115802a604ce00a9810f802a6044200a982c1802a613ce00a98450802a6089a05f2803ac34cc00eb0019003ac299c00eb049b003ac000400eb0785003ac259400eb0aef003ac034c00eb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x75824d801d618ae00758126801d60542007584f9801d609320075816b801d60cea00758244801d60f7a007583f1801d6090a00758456801d60a220075825d801d60ece) (ReplayFast.packedGroup 0 0x758699801d604ee))))))
def a9 : List (Nat × Nat) := [(3,0x1fc0f1072038018009004001f00f202f), (14,0x38a0ff07883901800bb054827c0f802c), (16,0x1fe0fd07883901c00c005d02a413e09004000f805e02c), (17,0x1ac0cba6342aa07142740f107202e815a0a904c80f807601d), (27,0x7883901c00c0054824010007c03c80f805e01e), (29,0x7f83f41e20e4067831417609f), (37,0xd601c508003f41e20e407003781980c005d02d815209f04801f80f803e01d80c005e02d), (45,0x35887141aa0cc06002e816c09003c818407c03c01d80c005e02a), (58,0xd601c507f83f41e20e4070030015009f04801e407c02f), (74,0x7141fa0f807883901c00d4054827c13a099)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b0087c1a2c021f082d0087c35f4021f04350087c20a4021f010b0087c09f4021f06510087c1514021f0a270087c2ebc021f08370087c04741641010b86998042e0536010b813b8042e13e6010b82888042e0a36010b812b8042e04b6010b84f28042e087e010b82998042e04c6010b822b8042e1602010b84f38042e085609088073c202401cf01110521403861a6600e1837f803860a2a00e1824c80386003e00e1824d803860d0600e1824080386097e00e1833d8038606a600e1851d8038608fe00e181e580386097600e18345803860f9e00e183f380386113e00e1863780386106e00e184b980386054600e180438213201bf01e1006fc106401bf025d006fc16a413a500918699802460526009181508024600060091824d8024613e60091816b8024604d60091813b802460c42009184f68024618220091859b80246172e009181658024609320091800f802460cea0091859f8024605aa0091824180246090e00918244802460fde009183f4802460fc6009183eb80246090a009182888024618020091825d802460ece009186b5802460a360091823f802460ce6009185338024605860091812b8024604b60091823d802460cf6009184f2802460ff20091825480246057a009181318024608ae009180098024613ce0091815a80246012200df806f8038611f600e184188038612fe00e184f88038600d600e180988038616c600e18045815ba01bf04f7006fc290401bf082d006fc20a401bf0435006fc067401bf0909006fc10ac1601009182738024609720091834a80246009e0091840480246022207a8801bc34cc006f0007001bc0a84006f0003001bc126c006f09f3001bc1264006f0675001bc120c006f0487001bc00dc012302a70048c0144012302e30048c0e2c0123048d0048c219c012303350048c0064012306ab0048c1454012304890048c1fbc01230bf30048c1214012308410048c0a54012304bb0048c30640123047f0048c0444012300750048c024401bf0679006fc239401a9009186998024606c200918246802460d560091828a802460912009182428024609760091833a802460936009181538024613e6009185f9802460fc6009183de80246049a0091800e8024606f2009180f08024608320091805b80246186600918339802460b2e0091830c802460862009183af833ba00eb008f0693401461a66005181538014609360051816b8014604ee00518608801461252005183f2801460976005183338014608fe0051805b8014608f6005183398014618ae082a801bc34cc006f0007001bc0a84006f02cd001bc000c006f049b001bc27cc006f0499001bc0b5c006f02d5001bc1a0c006f0481001bc11f4006f0675001bc00dc00a30051003ac0cbc00eb02d9003ac0cd400eb0827003ac20ac00eb031d003ac0cc400eb0523003ac0c7c00eb0a67003ac09dc00eb047b003ac207c00eb09f1003ac024400eb047f003ac11e400eb04bb003ac121400eb07cf003ac1f9c00eb0847003ac1f9400eb089f003ac31bc00eb0489003ac144400eb0721003ac27b400eb0945003ac162400eb01db003ac145400eb064b003ac20dc00eb02bf003ac23cc00eb0cc1003ac020400eb0089003ac03ac00eb050d003ac243c00eb0d73003ac140400eb0295003ac287c00eb040f003ac01d401bf0d1302cf401d613da00758135801d6166e007584d3801d60b06007585238195200a30d330028c001c00a300030028c126400a3049b0028c19d400a304830028c121c00a30051003ac014c00eb02e3003ac0e2c00eb048d003ac219c00eb034d003ac006400eb008f003ac1aac00eb0981003ac0ecc00eb0515003ac1fbc00eb07bd003ac30e400eb07e9003ac1f8c00eb0841003ac2e8c00eb00d5003ac022400eb008b003ac0a5400eb08ed003ac249400eb0b51003ac1b3c00eb06c1003ac31cc06f1005386998014e05420053814f8014e0b120053824c8014e09360053816b8014e18ae0053813b8014e00760053803a8014e18de005383338014e0976005383b38014e00ce0053823f8014e11ca005383d58014e0ce6005383238014e08f60053833c8014e0796005380448014e01160053851d8235200a30d330028c000c00a3049b0028c001c00a3024d0028c27cc00a304990028c0b5c00a306750028c120c00a304870028c034c00a302e30028c0e2c00a3048d0028c219c00a303610028c0d3400a300190028c1aac00a300910028c145400a307ef0028c1ef400a307e30028c210400a308ad0028c144400a300d50028c0a5400a300510029c014c01bf0319006fc0c0401bf040f006fc32cc01bf01c3006fc2a4c01bf0ca1006fc08ac01bf0223059240356090600d58243803560a2a00d583eb803560d3200d5816a803561aba00d584ba821b201a70d330069c126c01a7024d0069c0a8401a702cd0069c0b5c01a702770069c00ec01a700750069c145401a706ff0069c1aac01a700a90069c034c01ab07e7006ac31bc01ab02a3006ac162401ab00b900684034e1a6600d3813b8034e015200d383558034e05ae00d3824d8034e007600d3862b8034e049a00d381508034e059a00d384f98034e093200d3833a8034e097600d383b38034e0cce00d3823f8034e11ca00d383d58034e0ce600d3800c8034e0cf600d381e58034e077600d3821e8034e04ba00d3805c8034e01a200d381fe8034e144e00d383528034e106e00d383058034e08b600d384c68034e059605828068c09dc01a30c570068c093401a309f30068c22b401a305110068c10fc01a305fb0068c094401a302130068c086401a309e50068c183c01a3022b0068c099c01a302210068c160c01a3089d0068c228401a3044d02f9402e61a6600b9824d802e613e600b9816b802e608ce00b98328802e60bea00b98116802e6115a00b985e7802e6177e00b98115802e6044a00b98111802e6043a00b98295802e60c1600b982158245201530d330054c0b5c015307e50054c1174015304450054c12ec0153052b0054c11fc0cf5) (ReplayFast.packedGroup 4 0x1230d330048c09dc012300030048c12640123001f0048c0a4c012302a10048c126c012309f30048c0b5c012306830048c12040123047d0048c30440123026b0048c10ec012306210048c2cdc012309ed0048c2e5c012300910087c1454021f06fb0087c1bfc021f08150087c1b74021f00df0087c043c024307670090c30ec024302dd0090c14dc024307cf0090c1f9c024308470090c227c02430c6f0090c20dc024305110090c0a8c024308f50090c146c024300870090c095c024309730090c2794024302950090c287c024302630090c29a413cd010f86998043e04ee010f81498043e0542010f80018043e0936010f84f98043e05ae010f81358043e0c42010f84f68043e1822010f859b8043e172e010f806f8043e0122010f836e8043e0596010f824c8043e003e010f833a8043e167e010f81668043e14ce010f80278043e01c2010f80478043e01ce010f8087804860976012182428048618de0121833e8048603aa05f48087c34cc021f02cd0087c000c021f04990087c19d4021f0b3f0087c007c021f00910087c1b74021f004f0087c09dc021f049b0087c0b5c021f026b0087c1884021f0b370087c0a4c021f02a10087c27cc021f09ed0087c3044021f0b970087c0b2c021f00df0087c299c021f00e10087c023c021f00e70087c1bfc021f05150087c11fc021f06730087c11ec021f03cb0087c13dc021f))
def a10 : List (Nat × Nat) := [(27,0x1e20e4070030012008003e01e405e01e), (40,0x1c507f83f41e20e406000fc05e01e), (41,0x38a0ff07e83c41c80e006002a013e09003c80f805e02d), (58,0xd6065d2aa071422004f01780b4040011), (72,0x1fe0fd07883901c00c005d82a412008003c80f805e01f), (84,0x7142000fd078835418002c), (92,0x1c508003f41f00f1072037819a0ba05702b415009f), (104,0x76b07f83f41f00f1072035019e0cc062830015c0a804f8240108030), (105,0x38a0ff07e83c41c80e006002a013e09003c80f805e02c), (106,0xe0465d2aa0714100079037018409e030014808002200e), (111,0x8003f41ee0f107202ec15a0a9), (112,0x1ac438a10007e83c41800b605602000f207603081780a003e01780b004001f), (115,0x1ac41f0080030817809a030016808002200e), (133,0x1fe0fd07b83c41c80d406783141800b805702b015209d0480210098018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4990027c04d4009f06fd0027c126c009f02310027c09ec009f09f30027c146c009f02570027c3624009f01e10027c0a8c009f00250027c0a84009f06750027c11fc009f047b0027c19ec009f082b0027c28ec009f08250027c2f74009f050d0027c00e4009f06730027c2ce4009f01830027c0544009f09990527400e605ae003986c0800e60862003984fb800e608360039820182c02006f0d33001bc000c006f049b001bc09ec006f0d89001bc0784006f02a3001bc27cc006f0c67001bc08c4006f0025001bc1264006f02d7001bc19d4006f0483001bc121c006f0489001bc1fbc006f07e9001bc1f8c006f07f9001bc12a4006f0485001bc2dfc006f0a17001bc12ec006f0767001bc0a54006f047f001bc0064006f047b001bc19ec006f082b001bc26c4006f0d29001bc3604006f003f001bc05dc006f0081001bc20a4006f0673001bc312c006f0a2b001bc1a9c0725002586998009609360025816b800960fca00258293800960976002581258009608fe0025823d820aa000f0d330003c0a84000f00030003c1264000f06750003c120c000f04870003c001c004b00370012c007c004b0025001cc0b8c0073038b001cc123400730867001cc299c0073004f001cc1aac00730515001cc1224007307ef001cc1ef4007307e9001cc1f5c00730c19001cc121400730841001cc045c00730111001cc12ec00730b6b001cc25c400730075001cc02ec0073036f001cc0d8400730667001cc284c0073034d001cc239401a9002586998009600060025824c80096003e002581498009605420025824d8009613e60025813b80096025e0025804880096004a00398090800e61252003982cf800e6186e00398167800e604d200398133800e613ce003984f2800e605620039815e800e600020039828a800e60dfe003980ab800e60ece0039816f800e605b6003983e7800e610e200398440800e60072015b80378056e106e015b84458056e0166052880abc34cc02af000300abc04bc02af009100abc009402af027700abc048402af000100abc1b7402af06ff00abc145402af049b00abc27cc02af02a100abc0a4c02af092900abc167c02af0c3700abc099c02af09e500abc0af402af026900abc279c02af02b100abc126402af001f00abc19d402af0b3f00abc0b5c02af02d500abc299c02af004f00abc055c02b707cf00adc1f9c02b70c6f00adc21c402b7088100adc20dc02b7051100adc0a8c02b700d700adc17ec02b7025100adc1a0402b70d5700adc044402b7012300adc2a1c0b71015786998055e0dba015780018055e0936015784f98055e04ee0157861b8055e04ce015784f28055e057a015781508055e059a0157824c8055e0cea0157825d8055e0cce0157823f8055e11ca0157823d8055e0cf2015786af8055e1476015784148055e029a015785138055e186a0157804082f9a029b0d3300a6c09dc029b049b00a6c27cc029b02d700a6c344c029b05b700a6c3294087d00018699800060936000184f98000604ee0001815080006052600018494800060b3e0001861b8000604ce000184f280006025e0001824c80006003e0001816b800060cea0001824180006090e00018244800060fc6000183eb80006090a00018288800060976000183b3800060cce000186b5800060bf60001823f8000614ce000181288000608f60001833c800060ff20001825080006148a00018000805361a26014d841480536009a014d83f580536008a0b4a8090c34cc024304990090c19d402430b3f0090c1ef402430121036e400961a660025800180096025e002580488009604ee0025824c80096003e0025833a80096167e0025814980096054200258166800960936002584f98009605ae002586088009604d60025831080096166e002584f680096172e002581658009602820025828a800960dfe0025835580096004a014d83b3805360a6e014d816d805360f9e014d83f38053618de014d81e58053600aa014d841b805360a22014d8151805360b12014d80ed805360bc6014d82fd805360f92014d80a880536057e05ce8012c34cc004b00030012c0b34004b02a10012c1264004b06750012c2cfc004b01410012c1b74004b02cb0012c0b5c004b06210012c10ec004b001f0012c126c004b09f30012c299c004b004f0012c0094029b04bb00a6c1f9c029b0c6f00a6c1444029b02a300a6c1624029b01db00a6c17ec029b05a700a6c151c029b044f00a6c10ac029b02b700a6c2794029b069f00a6c075c029b028502a740096009e0025837f800960a2a0025800f8009605420025823f800960f56002583398009611ca0025823d800960cf20025848e8009610d2002581e58009614760025841b80096004a014d8345805360bc6014d8392805360d42014d804380536133a06da80a0c34cc028302cb00a0c0b5c0283062100a0c126c028309f300a0c12640283067500a0c1224028307e300a0c12140283051100a0c12ec0283076700a0c35ac028305fb00a0c11fc0283067300a0c113c02830a4700a0c11ec0283067900a0c154c02830a1100a0c181c028307a300a0c08640283042500a0c10b40283044d00a0c15ac1059012f8699804be04ee012f824d804be05ae012f8153804be0176012f8608804be1252012f83f28199a01230d330048c09dc012300030048c1264012306750048c2cfc012302930048c0a840123049b0048c27cc012300910097c043c025f06dd0097c0484025f09290097c167c025f0c370097c09a4025f02670097c279c025f09e50097c27dc025f02530281404861a660121837f804860a2a0121824c8048605ae0121816a804860cea01218157804860fca012184cf80486041201218105804860152012183b3804860cce0121856a8048614a60121804780486009e0121867b80486023a0bae8087c34cc021f02770087c126c021f09f30087c0b5c021f06750087c1ef4021f07e30087c2f8c021f05110087c2ee4021f059f0087c146c021f0c370087c095c021f02690087c344413cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x918560802460f560aee8027c34cc009f00030027c126c009f02310027c09ec009f00250027c1264009f0d890027c0a8c009f01e10027c00dc009f05150027c1bfc009f06ab0027c123c009f01350027c013c012307670048c30ec012302dd0048c1f3c012308470048c227c012307b50048c1ae401230183044b4013e1a66004f80018013e0936004f813d8013e1b12004f80f08013e0546004f84f98013e18ce004f81188013e004a004f824c8013e0d06004f82408013e0032004f802780246097600918242802460f9e009183f380246108e00918461802460cfa0091852880246112e0091814a8024601de009180bb802460312009184d8802461af20091825f828ea009f0d330027c000c009f) (ReplayFast.packedGroup 2 0x918699802460936009181188024604f600918012802460542009184f98024609320091816b802460cea0091824180246090e00918244802460fde009183f180246090a009185bf802461a160091825d802460ece009181518024608fe0091800c802460bf60091823d802460cf20091815f80246105600918648802461b02))))
def a11 : List (Nat × Nat) := [(0,0xd601c507f83f41e20e407003501800ba054024005e01f), (3,0xf1072038018009004001f00f202f), (18,0x7142000e106a834018001e), (27,0xd600fe07e83c41c80e106002ec15209004000f805e01e), (28,0x7141fa0ee07503901a80d006002ec16e0ae05602a413e090), (39,0x1fc0fd07883901c20c005d82a412008003c80f805e01e), (72,0xd601c507f03f41e20e407083001760a804800f805e01e), (135,0x1ac038a0ff07e83c41c80c005d02b815209e), (151,0x1c507f83f41e20e406000fc05e01f), (160,0xd601c508003f41f40f807b83c41c80c005d82d815c0a8048017807c01f), (166,0x1c507f83f41e20e406a03001740b70570274120084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d3002ec19f400bb0251002ec1e9c00bb0883002ec017401e702db0079c20bc0d7500338699800ce04f60033824d800ce046200338150800ce09320033816b800ce0cea0033825d800ce0ece00338333800ce08fe00338472800ce00320033823d800ce0cf2003382fd800ce1056003381e6800ce057e003385ee800ce1a520033840c800ce158200338416800ce1052003381e9800ce074e00338079800ce0a2a0033837e800ce147600338355800ce091e0033809a800ce15de00338376800ce00ae003386a3800ce0d1200338437800ce151a0033835a800ce0066016f81da805be07b606968079c0e9c01e703cd0079c006401e704830079c121c01e707ef0079c1fa401e707ed0079c2dfc01e70cc30079c257c01e7094f0079c20d401e706f90079c2fdc01e700f300b7c0ebc0d2d016b8699805ae009e016b8001805ae0936016b8118805ae04f6016b8012805ae13e6016b824c805ae05ae016b8341805ae0902016b823e805ae0cea016b8241805ae090e016b86c4805ae0a36016b8151805ae03c2016b8161805ae04ae016b84f2805ae057a016b80b2805ae090a016b83e7805ae108e016b844f805ae1102016b8244805ae16fe016b81f1805ae0a2a016b837d805ae1042016b8355805ae1452016b8247805ae112e016b80c1805ae0b76016b8037805ae00d6035480b2c34cc02cb027b00b2c12ec02cb076700b2c199c02cb047f00b2c006402cb047b00b2c19ec02cb082b00b2c2f7402cb0d2900b2c206402cb082d00b2c20a402cb0a3100b2c003c02cb03a500b2c00cc02cb0a7900b2c01dc02cb008b04d14013e1a66004f80018013e0936004f81188013e04f6004f80128013e059a004f84f98013e0d06004f82408013e08fa004f802780596054e016580ab8059602b601658242805960fce01658244805960a2a0165835580596091e016580608059602ca016b83b2805ae1b02053680b2c34cc02cb02a100b2c000c02cb049b00b2c08c402cb027b00b2c27cc02cb0c6f00b2c0a8c02cb05fb00b2c230c02cb029500b2c009402cb09f900b2c0b3402cb049900b2c059402d7082700b5c0c7c02d7032500b5c107c02d7016900b5c119c02d70a2100b5c188c02d70c8100b5c195c02d70b9b00b5c2f3c02d7044f00b5c112c157d01698242805a609120169837f805a60a2a0169844f805a60f9e0169816a805a610720169833e805a604a20169835e805a60f4e01698030805a6028a0169809b805a600b207f680b2c34cc02cb000300b2c126402cb048500b2c122402cb06fb00b2c227c02cb068300b2c120402cb047d00b2c1bf402cb082100b2c28a402cb02a100b2c126c02cb023100b2c09ec02cb09f300b2c31bc02cb02a300b2c17ec02cb02bf00b2c1bfc02cb051500b2c230c02cb029500b2c1f9c02cb07cf00b2c0b5c02cb02d500b2c2f7402cb0d2900b2c360402cb030d00b2c0d0402cb04c300b2c0bd402cb0ac100b2c31b402cb068100b2c1edc02cb025100b2c004402cb07a700b2c01640f39015b86998056e02ae015b81538056e0a5e015b824d8056e0462015b813d8056e004a015b81508056e13e6015b824c8056e05ae015b833a8056e0976015b83b38056e08fe015b84728056e0032015b823d8056e0bf6015b84158056e057e015b85ee8056e1a52015b840c8056e1582015b84168056e02b60165828a805960d56016582478059601820165840680596083e016586c0805961122016582a28059613ce016582a980596037e016581328059608a6084880adc11fc02b7067900adc1f8c02b70a6b00adc360402b7006100adc1eac0af5015786998055e054e0157824d8055e04620157813d8055e004a015784fc8055e0542015784f98055e1b12015786338055e0a36015781518055e03aa015780f08055e05860157812b8055e13ca0157815e8055e02ae015b828a8056e0d56015b82478056e0182015b80ad80596097601658242805960fce0165846180596107201658440805960cfa0165814a805961b1e0165855a8059602ce016586c08059602ca053680b3c156402cf068f00b3c34741579016586998059609320165800c8059605420165824d8059605ae01658694805961b020165818680596131201658409805960022016580358059600ee056e80adc11fc02b7080d00adc11ec02b7003904154055e1a66015780128055e05420157824c8055e09360157816b8055e0cea015782418055e090e015782448055e0fde015783f18055e0ff2015782548055e090a0157850b8055e0976015783b38055e052a0157823f8055e0fda0157800c8055e08f60157833d8055e10a6015784158055e00260157803b8055e1b02015782b78055e101a015780358055e091e015781c981a8a009f0d330027c000c009f049b0027c08c4009f027b0027c0094009f04990027c1a0c009f04810027c013c02af009100abc145402af06ff00abc1aac02af048f00abc04d402af015700adc1d9c02b7083300adc30ec02b707cf00adc211c02b7089f00adc31bc02b707b500adc358402b70183044b4055e1a66015780018055e09320157809a8055e0dfe0157828a8055e0936015781188055e04f6015780128055e0542015784f98055e05ae0157816a8055e0d060157800c8055e02220157825d8055e0f9e015783f38055e108e0157844f8055e18de015784618055e14a20157844b8055e05460157814a8055e02ee015780c18055e0312015782f18055e0242015785ee8055e1b02015780ab8056e08f6015b83758130a02af0a3b00abc20b402af06d500abc1c8c0f6d01218699804860d060121824080486104e012186b0820aa02230d330088c1264022300190088c1bfc022305150088c126c022302310088c09ec022300250088c0a84022309f30088c0b5c022306750088c11fc022308e50088c11ec022306790088c17ec0223082b0088c28ec022302bf0088c2f7402230d290088c206402230ac10088c2bbc022307ab0088c36040223027d0088c289c02230c350088c020411e5) (ReplayFast.packedGroup 3 0xf3819e803ce066e00f381c3803ce104a00f38009803ce157600f385ee803ce1a5200f38077803ce0a1a00f38287803ce0f3e0888802ec34cc00bb004f002ec000c00bb049b002ec08c400bb027b002ec009400bb09f9002ec0a8400bb02cd002ec27cc00bb0499002ec0b5c00bb02d5002ec1a0c00bb0481002ec11f400bb0675002ec120c00bb0487002ec05ac00bb0033002ec121400bb07cf002ec1f9c00bb0847002ec227c00bb0c6f002ec230c00bb0489002ec2dfc00bb02a3002ec162400bb0295002ec145400bb06fb002ec1bf400bb06ff002ec17ec00bb043d002ec097400bb06ab002ec208400bb048f002ec28a400bb0897002ec05dc00bb0183002ec178c00bb0121002ec02e400bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89f003bc230c00ef0881003bc122400ef067d003bc0a5400ef03e3003bc145400ef06fb003bc208400ef06ab003bc28a400ef048f003bc02f400ef02df003bc0d5400ef006b003bc004c00ef09b1003bc01dc0add00738699801ce04f60073825d801ce0ece00738333801ce08fe0073800c801ce017a00738039803ce08f600f3833d803ce091e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4990039c0b5c00e706830039c120400e7047d0039c362400e70c670039c146c00e702a30039c078400e702c30039c095c00e709e50039c0af400e70073003bc121400ef) (ReplayFast.packedGroup 0 0x39c34cc00e7027b0039c126c00e702310039c27cc00e7))))))
def a12 : List (Nat × Nat) := [(25,0x197838a0fe07e83c41dc0e106002e815009003c80f805e01e), (39,0x7f03f41e20e4070830017609004001e405e01e), (46,0x7f03f41e20e4070830012008003c80f805e01e), (57,0x1c507f03f41e20e407083001740a904800fc05e01e), (136,0x35898d038a0fd07883901c20c005d82a012006e01f00bc03c011), (144,0xeac70309703c41800b104f01b80c803e017807801c004), (171,0x1c507f03f41e20e407083001760a904800fc05e01e), (173,0xcbc1c507f03f41f00f107203841800bb04800fc05e01e), (178,0x32f03f41e20e106783141800ba05602400d804f01f00c005e01e), (179,0x38a10007e83841bc0d0064830017c0bb0508278130090), (180,0x32f955038a0f1074839019808003f81e409e03001780a4040011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e300bac30ac02eb082f00bac1e4402eb088300bac1a0402eb025103d3401761a66005d80b4801760006005d824c80176009e005d800f801760526005d813d801760936005d8118801760542005d825d8017611ca005d802e805d613f2017580ba8063e052a018f84ca8063e0312068680bac34cc02eb004f00bac10ec02eb016900bac0a8402eb04bb00bac239402eb047f00bac19e402eb000300bac126c02eb023100bac09ec02eb09f300bac17ec02eb049900bac007c02eb005d00bac27e402eb016b00bac123c02eb076700bac0f3402eb02bf00bac05bc02eb001100bac04d402eb047b00bac19d402eb0b7900bac0a4c02eb02cd00bac0b5c02eb017500c7c2b04031f068f00c7c20b4031f0aef00c7c0acc031f021500c7c31b4031f029900c7c1eac031f0cc300c7c1d2c031f0a7300c7c1284031f041f00c7c03bc031f028b00c7c19f4031f086300c7c10940c4501758699805d609760175823f805d608f60175851d805d600060175824c805d6026a0175824d805d613f201758150805d604620175813d805d613e601758472805d60bf60175833c805d60ece0175800f805d605ae0175833a805d6196201758640805d61052017580ba8063e0b12018f833d8063e194a018f85e18063e01020cfa80bac34cc02eb000300bac126c02eb023100bac09ec02eb018900bac166402eb023d00bac320402eb02d700bac126402eb0cb100bac14bc02eb029300bac27cc02eb067500bac05d4031f0a5300c7c0114031f025104f24062603820189811b8062613d6059a80bac34cc02eb027b00bac000c02eb049b00bac320402eb02d700bac126402eb0cb100bac14bc02eb029300bac08c402eb09f300bac0b5402eb067500bac166402eb023d00bac27ac02eb004500bac279402eb045100bac113c02eb025100bac167402eb0a8f00bac2b5402eb01bd06bf401160876004582d68011604de004580eb801160f0e00458210801160c0602008008c34cc002300030008c126c002309f90008c0afc002304bb0008c11fc0023047b0008c1d9c002304990008c007c002302930008c09ec002302310008c0b5c002306750008c1f8c002307ed0008c342c002302610008c05c4002300110022c1a3c008b082d0022c0acc198500118699800460fae001183f1800460fde0011800f8004605260011813d800460936001181188004605ae0011824180046196200118640800461646001180e0800461052001183e9800460952001182cc800460022004584098011604a20045815b8011613d60045801f80116008a017580bb805d60102017584f2805d60fb201758158805d6147201758353805d6110601758160805d6149604da80b9c120c02e7048700b9c1ab402e708a50074405c61a660171824d805c60cea0171814a805c61646099480b7c0ebc02df03b100b7c272402df008902ec405ae1a66016b83b3805ae0932016b833a805ae16f2016b8149805ae0936016b8241805ae090e016b8355805ae1576016b828a805ae0fde016b85bf805ae01d2016b814a805ae164609948074c145401d307ed0074c21b401d300450074c03a402d706a900b5c33d416a5005d813d80176185a005d802e802a202d30d3300b4c013c02d3029300b4c09ec02d3000300b4c126c02d3023100b4c0a8402d302cd00b4c27cc02d302d700b4c362402d30c6700b4c075402d301e100b4c05a402d707e500b5c230c02d7083900b5c27e402d70d8f00b5c2ad402d7068f00b5c059c02d7014502d0405a61a6601698001805a609360169813d805a61b12016980f0805a60546016984f9805a618ce0169824c805a6009e0169800f805a6052601698118805a6059a0169816b805a60976016983b3805a608fe0169823d805a60cf60169802e805a613f201698009805a60a2a01698355805a6091e01698079805a60d1e01698416805a6028a01698468805a612d2067280a2c08c4028b027b00a2c27cc028b051b00a2c095c028b09e500a2c3624028b0d1100a2c279c028b057d00a2c1964028b021700a2c10ac0c3500f38699803ce093600f38118803ce04f600f384f9803ce0a3600f3812b803ce13ca00f3815e803ce058600f386c4803ce03c200f380ea803ce054600f38633803ce054200f3824c803ce05ae00f3833a803ce196200f38414803ce001e00f3803b803ce00d600f3855c803ce1b1e0ab4803bc23bc00ef008b02b74004e1a66001380018004e0936001384fc8004e04f6001386c48004e03c2001380ea8004e0546001384f98004e18ce0013824c8004e009e0013800f8004e0526001381188004e05420013816b8004e0cea001382418004e090e001383f78004e0fd2001383eb8004e0fda001382548004e0ff2001385bf8004e00260077850b801de1b1e0077814a801de156a00778429801de193600778347801de105a00778022801de0102007780a2801de05660077855e801de079e00778634801de14720077839c801de139200778531801de056a04d6802ec34cc00bb0499002ec0b5c00bb02d5002ec19d400bb0483002ec121c00bb099f002ec1ef400bb0209002ec145400bb06ff002ec2b5400bb0a53002ec1aac00bb0b7f002ec123c00bb06b9002ec060c181d004f86998013e04f6004f80018013e0936004f81188013e0542004f81668013e13e6004f824c8013e004a004f84fc8013e009e005d802e801de00e60077803b803ce090a00f38637803ce118600f38244803ce054600f382c4803ce052a00f3828a803ce0bf600f38355803ce091e00f3805e803ce05be00f38193803ce0cd200f381a1803ce017200f3823f803ce02d200f3823d828ea00ef0d33003bc09ec00ef02a1003bc126400ef049b003bc0b5c00ef0675003bc12ec00ef0767003bc199c00ef047f003bc239400ef0019003bc02f400ef047b003bc19e400ef048f003bc0cf400ef0337003bc209400ef03cd003bc1aac00ef0bdd003bc34a400ef050d003bc143c00ef0515003bc206400ef03d3003bc1fb400ef0a6b003bc00fc1815) (ReplayFast.packedGroup 3 0x6100bac243c02eb047700bac302402eb068f00bac20b402eb02b30661405a61a660169824d805a605ae0169833a805a60f7a016983f1805a61a16016984fc805a604f601698118805a613e601698633805a61426016980ea805a60ff20169850b805a61b1e0169855a8059a00bb0d33002ec000c00bb0499002ec013c00bb001f002ec19d400bb0b79002ec09ec00bb049b002ec08c400bb02a1002ec27cc00bb0483002ec121c00bb0169002ec017402eb048500bac1f3c02eb084700bac1f9402eb089f00bac31bc02eb08c300bac122402eb0b7f00bac0a8c02eb029500bac145402eb06ff00bac17ec02eb06ab00bac123c02eb0ce900bac05f402eb017700bac060c02eb05bb00bac35d402eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d7002ec19d400bb005d00bac0a9c02eb091100bac030c02eb037100bac0b9402eb048f00bac1aac02eb0abb00bac145402eb048900bac1ef402eb07e900bac1f8c02eb07ed00bac121402eb09f900bac342c02eb04bb00bac05c402eb02a300bac11fc02eb047b00bac05a402eb034f00bac162402eb05fb00bac21b402eb025d00bac0afc02eb) (ReplayFast.packedGroup 1 0x2ec34cc00bb0003002ec126400bb004f002ec007c00bb0293002ec09ec00bb049b002ec08c400bb02a1002ec27cc00bb))))
def a13 : List (Nat × Nat) := [(8,0x1ac0cbc0fd07883a41c80e106a030017809004001fc07c03001780a404401f), (9,0x6b02e803f81fa0f107203841a80c0054824010007901f00bc05a011), (34,0x4001fa0ee075836819e0bb056827813803a), (39,0x3f81fa0f1072038418009004001e405e01e), (46,0x3f81fa0f107203841800bb04802000f202f), (59,0xfe06c02780f806002f01680a801c00c), (116,0xe0465d2aa07140dc05e02780f806002f014808003e011), (121,0x2e807141fa0f107203841800a904c82400fe03e01780b402200e), (162,0xfd07c03c41c80e106c835019e0c505d82dc152098), (180,0xd601c507e83c41c80e106002f81760b705702a413c090), (181,0xed465e0e284001fc0e106f030012003e01800bc05201f), (183,0x6801f00e006002f014808c03e011), (184,0xd6065e0e284001c20de0600278120021), (185,0xe0465d2bf07140dc05e02780f806002f014808003e011), (196,0x4001fa0e106f03641a0099)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef824d803be115a00ef8244803be090a00ef825d803be08fe00ef823d803be0f7a00ef84fc803be093200ef8171803be0fda00ef83eb803be0fd200ef83f7803be003200ef8433803be054200ef84f9803be05ae00ef8079803be01de016b8153805ae101a016b85f9805ae180e016b8686805ae1426016b814a805ae0602016b818c805ae06c2016b81e7805ae1a42016b84a5805ae005a016b8147805ae134a016b82bb805ae0506016b814582b2201df0d330077c123401df06750077c120c01df04870077c210401df09810077c1aac01df0d2f0077c060c01dd00f38699803ce0cea00f38246803ce0d5600f3828a803ce0f7a00f3824d803ce054600f38047803ce06c200f3821b803ce13ea00f3866c8141a01df0d330077c0a6c01df048d0077c1aac01df05150077c122401df04850077c12ec01df047f0077c219c01df06750077c120c01df04870077c16ec01df0a970077c0a7401df03610077c1b9401df01e10077c10dc01df0cd905dd400161a660005800180016093600058118800160542000581668001613e60005824c8001605ae0005833a8001604f600058002803be0c4e00ef8124803be16be00ef8153803be002200ef8027803be00ca00ef825d803be0ece00ef802e803be08fe00ef8472803be003200ef8149803be08f600ef833c803be0bf600ef82cf803be057e00ef861b803be03ee00ef8134803be04ce00ef84f3803be13ca00ef8106803be04a200ef8068803be11a200ef8347803be105a00ef8159803be18da00ef8661803be094200ef8077803ce0cfa00f3868d803ce0ab208ce8068c062401a301bd02ce401961a660065816b80196093600658008801960c4e006585af8019604920065813d801960462006584f9801960fce0065863780196118600658151801960b12006582fd801961a2a00658030801960b3e006580a68156200c30d330030c121400c304890030c145400c306ab0030c126c00c30c6f0030c162400c302a30030c1f9c00c302d70030c02e401a1005d86998017604f6005d824d801760462005d8150801760932005d816b801760976005d83b38017608fe005d8472801760032005d823d801760cf2005d82fd801761056005d815f8017617ba005d86948017618ae005d8560801761032005d83d58017615de005d82bd8017614ca005d80308221a009f0d330027c0b5c009f049b0027c0a84009f00110027c189c009f0b5f0027c0a9c009f02490027c09ec009f02310027c27cc009f04990027c3624009f0c670027c146c009f01e10027c0034009f02a30027c0b0c009f02570027c0a4c009f01650027c2794009f08390027c22bc009f05990027c345c009f02170027c108c009f04270027c09d4009f0b010027c115c0b0500118124800460c4e0011813d800460462001184f98004604d60011801d800461796001182c180046001a001180088013e0c96004f82c48203a0023027b0008c113c00230a470008c154c00230a110008c181c0023068f0008c0864002304250008c10b40023044d02b5400360492000d813d800360462000d84f9800360a36000d812b8003613ca000d8457800360b36000d82cc800360382000d868c81562000b0d330002c013c000b005d0002c0014001b00bb0006c030c06f5000586998001600ba000580018001609320005802780016003e0005833a8001616f20005813d8001609360005824180016090e0005800280036001a00118242800460f9e00118423800460fca0011844f8004618de00118461800460912001185bf8004605460011814a800460a2a0011835580046091e001186748004602fa001180c1800460b76001186ba800460bc600118615800461476001184178004608f6001184418004608fe001185f3819a2001b0d330006c0014001b004f0006c0a4c001b02a10006c0174001b058f0006c000c001b04990006c007c001b06750006c2de4001b027b0006c126c001b02310006c0b34001b09f30006c0b5c001b06830006c12ec001b07670006c199c001b047f0006c2394001b047b0006c19e4001b05fb0006c0f34001b02bf0006c05bc001b000d0008c27e40023016b0008c123c002301350008c004400cb0a3b0032c004c00cb08290032c32c400cb08f90032c2b0400cb082d0032c0acc00cb02150032c2bbc00cb074b0032c29cc00cb02990032c1eac00cb028b0032c212400cb08d104b44004e026a001381498004e0542001386388004e0092001380328004e010e001386238004e121e0b708008c34cc002302a10008c000c0023049b0008c08c40023027b0008c27cc002304bb0008c2394002305fb0008c11fc002306790008c0b5c002306750008c1f8c002300110009c342c0027043d02c4400361a66000d813d800360932000d824d8003605ae000d80ba802a2000b0d330002c0174000b00030002c1264000b004f0002c007c000b02930002c09ec000b049b0002c08c4000b02a10002c27cc000b06750002c120c000b04870002c3624000b0c670002c146c000b01d50002c0784000b02a30002c095c000b09e50002c0af4000b00050006c1214001b07cf0006c211c001b07e50006c227c001b08c30006c20e4001b04890006c2dfc001b09f90006c0a54001b0d8f0006c1454001b0ab50006c1aac001b068f0006c123c001b0a350006c33a4001b017d0006c060c001b07390006c35d4001b0be7017b400161a6600058001800160936000581188001604f6000584f9800160a3600058161800161b12000581518001603c20005802e8001609320005802780016003e000581498001605420005816b8001605aa0005833a80016090600058243800160976000583b3800160cce0005823f800160dce0005823d800160cf6000581e88001602ea00058009800160a2a0005851d800160d560005824780016026a000584778001600ee000580798001612ce0005804180016000a000d80068063e11a2018f84168063e079e0b3a80bac343c02eb080700bac20a402eb029500bac00c41991) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x50016c1234005b06ab0016c000c005b05150016c1f5c005b04990016c1a74005b049b0016c1ef4005b09f90016c1fbc005b08410016c1224005b04850016c0b8c005b07ed0016c2604005b00190016c219c005b002d001fc0cd4007f00c3001fc34bc007f0183001fc34b4007f0295001fc2654007f004d001fc0c64007f0761001fc3494007f040f001fc279c007f036f001fc08dc007f078f001fc13ec007f034d001fc090c007f0b2b0283400b61a66002d8003800b6000a002d819d800b6091a002d8355800b60a2a002d8244800b6090a002d825d800b608fe002d823d800b6104a002d823c800b60006002d824c800b60cea002d8241800b6090e002d83f7800b61082002d8171800b60fda002d83f1800b61302002d800c800b610ce002d8150800b60936002d84f9800b605ae002d8456800b601de002d81a6800b611ca002d81e6800b601e6002d8153800b617e6002d8603800b61a1a002d814a800b60602002d8560800b60632002d8436800b618da002d81d3800b6007e002d8016805ae0d9e016b837c805ae0b6a016b8145805ae0d22016b82d1805ae051e07368079c34cc01e703cd0079c145401e707d70079c1f8c01e707bd0079c1fbc01e7049b0079c0b5401e704830079c121c01e70d2f0079c05dc01e7017f0079c060c01e701850079c21b401e70d050079c0a5401e702030506403be1a6600ef8001803be0cea00ef8003803be000a00ef8246803be0d5600ef828a803be0fc6) (ReplayFast.packedGroup 0 0x16c34cc005b06750016c120c005b04870016c001c005b))))
def a14 : List (Nat × Nat) := [(2,0xfd07883901c20c004802000f202f), (6,0xff07e83e01e20e4070833c18a0c005702a413c090), (8,0x7f83f41f00f1072038419e0c506002ec15c090), (9,0x6362aa01fc0d004f01f00ec06002f014807c03a011), (22,0x1e20e406002ec12008003f81f00f202f), (39,0x7141fe0fd07c03c41c80e106002a412002f), (46,0x65e0e283fc1fa0f107703841800a804800f805e01e), (48,0x32f87142000ff07e83e01e20e406f03501800ba05702a013e090), (50,0x32f87141fe0fd07c03c41c80e106002b8150090), (104,0x2000fd07b03841bc0d7068031816e099)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf180d1803c618b600f1815b803c601e200fb82ba803ee0a2a00fb836e803ee050200fb8355803ee091e00fb8086803ee01e600fb823d803ee08fe00fb825d803ee0cd200fb8423803ee113200fb86c1803ee031608c68079c20a401e7082d0079c0f3c01e703a70079c03e401e705b50079c044c0bb900f18699803c6093200f1824d803c60cea00f18244803c60d9e00f18242803c6097600f18333803c608fe00f1823d803c6105200f18416803c6079e00f181d3803c601f600f18047803c6196a00f18140803c60b6a00f18089803c602f20bee8063c09cc018f026d0063c316c018f09e70063c083c1141008f86998023e0cea008f83eb8023e0fd2008f83f78023e0932008f82418023e090e008f82478023e0726008f81c68023e1576008f84218023e122e008f808e82e2a009b0d330026c0b34009b04990026c0b5c009b02d50026c19d4009b04830026c121c009b07e50026c1ef4009b020b0026c12ec009b06670026c1454009b06dd0026c294c009b0ab90026c2f1c009b047f0026c1aac009b05430026c2dfc009b047b0026c123c009b00bd0026c04dc009b05c90026c062c009b018d0026c15e4009b00f90026c03dc009b082d0026c2fe4009b0b170026c0a541849000f86998003e0006000f824d8003e13e6000f81198003e03ca000f842f8003e04a6000f84f28003e04aa000f816b8003e1912000f813b8003e04be000f81508003e059a000f824c8003e0cea000f82978003e0876000f85ff8003e04de000f80038003e16aa000f814a8003e001e004d80268023e0c9a008f80ec8023e011e00c7836e8031e018e00f183f3803c60ca200f18513803c6097600f1823f803c601de00f1823d820aa01df02d70077c0b5401df0a8f0077c145401df06ab0077c123c01df0b790077c33a401df018b05d74031e116600c780f28031e16aa00c781198031e13e600c784538031e087e00c784508031e0aea00c781138031e036200c786668031e085600c782128031e084200c7846b8031e188600c782048031e0b4200c7852d808aa011f0d330047c0b5c011f08b30047c10ec011f052f0047c126c011f02330047c0794011f085f0047c0954011f0c890047c09dc011f06750047c1f8c011f0bad0047c1fe4011f0cb50047c229c011f08a10047c1634011f02270047c10d4011f0ccd0047c10ac011f04210047c235c011f0c430047c1024011f05a10047c296c0455008186998020609320081816b8020605aa0081833a8020609060081824380206065e0081819b80206104e00818415802060652008185c180206021a0081823d80206018e008180788020601ee0081823f802060f6a008182f08020609760081808e8020602b20081844080206111a05be8026c27cc009b02330026c0794009b085f0026c094c009b09e50026c09bc009b02550026c3224009b025f0026c361c009b08730026c10fc009b022903d6400b6026a002d836e800b6003e002d82dd800b61276002d80c1800b6023a002d80a8800b60b8e002d8611800b60eee002d81f081a82001f09f30007c08cc001f01e50007c217c001f02530007c2794001f026f0007c0954001f01b50007c27a4001f07ad0007c10fc001f0d550007c361c001f021b0007c0764001f022b0007c083c11410007822e8001e088a065a8002c34cc000b02a10002c000c000b04990002c126c000b06750002c120c000b04870002c139c000b00070002c08c4000b00050007c0b8c001f048d0007c219c001f06ab0007c2604001f05150007c1224001f07ef0007c1ef4001f07e90007c1f8c001f04850007c2104001f04bb0007c11fc001f047b0007c00b4001f02790007c35ac001f00190007c0de4001f000f0026c0d34009b003f0026c21b4009b00810026c2d34009b02a70026c02dc009b08ab01b7400fe1a66003f813c800fe0936003f83de800fe13f2003f83f1800fe05ae003f814a800fe184e003f859182062001f0d330007c09e4001f048d0007c1aac001f05150007c1224001f04850007c12ec001f04990007c19d4001f04830007c121c001f07ef0007c2104001f07e30007c1fa4001f07bd0007c2604001f08670007c126c001f02310007c0a84001f09f30007c0b5c001f04e70007c146c001f0c010007c0b0c001f03610007c1b9c001f000f001fc2d34007f09af001fc0a9c007f08ab01b74003e1a66000f833a8003e091a000f83558003e0a2a000f83f18003e0f7a000f84338003e0932000f824d8003e05ae000f80408003e0116000f803a8003e0ade000f814a8003e001e003f861380c6200330d33000cc0a8400330675000cc1234003306ab000cc1454003307e3000cc1ef400330489000cc1214003304bb000cc126c00330231000cc09e400330d6b000cc0cec0033047f000cc11ec00330825000cc11e4003309f9000cc126400330483000cc121c003307ef000cc2104003307d7000cc1fa400330981000cc0b8c00330019001fc0bac007f0391001fc219c007f02d7001fc2f2c007f0c13001fc2d24007f036f001fc0a9c007f0335001fc05c4007f0805001fc05cc007f0d1f001fc0d34007f0cb1001fc3014007f0319001fc0d84007f0977001fc021c1455002d8699800b6000e002d8002800b6091a002d8355800b60a2a002d8244800b6090a002d825d800b608fe002d823d800b60006002d824d800b60cea002d83de800b613f2002d824c800b60906002d8243800b60fde002d8420800b60fae002d83f1800b60fd2002d84c0800b605c6002d800c800b610ce002d8150800b60d06002d81cb800b60d3a002d8016800fe06f2003f805e800fe0f5e003f8681800fe02f6003f80bc800fe02fa003f80c3800fe0546003f8047800fe11c6003f81b0800fe007e004d8619801361a46004d846882e7a007f0d33001fc0de4007f048d001fc1aac007f0515001fc1224007f0485001fc12ec007f047f001fc11ec007f0867001fc19d4007f0319001fc0f4c007f0023001fc0c04007f0819001fc0f3c007f08ff001fc1b4c17e9) (ReplayFast.packedGroup 3 0x58f0040c0a54010304990040c19d4010304890040c1f8c01030bad0040c1fe4010304850040c1284010308a70040c163401030bc10040c12ec010306670040c10d40103047f0040c1b9c0103047b0040c020401e308290078c2de401e3001f0078c1e5c01e300310078c234c01e300f702364031e1a6600c780018031e05ae00c7824d8031e03ca00c786448031e04ee00c784f98031e046600c7842f8031e057e00c7812a8031e04a600c784f28031e058200c780078031e009a00c785aa8031e052a00c781508031e059a00c7824c8031e05aa00c780da8031e13d200c780e48031e039600c783d68031e087e00c781568031e130e00c7810d8031e11be00c781158031e018e00f186c3803c60c1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa3b007dc126401f7010d007dc04d401f706ff007dc145401f702a1007dc19d401f7002d007dc1b9c01f70667007dc1f3c01f7089f007dc35dc16c500f18699803c6059a00f1824c803c605ae00f1816a803c6097600f18334803c6108e00f1844c803c61b0600f180c58231a01030d330040c0a84010302d70040c126c01030c890040c09dc0103) (ReplayFast.packedGroup 0 0x1f70d33007dc1b7401f700f1007dc11fc01f7067b007dc11ec01f7))))
def a15 : List (Nat × Nat) := [(2,0x78839018009004001f00f202f), (3,0xfe07e83e81f00e006a83141800bc), (7,0x3f41e20e407003001760a904882000f202f), (12,0x7141fe0fc07883901c20c005d82400f802f), (22,0x358997438a0e004001fc0f206802f013c07c03001780a804001f), (31,0xd6065d2e807141fe0f10720384042011), (38,0x38a0fe07003541900c005d02a412208003c81a80d002f), (64,0x6b00e283f41e20e006403001740a9050827812208003c81a807c02f), (71,0xd601c507f038018008003f01e409803e01d80c005e020), (99,0x7e83c41c80e006002a413e09104001e407c02f), (119,0x1ac4cba1c507f03501980c804001e40c806102780bc04001f), (120,0xc6a1c506002e810007f03c818407c020), (121,0xba009c04c02000f206102f0170040008), (125,0x35887141c80e006002e815808003f81e40d003e01800bc04001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67b00bbc328c02ef0bab00bbc2f040b19016b8636805ae0d8a016b8416805ae010e016b8219805ae0b86016b8145807c2026f0d33009bc1264026f0675009bc120c026f0487009bc1fbc026f0b7f009bc123c026f00fb01c6402061a660081824d80206114e008184f480206130e008186aa8020618da008184168020603960081841180206037205568017c34cc005f000f0017c1224005f04850017c12ec005f047f0017c19e4005f047b0017c000c005f049b0017c19d4005f07e30017c229c005f04990017c120c005f04870017c1fbc005f0b7f0017c1f5c005f07e90017c00d4005f02330017c0b34005f09f30017c0b5c005f02d50017c139c005f02a90017c1b3c005f00810017c1b64005f00c70017c3604005f082b0017c045c005f016b0017c12e4005f08fb0017c20c4005f09f10017c05d4005f0ca50017c217c005f025f0017c0864005f02510017c15a4005f05750017c2794005f07a70017c06c4005f026f0017c04dc005f08290017c2f44005f09350017c00bc094501758699805d60cea01758241805d6090e0175847d805d613e201758418805d609ce0175825c805d600060175824c805d6003e0175836c805d60d0601758240805d60546017580f1805d60d8a01758038805d6010e017580c1805d6183e0175847b805d607c206b680b5c34cc02d7048900b5c121402d704bb00b5c11fc02d7047b00b5c19d402d707e300b5c126402d708d300b54045e003e011782418045e090e0117836c8045e022e017580c5805d6023a017583fe805d6183e017582e3805d60d4e017582e4805d6111601758237805d607c2017581f8805d602720175809b8136a02d7082b00b5c325402d70b6500b5c22ec1051014b80c58052e023a014b83538052e170a0cfe807dc34cc01f70675007dc234c01f70499007dc007c01f707d7007dc1aac01f70abb007dc2dac183100c7823f8031e0cf200c781e68031e054200c783d58031e0ce600c7809d8031e119200c780bf8031e030600c780c28031e19fa00c7804b8031e054600c781e08031e10be00c7815f8218201030d330040c1224010304850040c12ec0103047f0040c19e4010303cd0040c11ec010304990040c19d4010304830040c121c010307ef0040c2dfc010307d70040c1fa401030c390040c126c010302330040c0a84010302cd0040c0b5c0103048f0040c0e34010306ab0040c2aec010308d30040c245c01030c190040c1ed4010301150040c047401030b6b0040c2e840103082b0040c078c0103025d0040c2eac01030afb0040c2e240103085f0040c20a40103027f0040c20b4010302bf0040c0e9c01030b450040c03e4010303c303a9400d61a6600358007800d6054200358166800d600060035824c800d605ae0035816a800d60d0600358240800d60cea003583f2800d6133e003583de800d608ba00358104800d6041600358222800d609760035828a800d60dfe0035836e800d60a4a0035856a800d614a600358330800d608fe00358355800d60a8600358258800d6059e00358135800d604de0035823d800d6091e00358253800d6006a0081814a8020615c60081833d80206011a0081803880206054e0081806180206101a0081863b80206105600818485820a200e308370038c171c00e3018305d9400d61a66003583f2800d609760035823f800d608f60035833a800d60f7a0035828a800d609320035837f800d605aa0035816b800d6041200358105800d614a60035841b800d60a86003585e3800d6133e00358157800d6009a003580c5800d61192003582e3800d60bd600358339800d6054e00358061800d6027200358415800d60d4200358552800d601ae00358416800d60f36003585fc800d601fe00358315800d6051e003583ae800d6105200358079800d6006a07028026c1ef4009b05430026c0b54009b02d70026c0824009b020b0026c2f1c009b02cd0026c30941841000f86998003e0006000f824d8003e0466000f81668003e13e6000f824c8003e05ae000f816a8003e03ca000f86448003e10be000f813b8003e057e000f81298003e04aa000f84f28003e0582000f800780136009a007185aa801c6052a0071803880206010200c7828a8031e0dba00c783558031e091e00c7805e8031e018600c783338031e0cd200c781b98031e064e00c784238031e113200c784408031e1b0600c7823f8031e039600c7809b8031e022600c780ac8031e08f600c78542820b201030d330040c0b5c0103049b0040c3224010302770040c0a84010304990040c19d4010304830040c121c010304890040c1fbc010307e90040c1f5c01030bad0040c1fe4010304850040c128401030b7f0040c0ab4010308df0040c12ec010306670040c1b9c010300bb0040c02f40103048f0040c0e4c0103038d0040c0cdc0103031b0040c2aec010306a30040c2e54010300f70040c261c010307b50040c0474010301590040c22340b7900718699801c600060071816b801c60936007180f2801c619120071813b801c613e600718119801c610be0071815f801c604aa00718129801c613ca00718160801c6001e00718026801c616aa0071814a801c609320071833a801c6018e00718040801c60a2a0071836e801c60d5600718247801c601e20071823f801c608f600718415801c600e200ef8529803ba00e30d330038c031c00e300030038c003c00e302d70038c126c00e301e50038c322400e302770038c27cc00e302330038c217c00e302bf0038c095400e302530038c279400e302c10038c013400e30b550038c0a5400e300810038c1b7400e305150038c1aac00e3048f0038c03c400e3047f0038c11ec00e3082b0038c126400e3010d0038c04d400e302cd0038c237c00e3067b0038c03ec00e3007100a5c02b40297082900a5c00c40297066700a5c0dcc0297089900a5c2204029700f700a5c04dc152900ad80d5802b6048e06b28018c007c0063010d0018c00c4015b07350056c02b40297011700a5c052c02d7017d00b5c145c17d9) (ReplayFast.packedGroup 3 0x9383cd8024e022a009380898024e02b2009386958024e0f9a009383678024e0126016b85a2805ae0786092c8017c34cc005f000f0017c1224005f04850017c12ec005f047f0017c19e4005f047b0017c000c005f049b0017c19d4005f07e30017c229c005f04990017c120c005f04870017c1fbc005f0b7f0017c1f5c005f07e90017c00d4005f02330017c0b34005f09f30017c0b5c005f02d50017c139c005f002f00b5c1fe402d704a100b5c0ab402d7025b00b5c020402d7082b00b5c2de402d7001f00b5c04dc02d700c700b5c045c02d7053900b5c107c02d70b8b00b5c2e3c02d704b900b5c23ec02d7017500b5c27c402d7085f00b5c154c02d7044f00b5c114c02d7016b00bbc023402ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9382448024e090a0093825d8024e08fe0093823d8024e0cea009380018024e0fae009383f18024e0936009381198024e13e60093824c8024e05ae009382418024e090e009386c08024e16b2009384068024e0ce6009380e48024e0396009382478024e071a009384148024e105a0093855d8024e11a60093848b8024e01f20093860e8024e074e) (ReplayFast.packedGroup 0 0x24e1a66009381538024e079a))))
def a16 : List (Nat × Nat) := [(7,0x1fa0f107203801800a904882000f202f), (23,0xd600fe07e83c41c80e006002ec12208003c80f805e020), (24,0x35887141f00d405d02000fe06102780f807602f015008003e01d), (26,0x3f41e20e407003541800bb04882000f202f), (38,0xcba1c50b0035410007f03c818409e020), (56,0x3ab1c0cbf455405602a010007f03d01900bc04f01f00c005e004), (64,0xba01c507e835019a0bb04f824410808003c8124052020), (73,0x6b007f03f41e20e407003501800bb057027c12208003c80fc052020), (86,0x3f41e20eb067833413a091), (99,0x31a03f41e20ee06802d815008003f81e40dc05e027811407c02f), (119,0xd6265d0e283f81a80cc06402000f206102780bc04001f), (125,0xed46b00e283801a80c004001e40dc06101f00bc04001f), (139,0x32e87142c20e004001fc0f206e032015009e03e01780a404001f), (155,0x6b00e283f81c00d406002000fc07901f00bc04001f), (165,0xd5e16104001fc0dc06402780f806002f01680a403e004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698244801a6090a0069825d801a608fe0069833c801a609360069833a801a60fc600698453801a605420069816b801a613d2006985ac801a612fa006980e2801a606e2006983d5801a60aae00698486801a6051600698367801a60132006981de8193a005f0d330017c00d4005f000f0017c0b34005f00030017c1264005f02d70017c0b54005f06830017c1204005f047d0017c00bc00d305150034c1bf400d306dd0034c1aac00d3048f0034c04d400d3010d0034c01a402ef02a700bbc030c02ef00c100bbc05dc031f082b00c7c0c7c031f081f00c7c209c031f032500c7c11ec031f041f00c7c11fc031f04bb00c7c211c031f089900c7c360c031f011900c7c046c031f011d00c7c0564031f018f00c9c1a040327012b00c9c1e6c03270c2f00c9c22540327050d00c9c0b2c032701bd00c9c10cc03e5018f86998063e0932018f823d8063e08fe018f825d8063e113e018f83da8063e0936018f83f38063e114e018f81198063e059a018f84f98063e05ae018f816a8063e0d06018f82408063e0552018f83db8063e031a018f80f18063e04ba018f86518063e1756018f842f8063e09c2018f82c68063e042a018f81288063e19da018f82148274a031b087f00c6c12fc031b008d00c6c2494031b088100c6c01ac031b012d00c6c16f4031b056f00c6c015c1a9d01778699805de00060177824d805de0466017784f9805de0d06017780bb8063608f6018d823f806360986018d825d806360fce0d8080bbc34cc02ef000300bbc0b5c02ef049b00bbc27cc02ef023300bbc2d6402ef01cb00bbc072402ef01b500bbc126402ef010d00bbc19d402ef0a3b00bbc20a402ef082d00bbc05dc031b04bb00c6c11fc031b067300c6c19e4031b0d8100c6c1944031b054500c6c1eb4031b0bc700c6c078c031b079b00c6c19ec031b07f50601405de1a66017781d3805de01f2017781e7805de00060177824d805de13d20177824c805de021a01778166805de13e60177816b805de05aa017783f3805de108e0177844c805de1b06017786c0805de1a560177808a805de0226017781a0805de0516017782da805de120e017782bb805de14ba017783db805de051e01778004805de020a07d88034c34cc00d3002f0034c1b7400d300030034c126400d305150034c1aac00d3048f0034c043400d301350034c00d400d3000f0034c126c00d302330034c27cc00d302d70034c0b5400d306750034c024c00d304bb0034c11fc00d300c70034c11ec00d306790034c0f3400d301770034c20ac00d3001f0034c04a400d3006900c6c308c031b018b00c6c0474031b015900c6c171c031b088b00c6c0fc4144901298328804a60a8a00ee8034c34cc00d300030034c126400d300350034c00bc00d306dd0034c145400d306ab0034c123c00d300930034c12ec00d3047f0034c11ec00d306750034c126c00d302330034c0b5400d309f30034c003c00d301350034c043400d300c70034c05dc00d3082b0034c007c00d306790034c0b3400d302d70034c229c00d3017b0034c10fc00d3025b0034c063400d3002d0034c078c00d30ca30034c2eac00d30bc102c6400b605aa002d816b800b6019a002d823f800b60cf2002d8094800b6079a002d823d800b61476002d836e800b6021a002d833d800b600d2002d8046800b2031b013500c6c225c031b018300c6c331c031b088b00c6c19ec031b029d037a405ee1a66017b8001805ee0932017b836e805ee0a2a017b8355805ee091e017b8049805ee0976017b823f805ee08f6017b8415805ee003e017b8007805ee0cf2017b81e6805ee1476017b816a805ee0936017b84f9805ee0466017b809a805ee021a017b8063805ee059a017b816b805ee0cea017b80bd806360252018d806680636031a018f80168063e1116018f81518063e011a018f80438063e194a018f833d8063e0eb2018f812f8063e1756082880c6c11fc031b047b00c6c20ac031b023300c6c27cc031b029d00c6c01a4031b01e300c6c0974031b0ca300c6c2eac031b091300c6c2414031b085f00c6c1634031b042900c6c085419d90069800f801a608fe0069833c801a6026a00698150801a60cf600698557801a612de0069803480636010e018d852e8170a02f70d3300bdc000c02f7049900bdc11ec02f7082b00bdc007c02f7000f00bdc19e402f7051500bdc1aac02f7048f00bdc04d402f7049b00bdc08cc02f702cd00bdc27cc02f702d700bdc225c02f7018300bdc331c02f7088b00bdc19ec02f7029d00bdc078c02f7025d00bdc328c02f70bab00bdc244c02f7090500bdc217c02f7058d00bdc10a402f702150676405de1a660177836e805de059a0177824d805de13e60177816b805de05aa017786c0805de0ca2017782a2805de144e01778547805de178e0177844b805de03160d7a8049c0b34012702d70049c0b54012707cf0049c211c012708990049c360c0127018b044b400be1a66002f801a800be0876002f8007800be0006002f824d800be0466002f8150800be059a002f84f9800be0932002f833a800be0912002f83f7800be0fd2002f83f1800be090a002f8453800be0976002f823f800be08f6002f833c800be005e009381538024e012601778415805de16f201778061805de122201778247805de071a017781b8805de0d5601778469805de083e0177860c805de022a0177808c805de02360177808e805de02b2017780bb805ee070e017b8367805ee08ce017b8541805ee0f36017b8617805ee105a017b8165805ee0866017b8393805ee1136017b85ae805ee0bfe022a80bbc34cc02ef048f00bbc2aec02ef038d00bbc126402ef047b00bbc20ac02ef001f00bbc19d402ef048300bbc121c02ef0b7f00bbc05d402ef067b00bbc023402d501758699805d610560175824d805d6114e01758119805d605ae017580f1805d604ba017585d5805d609c201758414805d6050a017585bd805d6020a07d880b5c0ecc02d709d100b5c01ac02d7012d00b5c16f402d7056f00b5c015c1a9d) (ReplayFast.packedGroup 3 0xb004cc1b64013300c7004cc36040133082b004cc007c01330069004cc12e4013308fb004cc20c401330b41004cc27c401330183004cc022401330071004cc172401330925004cc04e40133097f004cc057c0d6d00698570801a611760ada8005c34cc001704890005c1214001704bb0005c11fc001706790005c2b8c0017067b0005c0ecc0017008d0005c11ec001706750005c1f8c001707e90005c30e4001707ef0005c0a54001702a10005c1264001704830005c121c0017048f0005c0e3400170abb0005c2e84001700890005c022c001700a30005c27440017006b0005c01a400170ae10005c2b6c0017040f0005c23f4001706170005c12a4001704a30005c04b40017000b02b7401a61a66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf004cc122401330485004cc12ec0133047f004cc19e401330003004cc00bc01330ae3004cc19ec013303b3004cc0234013303cd004cc11ec01330499004cc19d401330483004cc121c013307ef004cc2dfc013307d7004cc1f8c013307e9004cc00d40133049b004cc08cc013302cd004cc27cc013302d5004cc139c01330683004cc12040133) (ReplayFast.packedGroup 0 0x4cc34cc0133))))
def a17 : List (Nat × Nat) := [(5,0xd601c507f03f41f00ee07003501a00c005d82a012207e01f00e005e021), (22,0x3589974c681c507002b015008003f81e40ca04f01f00bc04001f), (23,0x7f03f41e20e4070030017609104001e405e020), (52,0x2e802ec16e09e04882100c2021), (73,0x358997c38a0e406a02000fe079030813c07c020), (76,0x6b007f03f41e20e4070030017609104001e407c02f), (148,0x6b132e87141fc0d404282000f206102780bc04001f), (181,0x357955025c12c09403f81f007e037019009a03001780b405200e), (186,0xba05540e284701fc0fd07c03c41c00d406002f81760b705682781220840308134040004), (189,0xd620fe07e83c41c80e006a032418009e048823810007902a00f805e020), (198,0x32f97e8ba25540e284b825812805602a00f206e02680bc05200e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf783f4803de0fc600f783eb803de01ae00f78242803de055200f78652803de097600f78367803de054600f7823f803de0ce600f783d5803de08f600f7833c803de0cf600f781e5803de105600f781d9803de003e00f78070803de097200f7847d803de05d200f78418803de13e200f78422803de106e00f78045803de19f200f784c6803de0a3e00f781de803de00d6053a8070c0a5401c3043b0070c2b8401c30adb0070c29a401c3040f0070c2ca401c3061704504031e1a6600c780018031e05ae00c7824d8031e005e00c7801d8031e054200c784f98031e006a00c784f68031e182200c7813b8031e166e00c785cb8031e059600c781538031e156200c780078031e059a00c7824c8031e05aa00c783418031e090200c78063803860dba00e18070803de08f600f7825e803de097e00f7823f803de098600f78046803de097600f7802a803de123a00f78423803de113e00f7844c803de0e4200f785db803de011200f7808e803de121a00f7842b803de08c600f7807f81eda01c30d330070c1bfc01c305150070c0a8401c304990070c0b5401c306750070c28ec01c3082b0070c2cfc01c3001f0070c038401ef04bb007bc11fc01ef0673007bc1eac01ef0679007bc19ec01ef03cb007bc0ecc01ef008d007bc247401ef0837007bc263401ef05e3007bc2b6401ef03bd007bc021c01ef0089007bc022c01ef039f0684403861a6600e1824c803860cea00e1859f803860dba00e1837f803860a2a00e1816680386093600e183e780386113e00e1844c8038618de00e1841b8038601c200f78151803de16c600f78043803de023a00f7860f803de10ae00f781ee8118a018f0d330063c000c018f02d70063c126c018f002f0063c00ec018f02a10063c27cc018f00350063c27b4018f0c110063c09dc018f0b370063c2e5c018f02cb0063c0a9c018f0ab10063c003c018f02330063c0b34018f04990063c0b54018f06750063c120c018f04870063c139c018f06830063c1204018f04890063c1fbc018f07e90063c1f5c018f04850063c12ec018f047f0063c19cc018f07ab0063c11ec018f06790063c19ec018f03cb0063c20ac018f008d0063c0ecc018f0b3f0063c007c018f00d70063c031c01ef04b9007bc23ec01ef0831007bc27c401ef0bb3007bc20dc01ef0087007bc022401ef008b007bc263401ef03bd06844031e1a6600c782448031e090a00c7825d8031e0ce600c781e58031e08fe00c7823d8031e093200c7833a8031e11a600c7827b8031e018e082c806bc34cc01af049b006bc1fe401af0919006bc113c0aa500c786998031e093600c783f18031e114e00c7821d8031e05ae00c781548031e033600c783678031e013200c784148031e039e00c785348031e0ace00c78594828ba01330017004cc0f5401330c95004cc1b0c0133011f004cc0efc012d002f8699800be006a002f8001800be0a5e002f8007800be0936002f8119800be0542002f84f9800be0932002f816b800be05aa002f8341800be0902002f823e800be005e0099814a8026615c60099804c8031e0a2a00c7836e8031e0d5600c782478031e018e00d781538035e018600d780608035e16b200d784158035e063e00d784138035e064200d781928035e08f600d7843f8035e011a00d7820f8035e08fe00d7825d8035e108e00d7844f8035e113200d782568035e0f6a00d7806b803de055200f780bb803de030a00f783db803de10ee00f78177803de023a00f786b7803de116e0a70806bc34cc01af0899006bc211c01af07e7006bc043401af0135006bc126c01af0233006bc0b5c01af02d5006bc10fc01af0681006bc096c01af0a83006bc04ac01af00f7006bc063c01af0119006bc048c01af0159006bc253401af0925006bc225401af0a87006bc220401af00d703424063e0bbe018f84428063e056e018f83b18063e0356058680c2c34cc030b049900c2c1454030b06ab00c2c123c030b00c300c2c209c030b082b00c2c11ec030b047f00c2c12ec030b089f00c2c1ed4030b084700c2c12b4030b089900c2c0304030b032500c2c107c030b031f00c2c0a9c030b013500c2c2b8c030b029500c2c14bc030b02a100c2c0b5c030b02d500c2c1a0c030b048100c2c11f4030b02a900c2c1edc030b017700c2c21dc030b02ef00c2c35bc030b08b700c2c29c4030b011900c2c046c031901778699805de08ce0177824d805de10560177823d805de08fe0177825d805de0fce01778453805de054e0177821d805de1ae2017780cd805de09fa017782b3805de08160177820682da2018f0d330063c000c018f04990063c0434018f01350063c2b8c018f02950063c126c018f09f30063c1a0c018f04810063c04ec018f00c700bbc11ec02ef04bd00bbc12fc02ef047f00bbc023402ef04bb00bbc1f3c02ef084700bbc227c02ef089300bbc060c176d00c786998031e000600c7824d8031e13e600c7814a8031e15c600c7824c8031e021a00c7809d8031e026a00c7837f8031e0a2a00c781198031e05ae00c7816a8031e0d0600c782408031e147600c785708031e15b600c7854c8031e187a00c781518031e018e0177825d805de0f9e01778423805de113e01778449805de03060bb2809dc34cc02770499009dc04d4027706ff009dc14540277049b009dc08cc027702d7009dc0b5402770683009dc1204027701b5009dc27a402770b59009dc2c9c02770923009dc0714027700c7009dc155c027704bb009dc0a2c027707cf009dc211c0277089f009dc224c02770183009dc06140277015f009dc2ecc02770a3b009dc20bc0277047b009dc130c02770055009dc04ec0fe1015f86998057e0936015f81198057e05ae015f81518057e130e015f842f8057e1196015f810c820e201330d33004cc00bc01330295004cc0a8401330003004cc126c013309f3004cc19d401330489004cc1f8c01330485004cc12ec0133047f004cc11ec0133009900afc0a9c02bf0bf300afc20ac02bf00c300afc244402bf038d00afc01a406e1) (ReplayFast.packedGroup 3 0x9785cb8025e054e009781658025e018e0097807b8025e0a2a0097837f8025e0dba0097808f8025e08f60097825e8025e097e0097823f8025e0986009781e68025e011a0097825d8025e00aa009783e78025e113e009785db8025e0112009780458025e0146009784868025e0eea0097804b8048e0f6e0123828f8048e077a01238035826f2023f0295008fc10ec023f0ae1008fc2b6c023f0a69008fc103c023f09e7008fc185c023f0449008fc1134162100f78699803de05ae00f7824d803de007600f78150803de13e600f784f6803de182200f7813b803de166e00f785cb803de059600f78153803de156200f78166803de093200f7833a803de090600f78243803de09ce00f78244803de0fde))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x489001ac1214006b04bb001ac11fc006b047b001ac126c006b0bf3001ac2a94006b01c9001ac20b4006b0829001ac1e6c006b07f50367400be1a66002f8007800be0542002f8001800be0936002f84f9800be0932002f816b800be05aa002f8341800be0902002f801a800be005e0097813b8025e18220097801d8025e166e009784f68025e1562) (ReplayFast.packedGroup 0 0x1ac34cc006b0675001ac234c006b))))
def a18 : List (Nat × Nat) := [(23,0x1fa0f107203801800bb04882000f202f), (26,0x35807141e20ee06002f816e09f04882000f206102f00b4052020), (76,0x5b02000ec06102f014009e04d01f00e006e02d013008003e01d), (107,0x1ac0cba1c507f83f41f00f707883901900a8), (112,0x17402000fd06a032417609e04882100c2021), (123,0x1ac038a0ff07e83c41c80e006a03001760a804881e405e021), (143,0xba010007e83dc1a80bb04f02440c2021), (157,0x1ac438a0fd07883b81a80c005d82b01500a004f824410007f03c817807c02f), (175,0x65f0e283f41e20ee050027c122031)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82d0018c28ec006308290018c03e4006303a70018c34ac0063079b0018c16d40063028b0018c1edc006307030018c15dc006301050018c00240063028f0470400b61a66002d828a800b60d56002d8247800b60dba002d8017800b6001e002d8001800b60936002d8119800b60542002d8166800b613e6002d824c800b605ae002d816a800b60cea002d8078800b608fe002d823d800b61476002d8063800b61056002d8016800c603c60031821e800c604ba00318524800c610be00318453800c6022e00318049800c61946003185d5800c60cce003182c6800c61052003185e0800c60062006d8077801b600da00b18065805ea005b047f0016c11ec005b0a3b0016c19e4005b06dd0016c0434005b01350016c19ec005b002d0058c3374016300b10091c060c0247011d05ab4031e1a6600c780078031e000600c780178031e0a2a00c783558031e091e00c7836e8031e01e200c7823f8031e0cf200c781e68031e08f600c7851d8031e093200c7809a8031e093600c781198031e054200c781668031e13e600c7816b8031e05aa00c780638048e0cf6012380f18048e087a012385248048e17120123842f8048e105a0123807c8048e022e012380498048e0cce0123808c8048e0f6a012380368048e1116012380c18048e023a012380a882fb200db029d0036c01b4024709130091c0684094501198066804660196011986988046602f20896808bc0b5c022f02d5008bc110c022f0209008bc001c022f0bcf03024031e1a6600c781e68031e000600c7836e8031e01e200c7823f8031e08f600c7851d8031e059a00c7824c8031e0cea00c780588031e012600c783338031e018e011780c18045e023a011780a882fb2018f0d330063c28ec018f00030063c1264018f01350063c1b74018f02d50063c19d4018f0ceb0063c2e04018f07d10063c0e84018f0d7b0063c046c0c2100b1809a802c605ae00b1816a802c6041200b18105802c6009a00b1856a802c6023a0b808047c34cc011f00050047c00bc011f000f0047c0a84011f00030047c126c011f09f30047c1264011f02d70047c19d4011f04830047c121c011f04e70047c1224011f07ef0047c1ef4011f07e90047c1f5c011f04850047c12ac011f04bb0047c199c011f047f0047c11ec011f06790047c02c4011f082b0047c2cfc011f001f0047c02ec011f008f0063c09dc018f0ab10063c2f8c018f06e70063c19ec018f059f0063c0f44018f0c370063c07dc018f02690063c099c018f09e70063c2794018f02bd0063c0834018f00c7008bc12e4022f08fb008bc20c4022f066d008bc25fc022f09f1008bc239c022f00b304224031e1a6600c781e88031e011a00c782448031e090a00c7825d8031e08fe00c7823d8031e0cea00c783f18031e0fd200c783f78031e093200c7824d8031e05aa00c784698031e018e0117808e8045e01160117840582e2a018f02bd0063c0234018f08a70063c120c018f04870063c1efc018f088b0063c2e14018f02990063c015c018f01310063c2094018f06250063c11e4018f04a10063c2a2c018f079b0063c11dc018f082d0063c0644018f01bb02aa4023e1a66008f80028023e005e008f82448023e090a008f83338023e0976008f823f8023e08f6008f80588023e1056008f805d8023e0006008f824c8023e003e008f80078023e0cf2008f833a8023e0fae008f83f48023e0f7a008f83f78023e0542008f81668023e0936008f816b8023e0906008f82438023e026e008f80478031e106200c785f08031e02fa00c780c18031e14be00c785578031e062a00c7812e82eaa011f0d330047c19d4011f04990047c1fbc011f07d70047c120c011f04870047c2dfc011f04890047c1214011f06670047c02ec011f07bd0047c04dc011f01170047c2cfc011f04bb0047c11fc011f047b0047c0b34011f049b0047c0b5c011f02c70047c023c018f0b8b0063c0974018f0bab0063c3254105100b18699802c6000a00b18007802c6091200b18242802c6097600b1823f802c60cf200b18017802c60cce00b18150802c6000600b1824c802c6093600b1816b802c605aa00b1833a802c6052600b180588031e04ee00c7862b8031e00a200c785588031e0ce600c783d58031e0cf600c780468031e197e00c781e88031e0d5e00c780988031e026600c780718031e023a00c780458031e12fe00c7840582e2a01630d330058c00140163000f0058c1224016304850058c12ec0163047f0058c19e40163047b0058c00bc016306670058c19d4016300030058c1f5c016307e30058c1fa4016307ef0058c0a840163049b0058c27cc016304990058c120c016304870058c2dfc016300b10063c0e34018f08310063c2d1c018f00bd0063c2f84018f01830063c222c018f0aaf0063c0a74018f006d0063c244c018f01a10251402c61a6600b1833a802c60fde00b1824c802c6090600b18243802c616fe00b18244802c6090a00b1825d802c608fe00b18333802c60fae00b18163802c6122e00b180588031e0cf600c780478031e197e00c781538031e017a00c7801a80dc201630d330058c19d4016307d70058c1264016304830058c121c016309170058c234c016304890058c1214016304bb0058c11fc0163047b0058c126c016307e30058c229c016307bd0058c08cc016302cd0058c0b5c016301e30058c097401630bab0058c2e240163085f0058c20a40163082d0058c0afc016303d30058c0e9c0163079b0058c2574016306cf0058c0a04016306c30058c0a140ae9008f86998023e0cea008f83eb8023e0932008f82418023e090e008f848b8023e0fde008f85bf8023e079a008f82448023e090a008f825d8023e08fe008f823d8023e0cce008f83f48023e0542008f83738023e0cf6008f80468023e07a2008f81d98023e012e008f83278023e0bae008f83678023e1716008f8047802c6031600b1808c802c614de00b18353802c6138e00b18492802c609b205e4804bc022c012f00b1004bc2e14012f0a6d004bc209408f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31828a800c6059a0031824c800c609360031816b800c605aa00318341800c608fe00318261800c60976003183e7800c6108e0031844f800c6113200318637800c6106e00318390800c60546003184d4800c6023a003183f0800c610ae00318231800c601fe07b68016c34cc005b05150016c1aac005b06dd0016c00bc005b000f0016c000c005b049b0016c08cc005b02cd0016c27cc005b04990016c0b5c005b02d50016c123c005b010d0016c00b4006302a70018c030c006300c10018c02f40063036b0018c199c006306690018c0d0c006303270018c211c006307e50018c226400630d830018c11fc006303cd0018c06d400630b590018c2a94006309e90018c044c0063047b0018c07240063) (ReplayFast.packedGroup 2 0xdb0d330036c023400db0a3b0036c1bfc00db05150036c126400db02d70036c0b5400db04bb0036c19a400db07cf0036c211c00db089f0036c0f4400db00670036c33dc00db08370036c1c8400db00970036c047400db080b0036c1f840f6d00318699800c60dfe))))
def a19 : List (Nat × Nat) := [(22,0x35883f81fa0f1072038018009104001e405e020), (24,0x1ac4bf25540e284001fa0f106002d810007903080f805e020), (54,0xd626352e807141800ba04001e40c203e01780b4052020), (71,0x1ac01fa0f1072038018008003e01e405e020), (75,0x5d009682e80dc04f01f00f007603001780a8052004), (140,0x1ac41c80d406282000fe07902c013c08a03e01c0080032005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2770060c0a84018304990060c126c018306af0060c1eac01830c570060c031c1055005986998016600a20059857180166052a0059824d801660466005981508016609320059833a801660912005983f180166090a00598453801660976005983338016608fe00598373801660cf20059833d80166011a005981d98016607a20059802c80306011200c18045803060c2200c1832780306050a00c18367803060ace00c1814081cba00b30d33002cc11fc00b30679002cc2b8c00b3067b002cc023400b3047b002cc0a8400b306e7002cc126c00b307e3002cc229c00b307bd002cc27b400b30277002cc2f8c00b30295002cc08cc00b309f3002cc0b5c00b306af002cc0a6400b307ab002cc016401830c570060c30dc018301f70060c20ac018302690060c099c0183001f0060c279c018309e50060c16ec0183020d0060c1894018301310060c08ac018307f90060c25fc01830953056d400c61a660031814a800c6005e00318001800c60936003184f9800c6006200c1815380306019a00c1828a803060d5600c1824780306018600c1806080366017a00d983338036606d600d98193803660fce00d983f282832019b0d330066c0a9c019b02a10066c126c019b06830066c19d4019b04890066c2fcc019b04850066c32b4019b06670066c11ec019b00bb0415400c61a6600318001800c615c60031814a800c6005e00318007800c6093600318119800c605420031824c800c60d0600318240800c600360031828a800c60dba00318355800c6091e003180188033608f600cd825e8033610fe00cd825f8033608fe00cd804680336097600cd8334803360f9e00cd83f3803360fca00cd844f80336118e00cd84538033602fe00cd80c080336030600cd80c380336124a00cd859780336176e00cd844080336098600cd84f48033610ea00cd814781e2200630d330018c000c006304990018c0434006301350018c1bfc006305150018c2b8c006302d70018c0b5400630a3b0018c00c4019b047f0066c19e4019b067b0066c0f34019b00af0066c060c019b01510066c171c019b05c90066c04e4019b00cb0066c033401b30667006cc1f3c01b30847039d4033614de00cd80b180336144a06a08065c34cc019704410065c110c019707e50065c12dc019706770065c058c0ccd00af8699802be093200af809a802be0dfe00af828a802be05ae00af816a802be0cea00af85c0802be139e00af842a802be113e00af8066802be074200af8065802be17f200af8333802be0c2200af80c08225a00630d330018c000c006304990018c04d400630ae30018c0a540063049b0018c27cc006302d70018c1a0c006304810018c12ec006306690018c1f3c006307e50018c227c006308c70018c1ed4006301830018c28b4006302a30018c057c00630a9905704006e1a66001b81508006e0932001b824d8006e0cea001b82418006e090e001b82448006e0fde001b83f48006e0fc6001b82428006e16fe001b84538006e0976001b83338006e08fe001b83738006e08f6001b833c8006e0cf6001b80468006e0766001b81e88006e012e001b83088006e0bae001b83278006e050a001b83678006e0ace001b81408006e0e5e001b80448006e015e001b85c28006e1116001b85c08006e08c2001b84bd8006e1022001b800d800c6156e0031802c8264a005b0d330016c0014005b002f0016c003c005b00030016c126c005b09f30016c023c005b002d0018c00c400a3012f0028400c61a660031816b800c609360031813b800c615620031836e800c604660031824c800c60d0600318240800c6006200d9862b8036601b200dd823d80376097a00dd825f8037608fe00dd804680376097600dd8334803760f9e00dd8423803760fca00dd844f80376113200dd81e88037600ce00dd839080376186e00dd825680376176e00dd81678037604d200dd833b80376023a00dd80598037608d600dd81ee8118a01b30d33006cc126c01b30233006cc0b5c01b30277006cc2ac401b30031006cc315c01b306dd006cc126401b30675006cc28ec01b3082b006cc2cfc01b3001f006cc01b401b3047f006cc19e401b3067b006cc031c01b30087006cc047401b30c1f006cc308c01b307e1006cc0a3c01b300d9006ec30dc01bb04ad006ec09a401bb0677006ec1a6c01bb03dd006ec199c01bb08990231403661a6600d9824c8036605ae00d9816a803660cea00d9810480366041600d983ae80366171a030e8063c34cc018f03b30063c0234018f04990063c007c018f06ff0063c1454018f049b0063c0b5c018f02d50063c19d4018f09cf0063c02c4018f0ceb0063c220c018f00570063c04c4018f08370063c2204018f05190063c0f9c018f00cd0063c199c018f0bf90063c1404018f0c370063c0b3c0e01006d8699801b60932006d824d801b618ae006d8415801b6003e006d851d801b604ee006d837f801b60a2a006d8341801b60902006d825d801b60cd2006d83e7801b6108e006d83f2801b6113e006d8637801b6106e006d8256801b6186e006d8151801b6145a006d8134801b6010e006d834d819da00630d330018c1b74006302a10018c0b34006304990018c1a0c006304810018c00c400db047b0036c12f400db04bf0036c11fc00db04c30036c023400db04bb0036c19a400db06eb0036c211c00db08990036c0f4400db00670036c0eec00db06af0036c1c8400db011d0036c02cc00db0d6d0055400c61a660031813b800c60dba0031837f800c60a2a00318150800c609320031824d800c605aa0031833a800c6147600318018801b60cf2006d833d801b6011a006d81d9801b600da00c783398031e0f5600c780588031e011200c7808e8031e011600c7842e8031e124a00c783ba8031e184600c7841b8031e0e2600c7815f8031e0e4200c780358031e123200c782b88031e058600c783948031e0ade00c781ba8031e01b200c7806e8118a01630d330058c1264016306830058c1204016306af0058c199c016307cf0058c227c1765) (ReplayFast.packedGroup 3 0xd9847e8036612aa00d980cd820e2015700670055c0f44015704c30055c0eec01570ca90055c3384015700ab006cc0f8401b30881006cc21c401b30b0b006cc0f1c19b500cd8699803360dfe00cd828a8033604ee00cd815080336093200cd816a80336097600cd83338033608fe00cd83738033608f600cd833c803360cf600cd851d80336079a00cd804680336076600cd81e880336018200cd804480336011600cd805980336124a00cd8308803360bae00cd81d080336058600cd81f3803360f6a00cd82b880336106e00cd827680336057e00cd84b780336161600cd84ab803360ea206e88060c34cc018304bb0060c11fc018306790060c19ec0183008d0060c11ec01830a3b0060c199c0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5581e6801560936005583f28015613da00558150801560986005580558015600aa006f81dd801be11b6006f8569801be0fe6006f8440801be0516006f8165801be00de00ff82ab803fe0b0600ff8147803fe059e0528806ec120401bb0679006ec02ac0cdd00d9869980366093600d983f380366114e00d981198036618ae00d985708036615b6) (ReplayFast.packedGroup 0 0x5586998015601ba))))
def a20 : List (Nat × Nat) := [(13,0x6b00e283f81a00c005d02b01500a004881e407c02f), (22,0x1fa0f1072038018008003e01e405e020), (24,0x3f81fa0f1072038018009104001e405e021), (40,0xe283fc1fa0f1072030007e02f), (42,0x197cc6c5f90e285e027413609604a02000ff07702e816c0ac054028013e08e04001e40dc03e01d80c005e00e), (44,0xd601c507f83f41e20e407003001740a804881e405e021), (54,0x35898d4ba01c507f83f41e20ee06002e816e0ac05400f805e020), (87,0xd625540e284b81c80c005d02000fe07901f00bc05a029), (88,0xeac7032aa071425c0c005d02b015003e01800bc05a026), (96,0xd6265e0e284b81fe0fd07883b81800ba05602a007c02f), (99,0x6b12aa071425c10007f83b81800ba05b82b015003e01780b405201f), (101,0x35887141aa0c005d01fc0f6056), (102,0x1ac4cbc1c507f83f41e20ee06803001740ac05401e407c02f), (108,0xcbe5d00e283fc1fa0f105b82440c2021), (110,0x32f98d838a17809d04d82580ba05b02b015008003c81b807c03b01800bc05000e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1784158005e18da001781ea8005e074e0017800f8005e0d9e0017800b8011e1292004780178011e010a004780458011e0b620047806d824ba005f0d330017c007c005f08290017c0e9c005f03b30017c126c005f0b850017c2094005f04790017c2294005f0b810017c038c005f0b430017c0124005f00470017c01f4005f0cd50669400b61a66002d8001800b605ae002d824d800b604f6002d8644800b60466002d81e2800b616fa002d8166800b605aa002d8341800b60902002d823e800b6005a002f8153800be005e006f828a801be0d56006f8247801be0186006f805e801be004a006f84fc801be00aa006f8415801be063e006f8193801be104e006f8190801be05de006f823d801be079a006f821d801be011a006f823f801be0976006f83f3801be108e006f844f801be1186006f85d2801be095a006f814a801be060a006f843e801be18da006f81ea801be0f6e006f800b801be00ce006f803d801be0c86006f82d8801be051e006f8080801be181a06768033c005c00cf03d50033c023400cf087f0033c324c00cf092f0033c2fec00cf00db02d8400be1a66002f8016800be0006002f816b800be0936002f813d800be1912002f8119800be078a002f85be800be059a002f824c800be0cea002f8241800be090e002f8244800be0fde002f83de800be0fd2002f83f1800be090a002f85bf800be13f2002f85d2800be1a16002f825d800be00aa002f8151800be08fe002f823d800be0cf2002f833d800be105a002f8414800be1056002f856f800be079a002f81d9800be18da002f81ea800be074e002f800f800be0186002f8367800be091e002f855d800be00c6002f8649800be005e006780418334a00c703a70031c01ec00c700790031c33440c85002f81d3800be0766002f80b5800be1926002f80318334a005b0d330016c000c005b049b0016c08cc005b027b0016c0f14005b02cd0016c1264005b02d70016c1a0c005b04810016c00b4005f05150017c1aac005f048f0017c019c005f04bb0017c11fc005f047b0017c00bc00df02950037c201c00df0a170037c141400df09f90037c091400df0055056f400be1a66002f8001800be05ae002f824d800be04f6002f8644800be0d06002f8240800be0932002f8016800be0a2a002f8355800be091e002f8033800be0976002f823f800be0cf2002f85be800be0cf6002f81d9800be011a002f8119800be078a002f823d800be105a002f851d800be0dfe002f8150800be059a002f84f9800be05aa002f833a800be005e006f8333801be015e006f8636801be0dce006f81e8801be0306006f8044801be0116006f829d801be0bae006f8492801be17f2006f8601801be0586006f81f3801be0f4e006f8685801be0ae2006f844b801be04a2006f855982a3a00cf0d330033c0b5c00cf049b0033c09ec00cf0c890033c2df400cf07cf0033c211c00cf07e50033c227c00cf08c10033c230c00cf08970033c0a8c00cf01cd0033c060c176d002f8699800be0876002f8001800be0932002f8016800be0a2a002f8355800be091e002f809a800be05ae002f824d800be04f6002f8644800be0466002f81e2800be16fa002f8166800be13e6002f833a800be08f6002f833c800be0cf6002f8416800be011a002f8636800be005e006780438019e0306006786078019e13f20067802a8019e10560067800f8019e16f2006783bd8019e1686006781478019e03a2006782d782e9200ab0d33002ac126c00ab0233002ac09ec00ab03c5002ac30a41739002f8699800be1476002f824c800be026a002f816b800be0936002f813d800be1912002f85be800be0cea002f85c0800be19d6002f842a800be003e002f8072800be17f2002f8415800be039a013a8016c34cc005b00030016c0b5c005b049b0016c09ec005b0c890016c08cc005b03c50016c2df4005b02cd0016c1264005b02d50016c19d4005b04830016c121c005b04890016c1ef4005b07e30016c1f5c005b04850016c2e94005b0d0b0016c12ec005b0b9d0016c0a8c005b047f0016c11ec005b06790016c19ec005b082d0016c20a4005b0adf0016c20ac005b03a70016c31b4005b03d50016c007c005b0a610016c1b3c005b0b430016c005c005b00490016c01f4005b07b10016c036c0c81000f86998003e0006000f824d8003e000a000f81198003e0542000f84f98003e0932000f816b8003e05aa000f83418003e0902000f8007800b6005e002d801680156052a005585718015600620055813b8015600a20055802c801560a2a0055837f801560dba00558066801560f9e005583f3801560fca0055844f8015618de0055841b80156114e005584948015605460055802a8019e0cd2006781a18019e06aa0067823f8019e178a006781d98019e08f6006780448019e01b2006784928019e0ce6006783d58019e1102006784868019e0ede006780358019e0f6e006781408019e025a006782b38019e050a0710802ac34cc00ab049b002ac09dc00ab0233002ac2b8c00ab00cd002ac31bc00ab02a3002ac1f9c00ab08a7002ac227c00ab07cf002ac0a5400ab02a1002ac126400ab02d7002ac0b5400ab0683002ac120400ab00550033c12f400cf087f0033c12fc00cf03d10033c019c00df006f0055c02240157008b0055c2c4c0157064f0055c0a14015707b70055c159c015702810397401be08f6006f8150801be0902006f85e4801be176e006f862b8130a00ab0d33002ac126c00ab0277002ac08cc00ab0ae3002ac033400ab0c6f002ac0a8c00ab0499002ac211c00ab0721002ac1f9c00ab08a7002ac1bfc00ab0515002ac1f3c00ab0837002ac227c00ab0295002ac0a8400ab02d7002ac0b5400ab0683002ac120400ab0a3b002ac1ed400ab0bb3002ac022400ab008b002ac028c00ab00b3002ac03ac00ab0151002ac036400ab059f002ac037400ab00550037c19ec00df03b30037c0f4400df00670037c175c00df053b0037c249400df07b70037c220400df072f0037c0fb4150d) (ReplayFast.packedGroup 3 0x49841b8012601460b208023c34cc008f04990023c007c008f049b0023c08cc008f027b0023c0f14008f082d0023c28ec008f06ff0023c1454008f02d70023c3224008f0b7d0023c1a0c008f04810023c19d4008f07cf0023c1f9c008f08470023c227c008f08c10023c20dc008f0ba50023c1eec008f02a30023c28b4008f008705a14005e1a66001780018005e04f60017824d8005e059a001780168005e1752001780288005e05ae001783138005e1912001781198005e078a001785be8005e09320017816a8005e0cea001782448005e0fd2001783f18005e090a001785b08005e174a001786858005e09760017814a8005e05460017823f8005e08f60017833c8005e0cf6001784168005e1052))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4980288012604920049816b801260c4e004981698012619120049811980126078a004985be801260542004984f98012609320049851d80126105a0049841580126003e00498023801260976004980668012608fe004984a38012615ae0049833c801260cf600498339801260f560049816580126011a004984d080126123a0049848f801260fe2) (ReplayFast.packedGroup 1 0x1261a660049800b801260a2a00498355801260dfe004980018012604f60049824d80126059a00498016801261752))))
def a21 : List (Nat × Nat) := [(7,0xfd07883901c00c004001f00f202f), (11,0xd600fd07883901c20c004882000f202f), (22,0x1fc0fd07883901c20c004882000f202f), (23,0x32e974038a12e04e013c07c03001780b405202000f8064024004), (35,0x1ac4cbe5d00e283f41e20e4070835018009101f00bc04001f), (36,0x17401fa0f1072038418009104001e405e020), (42,0xe283f41f00f1070837813e091), (49,0x155025a04d01f80f0070029010007c03a019), (51,0x5fa2e895502580ac054013408a03801780b405202000e8064028004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5150037c1fbc00df08410037c1f8c00df07bd0037c126c00df09ab0037c2d4400df036f0037c32fc06f10009869980026001e00098246800260d56000980018002609320009833a80026090600098243800260a2a000983eb8002607160009834c8002611a60009824480026090a0009825d8002610ce000983f4800260f6a000983f78002610820009861c800260f7a000980028002605420009824d8002605ae0009816a8002601f60009860c80026066a0009808980026023a0009803780026069a000985d080026079a000984458002603c6000985c4800261762000981808002606320009807c800260f36000981d3800260b6a0009835f800260d9e0009852e80026020a00098004801e6074608e08037c34cc00df000f0037c123400df06ab0037c145400df00030037c19d400df04990037c306400df011d0037c044c00df04830037c121c00df07d70037c1a6400df08d30037c001400df049b0037c1f8c00df08a70037c1ef400df08670037c0b5c00df02d50037c079400df0b150037c072400df01cb0037c0c6400df03010037c0e9c00df03cf0037c03e400df0d2b0037c16d400df02810037c297400df0cb50037c0a0c00df006f003cc32e400f306150283401be1a66006f824c801be10ce006f833a801be091a006f8355801be0a2a006f83f4801be0f6a006f8241801be090e006f83f7801be1082006f83f1801be06c2006f82a5801be130e0a96800bc34cc002f0003000bc1264002f0675000bc120c002f0487000bc1454002f07d7000bc1a64002f08d3000bc1224002f0485000bc12ec002f07e3000bc1fa4002f07bd000bc1fbc002f02cd000bc126c002f02d7000bc34bc002f0183000bc062c002f0d69000bc0a54002f0ae3000bc2c54155d000f86998003e0006000f824d8003e000a000f81198003e059a000f816b8003e001e0017813d8005e078a001780168005e0c4e001785d48005e002e006f800f801be0092006f814a801be15be006f850b801be048a0504800fc34cc003f06ff000fc1454003f027b000fc126c003f02cd000fc2ea4003f0051000fc0b5c003f0627000fc3224003f0b7d000fc08cc003f09f3000fc1264003f0683000fc1204003f047b000fc12f4003f087f000fc12fc003f047f000fc0f34003f008d000fc12ec003f0485000fc1f3c003f07e7000fc227c003f08c1000fc12c4003f0837000fc229c003f0bb7000fc0224003f008b000fc2494003f07a7000fc01e4003f0669000fc01bc003f001f003dc209c0f6900798699801e60dfe0079824d801e605ae00798313801e604f600798644801e60466007984f9801e607a200798548801e6155a0079833e801e6156607728037c34cc00df04810037c12f400df04bf0037c023400df047b0037c145400df06ab0037c126c00df02490037c0b4c00df02a10037c0b5c00df052f0037c251c00df026b0037c2b5c00df0bbd0037c130c00df02cb0037c098c00df06810037c1bac00df098d0037c0a941731) (ReplayFast.packedGroup 4 0xb87003dc02dc06dd00798699801e60cea00798246801e60d560079828a801e60f7a007983f1801e605ae0079824d801e60466007980f2801e61772007982c9801e6054e00798453801e6066a0079805d801e6017e007981bc801e606de007985da801e60b1a0079866b801e617260506800bc34cc002f048d000bc1aac002f0515000bc19d4002f0499000bc3064002f0159000bc046c002f0113000bc0454002f0867000bc0b54002f01c9000bc072c002f0319000bc0c04002f03a7000bc3104002f03cf000bc03e4002f05b3000bc0e14002f06cf000bc16d4002f0a5d000bc261c002f096d000bc0f1c19a90009869980026001e000981c580026091a00098355800260a2a0009824480026090a0009825d8002608fe0009823d80026000a000980018002609360009833a800260fc60009845380026093200098433800260fd2000983da80026090600098243800260fde00098420800261872000983de800261302000981c8800260466000981508002605ae00098273800260d960009800b800260ed200098004801e6052a00798571801e6162a007981b0801e6069a007985d0801e6011a007981d9801e6079a00798044801e6124a00798351801e600d600798037801e6066a00798570801e615b600798657801e606de007983d5801e615b200798486801e6050200798367801e60ace00798096801e6050a07108037c34cc00df04990037c123400df06750037c120c00df04870037c1aac00df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d83da800760fde001d8420800761872001d83de800761302001d81cd800760722001d8119800760542001d84f98007609ce001d836580076011a001d81d980076124a001d8351800760966001d81608007600d6001d82de8007600be001d802b800760f56001d82808007608ee001d801a800760506001d810880076066a001d805d800760186001d81bc800760ed2001d86538007613da001d85b38007609ba022a800bc34cc002f0009000bc003c002f038b000bc000c002f0675000bc1234002f06ab000bc1454002f07e3000bc1ef4002f049b000bc0014002f0233000bc0b34002f02d7000bc0794002f0b15000bc2ee4002f0593000bc01e4002f0017000ec007400f70361003dc0de400f7) (ReplayFast.packedGroup 0 0x1d8433800760fd2))))
def a22 : List (Nat × Nat) := [(4,0xf1072038018008003e01e407c02f), (7,0x7e83c41c80c004001f00f202f), (11,0x1e20e4070030015208003e01e405e020), (14,0xed46b03579974c681c509704a01f80f1072033c1800be054024411c08404001f00f206102f013c08003f01780b4052020), (15,0x358974438a0ff07e83c41c80e106002440f202f), (55,0x38a0ff07e030014009f03e00bc05a029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1763 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1763 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1763 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1763 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1763 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1763 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1763 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1763 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1763 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1763 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1763 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1763 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1763 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1763 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1763 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1763 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1763 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1763 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1763 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1763 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1763 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1763 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1763 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1763 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1763 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1763 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1763 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1763 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1763 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1763 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1763 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1763 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1763 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1763 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1763 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1763 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1763 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1763 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1763 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1763 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1763 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1763 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1763 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1763 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1763 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1763 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1763 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1763 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1763 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1763 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1763 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1763 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1763 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1763 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1763 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1763 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1763 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1763 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1763 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1763 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1763 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1763 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1763 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1763 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1763 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1763 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1763 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1763 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1763 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1763 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1763 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1763 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1763 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1763 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1763 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1763 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1763 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1763 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1763 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1763 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1763 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1763 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1763 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1763 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1763 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1763 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1763 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1763 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1763 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1763 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1763 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1763 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1763 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1763 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1763 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1763 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1763 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1763 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1763 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1763 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1763 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1763 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1763 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1763 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1763 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1763 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1763 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1763 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1763 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1763 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1763 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1763 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1763 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1763 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1763 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1763 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1763 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1763 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1763 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1763 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1763 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1763 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1763 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1763 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1763 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1763 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1763 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1763 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1763 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1763 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1763 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1763 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1763 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1763 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1763 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1763 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1763 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1763 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1763 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1763 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1763 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1763 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1763 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1763 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1763 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1763 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1763 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1763 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1763 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1763 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1763 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1763 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1763 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1763 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1763 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1763 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1763 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 15, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1763 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10063) : outRef i%2≠0 → outRef i/2<1763 ∧ newAt (outRef i/2)=i := by
  by_cases he0_79 : i<5056
  · by_cases he0_39 : i<2496
    · by_cases he0_19 : i<1216
      · by_cases he0_9 : i<576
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
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
        · by_cases he9_14 : i<896
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · by_cases he12_13 : i<832
                · have h := routePg12 ⟨i-768,by omega⟩
                  rw [show 768+(i-768)=i by omega] at h
                  exact h
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
          · by_cases he14_16 : i<1024
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · by_cases he17_18 : i<1152
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
      · by_cases he19_29 : i<1856
        · by_cases he19_24 : i<1536
          · by_cases he19_21 : i<1344
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
            · by_cases he21_22 : i<1408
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
              · by_cases he27_28 : i<1792
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
        · by_cases he29_34 : i<2176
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
              · by_cases he37_38 : i<2432
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
    · by_cases he39_59 : i<3776
      · by_cases he39_49 : i<3136
        · by_cases he39_44 : i<2816
          · by_cases he39_41 : i<2624
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
            · by_cases he41_42 : i<2688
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
              · by_cases he47_48 : i<3072
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
        · by_cases he49_54 : i<3456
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
              · by_cases he57_58 : i<3712
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
      · by_cases he59_69 : i<4416
        · by_cases he59_64 : i<4096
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
              · by_cases he62_63 : i<4032
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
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
        · by_cases he69_74 : i<4736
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
              · by_cases he72_73 : i<4672
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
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
  · by_cases he79_118 : i<7552
    · by_cases he79_98 : i<6272
      · by_cases he79_88 : i<5632
        · by_cases he79_83 : i<5312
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
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
        · by_cases he88_93 : i<5952
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
            · by_cases he90_91 : i<5824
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
      · by_cases he98_108 : i<6912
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
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
        · by_cases he108_113 : i<7232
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
              · by_cases he111_112 : i<7168
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
          · by_cases he113_115 : i<7360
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
    · by_cases he118_138 : i<8832
      · by_cases he118_128 : i<8192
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
        · by_cases he128_133 : i<8512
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
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
      · by_cases he138_148 : i<9472
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
          · by_cases he143_145 : i<9280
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10063 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10063 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10063 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10063 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10063 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10063 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10063 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10063 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10063 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10063 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10063 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10063 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10063 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10063 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10063 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10063 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10063 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10063 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10063 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10063 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10063 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10063 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10063 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10063 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10063 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10063 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10063 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 35, newAt (1728+i.val)<10063 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1763) : newAt i<10063 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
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
    · by_cases he7_10 : i<640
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
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
