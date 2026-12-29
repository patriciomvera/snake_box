import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2574f342560fd9894a24788f223188962150d350520d3223b88c222488502cd3ca42cb07c0f2a882865788be223884c9522d8e22288483f723a033a0ce0b5d88442c80b108e50b0c9492514956078494a251c52f146c51a0fe012a04a03ed0fa03020bfc2fb0b242b9048011f06dc1b4 else (if page < 2 then 0x88da22a363cda3363a27d883cc92323cca432454e532415cd2c34b1c527549b209c81320554db524c81a206552352594d7535949214514b214e453753683fe50dd4360d5224b0b442d050c01fe515145350b8d7635ed2bf895224a88fe2342db505a416225c894e24988fa227246091a else 0x58f56d600062898a22286896e251891a23a88ba2878a1625a894224588e53b24ec53b55a5e28489ce267896624f891223888b221e4bc53004c115c18a0227a89e2258893a24388ae21d5a2627e469154f552510a441d109446510c4421115406901940b1024408d027409a2578936242)) else (if page < 4 then 0x84c215767ae11265d213265c997184b612c84818f4845e1167ef1e477f09fb875613be4f113bb4ef1c5f4c3d3114c3130d7da1f6a698196e65b5ee765b1b7f6ea1bbe75c5d6d6919d6a71c5c7871bd9d66af5b236ca5b246c8189b6af18996261a236881a1e6755892623d88d64a9635 else (if page < 5 then 0x517d425492d1c04188f3d39b4da8329cb752c8096523d883814f84000b501ff05e21de87fa090823e0998272043812604a7f59fd87f6617485de1b7874de58797618386be1c4872ddf877d616c7815df785c5dff867616f86e1d39751a1487521c0b7035c0e702a14370321646c75508 else 0x62e9c4362e5c4068999326271895569d6695bdd0605a58ea023c15a54400c8243f10122bc900b23d53ea4cf125a3ba0e893a0c8e9053414c239030d07d41248b0a2bf8aca11050a574c5d097385c6d7195bf96fa5aa169f5a6168f5a1967059215f9579d5de57495c256a54ed52e14a7))) else (if page < 9 then (if page < 7 then 0x8aa62a78a9229f8a7229b8a5e2948a4e28d8a3228b00a9b0b85e89032cc890124421424840e1a385532c504d21486821a287a61a187a220487ea1f8878e1e58789d81871615976021c184d1c82866e1ad867219977ae0757775d218069d1a70bdc517b25c4c712dc4a80198e362f1c47 else (if page < 8 then 0x39c092b551122652f4b376a562b3000c90438dd8d67845a1100448da23608d523708d423488d352a15724f253e64ce13373b98ee557a95e95a889425bd5631563d51d146167659f9660597d5d556794d35a49691014d48f5c2d71681c937a805d2b75cfd7338ae62b88ac62b08abe2ad else 0x7615b477bbd9c06ad1ab781815df83360d282d60b3724428f5715d8c78483d07a159c3660997769ae061664db3e833a0d16bc1ae77bedef95da19f17dee1c902243944bd002c3b31313439408e827a00c4f193366a6964f7229a2c6c29b8f009175b85e4c316a2ded24b018d274093d9)) else (if page < 10 then 0x68d60896e6608881add4f805185171aa19755a6095287520607288c8095c2a1060c5d617542a24f903862f5ce240a18eb33b383bf0ef42870a153294ca93340f703dd503140e484d2274859218082c363085a09b663e0938251c3c708de89863a0d969e20da8375b366225eda6ad610e else (if page < 11 then 0x366d659444d47a4f8d54362f9af40a122ba083564d561988463e0eab3c2c88d8af564954c952e73e15c8544c90f7a19c2b0a690ac3ebd2b345b027309b9de32cc158a56c159223e1a7b62f4ec405b4eff3f1028a3c88f1e3b88ee13b80edf24f093d3c709387a20e8c4ccc15a8229d1e else 0xde8743858c202248027064981e73c903a94854229227939f6e60d9a658910e058d6c45af1b9a77e4eaf3b34915124839e2340ec508ac61c37882880bf4ed93b5cfbe43a11e670454062ce0fe30cb8344821cae730702a80d2021c4f7ce34300cae80d095963cdd942416c3960a95ef6)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x5b4a1ae592a00e361a0af0865fcb11b21eb70ede4d83615462864d232ffc83f39fe09109850046d4ce0b362848d324e13859c552a229017b63ed32b3f3c3a756b1bd22a159f072508e0690e1a40f34acd40156574e71658550866a594cae42a58ac90d983c42af8fdb7bc027c0580fca else (if page < 14 then 0x1a5879108c43ce1f05a556d64b1928dd1120c657146da96b63f34c6012307882400e4046706ea49183a6670879569508ff627d3a96de6170829d2d37565d238650047672d7ae5d617b621657b55d4599c3ce5ed82aa025b57f110f1ae1c2e4b51afb1ea46840f083c324299f53ac92da else 0xe70a646300a922c84d2a37553ee753111769b9b6b6a5dd384eacae2479d0e2493175286d095f4e50e635b3ce6070e986d49282638ad160359d19fb43ad11f3ed0a5f233d7f4103436708d97d423dc1bb1964af00f1cb22092cc6b0f282170eb026f3c183a235518324794c6d054cfe0)) else (if page < 16 then 0x7a28ef75fb1edd2e50b1e0df4da76419c2c5db150a0241b94394220882adbb373d5cdc736150d60d5fc615a561c614c5926eca16d6e95a936e81ab6707ddb07529d9170521957f5d878796a17e75cd6e885fde5b862a1a77f4de55864e1e02d54149052dd5d49862c06fdcadd6e2a0b4 else (if page < 17 then 0x319cfce31743872a8415e352498139942d585398a46b62040853162d61356e3403dba453f551171fc29953fc3065af9a7250516f26a1c60c5a111207781ddf3b187843b799f8183ddb325653253678d890a9cc4f08020c96f120dc3fccecb1a0ceaa4028b493cadb1e77a5f78364e07a else 0x746e0c52d18dc96151461002817e0d64a547979bc20c2016566517b34c0d9d15f696f02ce4b4e6f1cca56e38a356e349264c750013f857025f99e490cb033c6e4d98769a987776d9cfb645504a6c0dbbc3b719c5012091e23cd9682ae0e68406dc736725c564cc9cfa39ae02c485cc72))) else (if page < 21 then (if page < 19 then 0x5afc6f5109930a19044bb3f906873f00fdd1e946eb22608a21e9c4de31a8ef81385e4307b5baf736e02680a101c76e46c279f06bf6decc6e5ca5b51657e1693a208303f18a683ed8af11e8454b8769daa6d8d8e062fd63c6e5e28a7ae9d17051843b02c5e104d64e3286213c1127d814 else (if page < 20 then 0x7461cb572d9cb480e9db87691da185193f25431d34747dfb96b91dda61cdcc563418285fb8837735dcfd4e110e420a041b3ae0d32730dcec7651e072680de87f140f273047f10194ec70144fd14ba0141193ca5e2b7dafa22d185231a403a6d842ec54182440dd8c1800947341ddd510 else 0x3504fd81fc86fe09a43f00b047241e1d23448fcdc76c60a4676613c078c522f488824c1d546521ccc74020a87dd1d147d21f4dcc41fc1ba61e243be4880a982a20726064c3791e055cc7f0d2211598c0f3020c270658c3d30f0e2801306a70ee4c0b30142bb5e3cfde6ee4640637db13)) else (if page < 23 then (if page < 22 then 0x5364e5116f024e02d40bd12a16463908c706b8cae6133187460b980c2060770837d2fc38c08f457d8bfa5b285ff5cc96c985ee0e083895204dd8ea73a94ea43a7d60c58516ba587400058896b45c116185bb0a0922216b04d3d2874574d145b0171117d94df6e44a5715500ec28f015f else 0x2a64b4878c90f56d0d11b4785f7783788df3538d473b3c3de7500a25164c15105498aa2540a2328a42e53018a7c29046fd04dc69f0ddcc070bac6ee1df46421dfc23e0eb48334311e82228c8ca4ee5dbe4efddb42bbd74b0f2c1ea29e8245039c6a402f80c113a97de3028e5e02b0c11) else (if page < 24 then 0xf7c3c06b6dd3d3188c616dddb1a5b95ef20eb8b3d08046a10550a954c2443d828c8326efd6db5b816e15b7d2e15b74e2d5b78e2c5b65028026c7061a899356d70ae962a60e37499d9f77413066d092ca40020846ec584f62b1b6c1661adc13118ad629d77d3040e675f48fd0034446f else 0x22c332556e43211b600ee9611308d512)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2f7223f88fe23f095e23f88fcfb43ec623f6dacad22ae0ab42ae623f2b80fb0467539d72c0e18311c8f14ded0033e714a30938a185abd3a23edca672f84ea13e8623f3118e1b3a6457c88fc5392be0b141b7c6a44ec4c012fa4fa23e7579b19316ae466c6de000119c7a186a33174ac3 else (if page < 2 then 0x88fcfa388fe23f88fe23f88fdab688fe23f88fc8d488fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f2b10c4588fe23f88fe23f88fca5188fe23f88fe23f294223f88fe23f88fd0e188fe23f2f8a23f88fe23f38f623f88fcaac19200d988fe23f2af223f88fe23f88fe23f else 0x633623f34bc23d88fe23f88fe23f88fe23f88fe23f88fe23f88fcbda88fe23f88fe23f88fe23f88fcab388fe23f88fe23f88fe23f88fe23f88fe23f3eaa23f88fe23f88fcbfb88fca2b3538725228623f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fc0bc)) else (if page < 4 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fdacb88fe23f88fe23f88fe23f88fe23f88fe23f6b2a23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fc76b88fe23f88fe23f88fe23f88fe23f27e623f88fe23f88fe23f88fe23f88fe23f else (if page < 5 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f3eea23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else 0x88fe23f88fe23f88fe23f88fcfbd88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f))) else (if page < 9 then (if page < 7 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fc8a888fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f23c223f else (if page < 8 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fcafb88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f)) else (if page < 10 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else (if page < 11 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else (if page < 14 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f)) else (if page < 16 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else (if page < 17 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f))) else (if page < 21 then (if page < 19 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else (if page < 20 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f)) else (if page < 23 then (if page < 22 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f) else (if page < 24 then 0x88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f5ab223f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f88fe23f else 0x223f88fe23f88fe23f88fe23f88fe23f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x5b81dc06e017b703b80dc04f6e037013805f880c405a0299784b65a12996847e5a11d9684665a111d602d015802f580ec05a02bec05a02b005ca423f2908eca423329088e901880a4013a4062029013e20290138027380a404e007ce037014809e421098403e019008c7c23b1f08cc7c223f808403e017be02100f806e3a1198e8446e808403a00dba02100e8057b00f806c017d807403600bec03e01d00dc6422364042019004d900c80540136404201900ac201900a8026c80840320178403e01900bd701b807c02fb807c02e007ae03700c805f700f806402f3c05e01f007cf00f804401f7807c02200f9a02d00e8036680b401a005b403a00d002cd016804401b6807402200d9a02d006802ed00e80340176804401a00b9202900c8026900c804401348064012005a4022009002c9014802400f48064012007,0x9d709a80979094a091c090608f008da08c408ae0898086a083c080f07f907e307cd07b70789075b072e070006d206bc068f06790663064d062005f205dc05c60598056a053d051004e304cd049f04710443041603e803bb038d03600332030502d702a9027c024e022001f301c50198016a013d011000e200b50088005b002d0000) else (if page < 2 then (0x58423b6108cff02f813c03ffc0c205f00fe102f813c03f5d0a8d7421ff40ba04d00edd02a813403bf40c205d00ee102e813403bf40c205d026dd02d813403b020790308167c8164092019f206102c8067c81840b2049f205902b8127881840a2011e205102480470814409a011e206102881378814409a049e205102780470814409e011e2061028813f8814409e049e205102781370814409e04da204f02681269c06e02f014009e04a023003b3c0de04f025ef028813c01f4409e047007e102e814409b7409a045006ed028813408b740a204d022eb026812c01749094d9024811401344092045004d9028812408b9c09e047003e7027812408f5c09e049023e5026812408bfc07e03700fff01f80ec03ffc07e03b01bcec25b3b094cec23f3b08edd81ec07601bbb03d80ec0577603f01d80ae6e12f9b84b66e1299b847e6e1199b01d807c03801b80c804c0169b02d80ec03801b80c804c016,0xad70ac10aab0a7d0a4f0a210a0b09f509c70999096b093d090f08e108b208840856082807fa07cc079e07700742071406e606b8068a065c062e060005d2056e053f051104e304b504870459042b03fd03e703b9038b035d032f030102d302a502770249021b020501ef01d901c30194016501360120010a00f400de00c800640000) else (0x4081f40f20618103e81e40e30207f03c81c6fe17dbf85e6fe171bf84b6fe129bf847efe11dbf8466fa179be85c6fa12dbe84a6fa11fbe8477f81ec0d603bfa07b03580eff81f40f603bfe07d03d81aef2171bc8526f2137bc84b6f2129bc847ef211dbc8466f2111f207702b80dfc81dc0ce037fe07903b80dff81e40ee057b88586e214fb88536e212db884a6e211fb88466e2111e206f03681a6de151e206f02780bff81c40de04fe206f033813fe81b409a02dda06502680b7881b409a02dfa07103680b7881b40ca02dda06b02680b7881b40d602df206902480a7881a4092029f207103480a7c81a40ca029e206903280a7c81a40ce029e206903380a6c212db084a6c211f,0x83b080c07dd07ae07980782076c07560740072a071406fe06e806d206bc06a60690067a064c061e05f005c205ac05960580056a0554053e0528051204fc04ce04a004720444042e0418040203ec03d603c003aa039403660350032202f402c60298026a023c020e01e001b201840156012800fa00cc009e00700042002c00160000))) else (if page < 4 then (0x37c19e0cb063f5836c19e0cbd90648314113b20c906383179c19e0c7043f3835c19e0c7e7064831c10f9e0c9063821f9c19e0c9063eb833c1920c7e506a833418bca0c906282179419a0c9062ea83341920c5ff05f82dc15ffe0bf05d827ffc17e0bb057df82ec16e0affa05f02f01760b2055026bec17609b01dfd82ec15603bbb055826c0777a0bb04d80efd817c0b805b82c814c096f705b825c06fee0b705380dedc14e09701bdc82dc12e037ef05882bc157d60bb05782aeec15e0ab045f382dc14e087e7057829c10fce0b7057829edc15e0a7043f08284132091e10508274123c20a104f82476c17609f04ded82ec13a09bbb04e826c1177609f04e826f6414209904beb82dc13e097b704f826412f620a10488226c4142091046d882bc12208fcf057827c11f9e0af048823ebc13e091047e6827411a085cd04e824411b9a09104682167412208d042e6827411a08bcd04882341173a091046822f24132091044e48264112085c9048822410b32091044821664122089043c081e40e2061,0xc0e0bdf0bb00b810b520b230af40ac50a960a670a380a0909da09ab097c094d091e08ef08c0086a083b080c07dd07ae0758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x31c08f7e03fb1018d780beac0574e027a1010cf807e7403b3601b9900ccb805e5402b220118f007c68036240130e00785002c041fe0fd070c041fa0fb076ff83ec1b60bbfd07d836c177fa0fb07582effc1fa0fb05dff83dc1ae0b7ff07b839c16ffe0f907b82dffc1de0cf057ff83bc1ce0afff07783ac15ffa0ed0728337f41da0eb066c041c20df06cc041fe0e106fff837c19e09fff070837c13ffe0e106f833ffc1c20df06bff83841be0db8083f41c20ddfd06e833413bba0d50668277f41ba0d5066fe83841ba09de106e833413bfa0e106e8337841ba0d504efe83841ba0d5fd06e836c19b0107c83841b3c20d90648267e41b20d504cf083641aa0c9e106c835c133c20d10648247841a20cd048f0834419e091d10678324123c20d106783274419e0cd048f0834419e0cdee06f034019e0ca063023bb81a00cf065031811c04e,0xa260a1109fc09e709d209bd09a80993097e09690954093f092a0915090008eb08d608c108ac089708670837080807d907aa077b074c071d06ee06bf069006610632060305d305a305740545051604e704b804880459042a03fb03cc039d036e033f031002e102b102820253022401f501c6019701680139010a00db00ac00560000) else (0x13a095042ea826412b32095042ce826412b9608d045e3822410f4a08d042c58217c81d40abe40ea065fa07903afb03580afd81bc0d7940475408a015ea05d02afd01e80b7d0168077d01d80b7c80e4053c80a4033c80dc053d402bd407bd4073d80dc067680a404b5808e7011d500e8057a015002e402a005e806402bb007802e3809c00f6005ed4757e8072dd846afe283138a044808207fc0fffa07dfb03dfc81e7dc0efea075ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3ae057d502ae681372c09792049,0x689066706450623060105df05bd059b0586056505440523050204e104cd04ac048b046a044a042a040903e903c903b503a1038d036d034d033a0327030602e702c802a9028a0269025802400228021001fa01e401ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0xc685f9bf05d1b4c57f98449b8b44338b0431fc8797bb0d3f741a6e482fdc885f77d0b4eaa02181080060027702ec1600af053023bf81e00ef075039819d1e02780f804001f00d005a3c05902b80f804001f00d58410007903b016004001900b4780bc05b01f00ec04001f00b71419a0c9b801e40e206e03401840a0030b002000c205e02e01400416003081780b80580280082f007903b01d00e205801c5f810007f03d01d80bc03eb802000e206c0340140061ea0e506afe83d41abfa0f5072fc83d41abf20f5072fe83e41ebf60ed075f783b41d7da0e9072f583979c1cbbe0db04dfd837c1b7be0db065ee836c137be0dd06dfb835c18fb20d704bfa83641abb60d7db06aeb8357f417a09dfd05e82eef417609df905c8267e41720b7b905b8267d01780b80590290129ea095f5052de8256e412b66095bb05b82cf9414a085d504a82175413a095,0xa4c0a340a1c0a0409ec09d409bc09a5098e097709600949093208f308aa0861080a07b3074f06eb06c80664060d05b6055f050804b1048f046d044b0429040703e503c303a1037f036a03550333031102ef02cd02ab0289026702450230021b020601e401c201a0017e015c013a00f100dc00c700b2009d00880066004400220000) else (if page < 8 then (0x1f80e406f03501980c804e017008a6c06f03380f8070037019005bab1c0c0e206f032013ee008003a81c40dc0650185700f806002e81680a804cf406c01f00ec06002d0150090035aa0cd05e028013a08cdd86af84012003001000480180090007f03d01d80bc03e010007c034016e0068030016009e04e024411c08c0106e033417809d04d0217801be0da06b033813dd40da066032c115c80d4066032008802400a0030012f207401e00e006402400a4dc0e803c01c00c80480149481d007803801900900297f03a00f007003201200523e07401e00e006402400a4640e803c01c00c80480148e81d007803801900900290c87e60d006501400950c07e60d002879439f05f02f007c03cf287420bc01e74037705c00e39e1ba82e0071a70c94148024d306460a401249a22d83a01bc06802f49822c83a01bc06802f4c224c83b80dd7e0b4c12c0169860f403a70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a408e00774038a83a81cc06a03372c38b83980cdcb0e060e403271637683900c9c08db20da02d6d835783500a9ac0d0e0cc02675639683a80d5d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce286ede046dbd60689d5c687d1065fd0c65d,0xf210eb20e4e0e020dab0d540ce50c9c0c840c2d0bb00b330aea0aa10a6509f6099f094808f1089a084307ec07950749071706cc069b066a0639060805d7058b053f050d04dc04b704850439040703e3039703650333030102cf029d026b0239020701c8019601570132011c010600f000da00b50090007800600048003000180000) else (0x3f01800bd05d02b0139e00c005882b0150090f006002c415c0ac0546c03401920c60620223701a00cd0650310119d80dc068033419408cf907b03d01d00d805c5f010007d03d01b00b9fe0fa07b03b81bc0be8003fc1f40f607702fa000fd07d03d01d80bc8003f41f40f406e02f3e01b20d606a03201312803400c00520260045e010007903b01a00b1f80dd06d035019809cfe06f83681ac0ce04f4b00d803001680a80190007083701b00d00507403601a00c90620223401600a00488238111a00a00488238118088d0058028012208e0464001f20f40740360171b00b80500264128088e0060028413c09c0484001fe0f6077037817d0007f83e81ec0de05f6f02f814009f04b023af814009f04d025811df00f007483901900a8f007483981c80c805456027012008d04502133015809c0480234115e00ed07503901980ac8003f41f40ec06e55400f804401e0048e00ec03e01d00c8032f008003c81c40ce05801bca00e406a03200dc06002d01480480140080024b009a03c01800b4054024e282dc06f7003881ac0d005002780c005b55005e01f0078012000fd07d03d019a0c505e710167c505d80eef008003e81e40ec06801c7a837014009d04674037681a80cc0648003e01c20dc06a03401900a004c5d82dc1600af0530238117dc0be05782a814c08e8003841bc0c904c8246aa002800c004d006602801380910470228110084fe070037c1b40d60674700c205501d807c03bb80bc050027413408ccf05f02c015e0aa0537f03e81e409e04d01d80df701780a004e826810bfa0d505e02e01640a404cdf010007d03a01b00b803c,0x12a6125d121411cb1182113910f010a7105d10140fca0f800f360eed0ea30e590e100dc70d7d0d330cea0ca10c580c0f0bc50b7c0b330ae90a9f0a560a0d09c4097b093208e908a00863082407da078306eb06940671060d05ce05770561053e04e704ab046c03fb03a5035c031202e00270022701dd0194014b00f600ad00570000))) else (if page < 10 then (0x5d828013a094048822e000ff07e83d019a0bbe106682f013a09a048c001fe0fd07283341770007e83e81d80b9fd06a828013a09afe07c03dc1ac0b6e405602a014a084d605b0278130097fc07c03d41c80d4e2033c09f0007f83f41e80dc05dc780bc03e01b808003e01a00cdc010007103601a009e0308c00dc04001900a004400f1c03d816c07802000e80523005801c006402c0140045200d0058028012408800887013805c010007802800d50038014409c04c0240042a006002881380980480085200d0058028012408c008be02000fa07a03a01b00791c02e00f003a01a00a0032b807c02e81680a804c00e58010006102f01700b00209401a007002901300900112803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9600f006002d01500900192803400e006002901200225003801800a404c0240045e00f207603a01a00b0038bc02000f207403401600717804001e40ec07403400e29806c02e014009a0440065300d805c028013409400cbf02000fe076037017807d7e04001fc0f406e02f00fae007103701b00d00500185c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c220030010004401c00c0044400a0030010004401c00c88014006002000880300110007e83e81e80ec05df082e013209604a0222000fd07a03b01b80bb8003f41f40f406e02efd01b80d806a8310129b80bc05002741340948003841bc0dc0680282000e106f03701b00d08083f01f00f00700302f014009d04d02501190107f03e01e00e00604041fc0fc07c03c0181c00c00508278130090c40520250118088042fb03b81d00e7063029bb01b80d00668310119d80dc06803341940c4,0x13cf1386133c12f312a9126c123011f411b8117c1140111d10d3106f10180fc10f6a0f130ebc0e650e0e0db70d600d090cb20c5b0c040bad0b560aff0aa80a5109fa09a3094c08f5089e084707f00799074206eb0694063d05e6058f053804e10497044e040403ba0371032802de0294024a020101b7016d012400db009200490000) else (if page < 11 then (0xe046af03f817c0a801feac70303f81c40de064e806ed03e81b40cc02dd6065d0e281300917c04001f40e606c01e76a35781c40de064027ec032417009904b0217781760b704f826813208e9400e006002901180239f1bb76014007802d014804401c00c00476a35781a80cc064d5e0e003001680ac054e203901a80c80628213d01b80d806a833410bda8d5e02397013c07c03b01800bc05a026e046af009f6a381f6a35781c80d406603270235781fc0be054027f0235781840be054027f083781b80cf0648280133c08d5e07903081680b3fe0de068033c1940af048813a000fa06102d814007c03b010007c02dfa0e106f03601a00a0e106d82ec14009d04a4a00e206501c00c0052008bf00ac0165f805400a31a02d806d8d015c02ee046af08c01840b40370100064011c409404600b003001480800320088003f41e80db05d82763c06102b80f806e02000f806b811abc0b405602a70236183540b4056e046af06b81680a91802c00dc04001d00c805b8417809d04d02501198a0b8050026412c0859401c40ce03701800a404928034012407003001480165007103280e00600290134b00fa07101d80bc05a0299400dc06002d01480980117903b01b80d0067023009a5207603701a00ce0460135e40e806c0340194088024a681d00d806803281100492d03a01b00d006502200925207403601a00ca0440125e40ec05e02c015c08c016bf81d80bc05802b811802d1d03b01b80d0067023009a3e07602f01600ae04600b7c83841bc0dc06802825806c01e00c005a023bc02000f207303400e23802d01000740340058003f41f40f906682ee000ff07c835416e099,0x12fc12b01264121811d9118f114310fa10a4105a10420fd30f940f480efe0eb50e900e2c0e070def0da30d570d0b0cb50c690c060b890b400af70aa00a7b0a560a310a0c0999092808de087a083b07fc07bd0766071d06d4067d062605cf0578052104ca0473041c03c5036e031702c00269021201bb0172012800de0094004a0000) else (0x7102480dc05a029010004401955022005002780b4052020008c001fc0e106c03541a00ce066d5408c016006e02000c8028011c404001e40e806701f00a402dc40be81a006002901000640119e0c905b82bc12c088043ca006e0300148090032007b881d80e2067027812404d1c02e00ec04001f00e8032e007d03881b80d00500184400a002d010004401c0088c016006e02000f80640297c04001f40d806102d80eff419a0a004e8268123abc1c007f02f815003fc405802bc14009f043df010007d03d019405b2c01800b405401d002f3f07f03c00fc070e7e0fc07801f00e1fa0d504e82681230007e839419a09de06023e206e03601a00a003c01800b4054024ec06801f00dc0640300148098048016f403e01e00ec06002f015009803400ef403e01d80c005a02a010007403400ce806c034019408803c01c00c80480148003e81e40ce03701800a404910038818406002000880380110006102c013407801d00a0047e81d00e206102f01340780209401e409203001480900111e01f008003e016006802e5807d03580ec06002d0124b00e206b01d80c005a024dc06c01d80dc05e02d014dc010007d03881a009e030016dc00e206e03601a009e0490187101f2091e046af0e205f810007f03701780a803ef407103580f80760300168090035d00dda1c404001fc0e206402f00b40531c01d80b404001d00c802e5803b01800b404801d005fe83d01d60dc06682eff819c09e04901b80a40480198f82000fa06c02e00ec04001f00ed540148064014009f406c01f00ec06002d012007c01740070030010006402c01400880380117c03e81e80e806c03080f38807f03e80838807d02a80e004802000f8077e81e80d805502680f00700320120067d017007c03b016808003a00be0468706701fc0be054c680ae05400dc04fb00b70500264122087c680ae05600ec057c408c80c005a024010007403200caa802900880280130007c83d01e00e406c03201700a8,0x1687162515bf155b14f51491142d13d71380132912d2127b122411cd1176112d10e11097104d10030fc40f850f490f0c0ef40e780dfc0d800d040c880c250bc10b5e0afc0aa50a4e09f709a0094b08e70883086007e0077106f1069a064305fa0598052704e8047903fd03a6037603120296023401e801a90160012100b000710000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xe060f00387102000ff07e83781afc0c0e406a0330192000fe07c83d01d00e605c02db8803f00fc001fa0f407583701798d016c0ae05600ec05200c00471017e0afd5e11e07003500a804f01f008003e0160076b032e87141cbfa0ed07282f01700b204a71017e09fe203fc17fd58d5e0f003f81bc0c804fba009800c5d004f007ae80270039fc0fc07c8300023740b4e022ff07e83d01c20dc05dc600f2061010006402c008b802000f20710370140060029fd066828013a094048d8010006102e016009e020e046af02f815009e01f8f018409e03e010007c03400ebe02000fa074036013403bac0cba1c5066032358197438a065d6065d0e281c40a204f8c01600920290100064029ac0cba1c5002eb032e871410b7804001f40f206802c00e258051026811407803001680a63805c010007403400cd6065d0e28156000e106e03601920a0048c600f205501b808003e019dc06d034019c0cd0620230115f00e006c83201316e08003c819407803701900c0052014e203e81780af04d022f58197438a0d59601b007803001680a4019c08d5e16004001f40c20500278080033da8d5e17004001f40e206e02800c0053a1c19c07f03881bc0c9d00e046af03f81ec0ee06402a00efb51abc0fe07103781935783f80e206f032013f8813407802d0148080032011eac70307303900cc064be82000f207403400f00640300148090033c08d5e5540e2018406002f014807c033c08d5e16004001840bc0500268080033780b803e01e008003e01d00d00380190007103701b00a003c01800b404800cbc046016e08003c81a00b00370100066aa02000e206502800f007002d014fa035419a0c505e02e01640ac0547102f011804001e40c202000c80238812c08e00c005a02000e8017a01bb438807d03880bc05a029,0x14a81483143913fa13961373132912c312a0121311e1118b1168114510ec10c710a2107d1041101c0fd30f7c0f180ecf0e780e2c0dc80d710d320d000cb40c5d0c2b0bf90ba20b3e0af40ac20a6b0a1409b1097508f808ae087c082507a5072506d90666061a05ce056c05200495041503950319029c021e01ab013b00ca00660000) else (if page < 14 then (0x23807d03080b403a01a008cb00fa04d01800b4048011ec06e02f01680a401c0089601f409a03001680a40197003c81c40d80610148047880fa05e02bc13e08be106782ec13e096048eaf07001e40b405900cc700b803b00f8074033abc1f8071036819805b1c01d8074032011005f3f07f03e00fc078fd0668274132091e7e0f807801e00e171068028012208e03601a007803801800b4053f40f407403600e0064030016809004201d8f017806e02000f806801d2803c81240600290120046000f207603081780a002000c805bb587101fc0fc01071007e02fc6812c05702b007603001200740237e01580a804800c6000c205e02e014004001d00d0033a01b00cf0668324188088aa812c09400ec07002d0148098023c407d02f015e09d045c001e40d006102f014004001900b6802c01400910470217b585f01f80f803f8170077ac0cba1c506782c0140099048c001fa0eb06d8337f41f40e506e03341797e03f81e40e205e02780f806fc5075836c1780bb05902a8135fa0fb07c8364176099fb06f83581a9740130037011005c014004c90488228113c407702c015e08e0427101600af053027c10c084cf048823c1095f8aaa012af048823c109140860426c02801320960445e0100079033816004fec0ee07383641920c505371023c06102d807c033c404001e40d005801480800320140046af07001a80cc06403076a35781c80e206d03300b7811abcaa811e08e018407c03b00f8074023fa0f905d82e01640a404a5f810007f03d01e409e03e01bef02dc14009f04d023a5807102680f005a029008f101000790340184060029012006402300071034018409a03c01800b404800c8003881b00d005001e00c005a02400670235784780c205401f00ec03e01d00b7101bc0d0067833018c09d04d82381150007103701a00a003801800a404c0248003f81e40e806e034017807c037,0x159e154714f0149c144513ee13a4135b130f12c51279122f11f011b4117510dd10540ffd0fa60f360ef70ed40e610e220db20d5c0ce90c9f0c2f0be60b8d0b270aea0aa10a3d09d909900961090808d9088f0838080907e407b507930757070d06b7066d05ef05a3054a04bd0467040303ba036302e5026801eb016b00ed00700000) else (0x12808e03601700990340170078038014809803e01d00d0033811abcaa81c40b0818405201d00cde02dc14a0a004e826410bc403c81840aa02400f80663c06102b80f806e01f00e806b8808003f816c05402000fc001e40ec07403081780b004d01c00838803de204001fe0f907702674383f01e00cc03801b405b800bc04f027413409804a0240119c404e8264123c407f83e81c80cf066828013a08cda06c8324133c0c0fa07b03301900777403880610108066e008003c81c40dc04f02480c2e007903881b809e04d01800b7fc1de0cf018e8033c1600a004e824410c0848003e41ec0e806c5d004f026006e017bf02000fe07603881ac07c03bcbc1c40600278138090010f6a35783c00e197818009e04c0240043ca0c505e02e0164094e406782f816e0b00578213c01800ae05602a006374023009c04c00e004001600476a3a09abf2e87141c006a03301832e87141e0070035019ba81c20de06a03401980cb064028013008aeac703358197438a17004001c40dc04f01800b7a01bb4c6817005d82000e206e028013406002eb8834014009104701a007803801800b4054029e046af2aa071023006101800b405201d00cfd03c81c40d804f01e00c80600290120053901ae0d006783281920af04b821340140060029012007c0320110075e02e00f807602000f807401c00cec07002d00f807403201600880233c19a0cb06282801320910424f02680f807601f00e806402d10038818406001d008803000f3701b80c005202600f80640230007d03881b809202d0148067f81ac09e04d01d80b404800ce205c02680b405202000e806b8813407802d01480800220088003e81e80aa038019009003ba007803701780b40540290067d03881a007002d01480300110006102d814007801f00e80338811d03400c005202000c8022fe08003c81d80e2030014809a3e03001680a804001d00d00338813603c815c07002600ff101c20b0057828013e084b802000e206702781240612c036013406002d014807630037014808003e019002dc00fa079038813c05a029,0x17b516f61683162d15d61572151b149e1488143e13e51375134512d412a51259121a11b61152112310c0108310440fe00f870f550f090ec00e6a0e210dbb0d960d4a0cfe0c740bda0b400aa80a1b0992092208b3084407d60773071106ad064905e60584052204c0045d03fb0399033602d2026e020a01b3015c010500ae00570000))) else (if page < 16 then (0xfd07c83841bc0d00506802680f007003001680a8052026e406a034419e0c504882131c16c0a8053dd00e2038403c01cd5e5d02aa83800f205900cc400c204901800a404001100675638187102fc07f03881900c201fc504e824411a086df06d82f014009d04a6602c01580a004e026412208e0450213581a1c1bc0d0065031811c04eaa804f00f803c009fa0e106f035c1a0099048dd00e202400c2021e203fc1fa0f98003f41e80df06c8350179f20e106b035019e09d048f101c209f04ce002f816e0a004f8267880e104e8267b81c80de06a034019e0c9047013b5019e0be05b828013e0848003fc1f20d406782ec15f74038801e00e00437687101fc0f903f01f00c1c80cf05f02bc1540a60425d00e2027403c01080038419a0bb04e8247841ba0d6066eb03341760a004e8247841ac0bb0500274119c404f8274123d80e606e033c19a0c90467c83681a80b70500264129c4070827c13bf20da06c8267880cd057828013e09ddf06a02e014009b04c8253fc1c20df06a7f83bc1c80afe406f034019e0ca06302bc109c20df06a027f841be0d4067f101fe0df06a02e014c09beae072ff06f835019ffe0df06a027ffc1de0e4067fe83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea07303938813a03681ac07c01aaa812c03600ec06002d00880178811d03c8194028005e203fc1d60bc057826b88033ed073fe2039019e0b005782478811f04001e40d006101000678419a0b00578264123fa0fa07a03b01c20bc,0x113c10f31084102e0fff0fc00f670f030e900e540e0b0d8e0d280ce90c930c540c240bcd0b770b470afe0ace0a5e0a0809b10972091908c30884083a080b07c20779074906f3069d066d063e05f4059e056f054004dd04ae047f0428041003e103b203830354032502f602d402b20268020201b8016e0158014000f6009200490000) else (if page < 17 then (0xcbc1c4060018404201d8003e81d00d603b01800b4053c40be047010007d036017004001de2047004001f00e8050019c08d5e118030817c06e01f00cf603001680a804001f00e801788061010807ee8071012201c00c5d00e20384120021bf00a804c0240013c20da06c8327b01c20dc067833419208f042ff83901bc0d906a034019e0cc06282801380910474001fa0f906c035c16f0007c839c1ae0c9d5e5d02aa83800c10007c83901c20d40678314140084ed60fc07c02040e37804001fc0f206501b80a7901a80cf06282c014009d048f203841a80cf06682bc10804eee07203841a80cf066823809dcc0c8063825e5006502280e00600290046f03581a00cf065032011c0860274a01d80b405201d0088038017cfc1de0cf05781f80e1fa0e105e02741340910467102fc07f03e81e40bc03eeac6af039fc83501780b7050027413208ce200b4026011e205e01fa0e406e0334100079038819ee016e04001f80e206c03501a00cc0300177f83f41e80e606682ec13bfe0fd072833417609d9401e40ce03701800a4049c08dda5d00e200840231902e81540780380126702e014009e04e826412008f0455002780dc06002900f80640280118003f41b60bc05d828013bc40bc04a010007903880a402f7804001e40d006102a80e3811abc1c005f02a007f5783f80be054027807eaa011402e00a004d800c205e02c014009a02000edd02aa801e000ff07e83b81d80eb06a02fb841bc0dc06c032413e091ba01c407c8384181abc2f012807e03e010007c035019006e030014f102f012804001e40e205801480925003701780a4048019008d54011f100e2031014f1027407f03580b4035c0c38817804001e40e407103500a404fc407703781a00cf063023a000fd07d035417809d8003f41e80f007203701980bc05670236183800be04f00fc001fe0fd077037817c0bb,0x1568151c14b9144813f1138b132a12fa12bb127c123d120e11ab110710bd108010410fd00f910f3a0ed70e740e110de20d8b0d1b0cb90c6d0c170bc00b9b0b380b080a8a09ff09a90960090908bd087308030794073d06d90682063605ea05ab0547052204be04680429038f031e02c702af027f023501b5015e011400a300570000) else (0x8003fc1f20cf06282f816e099d6065d0e284001fe0fd06782fa7406b02d80f807803b016806b5785f82f016007f03f41e00c005e02000f2070030815007c03b01c00dc041fe0cf05f02bc1540a60426b032e83f41be09f04c8138098048d5e1780b804a016e08003c81c80e206101c00dc060029008802800c004ba0555002dd02aa802f581a1c38817e0be04701c20d0067033014009f04001e40ac05401f008003a0198003f41c20d506802f01700b20520283880e106802c015e09f048c7c09e04d015007403400e005dd004f027009a04901d80a4040005da06a032416e09904a0223880ff07703501a00cf0668238109dac2f00fe07c02000e806801bff83901a80d0067832418a0b604f026012208e044c001c80e106a033c18a09d0488212e815540e7c409d04b00d603e01800b404801ae205c027408003881ac0d003e018006b880e1067827c123ac0d0e0fd07d039417806102e8077841b40c905b82641231803c818406e01f00e8067f41c20cf06482dc132091ed46af0b804d810007203881a00a004d01f00e006e032018005af008003c81a00aa04901c65d0e285c01c0080038818009e030014f6b0b803f01f007102780b4053dac1c20de06802800f8078ff07e83901c20d406783141400910424001fe0e406a033c17609fec06002d012008003a019005cb0078030016809003600bff07e838419e099048e802c015e0a004e8244111e00d006002b81580a00488238119c80de06e833c19a0c606282bc109ac0cba1c507f03f01f00f007083781800a004eeb032e87142000e106f033c140099e203f41b60a004f827410d2d03d01b80d806b0278134055c4070835014009f0477101a80cf050027c1232c03d81ac0780300168093a01aa0d006483181117403880c0048808802e00a00276b0e204d81fc0f801f009802d7403880e102a8057880e706b82f81700a6043f1010007902480a4040019e041c4070030013c091010f6b0e203f81f007d0360124053c407703a01ce0d60670320132097990488228113c20d505b8280132096e201fc0fa07903601a00710007083781a00cd0500266e80278138098010ff83f01f40f007703801bc0c005f02dee007903881b80d80500187102f807d03c818405201d,0x19ac194818e2187e1789173316c015d815b3158e148c140e13b7135312e0128a121911b3110f109e107910080f8a0f4d0eda0e910e3a0de40d160cbf0c3f0bd90b800b030aac0a4b09f409ab095508e5087507db0768071106ad0663061905c20579051304ad046e041703c00367030102900261021801c1016a012b00ae00570000)))) else (if page < 21 then (if page < 19 then (0x73f0e203f41e00e105781f80e1740aaa1c409600c005a01d008d001800b404602000e804401dfe0f707202ec16e0af04700df8812801800b405201d00c8047811abc38811e030815003e00eeac7032aa07102f207101680a78817903c818406002900c8047881ac07c03c01b80bc05a029fa079038816009e03801680a6aa044410a03b01b80b4052011d003801680a805202600e8046aa07100ae02d00f8074032014c205c02b814007001f00c8052000e206802680f005a029008e501d80dc06002f01680a401d0007d03d013406002d0120077e81e40ca03001680a8052026ae03400ec06e02f01680a401d0007f83b81c80d405b827e5006802480dc052024003f083341760b00578274123a80cf05d82bc14009f04cc001fe0ee06f03501760b78003fc1dc0e406f02ec16f8d038812c05702b009a0298003841a80cf064828013b740aa81c404c007c03a011fd070835c1a00cf06482823c07f02780ec03e01d008c001f20e806482801320919601c409a02d0148077b587101c20cf03f01f3841920b804c82501239e0c905b82bc132087e204001fe0fd06783365007903880c0052023e006703300e2051008f100dc06801780b40531c030813405a01d00ccb00fa07101680a805328038812405a02900cd540e200bc05a029008c800c002100e0060021c407f83f41ca0e1f9070830013e09dbb05b8274132091db06682ec13a085f9064826412c085ed61c404081c40c3fa0f90708264123c58d6065d0e2e282b01500a5e203b81bc0d806b834019e0c90578266500cf064830017c0bb05b82bc15809904800e006002900880163c0bc050027412808003081780a003e018008003e01100755408f0178076037010007c022004e006f835419c09efd07c839019e0bb05b82bc10803aed61c407081e0041dac3880ff07e838419fc407e83ec1bc0d406782bc13e03be046af08f015009e03e01d808003e01d0077f83841a80cf057827c132084,0x165b15f5158f152d14ca14661400139a133612d41272120c11aa114410e2107f101d0fba0f580ef50e9e0e470df10d9b0d440ced0c940c3d0be40b8e0b370ae00a960a4a0a0109b8096e092408db0891084707fd07b30767071d06e006a40668062c05f005b1057505430514049603ca030b0298025c01ec01ad016100f000630000) else (if page < 20 then (0xe203fc1f20e406a033c15e099f9072035419e0cd05f02ec16e0b205782a013a099e203f41f20cf05782a013a099e203f41f20d505602a013a099f9072835c1920b7e203f41f20e6066832414009de203f41f20f0067832415e09f04ef101fa0f4078035019e0b8057827c13bc407f83e41c80de0678327a01c08d5e17e06a02000fe079032015009e03ee203b81c80de068033c19a0c9047013bf41aa0cd0648267e41ec0e506482e01330007f835019e0bb05b82bf880f4077039417c0bc05802bc12808ee506e03601aa0bc05c02c813bc407f833c1600af0427101fe0fd07282bc13a099da06a032416e099042f101fa0d4067827c13a084e203f41f20e506a02bc14009904a0213880fe07c83941800990428047880fd07c83941a809d04cf101fa0f90728354140099e7e6af0bf03f81e008003801900a804f01f00efb5197438a17004001c40c805002780c005ba20cba1c407c83b819e0af04e82640c2051008d5408801c40c203001680800320110077563819550258128038819807803b01c00c005a0290126af0e205f82f011e07002000fe079038818007c038010007f880ee06783341920af04e8267880fd07c83d01c80c9057827c133fe0cf06282ec14009f04ef101fe0fd0708276e8071013a01e00c5d02aa87102c013a04001840b605001f0082000ff072035019e0bb057d5408f017809e03b01b808003e004d6065d0e2838419e0b70578274133740aa81c408f0470230110070827407c0380180047811abcaa811e02a013c07c02000f806401c004bc04a016e08003c81d00d003701800a4049740aa811804e026006e02901000280097c09602000fa074026811406002d014f0235785e010007903a01840b405401bdd00e2027813002d0148088040011002f102f013c07c037014808003e019008d5409604a00d003b01800b405201d00ceaf2e815f8aaa11807001e4040019e283fc1a00cf06682ec16e0990477102680c005a0290100074034014e203701b00d506603201780a50424001c40dc04f02680c005a02400ed5409400dc0600290120044014004e106603241700b00500270132091aa81c4094046006002901000640150007f83b81ae0d006782f811c04ed005001c00b405202000e804401155022007103080a404001f0088032000f206102a814007602000f8076bf071023c02000f806401c0060025540880184092030016807c023cfc3880fe07e03000f0020008ff83901a80d0067833411c04e,0x1c381bd41b301acc1a681a2c19c8195718d9188217e8176a172e16e5168e161015ad1563150c14c3146c13ee138a133312dc124211b5111b109b0fe70f260ec20e510dfb0dbe0d7f0cf20c9b0c280bb50b0e0a7409e9096908eb086b07eb076f06ef067c060b059c052b04bb044803d8036502f40285021201a2012f00c900630000) else (0x70235787102fc11e04001fc0a802000ff102f008003e81e40d006501800b4053740aa81c4096838413a03e01c00c002355010007d030813405a029010007c023c40bc02000f207403080c00520240100064011ac0d0e0d505e027413402d0088037441974bf00d505b82a013e0900088026000fe06e030815c0a004f01d808003e0118003c81d80c204901800a4048011e2038018007103000c7880f80780300150078018f101fc0fd07803381800a804e026010007903080c4041dc0e405f02ec16e0b0057823b880fe07e83c018008003c81c00c203e014808003a019e203f419e0a004f8277f41dc0e4067833417c0bb05b82c015e09d01df101dc0e406782c015e09fe203f81c80e00600200061c407f03901c00c00400184061c407e835417009d04d014006002d0150080022008e203e41e00e406783241800bc04f027413007002f00f806002d0100046aa018409203701800b404001f00c80478808003f81c40c202f016807c023c08d5e1c408882000c2050027807c023e00c806001840a2011e203f81f20e4060027c138099040018406002d008e880e2032018009c03880b4052020008e5e0e2030015009c03700bc05a011e203c01800a803800bc05a011e203f41f20f406782bc13a099d600ce06002a013c098048018407c0370180047880fe07e83e01c00cd060028013a091d6065d07e83341760b8050027413208003c81d806002901200478808003f81e40aa03001680a804800ce203f81f00e4070030010007903080c3811abc38817804001e40e2061014807c033d00e046af0e205e010007d03c818407c02000f8067811abc2c00e004001e40c204d010007c02355009a02d006801aaa07102580cf064830015e09902800e006002d014808002200ccbc1c40600270042011d5e1c40bf05e01c008003f81e40e20640300167f41dc0eb06783341760afe203f81f00e4070030013808003080c2e8071018009f00c00438118d03880fe070030010007f03c81c40c2030016808003e01de046af2e8155038811c07002000f206803080f806002d014808003e01de2047410007f03c81c40c202900f8076aa071025811c01800b404001d007801b8118d03880c004f82000fe079038818406002d01000771a07101fc0f8078039018009f04e02000fe079038018406002d01000778811d07f03c018008003f81e40e006101057e2aa07100d005e01f00e0060029012008003e01d0050013811abcaa81c407002000f207103080f805a02000f8074023c403f81e40c205b0100074019c08d5e5540e2018407c03001780b404001f00eeaf2e807101dc0b0057824409e03e01800b4052027010007c03b74038812c01800b405201d0088027880de06a032413e09904702132f071023c0cf06002bc13c09c048023c07c02d014f101e80de06a834019e0bc050027c123c401800bc05a02900e8064023e80e505e02e016409d042ff83a81c80be05b82bc15408e,0x217b20fb207d1ffd1f7d1ee51e721df21d681cf81cae1c571ba51b421a901a4619af19581901189d17f817121692162115a1155814b3143313c0135c12f8125e11e01112109410160f890ee20e550e160d480cfc0c620c0c0b8e0b420a74098c090e088e07da06f2066705a604e5048103e7031902a60242019b011d00b900630000))) else (if page < 23 then (if page < 22 then (0x31a071015c0ac054013c09b9783880c00488184043c08cbc5540e2030015c0a8030813c05a010bf0555056027012005001e00c0040011004554028013c07603701800b40520200088012aa04b025003b01b80c005a02900880135816c09e03e01d80b404001f00776b07f03e0102061e283b81c80d4068027c12208401880875803301800ac04001f40e80300148077b81ae0d006783281700a004c825011d0007d03c81240600290120067c819c09e03e01c00c005e029012003b8a0fe07c03901bc0d4068033417c0b805b82c815e084e283901c20d406802ec16e0af04e8213b81c80e106a034019e0c505d8274132084ba011c06f02f814209f04c82380c204d008df82aa04401580a8028013c040011ed45550606ed07c03c018007703801a80c8037e203f81f80f806001e0041c4078038418009f03800578019c0c004f01fc0bf9783880c004e0073a083c0180070cbc0c00480042aa83f018007caaa0f006001c38a0cecbc63506065c06071409d9781800ba01d7f03000fc023f806001e0047e00c0038008f80180060011f803801800700307003000e6060fc07803000f8070fc07003000f8060fe07e03000fc07cfe07003000fc060f807803000f0070fc07c03000f8078f807003000f0060f806001e00e7e00c004c01c0031e00c0038004fc018007303878030017407001d78030016c07001b78030015c07001778030013c07000f7f03c018007e0387f03e018007e03c78030012007000870235787102f808003e81b00ac04d8003f41c20d00678264123c404001f40f206101000740337403880c000f0060021c08d5e5d02aa071026c11c08c027812207903a818405a029010007c009c08d5e1c403c818403e01d00cc7007602d010007c03a005,0x141613bd137112e4125711ca114a10db109c101e0f9e0f210ebe0e420d900d120c880bfb0b880b630af00a990a4209f909ba09880956092408f208dc08b7089f08890857082807f907ca079b075f073006f406b8067c0640060405c8058c055d052104f204c30487044b040f03d30397035b031f02ac025501f101a500bd00570000) else (0x7100d606102d80a803e019e201fc0f207103580b4035c407f83e81dc0cf05802bc13fc40be04b010007d038819406002de203fc1f20cf06002bc13e090ed675639683b819e0cd05d82bc0e206d016dc010007903881b009a0490184001fa0f007203841aa0cc05e02b3c4181c403a013c07002f01680a40295503880ae03a01a007002f01680a805202600ff1019c07f03b01a00ce05e0278134092029010807e5a0bc05002740fa07a03a01b007c03c01d80e006402a0127100fa07403601ac0b80500278134019ca0e106a8334133740aa81c402f00f805a029010007c03a019cbc1c406002740fe079030808003e010e201d0070029012008003e019002f6a35787100fe064027813407002d014808003e019002f28334132091042d7e2aa071023805e027813405a02000f807402fc08d5e5540e201f40e8038016809004001f00e8067811abc38807f03c813405a02000f8074033c403f81e40e405c02b00a4048022010007c03a019009002b1a155038802f01680a404001f00ed540e200bc05a029010007c03355038802f01680a404c02000e806758155038811e07e03b819e0c005f02bc13209004001f00f206403080c005a029010007c023d58e066b032e871014009d04c81f40a002d014804401c005ba01c4094847806002d014808003e01d008f90268124060029012008002200cfa04d01d80c005a029010007c03b55038811101800a4040019005554094038019e0c005f02ec16e0af04c82400fe079032018007803b01b80b405201d008fe038018009803e0084023c403a00b405201d00c8047880e006002701300900108046e807101f80f8070030005e02d014808003201100471025205c01800b404802000e8032e807101fc0fc07c038018009003c00472f071018009e04e024005e02d8003841bc0d506802838807402c012407002d0148080032014e806c02680f007003201800b405201d00a4001fa0d505d827412203be204001fa0d50500276000fd07603701760a004e80ee000fd07083401920bb0500277581550388100070830012204f01780b4052019ed60fe07e03e01032c03600f005a02a01480338807603400f8060029012007c00fe40b004901b80c0052024010007c03374038804f01680a404001d0088022aa071025812803400e006002d014809003a004aa81c408f81d8070030016808003e01d008d540e204b025002d01480440097e0aa81c409604a01580a804800440098d038812e05702b005200ee106f02ec16e09f0488212aa07102f207402f013c070029010007c03b74038a10007203841a809e048821004355038805002680c005a029010007c0220048e018409a03b016808003e01d,0x1eab1e541dfd1d991d281cc41c371bd31b621b4d1ae91a4f19aa18eb186d183117a4172416b315ff15c31529148213f5133612c3125d11ea10c110000f730f040e950e2f0d130cbd0c660c020b5b0aea0a6a0a0409ba093c08b3085c081207ae074a06b00671061a05a9052d04ba04200393032d02ad025401fe017100f100640000)) else (if page < 24 then (0x7402aa07101f80e4070830015e0a8050026412208003c81c409e00c8003881a009e04d01e00c005a0240067203401580a8052828012208e8003f81c20d5068033819a099ed61c407f03f01f004f012008403bdac1fc0fc07c01e409e03c01d80dc0640240108077880ff072038415e0a004c8247880ff072037815e08ee203f01800ae0540278138071c005682a3811abc38807d03c818405202000e80323a0fe07c039418008003f01c407c030014806b8115503881290600270130079014808003a0110050023b507101c20c0038813c060029010007c03a011bf05540e202440e8029010007c032005ed41c4060018406002f014807c0330007f839017c0bb05b82bc15408e01bf0208003fc1fa0e006a83001780bb03080f807601f008803a000fd07c83901a80cb06482f3f81f80c004081c4023c508003901c20c005702a013e091e283fc1c80c0057827c102071fe07e0380180081038d5507e0380180081038d5507c0380180081038f142000ff077030015c0a804f02600e203e01bfe03e01c00c004081c7b587101fc0e104081c4041fc0f80700300102071e203f81f80f806002040e2020e7e0fe07c02040fa071d5e0f803881a80d2029e204781800a104001f40c2050027807c0380180088012aa071023c05e028013c060029010007c023c407f0384180080038813c05202000f80740239e0c9053025812208e043f141c20d4067832413e09c04c0247880fe07083381800a004f82000e003001780a404c019e106a82dc132091042eb10607f83f41f20e406a033c180099e203fc1f20e4070030015e0ac04f8277880ff07c83941c00cf06002bc15809df9072833c1920c005f02ec16e0af056026412008401bf101fe0f8070033c1800af056027c121fe0fc07c038019e0c005f02ec16e0af04f80ec06fd58e0617004001f40e205002780c0053fa0ec06e03681aa0d006703341920bbe4070835019e0c50580274123c507f83e41c80e106a0280109c20d605d828013a091042f101fc0fd07203841aa09e04c8246e807102020fd07803901c20d506782781300840108043f41c20de068032418a0c005702a01400910475d00e2047813c09c04c00f804000edc05e028013a091042f101fe0ee06f035014009904882172c18a0ac04e0234109abcaa811e08e03800a804f01f00ec05a02000f8077901c00d406783141800b004f0260122021f907703901a80d0067831413a0990488212e20d0050024411c07903881b007803001680a6aa04b023811801800b405202000f8074032004d605e02d80f807803b015007c02c00e,0x1d7f1ca41c271bc41b601aed1a4619e2199819341912189217fa174616ac162c15b9153b147a141613cd135c12f812af12631217117f113610dd109410300fe40f980ee60e590dc10d6b0cfa0c480bff0be70b840b060a8809d7095908b5083507b8075506f1069b062a057604df046c042303b2036902c2023801ae0116007c0000) else (0xfe07e030010207c03c81c78810007283841800a8050026412208e04001c409c01de203fc1f80e5070830015e0a80500270132091038c001c20de06002a014009904881c40dc04f0180077880ff07e03981c20cf05782b014009c04c82475783e0100071027813407803001680a403a00ce203f01f00e006002a00e2060e203f01c80e106002bc15009904881c404201f00ef101f80e4070830015e0a8050026412204e,0x51804c20410036b02c6022e01940130008b0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1545 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8899 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x5000000000000001000000000000000212020000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8900 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8900 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8900 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8900 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8900 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8900 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8900 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8900 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8900 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8900 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8900 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8900 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8900 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8900 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8900 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8900 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8900 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8900 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8900 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8900 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8900 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8900 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8900 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8900 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 9, refAt (1536+i.val)<8900 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1545) : refAt i<8900 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8900, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1545) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8900, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1545
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13181c3804c6070601318562804c606fe013182a1804c6101e013181ca804c600720131833b804c607220131816a804c6072e013181c9804c617da013182a2804c60596013181be804c616de01318561804c60702013181c2804c60b5e01318602804c6179601318248804c614b6013183d7804c6129e01318148804c603d201318131804c6033a013180d0804c60dbe013181da804c6141e01318032804c600e601318098808160a4a02058294808160b6e02058461815a203d307af00f4c19c403d3039700f4c0e5403d3039300f4c0e4403d30bdf00f4c25e403d301d70236404b61806012d85f7804b61762012d81c3804b60706012d8562804b606fe012d82a1804b6101e012d81ca804b606fa012d832f804b60cc2012d801c804b60cee012d81c8804b617da012d82a2804b60596012d840c804b6025a01e98331807a60eaa01e9815f807a603d20205817880816040a03dd814a80f76056e03dd842e80d92056f0395015bc2ec4056f0387015bc0e0c056f0ac5015bc0dfc056f037d015bc197c056f0543015bc2fb4056f0545015bc0b2c056f080f015bc198c056f08bb015bc0e44056f02d5015bc2b0c056f0381015bc0e14056f02b701eec156c07bb0adb01eec211407bb055d01eec167407bb074501eec011407bb006101eec01bc07bb050501eec16dc08610365840780d9607220365816a80d960f16036583b880d960726036581c680d9607320365817580d96021e036581ee80d9607c209ac8178c2ec405e303870178c0e0c05e30ac50178c0dfc05e3037d0178c198c05e305430178c0e4405e302d50178c0e5405e30bed0178c151405e30acd0178c21b40e5502058561808160702020585d880816076a020583cd80816070e020581c180816158a020581bf808160a860205840780816072a0205801c8081617da020582a280816057e020584cd80816074a0205810280bc606fa02f1840c80bc60cee02f180ce80bc6031202f1856b80bc60db202f185e280bc6112e02f1856d80bc6073a02f185b080bc6052209ea80f4c2ec403d3038700f4c0e0c03d30ac500f4c0dfc03d30bed00f4c151403d3054300f4c0d8403d3004f00f4c013403d3007300f4c04c403d3050500f4c2e0c03d308c3056d40626033a0189811a82fc2025b0bb10096c0e1c025b03830096c2b14025b037f0096c0df4025b08190096c300c025b0bef0096c19c4025b05430096c203c025b06610096c197c025b03910096c0b54025b07710096c0e5c025b03950096c0e4c025b0bed0096c1514025b02cb0096c2dbc025b0ac30096c0e04025b05610096c2eec025b0acd0096c11f4025b00130096c292c025b02190096c04b4031303b500c4c08240313018900f4c2b5c03d30bd900f4c122c03d306d900f4c043c03d30adb00f4c258c03d303a500f4c2d8c03d307a900f4c124c03d3028f00f4c17b403d30b3300f4c01c403d30913057a404b61762012d81c3804b60706012d8562804b606fe012d85f6804b60a8a012d8009804b606fa012d840c804b60a86012d8407804b601a2012d800f804b617ca012d8252804b6025a08c280c4c08640313039300c4c0c540313039700c4c0e440313024700c4c08d40313020900c4c277c0313091500c4c0bc40313030500c4c0bec0313018900f4c07a406cb057301b2c121c06cb045901b2c072c06cb043d01b2c0cec06cb03650434c1f1410d10bbb814a82eee17620bbb81c382eee07060bbb856282eee06fe0bbb81be82eee10320bbb82a182eee101e0bbb832f82eee0ee20bbb85f682eee0a8a0bbb816582eee16de0bbb856182eee07020bbb81c282eee07e20bbb80dc82eee181a0bbb856b82eee09160bbb836c82eee178a0bbb808782eee0e860bbb860782eee0c360bbb84cb82eee18160bbb81d282eee05220bbb810782eee0f060bbb82d482eee03420bbb855682eee02360bbb85c2816ca0ac30c0302b0c2fbc0ac3067102b0c2ec40ac3038702b0c0e0c0ac30ac502b0c0dfc0ac3037d02b0c19840ac3065f02b0c0e5c0ac3039302b0c2fb40ac3054302b0c2dbc0ac30ac302b0c0e040ac3056105ddc2b341777047d05ddc2ffc17770a6705ddc1e6c177707af05ddc0ed417770bd905dd42ffe17620bff81c382ffe07060bff856282ffe06fe0bff81be82ffe0cbe0bff85f682ffe0a8a0bff856682ffe00260bff840c82ffe18060bff85f782ffe0a860bff840782ffe0cc20bff856182ffe07020bff813182ffe0e920bff81da82ffe01a20bff85f282ffe094a0bff80968230a0e930b6f03a4c2fb40e93047d03a4c2ec40e93038703a4c0e0c0e930acd03a4c19c40e930ac503a4c0dfc0e93037d03a4c19840e93067703a4c197c0e93039303a4c15140e93054303a4c1d2417ff0a0905ffc096c17ff006505ffc01cc17ff097d0587415861762056181c3815860706056185628158606fe056181be815861032056182a181586101e0561833b8158607220561816a8158617da056182a2815860596056185b7815861586056181c081586070a056180dc8158617e6056186008158615ae05618245815860db2056185e281586021e056182b082ffe0e860bff856d82ffe0cb60bff85ff8304606f60c11800d83046002e0c11800783046074a0c11850b83046041e0c1181488222218070bef0601c2ec4180703870601c0e0c18070ac50601c0dfc180705430601c203c1807037d0601c19841807065f0601c1dc418070bed0601c1514180702cb0601c2dbc18070ac30601c0e04180703850601c0fc4180702730601c21cc180707510601c221c180705af0601c301418070c030608c0a5418230c0d0608c122c18230bc30608c303c18230bf70608c186c182307430608c265c18230c0b0608c0e94182302910608c083c182307830608c16a4182301a10608c2a4418230aad0608c043c1823011b0608c2e140b650c0f85d88303e15860c0f81c08303e076a0c0f80ce8303a17870ac305e1c0e041787038505e1c0fc41787056d05e1c1e2417870bc30608c30440735) (ReplayFast.packedGroup 3 0x43d8027810f600c6043d80a4810f6105606868218c03ac0e3903e1833880f86072e03e181ca80f86072603e181c880f8616de03e1844280f86089603e180eb80f86039a041681eec203c07bb039301eec0e4407bb038d01eec0e6407bb02eb01eec043c07bb088101eec058c07bb016904d6404c6025a01318601804c617de013185d8804c6070e013181c1804c6158a013181bf804c60a8601318407804c606fa01318330804c60cbe013185f6804c60a8a01318561804c607020131809880f76159a03dd800980f76040a03dd81da80f7601a203dd800f80f76162a03dd825280f7600da0a0c8102c2dbc040b0bed0102c11f4040b06710102c0e5c040b03930102c1e6c040b07490533404c61762))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b30013c0a1c004f043d0013c2a9c004f011b0013c03b4004f059f0013c1ddc004f06870013c25d4004f05330013c009c02bf05e500afc057c08970165050f410f61762043d81c3810f60706043d8562810f606fe043d82a1810f6101e043d833b810f6072a043d85f6810f60a8a043d81be810f61586043d81c0810f6070a043d8087810f61446) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbed0013c1514004f02cb0013c3014004f0bcb0013c0f74004f0adb0013c156c004f080f0013c0e54004f00390013c19dc004f03910013c2b0c004f03810013c0e14004f) (ReplayFast.packedGroup 0 0x4f0bb10013c0e1c004f03830013c2b14004f037f0013c150c004f))))))
def a0 : List (Nat × Nat) := [(19,0x7101f80f807003541800a8038808003e01d), (150,0xe203f01c20c00540278138071), (152,0xe203f01c80c00540278138071), (196,0x7101fe0e4070833c15e091), (244,0x38810007f839015e08e), (258,0x3880e4067830015e0a804f0270120030), (347,0x1da83880c005402701300710320080034016), (376,0xe20300150098048007c03a016), (434,0x76b0e203f01f008003880a4048014), (494,0xed61c407e03e010007103080a404801d), (496,0x38810007f83f01dc0e006f030015e08e), (536,0x38818409a02d014808003a01a), (542,0xe045540e203801800a804001e40e206102a008003e01d), (1505,0x1fc0fc07c0300102071), (1537,0xe203f01800a804f02700e2021)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab50007c21cc001f00ed0007c164c001f000f0096c2b34025b06d30096c004c025b06ff0096c2ccc025b004f0096c01c4025b06cd0096c01ec0d0d000f85d88003e070e000f81c18003e158a000f81bf8003e0a86000f85f68003e0a8a000f81658003e0722000f816a8003e10e6000f82c98003e16de000f833f8003e1572000f833b8003e072a000f81be8003e1586000f81c08003e070a000f81f88003e0ada000f82d78003e0dca000f84408003e17d6000f80b08003e002e000f8007804b6113e06868078c2dbc01e300270078c2ac401e3067f0078c2b0c01e303810078c0e1401e3074f0078c2b3c01e30ac90078c0e5401e30bb10078c0e1c01e303830078c2b1401e3037f0078c0df401e3065f0078c198401e300390078c19dc01e305430078c0e4401e302d50078c0e5c01e303930078c2fb401e305450078c0b2c01e303f10078c15b401e308190078c1b9401e3012d0078c03c402bf0acd00afc1b4c02bf075100afc252402bf0b4100afc1b6402bf059300afc0e9402bf015f00bcc0a5402f30b6300bcc04ec02f302ad00bcc279402f303b500bcc007c02f30b1500bcc240c02f3007305064057e1762015f81c38057e0706015f83a88057e158a015f81bf8057e17da015f83698057e16de015f823e8057e159a015f83388057e06fa015f83308057e0cee015f832f8057e072e015f81ca8057e0726015f82a28057e0a86015f85618057e0702015f81c28057e0f5e015f81028057e14ce015f81da8057e04c6015f858a8057e1206015f80398283201e30bb10078c0e1c01e303830078c2b1401e3037f0078c0df401e306610078c0e5401e3065f0078c00e401e30b6f0078c009c01e30ac90078c2b3c01e30ab10078c2b0c01e303810078c0e1401e303f10078c15b401e308190078c1b9401e3012d0078c0bac01e3067f0078c1d3c01e306770078c150c01e303910078c0b5401e307710078c0e4c01e30bed0078c151401e302cb0078c05e401e306d90078c164c01e30b550078c2a8401e303150078c06e401e30bf30078c0cdc01e30c090078c0ed401e3015f0078c193c01e3027b0078c1e0c01e303a50078c264c01e3001b0078c03c405e3039d0178c183c05e308e503f3405e61762017981c3805e6070601798562805e606fe017981be805e60cc2017981ca805e60cbe0179801c805e616de01798013805e6159201798567805e6156201798561805e60702017981c2805e607e2017982b6805e6103201798372805e6025a01798175805e60a86017981c8805e605aa017981cb805e60726017985f6805e60a8a01798165805e6071601798139805e6110e0179818a805e60262017985f9805e6066e0179819c805e6052a01798604805e6076a017980af805e604f6017983c1805e6074a017983b6805e613260179800d805e601e2017981ce805e6022601798062805e616ca0179856c805e6076201798053805e602f202f1815680bc6046202f1817880f6e0f6203db814f8254205e303910178c015405e303930178c0c5405e303950178c00e405e302d50178c1dc405e3051f0178c147405e3050f0178c12f405e3028b03bf408c60f06023181cb808c60726023181c8808c6176602318446808c60d52023183f5808c60396041880bcc0bac02f3064b00bcc05a40841015f814a8057e0672015f819b8057e16de015f85618057e0702015f81c28057e07e2015f82b68057e1762015f81c38057e0706015f85628057e06fe015f81be8057e1032015f83728057e1562015f85678057e0726015f85f68057e0a8a015f82a18057e0276015f81568057e02f2015f83d88057e0462015f85b18057e119e015f80af80e7202f30b6f00bcc2b0c02f3038100bcc0e1402f303f100bcc15b402f30bb100bcc0e1c02f3038300bcc2b1402f3037f00bcc0df402f3081900bcc1b9402f3041500bcc0e7402f3015f00bcc083c1111015f85b78057e1562015f81758057e159e015f81c88057e1762015f81c38057e0706015f85628057e06fe015f82a18057e17da015f82a28057e0596015f85618057e0702015f81c28057e07e2015f81c58057e074a015f83b68057e0036015f80628057e01e2015f83828057e16ca015f803a8057e106e03b0809dc0bac02770395009dc0e44027702cb009dc17140277087d020e404c616de01318558804c61586013181c0804c6070a013181f8804c60ada01318372804c605d60131833f804c60e9e0131833b804c60f16013183b8804c6072a013182ec804c6163a013180ac804c60e32013182bf804c6108e013180bc804c607b60131801f81b12025b02eb0096c19dc025b0bb10096c0e1c025b03830096c2b14025b037f0096c150c025b03910096c0b54025b03950096c2fb4025b05450096c0b2c025b0b6f0096c2b0c025b03810096c0e14025b03f10096c1d1c025b053f0096c162c025b05870096c2574025b0b6b0096c0424025b057b0096c1074025b015b01fa4009e1762002781c38009e0706002785628009e06fe002781be8009e0cc20027832f8009e0726002781c88009e17da002782a28009e0a86002785f78009e1806002780968009e026200278013804ee0b5e013b8566804ee1496013b832e804ee0492013b818b804ee13ce013b83aa80bc2004f02950013c2ec4004f03870013c0e0c004f0ac50013c0dfc004f05430013c203c004f03970013c0e4c004f0bed0013c1514004f02cb0013c2dbc004f0ac30013c0e04004f03850013c3014004f0bcb0013c1244004f03dd0013c156c004f0adb0013c009c0277015f009dc2794027703b5009dc0334027700f7009dc15d40277043d009dc2a9c027700ed009dc188c0277013b01aa410f6072a043d84c4810f202bf0bb100afc0e1c02bf038300afc2b1402bf037f00afc150c02bf0bed00afc151402bf02cb00afc301402bf0bcb00afc0f7402bf0adb00afc156c02bf080f00afc0e5402bf003900afc19dc02bf037d00afc2b0c02bf038100afc0e1402bf0ad700afc043c02bf0a2500afc2fa41445) (ReplayFast.packedGroup 3 0x55b0096c1d0c025b01270096c0e6c025b0aad0096c18b4025b058d02d44049e101e012781c88049e05aa012783c58049e0ee2012781ca8049e0596012781c28049e07e2012782b68049e0236012783998049e0dd20127804e8049e02b2012780928049e0b1a012782d68049e0dc2012782d48049e02ea03f88078c08dc17e1002783b88009e07220027836b8009e12de002780938009e178209328007c2ec4001f03870007c0e0c001f0ac50007c0dfc001f037d0007c197c001f05430007c0e44001f02d50007c0e54001f03930007c2fb4001f05450007c0b2c001f0b6f0007c2b0c001f03810007c0e14001f06610007c19dc001f00390007c009c001f0ac90007c19fc001f0ab10007c03c4001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15f85848057e0d22015f82238057e0696015f81828057e0606015f80e98057e039203128096c2b0c025b03810096c2ec4025b03b50096c0e1c025b03830096c2b14025b037f0096c150c025b080f0096c1e2c025b07710096c0e4c025b03910096c2fb4025b05450096c0b2c025b03850096c0fc4025b056d0096c1e24025b0bc30096c2fdc025b) (ReplayFast.packedGroup 1 0x57e036a015f80cd8057e114e015f83348057e084a015f81cb8057e072a015f81c98057e0722015f811b8057e01e2))))
def a1 : List (Nat × Nat) := [(7,0x3880fc06002a013c09c), (19,0x35787101f007102780bc05a029), (120,0x7101fe0e407082bc13e08e), (147,0x7403811a1c3880fe07c033810007d038815009e02d014808403a014), (150,0xe203f81f80f8067030015007102a008403a014), (152,0x7101fc0fc07c03000e0038012008403e01d), (157,0xe806ed0e202000fa07903200c005a029), (175,0x3880ff07082bc13e091), (280,0x3880e106a82c015e0ac0500270132091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b900bec2ec402fb038700bec0e0c02fb074d00bec09bc02fb0ac500bec0dfc02fb037d00bec1fdc02fb067700bec09cc02fb00ed00bec2b0c02fb038100bec0ed402fb019d00bec083402fb067100bec09e402fb066300bec014402fb039100bec1d5402fb081900bec150c02fb080f00bec1e2c02fb039700bec0e5402fb0bed00bec151402fb02cb00bec0e1402fb03f100bec15b402fb078900bec08d402fb024700bec062402fb054f00bec202402fb033700bec0ce402fb029500bec04ac02fb039d00bec24b402fb011100bec01d402fb05b700bec05e402fb038d00bec0e6c02fb056900bec050402fb005502e6405e6101e017981ca805e6059601798496805e600ea017982db805e6011201798088805e6001601798155805e6041a01798149805e607220179816a805e60f16017981cb805e607e2017981c5805e60252017981cc805e60e860179838a805e604c2017981d8805e60f82017981fe805e6131e0179815681c82025701f10095c07b4025707c10095c2e6c025702f70353404a6023601298407804a607220129816a804a60f16012983b8804a6072e012981ca804a6059601298087804a602fa01298175804a60b8a012985c2804a615d20129830a804a610fa012981a6804a6095a0129841e804a60aee01298269804a607fe01298094804ae0122012b8163804ae0ffa04d68076c2ec401db03870076c0e0c01db0ac50076c0dfc01db037d0076c206401db07710076c0e5401db03910076c2fb401db05450076c150c01db0b6f0076c2b0c01db03810076c0e1401db047b0076c14fc01db05870076c25bc01db00270076c2f0401db03b50076c256c01db07170076c083401db02630076c098408a5000f81ca8003e0722000f85d88003e070e000f81c18003e158a000f81bf8003e17da000f82a28003e0a86000f81be8003e16de000f85618003e0702000f81c28003e0cbe000f8007803b604e200ed8076804ae1592012b83a7804ae0cfe012b8558804ae02560179855a805e610fe0179836c805e602c201798566805e60da601798523805e600260179854b805e617d601798554805e616ee017981da805e6019e0179858a805e6000a0af680b0c2ec402c3038700b0c0e0c02c3087f00b0c2b1402c3037f00b0c0df402c30b6f00b0c2b0c02c3038100b0c0e1402c303f100b0c15b402c3026500b0c16bc02c30a8700b0c1b94025b017f0544404ae16de012b8076804ae1562012b8561804ae0702012b81c2804ae0e9e012b8007804ae1762012b81c3804ae0706012b8562804ae06fe012b81be804ae0cbe012b82a1804ae0722012b816a804ae0f16012b83b8804ae072a012b85f6804ae0a8a012b8165804ae07e2012b82b6804ae1032012b83ed804ae15aa012b8372804ae0cc6012b8175804ae1672012b8547804ae11a6012b81da804ae16da012b854b804ae02be012b85fa81b6201db000f0076c2ec401db03870076c0e0c01db0ac50076c0dfc01db037d0076c197c01db03930076c2fb401db05450076c150c01db0ac30076c0e0401db080f0076c058401db0acd0076c28bc01db00130076c292c01db01790076c0c5c01db065d0076c092401db00ed0095c2ddc025703b50095c034402570b150095c283402570a730095c21b40257006d0095c1e84025709e70095c12940257026305f8403b6176200ed81c3803b6070600ed80b0803b6159a00ed8517803b6025a00ed8562803b606fe00ed82a1803b6101e00ed81be803b60cbe00ed81c8803b605aa00ed81ca803b617da00ed82a2803b6059600ed8561803b6070200ed81c2803b60a7e00ed82c5803b60b0e00ed836a803b6125600ed8524803b612d200ed8038803b602ca00ed8430803b617a200ed8565803b6025600ed8076821ea02f30bb100bcc0e1c02f3038300bcc058402f30acd00bcc28bc02f3012d00bcc2b1402f3037f00bcc150c02f3080f00bcc003c02f3066900bcc0df402f3065f00bcc0e5c02f3039500bcc0e4c02f3039100bcc2fb402f3054500bcc0b2c02f30ac300bcc0e0402f30c0500bcc2f2c02f300db00bcc0f7402f30adb00bcc24ac02f3053f00bcc05e403a70ba500e9c0ed403a70b1500e9c001415ed017985d8805e6070e017981c1805e6158a017981bf805e60a86017985f6805e60a8a01798165805e606fa0179832f805e6025a01798602805e61796017981ee805e60ab6017980b0805e6159a01798009805e6145e01798407805e6001e01798561805e60702017981c2805e607e2017982b6805e613060179850e805e617d60aac80b0c04b402c30bb100b0c0e1c02c3038300b0c2b1402c3037f00b0c150c02c3080f00b0c003c02c3027100b0c0df402c3065f00b0c0e4402c302d500b0c0e5402c30bed00b0c151402c302cb00b0c2b0c02c3038100b0c0e1402c3026500b0c16bc02c30a8700b0c301402c30bcb00b0c1d8402c303dd00b0c22ec02c3055b00b0c2b6c02c3059d00b0c1cd402c3006100b0c01bc02c3052900b0c151c02c305b702b4404b61762012d81c3804b60706012d8562804b606fe012d82a1804b6101e012d8007804b606fa012d832f804b60722012d85f6804b60a8a012d8165804b60fb6012d8331804b6057e012d809680586159a016184378058610da016180098058612ee016182c28058600c60161802f8058600ea0161827180586094e016184be8287a025b0bb10096c0e1c025b03830096c2b14025b037f0096c0df4025b065f0096c003c025b07db0096c198c025b02bf0096c2064025b05430096c203c025b03910096c0b54025b078b0096c1dc4025b03950096c0e4c025b0bed0096c1514025b02cb0096c2b0c025b03810096c0e14025b03f10096c06d4025b08d30096c0ed4025b00270096c14fc025b019b0096c229c025b02870096c057c025b0bc30096c04b402c3036500b0c22ec02c30ad700b0c156c02c3074300b0c2b6c02c3059d00b0c043c02c3062d00b0c04ec02c304c100b0c186c02c30aad00b0c05c402c3009d00b0c16340b59) (ReplayFast.packedGroup 3 0x1d3809f8074e095a01d3858c8074e0c3a01d385198074e10b601d380a78189a02530bb10094c0e1c025303830094c2b140253037f0094c2fb4025305450094c0474025306770094c150c0253080f0094c0e44025302d50094c1e2c025307710094c0e54025302cb0094c2b0c025303810094c0e14025303f10094c15b40253012900e9c0e6403a706e900e9c156c03a7074300e9c2b6c03a7015900e9c166c03a7059100e9c167403a7057f00e9c16a403a705dd00e9c058c0a8d0129808e804a6101e012981c8804a605aa012983c5804a60ee201298165804a6021e01298175804a6170a01298445804a6069a0129830a804a60802012980948074e016a01d3828b82de202fb000f00bec1f5c02fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17d8149805f60a86017d8407805f60ee2017d81cb805f60722017d85f6805f60a8a017d8165805f616de017d8561805f60702017d81c2805f607e2017d82b6805f60f12017d81da805f6041a017d80ce805f602fa01d382458074e178601d383e38074e074a01d3808e8074e025201d385658074e071a01d381cd8074e155a01d380878074e170a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5181c3801460706005185628014606fe005181be801460fee0051833b8014604e6005183eb801460f72005183a68014601da0051813c801460cc600518028805f61032) (ReplayFast.packedGroup 0 0x146001e00518137801461762))))))
def a2 : List (Nat × Nat) := [(7,0x1c407e030015009c), (40,0xe203f01c20c005401c409c021), (118,0x1c4070830015c0a805002440e203e), (148,0x7101fc0f806803001500a0048823810007d038818009c04d017007c032010), (149,0xe1067832c1920c705d828013a091), (150,0x7100fa079030808003a019), (176,0xe2030012207d038018403c01d), (188,0xd5e1c407f83e01dc0ea073038419e0be050027412208e03e81c40c804e02480f805c02d014806402c010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd80c480736073a01cd809580736159a01cd843680736098201cd83888073600c201cd80328073600be09b08095c2b0c025703810095c2ec4025703b50095c0e1c025703830095c2b140257037f0095c0df4025708190095c2dbc025701b70095c04ac039b048b00e6c252c039b022100e6c08540c69012b80ce804ae041a012b80db804ae072e012b811a804ae048e012b82a7804ae0256080880c4c038c162d01298561804a60702012985d8804a6076a01298028804a6001e01298137804a6070e012981c1804a6158a012981bf804a606fa012983fb804a60cee012983eb804a60cc6012982a1804a6101e012981c8804a605aa012983b8804a617da012982a2804a616de012981c2804a607e2012982b6804a60252018985668062608fa01898436806260c32018981d28062602f20189829f8062602fa018985ec8062613060189836c80626021e018983a18062615b6018982fa8062602760189853d82de202fb022500bec0e5c02fb031b00bec0e5402fb039300bec0e4402fb066700bec08d402fb024700bec277c02fb03e900bec075402fb01d900bec102402fb01cd0237405e6072a017981c8805e6003a06fa8094c2b0c025303810094c2ec4025303b50094c003c0253026f0094c0e1c025303830094c2b140253037f0094c0df4025307f70094c19dc025307d70094c198c025308190094c0a4c025303970094c2dbc025302650094c06dc025300ed0094c0834025302790094c0674025301790094c122c02530bc30094c04a402fb07c701d2405e61586017981c0805e61762017981da805e604de017981c3805e6070601798562805e606fe017981be805e60fee0179833b805e6036e01798076805e6033a01798338805e604f201798106805e604ca017983dc805e60722017983eb805e60eaa01798331805e61032017981cb805e617da017982a2805e60a86017981c2805e6046a01798123805e6031201798404805e60a9e0179819b805e606720179814a805e60256017980bc80e7200a30bb10028c0e1c00a303830028c2b1400a3037f0028c0df400a3000f0028c1f5c00a306630028c1ee400a308190028c150c00a303910028c0b5400a307710028c0e5c00a30bed0028c151400a30b6f0028c2b0c00a303810028c0e1400a303f10028c15b400a307890028c1d3400a3005100bec0a2402fb048b00bec2f0c02fb07c700bec0e9402fb011d00bec032402fb017d01eec2b2c07bb038d01eec0e6c07bb060901ed405f60192017d85d8805f6070e017d81c1805f6158a017d81bf805f60a86017d81c8805f605aa017d83b8805f617da017d82a2805f61586017d81c0805f6070a017d80be80f76154603dd81cc80f7615b603dd8304809b2051300510144c003c0513026f0144c2ec4051303870144c0e0c05130ac50144c0dfc0513037d0144c1fdc051306770144c09cc051307d70144c1ee40513074d0144c03b4051306710144c0e44051307550144c2064051305430144c203c051303970144c0c6c051303950144c0e4c05130bed0144c1514051302cb0144c2b0c051303810144c0e14051303f10144c15b4051307890144c0a2407bb038d01eec0e6c07bb010f01eec0c0c07bb06ed01eec0f6c07bb029501eec1ebc07bb01d301eec1aa407bb019301eec0bfc07bb0b9b01eec123c07bb024d01eec08cc07bb01d9023740f6e176203db81c380f6e070603db856280f6e06fe03db82a180f6e17da03db82a280f6e059603db840780f6e06fa03db83dc80f6e072203db83eb80f6e0eaa03db813780f6e0fee03db833b80f6e021e03db818180f6e072e03db81ca80f6e158603db81c080f6e070a03db82ba80f6e0ad203db82db80f6e026a03db827280f6e0eba03db815680f6e0f8e03a48181c1e2c060703910181c05040607005502e640bc6101e02f181ca80bc6072202f1816580bc6026602f1809a80bc602aa02f182db8205a0513026f0144c2ec4051303870144c0e0c05130ac50144c0dfc0513037d0144c1fdc051306770144c09cc051307d70144c1ee40513074d0144c03b4051306630144c2064051303970144c0e4c05130bed0144c1514051305430144c2b0c051303810144c0e140513017d0144c2a8c051303990144c08dc051302ad0144c1f1c051303a50144c09b4051302950144c1ebc051301e90144c253c051306a90144c08cc1735026d8064809b60236026d8407809b6072a026d8165809b60aea026d811d809b61782026d82dc809b600d2026d80ad822a20477011b011dc203c04770771011dc0e5404770391011dc0b2c047705cf011dc17ac04770069011dc04cc0477052902ac408de1586023781c0808de070a023783a1808de0ab6023785d8808de070e023781c1808de158a023781bf808de17da023782a2808de023602378137808de06fa023783fb808de0cee02378076808de0ce20237813c808de0a8602378407808de072e0237818d808de072a023781c9808de07e20237811b808ee0d52023b80d0808ee0326023b817f808ee1736023b84aa808ee091e023b8144808ee049a023b8119808ee074a023b80ec808ee151a023b8064808ee08de023b80b3808ee053e0738811bc09bc046f0bb1011bc0e1c046f0383011bc2b14046f037f011bc0df4046f07f7011bc19dc046f00ed011bc2b0c046f0381011bc0e14046f01d3011bc08dc0477029502ba408de1762023781c3808de070602378562808de06fe023785f6808de0a8a0237808d808de04de023781be808de0fee0237833b808de0fae02378331808de1032023782a1808de101e023781cb808de0636023781ca808de059602378561808de0702023781c2808de0e42023781ce808de04220237811b808ee1782023b82dc808ee00d2023b80ad808ee0b56023b8454808ee04da023b827d80e92046f011b011bc203c046f0391011bc0b54046f0771011bc1b8c0b6501d385f88074e047601e880bec046c02fb080f00bec0e4402fb02d500bec1e2c02fb077100bec0b2c02fb096d00bec00c40e65) (ReplayFast.packedGroup 3 0x1cd81c080736070a01cd8013807360a7e01cd81cb80736072601cd811b80736055a01cd83e380736074a01cd813680736052a01cd83d78073603a601cd84a7807360d5201cd811982e6a0067011b0019c203c006703910019c0b540067078b0019c1dc4006702cb0019c043c0067096d0019c1c04006707330019c00cc039b01330260404a600a201298007804a604de012985d8804a6070e012981c1804a6158a012981bf804a606fa012983fb804a60cee012983eb804a60cc60129840c804a60a8601298407804a607220129816a804a617da012982a2804a6059601298561804a60702012981c2804a607e2012982b6804a60f120129809480736159601cd81cd80736169a01cd8087807360a7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1cd85d880736070e01cd81c180736158a01cd81bf8073606fa01cd8007807360fae01cd833180736103201cd85f6807360a8a01cd82a180736006601cd84848073615ae01cd85d880736070e01cd81c180736158a01cd81bf8073606fa01cd840c807360a8601cd85f6807360a8a01cd83eb807360cc601cd801980736154601cd80db807361586) (ReplayFast.packedGroup 0 0x1cd80948073600a2))))
def a3 : List (Nat × Nat) := [(25,0xe201f40f207102780b4052019), (40,0x7101f80e106002a00e2021), (148,0x7101f80e106002a00e204e), (149,0x1c407e03841920c0057827412204e), (188,0x71005e02d014807c022008), (190,0xe203fc1c20cf06682c015e09d), (196,0x7902480dc060029012008003e019), (230,0xe203f01c20c005402440fa071), (233,0x3880ff072038415e08e), (285,0x3b51abc38807d03901c40dc068032014005a029), (376,0x1abc38817107e03e010007c038819005a029), (385,0x1c403c81a00ce03e01800a4048016), (493,0x3b507101c20c0054027412207903881b00c804f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7710048c2ec4012303870048c0e0c01230ac50048c0dfc01230bed0048c1514012305430048c2dbc01230ac30048c0e04012300910094c2b340253047d0094c04a4033301cd00ccc1974033301eb00ccc09ac0333061900ccc0e9403330199010bc14fc042f092b010bc07fc1595019981cb806660636019981ca806661756019985bb8066613be019982448066605fe019980cc8085e0ed6021780ec81d9a03ff039500ffc0e4403ff02cb00ffc204c03ff00750291407ae176201eb81c3807ae070601eb8048807ae159a01eb80e6807ae0cba01eb8028807ae001e01eb8562807ae06fe01eb85f6807ae0a8a01eb82a1807ae06fa01eb8331807ae137601eb80f5807fe0a7e01ff800e807fe1596092a80f5c199c03d7039300f5c092403d7031700f5c1dc403d7042500f5c0e5c03d70bb100f5c0e1c03d7038300f5c2b1403d7037f00f5c2fb403d7054500f5c150c03d70ac300f5c0e0403d70bab00f5c091c03d709ff00f5c1dbc03d7034500f5c085c03d709fd00f5c0ab403d7047300f5c0e9403d7029904b140076072a001d81bf800760a8a001d829f80076003a01eb8291807ae00ee0b0a80e6c2ec4039b038700e6c0e0c039b009100e6c2b34039b005100e6c2b14039b037f00e6c150c039b080f00e6c2fb4039b054500e6c0b2c039b0c0500e6c2f2c039b01cd00f5c07ac03ff010f0346407ae176201eb81c3807ae070601eb8562807ae012201eb8566807ae039a01eb8028807ae06fe01eb85f6807ae0a8a01eb82a1807ae025201eb81be807ae001201eb859a807ae0a7e01eb8135807ae180a01eb85b7807ae08fa01eb8407807ae072a01eb81c8807ae166201eb855d807ae073201eb84ef807ae174e01eb84d2807ae15b601eb84b5807ae0cc201eb821b82722039b0bb100e6c0e1c039b038300e6c0244039b0acd00e6c0144039b0c0500e6c036c039b0bcb00e6c04a4039b0ac500e6c0dfc039b054300e6c203c039b000f00e6c0e44039b02d500e6c1dc4039b0bed00e6c1514039b02cb00e6c0df4039b0ac300e6c0e04039b038500e6c0fc4039b056d00e6c1e24039b066300e6c26ec039b01cd00f5c2b2c03d7039b00f5c24ac03d7060900f5c043c03d7053f00f5c0bc403d7035700f5c19c403d706f700f5c0a7c03d706ed00f5c2d2403d70065041b40736001e01cd85d880736070e01cd81c180736158a01cd81bf8073606fa01cd84dd807360cc601cd802880736179601cd860280736025201cd85b78073617da01cd80488073608fa01cd8566807360a8601cd840780736072a01cd81c8807360a8a01cd816580736158601cd81c080736070a01cd81f880736023601cd80d280736166201cd81cc807360e8601cd856d807360c0201cd853c807360a7e01cd81d28073613be01cd81238073612d601cd84e180736130a039c80d2c203c034b039300d2c0e44034b010f00d2c0bac034b06f700d2c04cc034b015504d6404a616de012985f6804a601220129823e804a61762012981c3804a6070601298566804a600a2012981cb804a6001e0129818d804a6084a012981c9804a6158a012981bf804a60a8a012982a1804a606fa01298561804a60702012981c2804a604e6012983f1804a610c201298602804a612560129818b804a60cba0129829f804a613be012985d5804a616ee0129817f804a60e9a012984ff804a60ef6012981a280c4a012300510048c2ec4012303870048c0e0c01230ac50048c0dfc012305430048c203c0123000f0048c09bc012307710048c0e4401230bed0048c1514012302cb0048c0df401230ac30048c0e04012303850048c0fc40123056d0048c1e24012302650048c16bc012308710048c1f2401230c050048c2f2c012307610048c19dc012300910094c2b2c0253038d0094c0e6c0253055b0094c043c025307790094c1e1402530a390094c209c025304e70094c051c0253014d0094c053c025308b904c8402461762009181c3802460706009185628024606fe009181be80246001e00918132802460f920091833b8024600a2009182d780246180a009181378024610e2009183b0802460f7e009181c8802460ed2009183aa8024616de00918248802461796009182a180246101e009181cb8024606360091816a802460ee2009181ca802460726009185f6802460a8a00918561802460702009181c28024601220129856b804a6073201298333804a60ab6012985f0804a60a7e012980ce804a6048e012984f2804a603d2012981f0804a6064201298143804a60602012981a5804a60522012984f1804a601d2012981d2804a6032e01298103804a60456012980f5804a60f860129824c804a609060129823b804a6034a01298317804a60676012980ff8228201d300d50074c16fc01d300e90094c1534025302d30094c25940a690091808d80246101e009181c88024605aa009183c5802460ee2009181cb80246072a0091816580246021e009181758024601c20091830a802460c7a009182cb80246029e00918048824ba00a30bb10028c0e1c00a303830028c2b1400a3037f0028c150c00a3080f0028c003c00a3026f0028c0e5400a30bed0028c151400a302cb0028c0df400a30ac30028c0e0400a303850028c206400a307d70028c1fdc00a306630028c01440253012900e6c073404430acd0110c21b4044300d10110c007c044305e90110c1cbc0443006d0110c16dc178101cd85d880736070e01cd81c180736158a01cd856180736070201cd81c28073606fe01cd82a18073617da01cd82a28073606fa01cd840c80736025201cd8013807360a7e01cd802880736001e01cd8137807360fee01cd833b807360f7201cd81c8807360fae01cd83aa807360cc601cd8407807360ee201cd81658073607e201cd82b6807360f1201cd80db80736039a022181c6808860736022180878088603120221818180886073a02218376808860422022181ed80886052a022180c380886170a022180e980886178604e480c3c1aa4030f01a100c3c061c1169) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfd8528817f200670ac30019c0e0400670bb10019c0244006703b50019c01440067000f0019c09bc006703910019c0e1c006703830019c2b140067037f0019c150c0067037d0019c0e14006703f10019c15b4006707890019c0994006707bf0019c16bc006707690019c21c4006707c90019c1d5400670c050019c2f2c006707610019c0334006700f70019c00cc01fb039b007ec043c0d910033807b800ce019a003385d8800ce070e003381c1800ce158a003381bf800ce06fa003383b0800ce072a003381c8800ce17da003382a2800ce0a8600338561800ce0702003381c2800ce006600fd81cc803f60ab600fd856d803f60c4a00fd807e80406020201298381826d2012300510048c003c0123) (ReplayFast.packedGroup 2 0xfd85d8803f6070e00fd81c1803f6158a00fd81bf803f617da00fd82a2803f6023600fd8561803f6070200fd8048803f6076a00fd8019803f6159a00fd8068803f600a200fd82a1803f6059600fd81c2803f6180a00fd85e5803f610e600fd80d2803f6073200fd82ad803f615b6))))
def a4 : List (Nat × Nat) := [(14,0x6340e202b815807d03880a403e011), (25,0x3880fc06002a0122071), (40,0x3880fc0708300150071), (72,0x3880fc0678300150071), (116,0x70235782000fa07103081780a804d01f00f0076038010007c032016), (126,0xe203f01f00c005401f40e201f), (195,0x3401920af050027412208f), (210,0x38808003e81e40e206c03080a4048011), (255,0xe201f40e202f01680a4032011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e50018c2b3c00630bb10018c0e1c006303830018c2b140063037f0018c150c006303910018c0b540063078b0018c1dc400630bed0018c1514006302cb0018c107400630ad90018c0154006301090018c020c006301510018c0f7c00630031025e404ae00d2012b80ad804ae098a012b82c8804ae04c2012b800c804ae0c9e012b83e0804ae0fce012b85c0814c201fb0671007ec0e5c01fb031b007ec0e5401fb0393007ec074c01fb07af007ec1aa401fb0193007ec0bfc01fb0b9b007ec14b401fb024d007ec08cc01fb01d90237400be1762002f81c3800be0706002f8562800be06fe002f81be800be10de002f8139800be0066002f85b7800be003a002f8558800be1586002f81c0800be070a002f81f8800be0ada002f840c800be0dca002f8175800be001e002f8137800be0fee002f833b800be0fae002f81c8800be0f72002f83aa800be0cc6002f83a7800be159e002f8564800be072e002f818d800be0a86002f816a800be0f16002f83b8800be072a002f81c9800be17da002f82a2800be0596002f8017803f6055a00fd858e803f6163e00fd83e3803f6152e00fd83b6803f600a200fd8048803f6083a00fd814a803f603d200fd83d7803f60d5200fd84a7803f604660b9a8048c16e4012300690048c056c16cd0051808480c0a0067000f0019c09bc00670bb10019c0e1c006703830019c2b140067037f0019c0df4006707f70019c19dc006707d70019c198c00670b6f0019c007400670ac30019c0e04006703850019c0fc40067056d0019c2064006706e50019c2ac40067074f0019c2b24006705430019c0e44006702d50019c2fb4006705450019c0b2c006703b50019c00cc00a306d90028c2d3400a30a970028c014401230acd0048c11f4012306d30048c29ec0123017d0048c1bf4074900518561801460702005185d880146076a0051811a80146070e005181c180146158a005181bf8014606fa005183eb801460cc6005181cb801460726005180db80146041a0051809580146073a0051844b80146055a005185968279200670ac30019c0e0400670bb10019c0ed400670b6f0019c007400670ab10019c0e14006703f10019c15b4006703870019c0e0c00670ac50019c0dfc0067037d0019c2064006706e50019c0bac0067000f0019c09bc006707f70019c19dc006707d70019c0e44006707b90019c1d54006706630019c1d3c00670acf0019c2fb4006705450019c150c006702730019c21bc0067020d0019c00cc00a305f70028c00bc00a3057b0028c09ec00a307470028c067400a3012b0028c1b1c00a3039d0028c277c1125003385d8800ce070e003381c1800ce158a003381bf800ce06fa00338437800ce041a00338139800ce103200338561800ce0702003381c2800ce16de0033800e800ce0e9e00338007800ce072e003381ca800ce0726003381c8800ce17da003382a2800ce0a8600338156800ce163a003383e3800ce046a003383b6800ce165a003384f2800ce12a20033829f800ce053e05b48017c0bac005f03910017c0b54005f078b0017c1dc4005f03930017c0b2c005f05c50017c04ec005f057b0017c0434005f062d0017c29f4005f051b0017c00bc0067014d042840076072a001d81c8800761762001d81c3800760706001d85628007606fe001d85f6800760a8a001d82a1800761586001d81c080076101e001d8028800760122001d81da800760066001d85668007601a2001d800e803f604d600fd807e8066615960199859d806660bfa0199857b8066605720b3e807ec007401fb0ac3007ec0e0401fb0bb1007ec024401fb03b5007ec0e1c01fb0383007ec00cc01fb0acd007ec034401fb0ac5007ec0dfc01fb0bed007ec151401fb0841007ec014401fb0543007ec203c01fb0771007ec0df401fb0385007ec046c01fb01ff007ec14fc01fb00fd00ccc04a40333086100ccc2f44033306ab00ccc0dec0333065b00ccc17440333050900ccc04140c4900fd85d8803f6070e00fd81c1803f6158a00fd81bf803f60a8600fd8019803f6159a00fd800e803f6001200fd8135803f616de00fd85f6803f608fa00fd8028803f6101e00fd81cb803f6001e00fd818d803f60ee200fd8212803f6072600fd81c8803f60a8a00fd81be803f6158600fd81c0803f604e600fd83f1803f60e9a00fd8602803f60f6a00fd82ef803f6062e00fd832e803f6074a00fd85d6803f60d1e00fd81a1803f600ea00fd8501803f60a4200fd813a81aba003b0ac3000ec0e04003b0bb1000ec0244003b03b5000ec0e1c003b0383000ec00cc003b0acd000ec0344003b0051000ec2b14003b037f000ec150c003b080f000ec003c003b0bed000ec1514003b037d000ec26ec003b001d007ec2b2c01fb0aaf007ec21cc01fb00f7007ec17f401fb004b05de40076001e001d85d880076070e001d81c180076158a001d81bf8007606fa001d84dd800761586001d81c0800760122001d81da800760066001d85668007601a2001d85f6800760a8a001d84208007600a2001d82a180076101e001d83b880076070a001d808d8007601fa001d832e80076003a019980948066611e201998430806660d56019981bd806660cb6019982848066600e6019985e8806661762019981c3806660706019985628066606fe019981be8066613760199807b80666003e0199833b806660cc60199817c80666072e0199818d8066604de019985df82442025303950094c0e44025305fd0094c2bdc0253006d03c8400760726001d8124800761762001d81c3800760706001d85628007606fe001d82a18007617da001d85668007606fa001d84dd80076003a01298338804a6003e01298331804a605f201298068804a6101e012981cb804a60636012982a2804a61586012981c0804a6070a012981f8804a604e6012983f1804a6106a01298430804a61566012983d2804a6168e01298080804a6174601298156804a60a02012983dd804a60fda0129812a81122020303950080c0e44020301330080c04d415e9) (ReplayFast.packedGroup 4 0x3181f8800c60ada0031840c800c60dca003183eb800c60cc60031833b800c6006600318017800c60a860031816a800c6156200318175800c617da003182a2800c60596003185ae800c60122003185a6800c6152e003183a7800c60db2003183dc800c60eaa00318567800c60f16003183b8800c6072e003181ca800c6036e0031807e800c6066e0031819c800c6052a00318018804ae04f6012b84aa804ae074a012b83b6804ae02560151820e8054615b20151802a8020a0257031b0095c01a40257015b0095c2d9c0255009183f380246010a00918043802460c6609ae8018c0bac006303970018c0c6c006303910018c0b540063078b0018c1dc4006303950018c0b2c0063038b0018c01440063057b0018c02440761002f8019800be16de002f800e800be1562002f8561800be0702002f81c2800be07e2002f82b6800be1762002f81c3800be0706002f8562800be06fe002f81be800be1032002f8372800be05d6002f8007800be04de002f83fb800be0cee002f83eb800be0722002f83dc800be0eaa002f8331800be0cfe002f8564800be072e002f818d800be0a86002f816a800be0f16002f83b8800be072a002f85f6800be0a8a002f8165800be04e6002f8437800be005e0031813d800c60e8e003184aa800c6074a003183b6800c6080e00318549800c601fa0031814a800c60062015180348054602b6015185b3804aa00630b6f0018c2b0c006303810018c0e14006303f10018c15b40063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3181c0800c6070a003181c8800c616de0031800e800c615920031833f800c6001e00318137800c61762003181c3800c6070600318562800c606fe003181be800c60fee) (ReplayFast.packedGroup 0 0xc61586))))
def a5 : List (Nat × Nat) := [(14,0x1c407e0300150071), (23,0x3880fc0708300150021), (24,0x3880fc0708300150091), (40,0xe201e40ce03e01800a4048016), (72,0x3811abcaa813703c813c07c037010007c032004), (128,0x2aa07102e203001680a4022004), (148,0xaa81c4036014009e03001680a4040011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67700bac1f5c02eb075100bac09cc02eb00ed00bac19c402eb065f00bac203c02eb081900bac0e5c02eb031d00bac0e4402eb02d500bac1dc402eb039500bac0e4c02eb0bed00bac151402eb02cb00bac00cc02eb03a500bac088c02eb078300bac1afc02eb01a100bac075c02eb025300bac105c02eb08cf00bac09d402eb039d00bac032c0d05015b80188056e09d6015b85d88056e070e015b81c18056e158a015b81bf8056e06fa015b83ed8056e0cc2015b833b8056e0fae015b83a88056e04e6015b80768056e0ce2015b832f8056e0726015b818a8056e1032015b81cb8056e001e015b818e8056e084a015b85f68056e0a8a015b82a18056e16de015b85618056e0702015b81c28056e17e6015b85cc8056e02b601758156805d602f6017581c7805d602d2017581d2805d6044601758107805d60f060175824a805d608b60175810c805d60fbe01758109805d6088601758188805d608be0175835b805d60f6601758360805d603b601758315805d60f2a017580e3805d6111e017584488127a02d3010f00b4c0e4c02d3031500b4c203c02d3039100b4c0b5402d3078b00b4c1dc402d302cb00b4c047402d3094100b4c032402d3013500b4c01d402d3014f00b4c220c02d304c100b4c132402d3057500b4c097c02d3007d00b4c0bb402d3035100b4c2ca402d3028b00b4c099c089d015b81398056e1762015b81c38056e0706015b83ed8056e0fae015b83a88056e158a015b81bf8056e06fa015b83308056e0cee015b80768056e17e6015b80188056e0a86015b80878056e0cbe015b84078056e1032015b81cb8056e001e015b818e8056e0ee2015b81c98056e0722015b85f68056e0a8a015b81658056e1586015b81c08056e070a015b80198056e074a015b81118056e041e015b83c18056e0342015b807e8056e053a015b808c8056e022a015b830d8056e02a2015b82b48056e071e015b807d8056e0256015b835e8056e0542015b80ba8056e0f02015b83af8056e04a6015b846780e7202a3080f00a8c0e4402a3083f00a8c0534106d012b807d81a0201fb010f007ec2e1409c90033800d8301a00630bb10018c0e1c006303830018c2b140063037f0018c0df4006307db0018c1984006306770018c1f5c006307510018c09cc006300ed0018c150c0063080f0018c0e5c0063000f0018c0c74006307710018c0e4c00630bed0018c151400630ac30018c0e04006303b50018c232c0063020d0018c06740063039d0018c2a2c006302ad0018c08bc0063001d0018c0e940063002f0018c2d8c006306bf0018c1ea4006302530018c1f940f2d002f80ce800be116e002f83ed800be0f36002f85cc82152003b011d000ec2e1416e5000f81ca8003e0722000f85d88003e070e000f81c18003e158a000f81bf8003e0a86000f85f68003e0a8a000f81658003e06fa000f85b78003e1586000f81c08003e070a000f800e8003e1592000f83a78003e1562000f80178003e156a000f80188003e159a000f83698003e0fc6000f85238003e0db2000f854b8003e0066000f80498003e1552000f8007803f6152a00fd85bb803f6076a00fd8067803f615ba00fd857b803f605720b3e8007c0074001f0b6f0007c2ec4001f03870007c0e0c001f0ac50007c0dfc001f05430007c2fb4001f05450007c0b2c001f0ab10007c00bc001f0ab50007c00c4001f0acd0007c1b4c001f037d0007c1f8c001f00330007c024c001f0aa90007c09ac001f0a470007c2a5c001f0ac30007c0e04001f03850007c1d3c001f06d90007c2b24001f03970007c003c01fb031b007ec0e4401fb0271007ec19dc01fb0a55007ec290c01fb039d007ec2eac01fb09ef007ec0a4414ad009380048024e02fe009381758024e12e20a768019c007400670b6f0019c00bc00670ab50019c2ec4006703870019c0e0c00670ac50019c0dfc0067037d0019c00c4006707e30019c2fb4006706d30019c2b3400670ac90019c003c006705430019c2b0c006703810019c26ec006700330049c0ed4012700f70049c033c01270add0049c012c17790033800e800ce16de00338561800ce0702003381c2800ce1762003381c3800ce070600338562800ce06fe003382a1800ce17da003382a2800ce159e0033833f800ce156200338017800ce156a00338018800ce08fa00338369800ce0e9e003381be800ce0fc60033836c800ce159a00338523800ce152e00338007800ce1376003380198024e1552009385508024e0cce009382ca8024e1592009382128024e072e009381c98024e07e2009382b68024e1096009384ef8024e1756009384e58024e04b6009384ff8024e1606009384fe80e92006706670019c1e2c006707710019c0e5c006703930019c0e44006702cb0019c0fc40067017f0019c0bac006705c50019c04ec0067057b0019c0a540067010d0019c18b400670a7d0019c146c006707af0019c299c0067014b0019c0b8c0067026304ba400c6003a003185b7800c6005e0031855a800c615620031833f800c6159e00318007800c604de003183b8800c6072e003181ca800c60722003185d8800c6070e003181c1800c6158a003181bf800c60a86003185f6800c60a8a00318165800c606fa00318561800c60702003181c2800c607e2003182b6800c604ca003183df800c60b5e003183b4800c610e20031844a800c60f92003183aa800c60dca0031833b800c602fe003183bc800c605d6003182fb800c6146e00318413800c60af6003180a5800c602d200318273800c6012605968017c2dbc005f001d0017c2ac4005f0ac90017c003c005f026f0017c2ec4005f03870017c0e0c005f0ac50017c0dfc005f05430017c0e44005f02d50017c2fb4005f05450017c0b2c005f037d0017c2b0c005f03810017c0e14005f03f10017c15b4005f08190017c1f5c005f07f70017c1b94005f06630017c19dc005f02eb0017c00bc00630b5d0018c00c400670acd0019c1b4c00670a7b0019c2c3c006700630019c0184006700650019c017c1361) (ReplayFast.packedGroup 3 0x1758017805d616c60175835f805d60f5201758129805d60fca079680adc047402b7001b00adc034c0d1100318139800c61762003181c3800c6070600318562800c606fe003181be800c60fae0031832f800c6001e003181cb800c617da003182a2800c60a8600318561800c60702003181c2800c60062015b80ad805d6068e01758493805d602ea017b8156805ee02f6017d81c7805f602d2017d81d2805f60446017d81208127202eb0ac300bac0e0402eb038500bac003c02eb015b00bac249c02eb003100bac0a5402eb061b00bac0ce402eb0b6f00bac13ac02eb033700bac0d8c02eb0bb100bac0e1c02eb038300bac2b1402eb037f00bac150c02eb010f00bac0df402eb07db00bac198402eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17581bf805d606fa017583ed805d60cc20175833b805d60fae017583a8805d604e601758076805d60cbe017582a1805d6101e017581cb805d6001e0175818e805d60ee2017581c9805d617da017582a2805d6059601758561805d60702017581da805d6119601758106805d6073a01758545805d6022201758156805d6045e017580ad805d6074a) (ReplayFast.packedGroup 0 0x17585d8805d6070e017581c1805d6158a))))
def a6 : List (Nat × Nat) := [(7,0xe203f01800a8), (14,0xd0050024411c08003c81c409a04901e00c005a029), (23,0x3880fd072038419e0cd057826412204e), (24,0xe203841800a804c81e40e2021), (25,0x1abc1f0080038813c09a03c01800b405201d), (73,0x38807d03c81840600290120080032011), (126,0xd0050024411c08003c81c40d804f01e00c005a029), (149,0x10007f03c81d00dc06802780f806e01f), (168,0x7101fa0e406e0334100079038819c052024), (173,0x100071034013409203c01800b404801d), (180,0x3b51abc3880a004c81e40e204f02680b405201d), (186,0xe203841800a804c81c409c021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8870023c26f4008f03910023c1d54008f020d0023c198c008f05430023c203c008f08190023c1dc4008f03970023c2fb4008f05450023c0b2c008f03850023c0fc4008f011d0023c0074008f039d0023c251c008f07c10023c0984008f06270023c01d4008f009b0023c14a4008f01250023c0a54008f01510023c0e64008f0a910023c1d0c008f05690023c16a4008f0047040640546029e0151803a80546101e015181c88054605aa0151808780546102a0151801a81302024b0ac30092c0e04024b0bb10092c0ed4024b019d0092c1e6c0061001d85d880076070e001d81c180076158a001d81bf800760a86001d8407800760722001d816a800760f16001d83b88007617da001d82a2800761586001d81c080076070a001d8496800760222001d800e8049601a601258099804960112012581cc80496154608c88018c0e5c0063031d0018c2ec4006303870018c0e0c00630ac50018c0dfc0063037d0018c2b0c006303810018c0ed4006308d30018c221c006302730018c089c00630b910018c0834006302650018c2dbc00630b210018c2e5c006307a903ea400be1762002f81c3800be0706002f8562800be06fe002f82a1800be101e002f85f6800be0a8a002f81be800be0fae002f83ed800be0cbe002f8330800be0062002f801780496024a015185668054600260151806880546162a0151800f80546141a0151803681292024b0bb10092c0e1c024b03830092c2b14024b0ac30092c0e04024b03850092c0dfc024b05430092c2fb4024b05450092c0df4024b08190092c00bc024b00270092c14fc024b06710092c13ac024b00310092c1f5c024b065f0092c0e4c024b03150092c1f6c024b03970092c003c024b031d0092c1094024b0b6f0092c06e4024b017d0092c049402a302ad00a8c2f2402a3015100b4c0e9402d3022300b4c083c02d3078300b4c2fe402d3049500b4c116c02d3021900b4c1f7c02d3021300b4c0c4402d3034700b4c117c02d306b700b4c1ecc02d3044300b4c1b0402d301db00b4c18ac02d3079500b4c071c02d3088f00b4c2244093d015185d880546070e015181c180546158a015181bf805460a860151840780546072a015185f6805460a8a01518561805460702015181c28054602d20151806482a42024b000f0092c06e4024b0bb10092c0e1c024b03830092c2b14024b0ac30092c0e04024b03850092c0dfc024b05430092c2fb4024b05450092c0df4024b08190092c00bc024b00270092c14fc024b017d0092c19c4024b04eb0092c00c4024b03950092c1f5c024b065f0092c1f6c024b06610092c00e4024b080f0092c0e5c024b031d0092c0e44024b02d50092c1dc4024b03930092c0b2c024b0b6f0092c00cc024b03a50092c088c024b020f0092c1e0c024b01a10092c042c024b061b0092c0544024b010f0092c049402ff033700bfc0ce402ff06bf00bfc0d8c02ff01d700bfc094c02ff041700bfc233c02ff027500bfc0e7402ff00cb034140546005e01518018805461762015181c3805460706015185628054606fe015181be805460fb601518330805461032015185f6805460a8a015182a1805461586015181c080546070a015181f880546121201518548805460e86017a8092c042c024b06770092c203c024b07710092c0e44024b02cb0092c03f4024b01510092c0454024b05690092c0e3c024b00fb0092c1af4024b016f0092c05c4024b01770092c20ac06c1002f8018800be072a002f85d8800be070e002f81c1800be158a002f81bf800be06fa002f83eb800be0cbe002f83ed800be0cc2002f801c800be0726002f818a800be0a86002f8407800be072e002f8007800be063a002f83b8800be084a002f85f6800be0a8a002f8561800be0702002f81da800be005e0125856680496165e01258525804960a7e012581048049604320125810280496068e012580ba80496074a012584cd804960e3a01258092805fe04ce017f8147805fe055a017f83358127202eb033700bac082402eb031d00bac088c02eb09e900bac090402eb06bf00bac079c02eb07bd00bac094c02eb048100bac0bdc02eb09db021f404960e36012584cd8049612c60125812f8049604ce0125814c804960e9604588017c2b0c005f03810017c2ec4005f03b50017c0e1c005f03830017c2b14005f037f0017c0df4005f07db0017c1984005f06770017c1f5c005f065f0017c150c005f080f0017c0e5c005f000f0017c0c74005f07710017c0e4c005f0bed0017c1514005f02cb0017c06e4005f08cb0017c0834005f00ed0017c0e74005f0a8b0017c0444005f02ad0017c08bc005f015b0017c0e94005f002f0092c2d8c024b06bf0092c1ea4024b02530092c1f940f2d003185d8800c6070e003181c1800c6158a003181bf800c606fa003183ed800c60cc20031833b800c60fae0031832f800c60a8600318407800c6103200318007800c607220031816a800c60ee2003181ca800c617da003182a2800c61586003181c0800c6070a00318139800c60ea200318076800c60062012580ba8049609d6012580be80496152201258092805fe02fe019381568064e1816019380648064e074a019381118064e041e019383c18064e17f20193822d8064e03420193810c8064e0426019381ce8064e0d6e019380888064e08720193814e8064e0dc605b08064c0494019302cb0064c0474019309410064c006c019300c900c9c04d40327071f00c9c2f04095d017f85d8805fe070e017f81c1805fe158a017f81bf805fe06fa017f840c805fe0062017f8007805fe04e6017f83ed805fe0fae017f83a8805fe0cc2017f833b805fe01da017f80be805fe1522017f80ba805fe1586017f81c0805fe070a017f81cc805fe0e86017f832f805fe0a86017f8407805fe0ee2017f85f6805fe0a8a017f81f8805fe0066017f80bd805fe074a017f8107805fe0f06017f80d08042a02fb092705f9405ee01f605a88085c203c021703910085c0b54021707710085c04640217010b00bdc1b8c09c9) (ReplayFast.packedGroup 4 0x79c0e5401e706610079c197c01e700390079c198c01e702cb0079c22ec01e702bf0079c19c401e702790079c19dc01e702930079c0e5c01e7031d0079c0aa401e707710079c0e4c01e703910079c1e6c01e70a2b0079c215401e707950079c0a1c01e703490079c06f401e704170079c09dc01e701d70079c1e0401e7029d0079c131c01e703f50079c01c401e700730079c01d401e704e10079c1bbc01e70b930079c17c401e703f70079c03cc09b500ed833b803b6176200ed81c3803b6070600ed8562803b606fe00ed81be803b6005e00ed8331803b60a8600ed8407803b6103200ed8007803b6072200ed816a803b60ee200ed85f6803b60a8a00ed8165803b6158600ed81c0803b6070a00ed829f803b60b1600ed84b7803b6169a00ed85e0803b615b600ed8264803b6120e00ed804482272008f0bb10023c0e1c008f03830023c2b14008f037f0023c0df4008f0ac30023c0e04008f03b50023c234c008f06610023c19dc008f020d0023c00bc008f08190023c003c008f03970023c0e54008f02730023c221c008f00ed0023c089c008f01690023c0e94008f004700bfc0ab402ff0b2500bfc2c8408350169818e805a6044e016985c8805a6032e0169827d805a607e6016980ec805a60d7e08568023c2b0c008f03810023c2ec4008f03b50023c0e1c008f03830023c2b14008f037f0023c0df4008f08d30023c1984008f06770023c09cc008f00ed0023c0674008f000f0023c00bc008f))
def a7 : List (Nat × Nat) := [(14,0x7101f00d006002a014009104702000e204d02480f8032016), (23,0x3880e106002a0132071), (24,0xe203f41dc0e40708324180098048823809c021), (35,0xe203841800a804881c409c021), (100,0x1abc1f007f038813c09a03b01800b405201d), (118,0x3880e1067830015c0a8038808003e016), (121,0x17403880fd072038419e0cd0578278138098047013809803001680a4040010), (133,0x7101a00a00488238100071032813c05a029), (146,0x7101fa0e407083241800af04c024409c021), (168,0x1c409682000f20710148090042019), (180,0x3f41c20cf06682ec15e0a004e824409c03b), (186,0x7e83941c20cf06683241760b70560270132090), (189,0x1d00dda1c404001fc0e206402780b405201f), (190,0xe203fc1fa0e10578280132091)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd807e80736073201cd8548807360e8605a88065c24b4019700cb00e6c0444039b013302554068e176201a381c38068e070601a385628068e06fe01a381be8068e10de01a381398068e158601a381c08068e070a01a382a18068e17da01a382a28068e103201a3800e8068e004e01a3829f8068e0ce201a382758068e005e01a381cb8068e001e01a3818e8068e072a01a381c98068e16de01a381388068e110e01a384de8068e044e01a385c88068e0d5201a380238068e034601cd815680736164601cd80d880736087601cd819b80736068e01cd81b180736093601cd80eb8073603b201cd820b80736109201cd80dd80736031a06a680d8c19c40363039700d8c0e4c0363033f00d8c07140363033d00d8c1b2c0363041700d8c06ec0d4d01a385d88068e070e01a381c18068e158a01a381bf8068e17da01a382a28068e158601a381c08068e001e01a3800e8068e09d601a381398068e06fa01a384378068e005e01a381388068e110e01a381c28068e0a8601a3840c8068e004e01a3829f8068e072e01a3818e8068e044e01a385c88068e0d5201a380238068e074a01a3808e8068e137a01a383318068e101e01a380c88068e042201a381ce8068e125a01a380888068e026604e480c8c2ec40323038700c8c0e0c03230ac500c8c0dfc0323054300c8c203c0323077100c8c2fb40323054500c8c2b0c0323038100c8c0e14032303f100c8c042c032300fd00c8c0e6403230a9100c8c1d0c02f5004781cb8011e063a004781138011e1722004781ca8011e041e004783298011e032e0047827d8011e06020047822a8011e0362004780ec8011e035e0047835f8011e0d66004782b2818c2003b0bb1000ec0e1c003b0383000ec2b14003b037f000ec0df4003b002f000ec198c003b0543000ec203c003b0391000ec2fb4003b0545000ec0b2c003b001d0023c2b34008f086f0023c21b4008f004700c8c1fdc032302bf00c8c004c0323097700c8c16140323006300c8c017c0323007500c8c138c032304a700c8c25f4143d004785d88011e070e004781c18011e158a004781bf8011e06fa004782a18011e17da004782a28011e101e004780178011e0cc60047800e8011e159a004784368011e008e0191829f806460ce201918007806461586019181c0806460ee201918437806460c32019181d2806460446019185b78064608fa019181da806461032019181cb80646063a019181c88064605aa019181ca8064607260191833b806460046019183958064615a2019184de8064601da0191835f8064603ae019182048064604ea01918391806460a420191844e8064600c6019180308064600ca0191802f8064615b609b080bfc102c02ff040500bfc06440d4d00ed83cd82982008f0a050023c05e40fed001d8561800760702001d85d880076076a001d81c3800760706001d85628007606fe001d81be80076005e001d8331800760a86001d8407800761032001d800780076072e001d81ca8007617da001d82a28007611a6001d8106800760cc2001d802380076003a00ed8156803b601da017f80c9805fe15a2017f8113805fe036e017f8590805fe164a041a8076c007401db02ad0076c2b0c01db03810076c2ec401db03b50076c0e1c01db03830076c2b1401db037f0076c0df401db08d30076c198401db002f0076c0e4401db07550076c011c01db00ed00bfc067402ff026500bfc150c02ff080f00bfc003c02ff039700bfc0e5402ff0bed00bfc151402ff03a500bfc1f1c02ff093900bfc197c02ff00f300bfc2f2402ff003900bfc0a54056d001d8023800761762001d81c3800760706001d85628007606fe001d81be800761586001d81c080076076a001d8469800760cc2001d8017800760cc6001d82a180076101e001d81ca8007617da001d82a28007602fe001d80c98007615a2001d80db800761762001d81c3800760706001d85628007606fe001d82a18007617da001d82a280076072a001d84078007606fa001d8017800760cc6001d8561800760702001d81da8007611a6001d833080076008e001d80bf800760326001d856880076023a001d8142800760722001d83aa8007601da001d80ce800760cee001d8106800761032001d81cb80076001e001d818e800760ee2001d8212800760726001d800e8068e073a01a384a38068e0f3a01a385c88068e0f8201a381308068e031a01a383138068e0d6601a383538068e00de01a380f88068e0be601a380e48068e033201a380d08068e051601a384358068e0bce01a3813381522034309e100d0c1ea40a95019981c9806660d4e019980dd806660ce2019981cb806660f36019983e58066604020199840480666038a0199819880f92032702bf00c9c00e41335017f8561805fe0702017f85d8805fe076a017f81c3805fe0706017f8562805fe06fe017f81be805fe11a6017f8330805fe005e017f81c8805fe0eaa017f8023805fe01da017f80ce805fe0ce2017f833b805fe04ca017f8331805fe0a86017f8407805fe1032017f81cb805fe001e017f818e805fe0552017f83c5805fe072a017f85f6805fe0a8a017f8165805fe074a017f8111805fe02fe019380db8064e0cbe019380798064e00720193819b8064e052a019381208064e0d7e0193815b8064e03ae0193849f8064e07320193809f8064e021e019380c48064e0b9a019381ce8064e04ea019383de8064e0346040880bfc003c02ff0bb100bfc2b0c02ff038100bfc0e9402ff022300bfc0ed402ff038700bfc0e0c02ff0ac500bfc0dfc02ff037d00bfc234c02ff066100bfc00bc02ff039100bfc1d5402ff004700bfc03b402ff019d00bfc19dc02ff020d00bfc099402ff066300bfc150c02ff080f00bfc206402ff039700bfc0c7402ff02a900bfc0e5402ff0bed00bfc151402ff02cb00bfc05a402ff065f00bfc00e402ff00f300bfc0a5402ff06bf00bfc0adc02ff02a700bfc094c02ff093f00bfc0e6402ff013f00bfc062402ff03ed00bfc0e7402ff029100bfc21ac0a95) (ReplayFast.packedGroup 3 0x8a700e5c087c0397034900e5c0734039702ad00e5c19d40397049b00e5c075c039701d900e5c1114039701c900e5c072c03d7041700f5c0d8c03d7033700f5c201403d7020f00f5c2fec11d501cd800780736176201cd81c380736070601cd85628073606fe01cd81be80736034601cd83308073604e601cd843780736158601cd81c080736070a01cd82a18073617da01cd82a280736103201cd800e80736004e01cd829f80736033601cd845380736043e01cd81918073602be01cd83fb8073609d601cd8017807360cc601cd8407807360ee201cd81cb8073607e201cd801980736074a01cd810780736021601cd830d80736019601cd81ce8073610d601cd85d080736103601cd814e807360522))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb100d1c0e1c0347038300d1c2b1403470ac300d1c0e040347038500d1c0dfc0347054300d1c2fb40347054500d1c0df40347081900d1c00740347002700d1c14fc0347067100d1c13ac0347039700d1c003c0347031d00d1c10940347039500d1c0e4c0347039100d1c2dbc0347027300d1c21bc034701a300e5c19840397019b00e5c057c0397) (ReplayFast.packedGroup 0 0x347))))
def a8 : List (Nat × Nat) := [(14,0x3880e106002a00e204e), (35,0x1c407e838419c0cd050027412208e), (101,0x8003881b809e04901800b4052019), (118,0x3f41c80cf06682f81760b705802bc13a03b), (191,0x37019a0bc0500274134086), (200,0x3880fe07c03401800a8050024411c08003881b009e01f), (201,0xe204d01d80c005a029010007c03a019), (204,0x7101c80d0067833018c0af047022810804e), (208,0x7e83941c20dc06c034019e0bc05c02c814009d), (209,0x3880e106002a00e2021), (216,0xe203b41d60bc057827411c084)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8381c08020e1762008381da8020e041a008384698020e04e6008381c38020e0706008385628020e06fe008381be8020e1032008380078020e072e008380af8020e04d6008384438020e044e0083804180496055a01258592804961642041a8041c2ec4010703870041c0e0c01070ac50041c2fb4010703910041c0e5401070ac30041c0e04010703850041c2dbc0107001d0041c1d3c0107000f0041c0aa4010703b50041c24fc0107009d0041c0dfc0107037d0041c2064010703f10041c15b4010706e50041c04fc010703a50041c234c010706610041c09cc0107015f0041c008c010700830092c150c024b05450092c0b2c024b00510092c09ac024b08870092c0834024b067f0092c2b3c024b07710092c0e5c024b038b0092c022c024b039d0092c04940323094700c8c0cdc0323033900c8c1f04032303b100c8c09840323006900c8c057403230a3d00c8c10bc0323057f00c8c05cc069d008b80058022e0226008b80718022e0b7a008b80a68118a0107037f0041c150c010703910041c0b540107078b0041c162c0107094d0041c022c0105015f81c88057e16de015f85d88057e070e015f81c18057e158a015f81bf8057e06fa015f840c8057e1586015f81c08057e070a015f81f88057e0ada015f800e8057e0dca015f83a78057e001e015f81548057e127e015f809f8057e041a015f85648057e072e015f818e8057e084a015f81c98057e17da015f82a28057e0a86015f85508057e10e2015f818a8057e1196015f85458057e073a015f81568057e045e015f80898057e0216015f82318057e0516015f82a58057e0f52015f85d98057e133204028085c0e44021702d50085c0b2c0217014d0085c053c021705270589400be0ee2002f81ca800be0722002f81bf800be0a8a002f829f800be0b0e0716800ec003c003b0391000ec2ec4003b0387000ec0e0c003b0ac5000ec0dfc003b0bed000ec1514003b0543000ec0df4003b0ac3000ec0e04003b0385000ec203c003b002f000ec198c003b001d0085c068c0217010b00afc2b3402bf086d00afc034402bf0b1500afc2b4402bf07f700afc26f402bf067700afc268c02bf082f00afc226c1049010b80d18042e1762010b81c38042e0706010b85628042e1586010b81c08042e070a010b81bf8042e0a86010b85f68042e0a8a010b81be8042e1032010b800e8042e004e010b829f8042e09d6010b80178042e0cc6010b84078042e072a010b81c88042e0596010b80c88042e0cc2010b83fb8042e0336010b80da8042e02be010b845d8042e114e010b81918042e0396010b81d28042e041e010b808580736055a01cd85e4807360bf601cd856d80736051601cd8435807360b3a01cd82fc80736073a01cd8030824b202170bb10085c2b0c021703810085c072c021703a50085c083c0217000f0085c0e1c021703830085c2b140217037f0085c0df4021701910085c1984021701b50085c0e14021705430085c2fb4021705450085c20640217001d0085c009c0217053f0085c066c021708a70085c087c021703230085c057c021701a30085c13ac0217002f0085c198c0217080f0085c1dc4021703970085c0fc40217010b00e6c186c039b00cb00e6c0e74039b086b00e6c2e84039b081b00e6c0a74039b029100e6c03f4039b090900e6c2a44039b074302d44072e072a01cb85d88072e070e01cb81c18072e158a01cb81bf8072e06fa01cb80178072e0cc601cb82a18072e17da01cb82a28072e059601cb84078072e034601cb80c88072e0fee01cb845d8072e158601cb81c08072e070a01cb840c8072e003a01cb80138072e0a7e01cb83308072e02be01cb83b88072e006601cb84a08072e179201cb80378072e00ea01cb856d82642032301a300c8c2ec40323038700c8c0e0c03230ac500c8c2b0c0323038100c8c0e140323037f00c8c150c03230bed00c8c15140323037d00c8c20640323001d00c8c009c0323053f00c8c13ac0323002f00c8c198c0323080f00c8c0e5c0323000f00c8c0c740323039100c8c0b540323039500c8c0b2c03230b6f00c8c19dc032301cb00c8c2b44032309bd00c8c089c032301b700c8c2e440323019100e6c1aa4039b02ad00e6c2f24039b004700e6c2c8c039b0adb00e6c0e94039b029d00e6c06c4039b043b00e6c0a54039b034700e6c0f6c039b049b00e6c2a44039b02a700e6c0764039b0b5b00e6c166c039b084900e6c0634073d01cb80d18072e176201cb81c38072e070601cb85628072e06fe01cb81be8072e005e01cb83318072e0a8601cb84078072e001e01cb81ca8072e17da01cb82a28072e158601cb81c08072e032601cb80e580736044603a480c8c2ec40323038700c8c0e0c03230ac500c8c2b0c0323038100c8c0e140323037f00c8c150c03230bed00c8c15140323037d00c8c20640323001d00c8c009c0323053f00c8c13ac0323039700c8c003c0323031d00c8c0644039b03a500e6c088c039b01cb00e6c2b44039b0b9100e6c1aa4008d01cb81c88072e176201cb81c38072e070601cb85628072e06fe01cb81be8072e005e01cb83318072e004601cb833b8072e034601cb800e8072e0a8601cb84078072e103201cb80078072e05aa01cb83c58072e0ee201cb81cb8072e072a01cb85f68072e0a8a01cb81658072e158601cb81c08072e070a01cb815f8072e007201cb81b08072e009e01cb80268072e00e601cb80b78072e07b201cb83778072e150201cb85c18072e054201cb81708072e15b601cb832c8072e104a01cb81cc8072e0d7a038e80c8c0e4403230bb100c8c0e1c0323038300c8c2b140323037f00c8c0df40323002f00c8c198c0323002300c8c19dc03230ac300c8c0e040323038500c8c150c03230bed00c8c15140323081900c8c00740323002700c8c14fc0323080f00c8c0e5c0323000f00c8c0c740323039500c8c04740323072700c8c2b44032309bd00c8c089c03230b9100c8c1aa40323019100e5c08440397039d00e5c24b40397011100e5c04cc09c9) (ReplayFast.packedGroup 4 0x8381398020e001e008381cb8020e072a008381c98020e17da008385d88020e070e008381c18020e158a008381bf8020e06fa008385b78020e1586008381c08020e076a008384698020e041a008380418064604f6019183a3806460f0e0191833880646033a0191819c8064608a6019183638064608ae019180c180646110e019180b480646031a019183ac806460d66019180dd8064605ea019182048064603aa019182ea806460f520191839e81fa20307020d00c1c06740307045700c1c1b1c0307045300c1c0e4c030707d700c1c232c0307078300c1c08c4030707eb00c1c060c032307a900c8c0bdc032307e504274020e1586008381c08020e1762008381da8020e041a008384698020e04e6008381cb8020e001e0083818e8020e072a008385f68020e070e008381c18020e158a008381bf8020e06fa008385b78020e01060191811180646024a0191813580646110e019180b4806461722019180cb806460d5a08b28092c0e44024b0b6f0092c2ec4024b03870092c0e0c024b0ac50092c0dfc024b037d0092c2064024b0ac30092c0e04024b03850092c0fc4024b056d0092c0074024b06e50092c1d3c024b000f0092c0aa4024b093f0092c04fc024b020d0092c234c024b09070092c2b24024b03930092c2fb4024b05450092c150c024b0aa10092c21c4024b08cb0092c2a2c024b039d0092c0ab4024b01130092c042c024b04630092c0a2c024b054b0092c1ea4024b0b6305cc4020e1586))
def a9 : List (Nat × Nat) := [(14,0x1c40708300150071), (23,0x18d03880ae05601a005200c), (65,0x7101c20c0054024409c021), (69,0x4001e40ec04901800a4048019), (133,0x5540e205e40d004901800b405201d), (146,0x3880e106783341800a80500244060018), (175,0x3880e106783301800a80500244060018), (193,0x7101fa0e106782c015e0ac050026412204e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f81c0800fe070a003f81f8800fe0ada003f800e800fe0dca003f8007800fe17da003f8010800fe0e8e003f84bf800fe027e003f813d800fe0106003f8275800fe04e6003f8132800fe159e003f82a1800fe05aa003f83c5800fe0ee2003f81ca800fe0a8a003f8165800fe1542003f8438800fe150e003f83c1800fe0322003f807d800fe074a003f81ce800fe0036003f8089800fe018a003f85b4800fe0e3e003f820e800fe05da003f8051800fe023e003f82e3800fe0a32003f801f812da004302730010c0e5c0043000f0010c0c74004304250010c0e54004303930010c0e4400430bed0010c2ec4004303870010c0e0c00430ac50010c0dfc0043037d0010c2b0c004303810010c068c004303a50010c088c0043020f0010c0084011b026b0046c023403ff067100ffc07fc040302ad0100c1f1c040304950100c116c040308870100c1eac040303270100c066c0403049d0100c126c040302410100c076404030bfb0100c1114040301c90475407fe072201ff85b7807fe176201ff81c3807fe070601ff8562807fe06fe01ff81be807fe103201ff8561807fe070201ff81c2807fe07e201ff82b6807fe003a01ff8372807fe001e01ff8046807fe12fe01ff809f807fe072a01ff804e807fe055601ff8010807fe04d601ff80d1807fe074a01ff8107807fe044601ff8041807fe09d601ff8139807fe159e01ff83c5807fe0ee201ff81cb807fe072601ff82a1807fe17da01ff82a2807fe059601ff8045807fe073a01ff8023807fe0cbe01ff8443807fe057e01ff80cd807fe0c5a01ff8453807fe064601ff8143807fe069201ff85d0807fe139e01ff82d1807fe053a01ff8120807fe02e601ff81d5807fe098e01ff803480e82008f020f0023c061c008d008d80108023604d6008d80418023609d6008d8139802361586008d81c080236070a008d85b780236003a008d83a7802361592008d85d880236070e008d81c180236158a008d81bf8023606fa008d840c80236001e008d81ca802360722008d85f6802360a8a008d82a1802360a7e008d82c5802360dae008d858f802360abe008d81568023604b2008d8046807fe176a01ff83aa8227200430bb10010c2b0c004303810010c068c004303a50010c083c0043000f0010c088c004300830010c13ac004302730010c099400430b6f0010c0e1c004303830010c2b140043037f0010c0df4004308190010c0e14004303f10010c15b40043001d0010c1b9400430ac90010c0e5c0043031d0010c150c004303910010c0b54004303950010c2fb4004305450010c2a84004308710010c2a1c004300390010c19dc0043002100ffc25fc03ff017d00ffc064403ff013f00ffc0e7403ff011300ffc042c03ff007700ffc07ac03ff02ad00ffc222403ff0bf900ffc116c03ff028b00ffc1f7c03ff02a1025e407ae022601eb81c8807ae05aa01eb81ca807ae16de01eb8561807ae070201eb81c2807ae07e201eb82b6807ae118e01eb842d8273a00ef0391003bc0b5400ef02cb003bc05c400ef0173003bc149c16250021833b8008616de002185d880086070e002181c180086158a002181bf8008606fa0021840c800861586002181c080086070a002181f8800860ada0021800e800860dca00218567800860a86002181c88008605aa002183b880086072a002185f6800860a8a00218165800860a7e002182c5800860b0e00218010801de0abe00778573801de12c2007782e5801de00ee01eb8451810720347008300d1c09cc03470b6f00d1c2ec40347038700d1c0e0c03470ac500d1c0dfc0347037d00d1c206403470ac300d1c0e040347038500d1c0fc40347056d00d1c0074034706e500d1c2b3c0347000f00d1c0e5c03470bed00d1c15140347054300d1c2bfc0347097f00d1c068c03d7026b00f5c072c03d7039d00f5c084403d701eb00ffc0ab403ff0b2100ffc221c03ff019b00ffc229c03ff021f00ffc085408b501eb81c8807ae072a01eb8007807ae16de01eb8561807ae070201eb81c2807ae07e201eb82b6807ae003a01eb85f6807ae176201eb81c3807ae070601eb8562807ae010601eb857f807ae12fe01eb804e807ae055601eb8139807ae06fe01eb81be807ae103201eb8372807ae159e01eb83c5807ae0ee201eb81c9807ae0a8601eb82a2807ae059601eb80f5807fe152a01ff83fb807fe033601ff856a807fe003601ff8453807fe0c5a01ff80e6807fe050e01ff841b807fe02e209ce80f5c068c03d7026b00f5c0e4403d7039500f5c003c03d70b6f00f5c2b0c03d7038100f5c0e1403d703f100f5c15b403d7001d00f5c2fb403d70bb100f5c0e1c03d7038300f5c2b1403d7008300f5c2bfc03d7097f00f5c027403d7027300f5c0dfc03d7037d00f5c206403d706e500f5c2b3c03d70ac900f5c0e5c03d7031d00f5c150c03d7054500f5c0b2c03d7027100f5c008c03d7088700f5c014403d7022700f5c2e4403d701cd00f5c098403d7001900f5c004403d7084900f5c06bc073d01cd83b880736072a01cd81c880736059601cd838f80736083a01cd842d80736023e01cd80a78189a0397077100e5c0e540397039100e5c0b2c0397000b00e5c044c039700c500e5c1684039700e300e5c16f40397007500e5c02c40397042f00e5c13740397006900e5c028c083901a381c88068e16de01a385d88068e070e01a381c18068e158a01a381bf8068e06fa01a3840c8068e158601a381c08068e070a01a381f88068e0ada01a3800e8068e0dca01a380078068e17da01a380418068e15fe01a384bf8068e027e01a382758068e04e601a381328068e159e01a381ca8068e0a8601a382a28068e059601a385508068e10e201a385438068e003601a3807d8068e0e3e01a380c88068e073a01a380898068e16d201a3820e8068e05da01a380518068e023e01a3828b81c120323039300c8c0c540323039700c8c0c740323021100c8c0864032308cf00c8c24f40323058900c8c152c0323033300c8c0bec032306a700c8c0cd40c55) (ReplayFast.packedGroup 3 0x8d837280236159e008d81cb80236063a008d81ca80236074a008d80468054e055a015380628054e0cbe015384438054e0036015380cd8054e0e3e015384538054e083a0153814a82dc2018b03970062c0c74018b03950062c089c018b0b910062c2c8c018b06a90062c06c4018b06b10062c10ec018b033701b14028e04e600a381088028e11d200a384438028e030e00a3845a8028e08a600a380c681aca011b03910046c04fc011b03950046c0274011b000b0046c044c011b00c50046c1684011b00e30046c118c011b01770046c054c011b06930046c1374011b015d0046c028c0839003f81c8800fe16de003f85d8800fe070e003f81c1800fe158a003f81bf800fe06fa003f840c800fe1586))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8381c38020e0706008385628020e06fe008382a18020e17da008382a28020e0596008381c88020e007e0083804180236001e008d85b7802361586008d81c080236070a008d81f8802360ada008d800e802360042008d83a38023612fe008d81be8023604f6008d8135802360146008d81ce802360b42008d81558023609d6008d8139802361032) (ReplayFast.packedGroup 0 0x20e1762))))
def a10 : List (Nat × Nat) := [(16,0x7101c20c00540244060021), (31,0x7101c20c00540244042018), (35,0x3880fd070833819a0c9057828013a091), (59,0x5540e205fc0d004901800b405201d), (65,0x7101c20cc06002a0122021), (98,0x38810007f03f41e00e106703301600af056028013a091), (200,0xe203f41c20c90578280132091), (229,0x3a01bb438807f03c813c09a04901800b4052019), (230,0x740376871010007f03c819809e04d01800b405200c), (245,0x1c40bf05e01fc0c004001fc0f2070027812407c029)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381000cc0e14003303f1000cc15b4003306e5000cc0e5c0033000f000cc0c7400330395000cc150c003302cb000cc0064004b02230012c083c004b00250051c2a54014707f70051c066c01470ad50051c22ec014708a70051c1674014703230051c0d24014705a30051c011c0147039d0051c0854014701e50051c2e840147045b0051c158c014702570051c0904014706f50051c1e54014706b30051c1a9c014701f3023c4011e01c6004783218011e00c205bc8012c0064004b00830012c13ac004b03910012c0e54004b000f0012c2dbc004b0ac30012c0e04004b03850012c0fc4004b056d0012c0074004b0bb10012c0e1c004b03830012c2b14004b037f0012c2fb4004b05450012c2b24004b00210012c00fc004b008d0012c25fc004b009d0012c0df4004b08190012c1b94004b05430012c0b2c004b01890012c03ec004b039d0012c2d84004b0047056840066010600198275800660722001981ca80066001e001985b7800661586001981c080066070a001981f8800660ada0019800e800661762001981c3800660706001985628006606fe001985f6800660a8a001985648006600420019801f80066011a001984bf80066013a001981358006604ca001981be8006610320019837280066159e001982a18006605aa0019816580066074a001980e580066073a001981088006600320025854a800960fee002583e48009603360025845d80096003600258453800960b3a002582c280096050e0025810f80096042a002583a28009613220025822d80096004a00a380318028e02e200a380b18028e055a08ec800cc2b0c00330bb1000cc0e1c00330381000cc0e14003303f1000cc0e0c00330ac5000cc0dfc00330543000cc2fb400330545000cc2dbc0033001d000cc2b3c0033037d000cc20640033056d000cc1b940033000f000cc2b2400330021000cc00fc0033008d000cc25fc00330083000cc072c0033039d000cc084400330391000cc0e540033009d000cc19fc00330397000cc0c74003302cb000cc008c00330b53000cc014400330ad1000cc089c00330b91000cc2c84003302ad000cc073400330261000cc0064014700110051c2124014701af01cf402360722008d81bf802360a86008d81be802360a7e008d82c580236169a008d85a581fda0107003f0041c008401070b6f0041c2ec4010703870041c0e0c01070ac50041c0dfc0107037d0041c206401070ac30041c0e04010703850041c0fc40107056d0041c0074010706e50041c19fc01070ab90041c2a7c01070a9d0041c1d3c01070ac90041c003c010702a90041c150c010703910041c0b54010707710041c0e5401070bed0041c1514010702cb0041c0ed40107093f0041c234c0107009d0041c1984010700830046c06dc011b065f0046c0afc011b0b610046c22ec011b09670046c15fc011b0b510046c20cc0c65008385618020e0702008385d88020e076a008385b78020e003a008380108020e1592008381c38020e0706008385628020e06fe008385f68020e0a8a008382a18020e007e008381be8020e11a6008383308020e169a0083854b8020e033a008381658020e07220083840c8020e070a008381f88020e0ada008383728020e0312008381ce8020e072a008383a78020e001e008381548020e127e0083804e8020e04d6008383aa8020e00a2008381068020e04ca0083833f8020e159e008381cb8020e063a008381c58020e128e008383ce8020e00ee008381428020e02d2008380798020e0cbe0083819b8020e0672008381208020e0d7e0083801c8020e0762008383de8020e054e008380348020e04c205c8803bc2b0c00ef0381003bc2ec400ef03b5003bc083400ef0947003bc1e7400ef019d003bc19c400ef0387003bc0e0c00ef0ac5003bc0dfc00ef037d003bc234c00ef0661003bc0e5c00ef031d003bc109400ef0393003bc0e4400ef0385003bc0e9400ef0b53003bc2b4400ef0b91003bc2c8400ef07c1003bc063400ef06b3003bc1a9c00ef08b5003bc07c400ef05f3003bc066400ef01c9003bc068400ef023d003bc21ac00ef0809003bc1a1400ef0253003bc071c03b5003f8010800fe04ca003f85d8800fe070e003f81c1800fe158a003f81bf800fe06fa003f85b7800fe003a003f855c800fe0cb6003f81bd800fe1032003f8561800fe0702003f81c2800fe07e2003f82b6800fe0dca003f833f800fe1592003f8007800fe072a003f81c8800fe17da003f82a2800fe0a86003f8550800fe10e2003f8543800fe144e003f83eb800fe0372003f85a7800fe0cee003f854b800fe12fe003f80c8800fe027e003f81ce800fe007e0077813d801de0f06007781d2801de003600778472801de00ee0083807d8020e0fce008384da8020e0e5a008380278020e01de008380738020e16ae0083829a8020e01ba008380528143200ef01b9003bc2ec400ef0ac3003bc0e0400ef018301da400fe16de003f85d8800fe070e003f81c1800fe158a003f81bf800fe06fa003f840c800fe1586003f81c0800fe070a003f81f8800fe0ada003f800e800fe0dca003f82a1800fe001e003f8550800fe0372003f8564800fe04ca003f8543800fe17da003f82a2800fe0042003f8438800fe169e003f854b800fe0322003f81ce800fe0226003f81c8800fe12fe003f809f800fe02fa003f833b800fe0fae003f8513800fe1572003f832d800fe06f6003f81cb800fe063a003f816a800fe0216003f803b800fe007e008381da8020e01f6008380f58020e055a0083804180236074a008d811180236041e008d84448023617f2008d822d802360516008d83ef80236054204bc8041c19dc010703950041c00e4010703910041c0b54010702cb0041c2394010707e70041c285c010709b50041c019c11cd003f80928057a004303970010c2fb400430bb10010c0e1c004303830010c2b140043037f0010c0df400430b6f0010c0084007f027b001fc1d1c007f003f0041c09ac010700830046c083c011b09550046c23a4110d) (ReplayFast.packedGroup 3 0x7783ac801de00ee008380dd8020e073a008382048020e112e008380eb8020e055a04688012c09ac004b026f0012c10d4004b004503a2400660722001981ca80066001e001985b7800661586001981c080066070a001981f8800660ada0019800e800661762001981c3800660706001985628006606fe001985f6800660a8a001985648006600420019801f80066011a001984bf80066013a001982a18006606fa00198041800660032002580da80096036e00258330800960cbe0025807d82d8200330083000cc13ac00330bb1000cc0e1c00330383000cc2b140033037f000cc2fb400330545000cc2dbc0033001d000cc2b2400330021000cc00fc0033008d000cc0df400330819000cc2b0c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2580468009612fe002583388009604d6002581be80096103200258372800960cfe002581cb80096063a002582a18009607220025816a80096072a002581c980096076a0025846980096041a002580ce800960f0e00258330800960eaa002583638009608a60025822b80096068e002581308009604be00258012801de15a200778113801de02d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x258561800960702002581c28009607e2002582b680096003a002585d880096070e002581c180096158a002581bf8009617da002582a28009615920025801080096007e) (ReplayFast.packedGroup 0 0x25800c8009604f6002580078009616de))))))
def a11 : List (Nat × Nat) := [(12,0x3880e106002a0122030), (16,0x3880e106002a0122021), (18,0x7101c20c0054028012204e), (31,0x3880e106002a0122018), (35,0x7902480c00520240100064028008), (70,0x6342aa07101c20ae05400b4040019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b85fe8026e026a009b803a8026e055a009b83ae8026e0992009b814f8026e07f6009b813a8026e1002009b82368026e052a009b84868026e0f4e009b81258026e0f1a07948046c19dc011b0ac30046c0e04011b03850046c0fc4011b00190046c0ee4011b0bb10046c0e1c011b03830046c2b14011b037f0046c0df4011b08610046c2dbc011b0ab50046c2fb4011b05450046c150c011b0ab30046c1e94011b09730046c2a94011b010f0046c156c011b0a6d0046c0e44011b0bc70046c2aac011b085b0046c237c011b00250046c04fc011b057d0046c0bbc011b01710046c17840965008381038020e033a008381c98020e062a008381cb8020e063a008382128020e048e0083803b8020e1302008385fd8100a00ef0397003bc093c00ef0207003bc0c7400ef0b59003bc1afc00ef02290470400fe021e003f81c8800fe05aa003f83b8800fe0596003f808c800fe05da003f8304800fe0a2a003f8055812ea004b07a50012c25cc004b010f0012c0e44004b02d50012c1dc4004b03950012c0b2c004b05290012c1324004b09c70012c202c004b01350012c026c11a900218132800861762002181c3800860706002185628008606fe002181be80086150e0021833b8008610e200218561800860702002181c28008607e20021800c8008615fa002181dc8008610c2002185b780086156a002185f6800860a8a002182a1800861566002183d28008612e6002182d780086154a002180878008614da002181c88008605aa002181ca8008607260021816580086074a002184a08008602e60021803a8008609920021803e800860042002585e3800961556002583a98202a00430bb10010c0e1c004303830010c2b140043037f0010c150c004300190010c2dbc00430afd0010c2ad4004305af0010c2a940043010f0010c0e44004302d50010c29b400430bed0010c1514004302cb0010c0df4004308710010c2b0c004303810010c0e94004309410010c01d4004304c90010c09d4004304c10010c097c004305290010c0474004303850010c2184004302650010c2a1c0043001d0010c0674004306710010c19dc004303950010c00e4004303970010c0e4c004306630010c248c004303150010c09cc0043000f0010c0c74004304250010c091c004304170010c09dc004301c30010c0fd4004300210012c0e74004b020b0012c1154004b04110012c0bcc004b04030012c1e8c171d0021808e800860ee2002180698008602b6002182e780086055a002181738008603d20021814a81a6a003b0395000ec0e44003b037f000ec1514003b053f000ec00bc003b095b000ec005c0851001981ca800661762001981c3800660706001985628006606fe001982a18006617da001982a2800660596001981be8006616de00198561800660702001981c28006607e2001982b68006610320019800e8006615920019833f800660dca0019800c80086159a002183698008610de00218010800960cc60025843680096004a003f854a800fe0fee003f83dc800fe12ee003f845d82f9a004b00210012c0e44004b03950012c003c004b0b6f0012c2b0c004b03810012c0e14004b03f10012c15b4004b001d0012c2ec4004b03870012c0e0c004b0ac50012c0dfc004b0bed0012c1514004b00190012c2b34004b0a470012c2a5c004b097f0012c0274004b037d0012c21bc004b06d30012c2ae4004b0ac90012c150c004b02d50012c09c4004b09490012c2694004b0ad10012c29ec004b0b0d0012c018c004b00610012c0194004b005f04d8400860722002185b7800861762002181c3800860706002185628008606fe002181be80086103200218561800860702002181c28008607e2002182b680086003a0021837280086001e002185f6800860a8a0021800c80086159a0021852380086152e002184bf80086027e002183388008610de0021836980086159e00218564800860a860021816a80086072e002181ca80086072600218165800860716002183eb800860fb60021832f800860cc20021858880086168a002184a2800860dba0021841b80086076a002181ce80086040a0021848980086066e0021819c8008602ea002184ca80086086e002181d880086074a002180598213200330b6f000cc2ec400330387000cc0e0c00330ac5000cc0dfc0033037d000cc206400330ac3000cc0e0400330385000cc0fc40033056d000cc0074003306e5000cc19fc00330ac9000cc003c00330543000cc0e44003302d5000cc1e2c00330771000cc0e5400330bed000cc1514003302cb000cc00840033003f000cc02340033097f000cc0274003300190012c06d4004b01b70012c1984004b065f0012c0afc004b0b610012c15fc004b06330012c0bbc07ad0019800c8009604f6002580078009616de00258561800960702002581c28009607e2002582b680096003a002585d880096070e002581c180096158a002581bf8009617da002582a28009615920025801080096007e002580468009612fe002581be800961032002583728009615720025854f80096153a002582a18009607220025816a80096072a0025816580096004a0077803b8020e152a008383fb8020e15aa008384748020e0e12008381088020e041e0083812d8020e073a008381d28020e0226008382d08020e01c6008383218020e0036008385958020e008a008380308020e0e3e008381768020e0b4e008384ab80f8a00ef0025003bc13ac00ef0019003bc09ec00ef0391003bc2dbc00ef0bb1003bc0e1c00ef0383003bc2b1400ef037f003bc0df400ef0819003bc2b0c00ef0381003bc0e1400ef03f1003bc15b400ef001d003bc1b9400ef000f003bc2fb400ef0545003bc2b2400ef0021003bc00fc00ef008d003bc25fc00ef013f003bc0e5400ef009d003bc0aac00ef0397003bc0c7400ef0543003bc03ec00ef0b61003bc2b4400ef0227003bc2e4400ef0955003bc031400ef06a9003bc1ac400ef02ad003bc0a7c00ef04b3003bc05ac00ef016f003bc1c0c1369) (ReplayFast.packedGroup 3 0x9b804c8026e09ca009b846a8026e0232009b833d8026e0606009b82198026e0e0e009b81348026e0516009b81ce8026e031606a48041c13ac01050021800780086072e002182d7800861762002181c38008607060021857e8008604ca002185628008606fe002181be80086150e002181ca8008610e20021801c80086011a00218127800860a86002185f6800861586002181c080086070a0021800c8008610c2002185b780086156a0021855280086021e0021800e800860ce2002181c9800860cc60021818a80086144e00218559800860f4a002181f88008607720021853680086063a002181c88008605aa002183b8800860a8a0021816580086074a002180108026e0036009b84a08026e076a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b82a18026e070a009b800c8026e15fa009b84308026e16de009b855a8026e0b5e009b85528026e021e009b84388026e04ca009b85438026e003a009b81ca8026e0072009b80468026e0042009b80418026e076a009b833b8026e07e2009b81dc8026e0a8a009b85598026e0f4a009b84b98026e14da009b81c88026e0596009b80128026e0266) (ReplayFast.packedGroup 1 0x9b85618026e0702009b85d88026e17da009b80078026e04e6009b81c38026e0706009b85628026e06fe009b81be8026e0cc6))))
def a12 : List (Nat × Nat) := [(12,0xe203841800a8), (14,0x6342aa071015c0ac03400a403e01d), (16,0x7101980c00540244042018), (18,0x7032aa071025008003c81c80e203e01800b405201a), (31,0x155038817809482000f2071032812405a029), (59,0x3880ff07e83b81ca0cf066826412208e), (65,0x7101fe0fd067833415e0ac0540280132091), (70,0xe203f81f00c0054018003e01a), (77,0x7101800a80488200042018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b801c800ee0042003b81c8800ee05aa003b81c9800ee17da003b82a2800ee0596003b8408800ee0076008d8041802360992008d803d8023606c2008d80278023600e6008d854082c4a010702650041c2ec4010703870041c0e0c01070ac50041c0dfc0107037d0041c2a1c010706770041c0e54010708710041c00e4010700210041c150c01070bed0041c1514010702cb0041c018c010700650041c01d401070a810041c0d84010705a5044f400ee1762003b81c3800ee0706003b8562800ee06fe003b82a1800ee17da003b8087800ee04ca003b81be800ee150e003b8438800ee003a003b8561800ee0702003b81c2800ee0a8a003b81c8800ee0726003b800c800ee0042003b81ca800ee0072003b833b800ee101e003b8013800ee074a003b8331800ee0b5e003b8007800ee076a003b803b800ee178e003b82d7800ee0032003b85b7800ee17da003b8007800ee1762003b81c3800ee0706003b8562800ee06fe003b81be800ee0cc6003b8561800ee0702003b81c2800ee0a86003b82a2800ee0722003b81c9800ee0042003b8438800ee04ca003b8543800ee072a003b801c800ee0cee003b8407800ee004e003b81d2800ee021e003b800e800ee076a003b803b800ee091a003b8408800ee0cb6003b81bd800ee072e003b818e800ee00760083851d8020e068e008381208020e093a008382358020e051e008381538020e0b1e0083804180236071e008d85f4802360ab60a228041c043c0107080f0041c19dc010703910041c0b54010703950041c0b2c01070a210041c03e401070a81050b401de033a00778103801de0ce2007781c9801de062a007781cb801de063a00778212801de072200778123801de010600778515801de00ee008d83ca8023612f2008d84c080236037a008d80e8802360692008d817e802360452008d83038023603560498801dc2ec400770387001dc0e0c00770ac5001dc0dfc00770543001dc2fb40077010f001dc09940077037d001dc2a1c00770871001dc00740077019d001dc20440077065b001dc0dec00770ac3001dc0e0400770385001dc151400770391001dc0e4c00770019001dc008400770395001dc00e400770677001dc203c00770027001dc0e9400770663001dc16bc0077000f001dc0b54007702cb001dc0fc4007703b9001dc2acc0077008d001dc009400770247001dc018c00770075001dc01dc00770a81001dc169400770bf1001dc0a44142d002780878009e05aa002781658009e0862002784a08009e13360027838e8009e00e60027803a8009e029e002781698009e058a002780738009e0992002782b38009e00fa002781af812f2004305af0010c0994004300190010c0e5c0043000f0010c0c74004303930010c0e4400430bb10010c0e1c004303830010c2b140043037f0010c150c00430bed0010c1514004302cb0010c0df400430b6f0010c2b0c004303810010c0e14004303f10010c09cc00430afd0010c2ad400430a6d0010c0ee4004308610010c2acc00430aa50010c0084004f0027001dc2b44007707cf001dc19dc00770023001dc01440077003b0051c0e9401470a410051c08b4014701970051c194c014705e30051c1f0c014706670051c2e440147041f0051c0c2c014701af0051c1a9c0147083b0051c07041131003b85d8800ee070e003b81c1800ee158a003b81bf800ee0a86003b85f6800ee0a8a003b83d2800ee011e003b8139800ee0032003b81cb800ee001e003b818e800ee0726003b8561800ee0702003b801d8028e055a00a385e38028e105a00a385928028e0cce00a381278028e0f2e00a381268028e0cfa00a382368028e0f4600a3814f8028e0eba03b48047c0e44011f02d50047c1dc4011f03950047c0b2c011f01330047c04d4138d003b808e800ee021e003b83d2800ee0722003b816a800ee0ee2003b81ca800ee0596003b80a8800ee0b6e003b84e3800ee0cf6003b8176800ee0c12003b831d81452004f00210013c09ac004f05af0013c0064004f0bb10013c0e1c004f03830013c2bf4004f0aa50013c2acc004f0ac50013c0dfc004f037d0013c2b0c004f03810013c0e14004f08610013c0fc4004f03b90013c2dbc004f0ab50013c29b4004f000f0013c0e5c004f0bed0013c1514004f05430013c09bc004f08870013c00ec004f03a50013c026c004f03b50013c009c011f053f0047c066c011f008f0051c0ab401470bc70051c13e403d1008f815f8023e0f4a008f84b98023e021e008f83c58023e0ee2008f81cb8023e072a008f81c98023e0722008f81658023e02a2008f83168023e0b6e008f84d08023e0b4a008f81fd8023e1016008f833d8023e0282008f82198023e0a3a008f80168023e0152008f80288023e0826008f80478176a01370b6f004dc2ec401370387004dc0e0c01370afd004dc2ad401370a6d004dc09cc013705af004dc0e5c0137031d004dc229401370207004dc0d2401370a07004dc08a401370239004dc2f1c01370a5d004dc123401370241024e400ee057e003b85d8800ee070e003b81c1800ee158a003b81bf800ee0a86003b8087800ee0032003b8007800ee0722003b816a800ee0f16003b83b8800ee072e003b81ca800ee17da003b82a2800ee0596003b808e800ee0036003b84a0800ee1652003b8038800ee00ea003b80a8800ee0542003b8260800ee055a003b85e3800ee09d2003b82ce800ee051e003b801d8134200430bb10010c0e1c004303830010c2b140043037f0010c150c004300190010c2dbc00430afd0010c2ad4004305af0010c2a940043010f0010c0df400430ac30010c0e04004303850010c2184004302730010c09940043000f0010c0e5c004303950010c0e4c004303910010c2fb4004306630010c21c400430a870010c0c54004300390010c0074004306710010c02340043024f0010c00840137009b0051c0ab4014704fd0051c13e40147030f0051c0c44014707af0051c07a40147046d0051c1aa4014701cf0051c0654014701850051c14ac090d) (ReplayFast.packedGroup 4 0x28e176200a381c38028e070600a385628028e06fe00a382a18028e021e00a385618028e070200a381c28028e17da00a382a28028e072200a381c98028e003200a380108028e06fa00a384388028e04ca00a385438028e072a00a3801c8028e0cee00a384078028e004e00a381d28028e007600a3856d8028e11b200a384308028e0b5e00a385e78028e011a00a380178028e11de00a384788028e05aa00a381658028e0ba200a3844f8028e010600a381b08028e099200a380398028e029600a382db8202a005f0bb10017c0e1c005f03830017c2b14005f037f0017c0df4005f06630017c003c005f0bed0017c2b0c005f03810017c0ed4005f02070017c01dc005d008d83d2802361762008d81c3802360706008d85628023606fe008d82a180236101e008d81ca802360072008d800c802360722008d85f6802360a8a008d852d80236071e008d814a80236027e008d8512802360fe2008d85be8023602ee008d840581c3a005f03970017c0e4c005f0bb10017c0e1c005f03830017c2b14005f037f0017c0df4005f06630017c248c005f02650017c289c005f00210017c0064005f03950017c0e44005f0bed0017c1514005f05430017c2dbc005f047b0017c14fc005f002f0046c256c011b02610046c098c07d5003b85d8800ee070e003b81c1800ee158a003b81bf800ee0a86003b8087800ee101e003b8132800ee06fa003b8543800ee0cee003b81ca800ee10e2))
def a13 : List (Nat × Nat) := [(16,0x1c406002a0122021), (19,0x1abc1c00b703c81c409a03e01b80c005a029010007c03a01a), (23,0x1c407f83341800a804881a009c018), (29,0x2aa07101800a804881e40e2018), (59,0x7101fe0fd067833415e0ac054026412204e), (65,0x1c4094830015009102780c0044018), (70,0x76b0e203f81800a804001e40e4071030808003e01d), (71,0xeac7032aa07102e207103300c005a029), (77,0x1c407e838019e0cd060027c122021), (81,0x38187101800a804881e40e2018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8554800be1762002f81c3800be0706002f8562800be06fe002f85f6800be0a8a002f82a1800be07e2002f85e3800be14b6002f8548800be052a002f807c816a2002f0265000bc2ec4002f0387000bc0e0c002f0ac5000bc0dfc002f037d000bc2a1c002f0871000bc0084002f05af000bc0064002f000f000bc150c002f0391000bc0b54002f0397000bc0e54002f0bed000bc1514002f0b6f000bc2b0c002f0381000bc0e14002f002f000bc2b24002f0acf000bc1d3c002f067f000bc2ad4002f0b4f000bc2a5c002f0671000bc0234002f00a5000bc03dc002f001b000bc0e94002f0017003dc01ec012b02ad004ac0394012b0af1004ac13e4012b04fd004ac093c012b07af004ac0a84012b046d004ac2c1c012b02a3025e4005e01ee0017833b8005e072a0017801c8005e07220017816a8005e0ee2001781658005e07e2001780868005e00b6001780848005e083a001780348005e00fe001780278005e00e20017804a8005e136a001783c98005e002e04c4803fc19dc00ff0395003fc2a0400ff040d003fc2e2c00ff07e7003fc021c00ff0af3003fc1c2c0a69007b800c801ee16de007b8017801ee156a007b8132801ee1762007b81c3801ee0706007b8562801ee06fe007b81be801ee150e007b8052801ee01ee007b833f801ee159e007b8564801ee0cee007b81ca801ee10e2007b801c801ee0042007b82a1801ee0722007b816a801ee0ee2007b81c9801ee17da007b82a2801ee1586007b81c0801ee070a007b81f8801ee0152007b8027801ee012a007b80a4801ee0c9a007b829b801ee06c2007b84da801ee1052007b829a801ee00fe007b803d802ce002e00b38161802ce0f1e00b38389802ce11f600b3805e802ce017e00b382878107201530bb10054c2b0c015303810054c0e1c015303830054c2b140153037f0054c2fb4015305450054c0e54015300210054c0df4015308710054c099401530a870054c006401530b6f0054c00bc01530ab50054c02940153001b0054c0e940153067f0054c2b24015306770054c289c015306630054c003c015305430054c0e44015302d50054c1e2c015307710054c0e4c015302cb0054c0e1401530a810054c103401530b8b0054c0134015300650054c021c0153014b0054c2a14015304b90054c12ec015303d90054c269c0153007d0054c037c015302670054c0a34015304cb0054c0e740153025f0054c27a411c5001b807b8006e0072001b800d802a6160200a98063802a601d600a9807f802a60da200a9807280d4a014b008d0052c09ec014b0b6f0052c00bc014b0bb10052c0e1c014b03830052c2b14014b037f0052c0df4014b08710052c0994014b0a870052c2fb4014b05450052c150c014b00210052c2b24014b0b4f0052c2a5c014b00190052c2ad4014b0ac30052c0e04014b03850052c1d3c014b03950052c00e4014b03970052c0e4c014b06630052c248c014b0a270052c16bc014b000f0052c0c74014b03f10052c15b4014b03b50052c0674014b07870052c0d1c014b00a50054c02a4016703a50059c081c016700770059c0904016703eb0059c17640167048d0059c1274016702610059c28640167028f031c402a6067200a9819b802a616de00a985d8802a6070e00a981c1802a6158a00a981bf802a617da00a982a2802a60a8600a98564802a6169e00a9854b802a6003200a9855a802a6159e00a98007802a6072200a9816a802a60ee200a981ca802a6158600a981c0802a6070a00a981f8802a6071600a9800d802a6160200a98038802a6012e00a98084802a6076200a98034802a6022e0b1a8052c09ec014b06710052c0e5c014b03930052c0ab4014b0af10052c2794014b075b0052c0bf413c5009780b68025e02920097807f8025e009e009781a38025e0ce2009785b78025e0cfe0097833b8025e072e0097818e8025e072a009781c88025e1586009781c08025e070a009781f88025e0ada009784148025e14fe0097847c8025e1096009784ef8025e05f609e28046c0064011b0b6f0046c00bc011b0ab50046c2ae4011b0acf0046c2b24011b02650046c2ec4011b03870046c0e0c011b0ac50046c0dfc011b037d0046c2a1c011b06770046c0e54011b08710046c00e4011b00210046c0e44011b05430046c2fb4011b05450046c0b2c011b0ac30046c0e04011b03850046c0fc4011b008d004bc03dc012f0083004bc20dc012f00a3004bc0434012f041d004bc01a4012f0875004bc26d4012f0073004bc025c11ad00a3833b8028e072a00a3801c8028e072200a3816a8028e072600a381658028e099200a3803d8028e06c200a380278028e00e600a3854082c4a011b0bb10046c2b0c011b03810046c0e14011b03f10046c0e1c011b03830046c2b14011b037f0046c150c011b0bed0046c1514011b00210046c0df4011b08710046c0994011b0a870046c2dbc011b002f0046c2b3c011b00190046c2ad4011b003b0046c0e94011b0ac90046c2d3c011b0a970046c19fc011b074f0046c19dc011b06630046c16bc011b000f0046c0e5c011b056d0046c0ed4011b00770046c1764011b0af10046c296c011b048d0046c2864011b03470046c0904011b0a230046c1274011b02990046c044c011b021d0046c0e74011b018b0046c1d94011b01e70367400ee0cee003b81ca800ee0072003b81c8800ee0596003b8580800ee00c6003b8038800ee012a003b841b800ee0e0a003b846b800ee023e041c8017c0994005f0bb10017c0e1c005f03830017c2b14005f037f0017c0df4005f0a870017c19dc005f03950017c21c4005f00390017c0084005f05af0017c0064005f03930017c0e44005f0bed0017c1514005f05430017c2b0c005f03810017c0e14005f080f0017c043c005f00270017c0e94005f003b0017c2b6c005f08d90017c2184005f0bcf0017c0234005f002f0051c0334014709890051c028c014b055d0052c1aac014b037b0052c196c014b09370052c0194014b00990052c040c014b05370052c26e40a69) (ReplayFast.packedGroup 4 0x1ee1762007b81c3801ee0706007b8562801ee06fe007b82a1801ee021e007b8407801ee0722007b800b801ee0046007b8135801ee0042007b82d7801ee0032007b816a801ee072a007b85f6801ee0a8a007b8165801ee06fa007b8561801ee0702007b81c2801ee04de007b845d801ee00ee007b82ce801ee10c2007b83fa801ee179e007b8466801ee00c2007b80a38205200ef04c1003bc01840e89001780108005e0b5e001781328005e0032001781ca8005e1762001781c38005e0706001785628005e06fe001782a18005e17da001782a28005e0596001781be8005e16de001785618005e0702001781c28005e10e2001785438005e0cee0017800b801de155200778535801de073200778552801de15760077856d801de00ee007b8041801ee0146007b85e0801ee0b6e007b8038801ee00e6007b820682e2a00ef05af003bc099400ef0bb1003bc0e1c00ef0383003bc2b1400ef037f003bc0df400ef0a87003bc005c00ef002f003bc2b0c00ef0381003bc150c00ef0bed003bc151400ef0871003bc008400ef0b6f003bc2aa400ef0395003bc00e400ef0019003bc2a9400ef0431003bc0e9400ef0385003bc0e6400ef055b003bc2b6c00ef0677003bc29ac00ef0a11003bc14fc00ef0663003bc003c00ef007701da400be1586002f81c0800be070a002f81cc800be0e86002f800c800be154a002f85b7800be14d6))
def a14 : List (Nat × Nat) := [(11,0x1c406002a0122018), (13,0x79030813c09a03b016808003e01d), (23,0x7101fc0f806002a00f001f), (29,0x3a01bb4388079030813406002d014808003e01d), (59,0x174013809803400e0060029012008002c008), (61,0xe2030015009103c81c403e01d), (63,0x3811abcaa81c408e03800f206b030813c07002d013008003e01d), (75,0x38811d07e839419e0c005802bc13208e04001e40e006803080e004001f), (81,0x1550388128034013c06002d014808003e01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3930047c0fc4011f01890047c0144011f008f005dc0e7401770299005dc04340177041d005dc0a6c01770069005dc2dfc0177042f005dc14c4017700bb01d2402f6072a00bd81c8802f600de00bd8039802f60e0609b4805dc093c01770839005dc1ebc01770795005dc06f40177024b005dc12140177046f005dc07cc017703e7005dc24840d4d00b381ca802ce072200b38030802ce00ca00b38381826d2011f00170047c0064011f0b6f0047c01ec011f0ab50047c0384011f00830047c2b0c011f03810047c0e14011f02b30047c19fc011f08030047c2b24011f06770047c09c4011f00210047c2ec4011f03870047c0e0c011f0ac50047c0dfc011f05430047c0e44011f02d50047c0e54011f03930047c2fb4011f05450047c0b2c011f037d0047c1304011f04c90047c001c011f007d0047c26d4011f00910047c013c011f004d0047c052c011f0a85025e401ee0722007b800b801ee0046007b8041801ee0042007b85d8801ee070e007b81c1801ee158a007b81bf801ee0a86007b8087801ee00f6008f80c08023e01ee008f806681b2200f70bb1003dc0e1c00f70383003dc01ec011f0ad10047c2b14011f037f0047c150c011f0bed0047c1514011f02cb0047c19dc011f03910047c005c011f00230047c203c011f00510047c043c011f00830047c0084011f00190047c003c011f03970047c0e54011f037d0047c2b0c011f03810047c0e14011f03f10047c0ee4011f08610047c2acc011f0ab70047c1e94011f065b0047c023c0167037b0059c02a4016704e50059c0ab401670b270059c02cc01770061005dc019401770703005dc18cc017707e70337402ce101e00b381c8802ce05aa00b383b8802ce072a00b38165802ce0be200b38260802ce138e00b38003802ce00e600b383f38261a015301190054c04540d350083800b8020e0042008382d78020e04ca0083800c8020e001e008381ca8020e0722008385d88020e070e008381c18020e158a008381bf8020e17da008382a28020e0a86008381be8020e16de008385618020e0702008381c28020e07e2008382b68020e076a00838041802a60cc200a983e7802a6011a00a98564802a60e9e00a9833f802a6156a00a98022802a60e8e00a98054802ce0bb200b38578802ce013a0a648054c09ec015303970054c093c0153075b05bd40116072a004581c88011605960045845d801160e6a00458022802a600c200a98037802a60be200a983018104a011b00170046c2ec4011b03870046c0e0c011b0ac50046c0dfc011b037d0046c0994011b07cf0046c0afc011b026b0046c0084011b03950046c0e44011b05430046c2fb4011b05450046c0b2c011b080f0046c043c011b08bb0046c0234015301810054c03840153069d0054c0254015300070054c24dc015308150054c1ad401530147029740236072a008d800b802361762008d81c3802360706008d85628023606fe008d82a18023617da008d82a2802360596008d81be8023604ca008d83e7802360042008d845d802360f92008d8135802360032008d81c88023605aa008d8561802360702008d81c28023610c2008d855b802360b3a008d8388802360982008d803b8023600ea008d830181ad201070ac30041c0e0401070bb10041c0ed4010700170041c0084010702650041c0064010703970041c003c0107031d0041c0aa4010703950041c0e4c010703870041c0e0c01070ac50041c0dfc010705430041c2fb4010705450041c0b2c01070b6f0041c0e14010703f10041c15b4010700830046c2b24011b0acf0046c19fc011b0ab50046c2d34011b0a830046c1de4011b0a970046c2b44011b08270046c19c4011b019d0046c2d7c011b0a930046c212c011b00a50046c0ab4011b008d0054c09ec015307870054c277c015303470054c0bfc13c5008d8165802360ef2008d8070802361506008d81c8802360046008d833b80236072a008d81f8802360312008d802880236011a00a98086802a6083a00a98034802a616fe00a9829a802a6028600a981ae802a60db600a98266802a6017600a98267802a601ea04d88052c2c9c13c9008d83bc8023601c2008d833b802360722008d816a80236012a008d83c2802360982008d84ba8023609ce008d815e81672010700170041c0084010700190041c2ec4010703870041c0e0c01070ac50041c0dfc010705430041c2fb4010705450041c0b2c0107037d0041c2b0c010703810041c0e140107080f0041c043c010700830046c0604011b00e10046c1e14011b00950046c24dc011b08150046c0234014b065b0052c051c014b037b04cf402560726009581c88025600c2009580a68182a011b010f0046c203c011b03910046c008c011b06770046c0b54011b07710046c0e54011b02cb0046c1304011b08150046c1674011b014f0046c019c011b05bb026140046101e001183b88004605960011808e8004601aa0011834580046069a0011800880236025e008d80998264201070bb10041c0e1c010703830041c01ec01070ad10041c005c010700210041c16bc010700190041c003c010703970041c0e54010703930041c2b140107037f0041c2fb4010705450041c150c0107037d0041c2b0c010703810041c0e14010708610041c2d340107053f0041c0674010700830046c0ab4011b0bc70046c2c9c13c9008385618020e0702008381c28020e07e20083800c8020e0772008385d88020e070e008381c18020e158a008381bf8020e06fa008384308020e17da008382a28020e0a86008385598020e0f4a008384b98020e00420083800b8020e169a0083829f8020e05960083833b8020e0722008380118020e101e008380288020e021e0083816a8020e072a008381c98020e007a008380308020e00ca008380b88020e00ea008383058020e138a008382db8020e0de2008385558020e0d36008381ad8020e052a0083814882fc2007b010f001ec203c007b0677001ec0e44007b02d5001ec0e54007b02cb001ec0094007b04c1001ec00f40b39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7803d8001e1762000781c38001e0706000780108001e04ca0007800c8001e156a000785618001e0702000781c28001e0cfe0007800b8001e1506000785688001e16be000785498001e049e000780418001e158a000781bf8001e17da000782a28001e15920007857d8001e0ce2000782a18001e0596000783bc8001e01c2000781598001e1006000785678001e0722000780118001e0cee000781388001e05aa000781ca8001e06fa000781f88001e07160007800380136055a004d859380136074e004d805d80136009e004d802680166010e005980a5801660e060059832b80166150a005983f38016600b200bf825e802fe0e1600bf8151802fe028200bf829a802fe08da00bf8579802fe048a00bf812180ec201770397005dc0e5401770391005dc1a7c017709b5005dc0ea401770be3005dc0a840a71000780708001e072a000781c88001e0f0a000784da8001e05820007800381a72011f0bb10047c0e1c011f03830047c2b14011f037f0047c150c011f00210047c005c011f00830047c2dbc011f007b0047c2b24011f00190047c2b0c011f03810047c0e14011f02b30047c19fc011f08030047c02f4011f00b30047c0994011f0ab50047c2fb4011f05450047c2bec011f0a830047c2b44011f03970047c003c011f031d0047c2d7c011f0a930047c093c011f06cb0047c19c4011f02cb0047c1de4011f0acf0047c0e44011f00230047c19dc011f02710047c13ac011f07710047c0e54011f) (ReplayFast.packedGroup 0 0x780478001e001e000781cb8001e16de))))
def a15 : List (Nat × Nat) := [(3,0x7101800a804881e40d001f), (8,0x155038808003881a00c204d01680a4040019), (30,0x381955038812804001e40e407101680a403e019), (34,0x1c08d5e5540e2018406002d014808003a019), (61,0x7101800a804881e40e201f), (65,0x3880c005402440f204e), (70,0x7101800a804881e40e201e), (71,0x7101800a804881e406001f), (74,0xe204a41000790340160040019), (82,0x2000ff07e833c1760b7057827412203b), (84,0x1abc1c007103681980c002d), (89,0x5540e204a40bc04f014808003e019), (94,0x5540e204b40bc04f014808003e019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2183b880086072e002181ca800860726002182a2800861586002181c08008612560021829f800860ce2002180268008603020021806d8008612c6002181d2800860042005b85688016e00b2005b81da8016e01ee005b82fe8016e00960bbc8010c0604004306770010c2ec4004303870010c0e0c00430ac50010c0dfc00430bed0010c001c004306d30010c2b34004300190010c1514004305430010c0df400430ac30010c0e04004303850010c00841429005985b78016601da0059841c80166091a05d28010c06040043010f0010c0e44004302d50010c004c00430021002cc262c00b3014502834013604e2004d800b801361762004d81c3801360706004d85628013606fe004d85f680136000e004d836980136159a004d800c801360722004d82a1801360a8a004d8165801361586004d81c080136070a004d802680166076a00598068801660bfa005980948016600be00598294802a2009b0bb10026c0e1c009b03830026c2b14009b00070026c2b34009b037f0026c2fb4009b05450026c150c009b092b0026c14fc009b02a50026c09c4009b00170026c0e4c009b03150026c1b4c009b0b6f0026c11f4009b00190026c0e5c009b000f0026c0c74009b04250026c013400b302ad002cc2f1c00b309e5002cc093c00b309df002cc100c00b30807002cc0c140409004d800c801361566004d8561801360702004d81c28013607e2004d81dc801361762004d81c3801360706004d856280136000e004d85668013606fe004d85f6801360a8a004d82a1801361256004d829f801360ce2004d808780136054a004d83698013616de004d823e80136001e004d83b880136072e004d81ca801360726004d81be8013612c6004d81d2801360042004d85688013601da004d841c80136091a05d28010c19dc004303950010c00e4004300250010c01941689001781c98005e062a001785d88005e070e001781c18005e000e001785668005e072e001780078005e063a001782128005e17da001785628005e06fe001781be8005e1586001781c08005e070a001781f88005e04e60017841a8005e0ea2001782ad8005e05f20017800b800860732002184fc800860d2a002184218008613a600218179813c2002f0bb1000bc0e1c002f0383000bc2b14002f0007000bc2b34002f037f000bc2fb4002f0545000bc150c002f037d000bc2b0c002f0381000bc0e14002f0019000bc1f8c002f0861000bc24ac002f053f000bc2acc002f07a5000bc1d44002f02f9000bc2dbc002f0ab5000bc0fc4002f0835000bc09cc002f0393000bc0c54002f0397000bc003c002f031d000bc0a94002f00170010c0084009b02ad0026c2f1c009b024f0026c2774009b06cb0026c20c403d1002185d880086070e002181c180086000e00218566800861586002181c08008605f2002185628008606fe002185f6800860a8a002182a18008612560021829f80086002e002181da8008601a2002180878008607260021818a800860da6002180078008607220021816a800860ee2002181cb800860596002184b1800860c12002181d28008607f60021851f8008600fa0682800bc2ec4002f0387000bc0e0c002f0ac5000bc0dfc002f0543000bc043c002f02a5000bc19c4002f0b6f000bc2fb4002f0007000bc11f4002f0acd000bc0064002f000f000bc1dc4002f0397000bc0e54002f0393000bc1514002f0ac3000bc0e04002f0011000bc0e94002f0963000bc0ab4002f0bc7000bc2c9413c90011818e80046045a0011807680046092e001180ec81afa000f00190003c2ec4000f03870003c0e0c000f0ac50003c0dfc000f05430003c0e44000f02d50003c1dc4000f03950003c2fb4000f05450003c0b2c000f037d0003c2dbc000f0ac30003c0e04000f03850003c0994000f05af0003c0084000f00170003c001c00230aa90008c29ac002303990008c2a9400230aa30008c156c00230adb0008c0114002307cf0008c0044009b00f70026c02cc009b00bd0026c14a4009b05b70026c1a64009b0bc10026c131c009b04c10026c019c0b39001185d880046070e001181c180046158a0011800b800460b5e001185b780046000e001185358004607320011856d8004606fe001182a1800461586001181c080046070a001182ad800460032001185528004606fa001181328004617da001182a280046004200118022800460f9e00118309800460a7e00118017800460cce001185688004615520011800780046072e001181ca800460726001181c8800460596001181da80046014a0011815680046009a001181d28004601aa00118008801661782005982db8016600de005980828016610ee06108026c0674009b02470026c081c009b08390026c28ac009b09810026c2804009b01d502ea4001e002e000781358001e0042000782d78001e04ca0007800c8001e072e000780078001e063a000785d88001e070e000781c18001e158a000781bf8001e0a86000781c88001e05aa000783c58001e0ee2000781c98001e17da000782a28001e0596000781be8001e16de000785618001e0702000781c28001e0106000782758001e000e004d8330801360f92004d83e780136011a004d8334801361592004d83a7801360cfe004d855a8013615f6004d8022801360efa004d8070801360336004d813d80136009a005981d28016600b2005b85348016e0ca2005b81278016e11a2005b83d78299a00b30397002cc0ab400b30af1002cc13e403d1004d807080136057e004d8063801361262004d84108013607aa004d817781552000f00170003c0084000f00190003c2ec4000f03870003c0e0c000f0ac50003c0dfc000f05430003c0e44000f02d50003c0e54000f0bed0003c1514000f02cb0003c2dbc000f0ac30003c0e04000f03850003c0fc4000f00230003c01ec000f0acf0003c19fc000f0ab50003c1de4000f008f0003c001c009b005d0026c0434009b005b0026c0424009b06570026c1074009b00850026c01a4009b0b7f0026c1c2c0a69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d8102801361446004d802780136141200968010c0a94004302710010c005c004306770010c2ec4004303870010c0e0c00430ac50010c0dfc00430bed0010c1514004300070010c2b34004308410010c1b4c004300190010c150c004303910010c0b540043037d0010c2b0c004303810010c0e140043010f0010c0084009b08610026c2f3c009b06ab0026c036c009b037b0026c196c009b02c70026c1744009b09370026c0224009b00990026c040c009b014d0026c1c2c009b09b90026c20a40a69002185d880086070e002181c180086158a002181bf800860a860021808780086054a0021813880086002e002185f680086000e002183698008616de0021823e80086159a0021800c80086001e) (ReplayFast.packedGroup 2 0x13616de004d8010801361762004d81c3801360706004d85628013606fe004d85f6801360a8a004d800380136159a004d852380136152e004d800c80136156a004d833f801361592004d813880136002e004d833b801360da6004d823e80136001e004d82a1801360722004d816a8013606fa004d8561801360702004d81c2801360cbe))))
def a16 : List (Nat × Nat) := [(3,0xe20300150091), (8,0x7e833c19a0be05d82dc1600af050027412803b), (11,0x3880c00540278132021), (16,0x7101800a804c81e40e201f), (38,0x3880cf06002a013809904001e40d001f), (44,0xfd07c038019e0cd06002f81760b705802bc13a03b)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48d0017c007c005f09bb0017c197c005f00130017c28bc005f06d30017c003c005f03910017c0b54005f07710017c0e5c005f03950017c0e4c005f02cb0017c036c005f05ff0017c043c005f01810017c2634005f06890017c1a2c005f0a290017c29cc005f029d0017c23d4005f03470017c24140941001f85d88007e070e001f81c18007e158a001f80038007e159a001f81bf8007e17da001f82a28007e0a86001f84958007e0a7e001f81be8007e0cc6001f800b8007e1376001f85178007e0cbe001f83308007e0da6001f800c8007e001e001f85b78007e1586001f81c08007e156a001f85258007e0042001f81da8007e003e002f8552800be0682002f801c82702004303950010c0e44004300d10010c2bdc00430005058a4007e1762001f81c38007e0706001f85628007e06fe001f82a18007e0032001f85b78007e156a001f80878007e054a001f85618007e0702001f81c28007e07e2001f81dc8007e17da001f82a28007e1566001f83d28007e12e6001f80038007e159a001f84958007e0a7e001f81be8007e0cc6001f800b8007e1376001f832f8007e0cc2001f83348007e0ee2001f81cb8007e072a001f81c98007e0722001f85d38007e178e001f85558007e027e001f842d8007e08c6001f859e8007e02e20a2c800bc2ec4002f0387000bc0e0c002f0ac5000bc0dfc002f0bed000bc1514002f0007000bc2b34002f0841000bc1b4c002f0019000bc003c002f0395000bc0df4002f0b6f000bc2b0c002f0381000bc0e14002f02b3000bc09c4002f0017000fc0084003f004b000fc2b24003f0adb000fc2184003f06ab000fc036c003f091d000fc0e64003f037b000fc1f84003f065b000fc0e3c003f0a5d000fc0b94003f02c9000fc1744003f0a53000fc2754003f0775000fc14fc003f002f000fc0ed4003f0621000fc007c009b0a710026c25ec009b05330026c274c15a1004b80108012e04e2004b800b8012e1762004b81c38012e0706004b85628012e06fe004b85f68012e000e004b83698012e159a004b80078012e0a8a004b82a18012e16de004b85618012e0702004b81c28012e07e2004b82b68012e009e004b80268012e0dca004b83f08012e0bb2004b807c8012e00b6004b81da8012e019e004b82fe8012e00960bbc802dc003c00b70b6f002dc008400b70ac3002dc0e0400b70385002dc0fc400b7056d002dc013400b706e5002dc1f8400b7004f002dc2ec400b70387002dc0e0c00b70ac5002dc001c00b70acd002dc0dfc00b70bed002dc151400b70543002dc24ac00b7053f002dc19c400b70271002dc005c00b706d3002dc006400b70397002dc0e4c00b70391002dc0df400b709fb002dc197c00b7044d002dc081400b70013002dc274400b709d5002dc2ea400b709d7002dc0e7400b70267002dc261400b70043043c40136009e004d85d880136070e004d81c180136158a004d800380136159a004d81bf8013617da004d82a2801360a86004d8495801360a7e004d813880136002e004d836980136072a004d81c8801361586004d81c08013601b6004d800680136005e004d81da8013601ee004d82fe8013600960bbc8017c0084005f02710017c2dbc005f0bed0017c001c005f047d0017c0134005f09df00174003604b6000d84b580036086e000d84c5800360b86000d80068160a009f0bb10027c0e1c009f03830027c2b14009f00070027c2b34009f037f0027c2fb4009f05450027c150c009f092b0027c14fc009f00210027c09c4009f00170027c1b4c009f00190027c003c009f02a90027c2dbc009f0ac30027c0e04009f03850027c0fc4009f0ab50027c2a94009f07e10027c1f34009f004d0027c0ed4009f0ad30027c0344009f05fd0027c012c1779004d8007801360682004d800b801361762004d81c3801360706004d85628013606fe004d85f680136000e004d836980136148a004d8102800e61762003981c3800e6070600398003800e6159a00398007800e60fc2003984ea800e6068200398338800e6072e003981c9800e6072200398562800e606fe003985f6800e60a8a003982a1800e6148a003985d48292a004302710010c005c00430bb10010c0e1c004303830010c2b140043037f0010c2fb4004300070010c1b4c00430b6f0010c11f400430acd0010c00640043000f0010c1514004305430010c2b0c004303810010c0e14004302a50010c008400730ac9001cc1d3c0073067f001cc2ad400730a47001cc2a5c007300390026c0ab4009b0af10026c0134009f03b50027c033c009f00f70027c17f4009f004b05de401360cee004d81cb80136063a004d81ca801360726004d84ef8013613ca004d812d80136086e0bdc801cc006400730b6f001cc008400730ab5001cc19fc00730ac9001cc09c400730017001cc2ec400730387001cc0e0c00730007001cc2b3400730ac5001cc0dfc00730bed001cc151400730543001cc2b0c00730381001cc0e14007300390026c0ed4009b00cf0026c29440bf9003985b7800e60042003985d8800e6070e003981c1800e6158a003981bf800e617da003982a2800e6000e00398566800e6148e0039854b800e60ce20039800c800e6156a0039833f800e6159e00398564800e6054a00398138800e6002e0039833b800e60da60039823e800e6001e003983b8800e6072e003981ca800e60726003982a1800e60596003981be800e61586003981c0800e6070a003981f8800e6009e003981d2800e600b20039832f800e6040a00398026800e60072005b80098016e052a005b80848016e083a005b80348016e0e1a005b82618016e00e206968027c2dbc009f00210027c2ec4009f03870027c0e0c009f0ac50027c0dfc009f0bed0027c1514009f00070027c2b34009f0a470027c2a5c009f00190027c2ad4009f067f0027c2b24009f02710027c005c009f06d30027c150c009f03910027c0b54009f02cb0027c2b0c009f03810027c0e14009f00150027c2d0c009f00d70027c28d4009f039d0027c04141461) (ReplayFast.packedGroup 3 0xb6f0017c2b0c005f03810017c0e14005f03f10017c15b4005f03b50017c067c005f0ba70017c1234005f002f001cc1d3c0073067f001cc176400730af1001cc286c0073013f001cc286400730a13001cc29bc00730551001cc00e4009705c10025c2b7c009702d30025c0a440ee500398561800e61762003981c3800e6073a003981a3800e60702003981da800e6072e003981ca800e6074a0039847a800e60482003984f4800e6120a04a08017c0a94005f00190017c2dbc005f0bb10017c0e1c005f03830017c2b14005f00070017c2b34005f037f0017c2fb4005f05450017c150c005f092b0017c14fc005f037d0017c198c005f00170017c1984005f0ac30017c0e04005f03b50017c2e9c005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a50017c007c005f0bb10017c0e1c005f03830017c2b14005f00070017c2b34005f037f0017c2fb4005f05450017c150c005f092b0017c14fc005f037d0017c198c005f00170017c26ec005f065f0017c004c005f0a2f0017c0e4c005f06610017c19a4005f07d90017c1b4c005f00190017c003c005f03910017c0b54005f07710017c0b2c005f) (ReplayFast.packedGroup 0 0x5f))))
def a17 : List (Nat × Nat) := [(6,0x2aa02140e206101d80dc06002d014808003e011), (11,0x1c406002a013201f), (15,0xaa81c406002a00c0018), (16,0x1740aa81c4038813c06002d014808003a011), (23,0x15503880c005401e409c018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f852c800be0fe6002f803382cfa004708110011c0e54004703910011c09c4004700f90011c26940047090f0011c019400470073057a400561762001581c3800560706001585628005606fe001581be800560a86001585f6800560a8a0015800380056159a0015836980056002e0015800f800560fc6001580098005612560015829f800560ce2001580048005616de0015823e8005600320015800780056072e001581ca80056072600158561800560702001581528005601c20015802c80056074a0015800a8008e01ae002382518008e006e0023802f814ea002300070008c2ec4002303870008c0e0c00230ac50008c0dfc0023037d0008c007c002307e30008c005c00230bed0008c1b4c00230acd0008c0e54002303910008c1514002305430008c2b0c002303810008c036c002300110011c0ed4004705fd0011c2bdc004702b9059f40046001e001185d880046070e001181c180046158a001181bf8004606fa001182a18004617da001182a280046000e00118566800460da60011800b80046003e001183f180046002600118561800460702001183b8800460c32001181d280046045a00118495800460a7e001183388004616de0011823e800460032001181cb80046063a0011821280046072a001181c98004607220011802c8004601da001181a080046062e001180088008e14060023835f8008e0cc2002384ec8008e03b2002384f98008e14ea002382ff80e72003f0bb1000fc0e1c003f0383000fc2b14003f0007000fc2b34003f037f000fc2fb4003f0545000fc150c003f092b000fc14fc003f0017000fc1b4c003f0019000fc0e54003f0391000fc2dbc003f0ac3000fc0e04003f0ab5000fc007c004700230017c0ed4005f00d10017c17f4005f0af70017c0ae4167d002385d88008e070e002381c18008e158a002381bf8008e06fa002382a18008e17da002382a28008e000e002385668008e0da60023800b8008e12560023829f8008e0032002385b78008e156a0023800f8008e0026002381cb8008e001e0023818e8008e0726002381c88008e1586002381c08008e005e002385528008e06820023818b8008e0022002383308008e13e6002380d68008e13e2002381ce8008e14ea05fe8009c09ac002703950009c0e44002702cb0009c197c002700130011c25dc004708bb0011c1614004700630011c01d40047060304d540046176200118561800460702001181c38004607060011800380046159a001185628004606fe001185f6800460a8a001182a1800460ee20011800b8004612560011829f80046003e0011830c80046074a00118338800461022001180048004604d6001183698004616de0011823e800460032001180078004607220011816a80046072e001181ca800460726001181be8004604e2001180118004612920011824480046134a001185688004600220039821b800e601da00398133800e6066e003982cc800e613ea0039806c80e72005f0bb10017c2b0c005f03810017c0e1c005f03830017c001c005f0acd0017c2b14005f037f0017c2fb4005f05450017c150c005f07710017c005c005f092b0017c14fc005f001f0017c1864005f03a50017c19c4005f08110017c0024005f026b0017c1b4c005f0b6f0017c11f4005f00190017c003c005f03910017c0b54005f03970017c0e54005f03930017c0b2c005f037d0017c0a94005f010f0017c0164005f04c10017c1c44005f00770017c197c005f00750017c1bac005f0603035a4007e0ce2001f85d88007e070e001f81c18007e158a001f81bf8007e0a86001f80038007e159a001f800b8007e0012001f81358007e16de001f85f68007e08fa001f800c8007e001e001f83b88007e072e001f81c98007e0a8a001f85618007e0702001f81398007e0e9a001f859b8007e0bbe001f80d68007e0f6a001f85318007e1156001f827a8007e074a001f849a8007e0f2e001f808e8007e002a001f80d48007e0ad6001f813181112002f0bb1000bc0e1c002f0383000bc2b14002f037f000bc2fb4002f0545000bc001c002f0acd000bc2104002f06d3000bc0064002f0397000bc003c002f031d000bc150c002f0391000bc0b54002f0771000bc0e4c002f037d000bc2dbc002f0ac3000bc0e04002f0385000bc198c002f0017000fc1984003f09bb000fc069c003f065f000fc28bc003f0013000fc007c005f0ac90017c2b6c005f08d90017c23c4005f08ef0017c207c005f08610017c1aac005f097d0017c036c005f0a4b0017c2474005f037b0017c01b4005f01350017c01d4005f01050017c053c005f0af90017c196c005f04a50017c23cc005f0a730017c2aec005f02630017c1f84005f091f0017c2934005f0a0b0017c27dc005f02910017c1e64005f040f0017c0ccc005f08d101aa4007e1762001f81c38007e0706001f80038007e159a001f85628007e06fe001f85f68007e0a8a001f81be8007e0cc6001f800b8007e1376001f832f8007e0026001f85178007e0cc2001f83348007e0da6001f85b78007e08fa001f80078007e072e001f81c98007e0722001f82a18007e1586001f81c08007e070a001f81f88007e0ada001f84958007e0a7e001f800f800be000a002f81da800be005e0039801c8010e0dca004383f08010e0096004384ea8010e1752004381ce8010e0fe6004380218013600be004d8036801360c060b0c8025c1e6c14bd003985d8800e6070e003981c1800e6158a00398003800e6159a003981bf800e617da003982a2800e60a8600398495800e60a7e003981be800e60cc60039800b800e60cc200398561800e6070200398369800e613760039832f800e6145e0039800f800e6000a003981da800e6033e00398009800e60cd2003981c8800e605aa003981cb800e607260039806d800e6149600398518800e6127600398036800e600ea00398251800e60e4a00398489800e614e6003981b3800e60f32003984ed800e6036605708002c0e54000b03910002c033c000b0af70002c00141629) (ReplayFast.packedGroup 3 0x6d30008c2b34002303950008c0e44002305450008c150c0023037d0008c2b0c002303810008c007c002307e30008c0044002b03b5000ac033c002b05fd000ac2bdc002b02b9059f400461586001181c080046070a001185b7800460022001583a7800561762001581c3800560706001585628005606fe001581be800560a86001585f6800560a8a0015800380056159a0015836980056002e0015800f800560fc6001580098005612560015829f8005600120015813580056072e0015800780056063a001581ca800560726001581f8800560ada0015800a800be0732002f81a0800be062e002f83f0800be0bb2002f8011800be0cc2002f84f9800be035a002f84f8800be073a002f8527800be14ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98004800460022001585648005615b600158430800560d560015806d80056123a001583f18005606f60015832d800560ba2001582b78005600c20015804c800560206001580a6800560c0a0015829e800560732001584dc800560fc20015804e82af2002300170008c2ec4002303870008c0e0c00230ac50008c0dfc00230bed0008c001c0023) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x782a18001e06fa000785b78001e1586000781c08001e070a000781c88001e072a0007816a8001e001e0007800c8001e000e00098566800260da60009842080026002e) (ReplayFast.packedGroup 0 0x1e1762000781c38001e0706000785628001e06fe000785f68001e0a8a))))))
def a18 : List (Nat × Nat) := [(2,0x1740aa81c4030813c06002d014808003a011), (3,0x7101800a8), (9,0xba05540e2027006002d0148080032011), (17,0x2e8155038809803f818406002d014808003e011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f83fd8013e16de004f83618013e08f6004f83cd8013e170e004f832f8013e05ba004f818c8013e0c8a004f813d8013e0a86004f82168013e0096004f839d8013e055a004f80268013e0bd6004f82158013e095e004f85578013e0e82004f808e8013e175e004f81a08013e052e004f82bc8013e0cf2004f814081102009b0bb10026c0e1c009b0ac30026c0a64009b01110026c250c0739004b816a8012e0596004b80998012e026a004b82948271a00870bb10021c0e1c008703830021c2b140087037f0021c0df400870ac30021c001c0087066d0021c0ac4008706290021c2b1c0087063f0021c1fec00870b6f0021c2fb4008706c30021c11ec0087079b0021c2e1c0087065f0021c0c640087027b0021c1ab4008706470021c2b04008705430021c1514008702cb0021c0e04008703850021c2e740087085f0021c1ea40087021b0021c142c0087061b0021c0ab4008709970021c15e4008703a50021c0a04008707290021c1f14008708b10021c2bac008701f50021c0cac008703110021c110408e500378139800de000e00378563800de1762003781c3800de070600378566800de158600378562800de06fe003781be800de0cc600378361800de04f600378323800de0c820037831f800de1582003782a1800de17da003782a2800de0596003781c0800de070a003781f8800de0022003781dc800de156600378552800de0f4a0037816c800de021e003781fd800de003e0037816e800de05b60037816f800de0cbe00378494800de157e00378557800de05f200378029800de0dce0037827f800de0c92003781d2800de0d4e00378140800de0eba0037812e800de0266003781f781302003f0ac3000fc0e04003f0385000fc0fc4003f03b9000fc001c003f0ac1000fc2ec4003f0647000fc2acc003f07a5000fc0fec003f0387000fc0e0c003f0ac5000fc0dfc003f0543000fc2a94003f010f000fc19b4003f03ad000fc1914003f0ac7000fc2dbc003f0bed000fc11ec003f079b000fc09ec003f063f000fc1ab4003f02b1000fc18a4003f07fb000fc1514003f02cb000fc0064003f0579000fc0e94003f001f001bc1d04006f03a3001bc029c006f002f001bc1504006f00370021c08fc008700390021c0ab400870bc70021c078c103900398087800e605b200398560800e6055e00398462800e60d0600398099800e602aa00398351800e6015e05bc801bc2a94006f0007001bc2b1c006f0bb1001bc2b0c006f063f001bc1ab4006f066d001bc0ac4006f0629001bc1fec006f0ac1001bc0e1c006f0383001bc2b14006f037f001bc2fb4006f0545001bc150c006f0aaf001bc2f2c006f011b007e400be0282002f802a800be0a3a0836800fc043c003f02d9000fc0454003f06e3021540066021e0019816c80066023a0019837181d72002f010f000bc0b64002f02cb000bc1a0c002f00fd000bc0154015100118003800461762001185618004615820011832280046158e001183368004616de001185f6800460d860011823d800460f360011813d800460c7e0011835680046056200118314800460ff60011832380046070e001181c180046158a001181bf800460a86001182a2800460596001181be800460702001181c2800460f520011845680046055a001180088005e157e001785708005e0cbe0017816e8005e0066001782bc8005e074a001780888005e002a001782a08005e05aa001780048005e0732001785518005e139a001780998005e0dc60017829481a62002b0ac7000ac1ab4002b02b1000ac1fec002b0315000ac0c1c002b01dd000ac267415c9001185d880046000e0011856380046158600118314800460f520011845680046055a00118560800460c8a001185b78004617da001183618004608f60011813d800460c8e00118320800460c7e0011815880046070e001181c180046158a001181bf800460a86001182a2800460596001181be800460702001181c28004605b600118007800460a82001184d9800460cbe00118019800460af2001181d280046022200118394800460022001581cc800561546001584e68005602660015809a800560b6e001582d2800560ab2001582098005600060015802b8119200230bb10008c2b0c002303810008c0e14002303870008c0e0c00230ac50008c0dfc002305430008c2fb4002305450008c001c00230ac10008c09ec002302db0008c0ab4002300330008c0e94002305790008c003c002305410008c191400230ac70008c18fc002306ad0008c19b4002302b10008c18a4002307fb0008c191c002306410008c0b2c002300fd0008c0a7400230011000ac22fc002b022f000ac186c002b0475000ac1954002b018f000ac04d4002b05a501cf400461762001181c3800460706001185628004606fe001182a18004617da001182a28004604f60011800380046158e00118561800460c7e00118356800460cda00118158800460c52001183fd800461582001181568004601fa0011816c800460222001183228004616de0011823d800460f3600118165800460702001181c2800460916001183768004603c600118091800460e0e00118341800460e6e0011813a8004604ee04168007c2ec4001f03870007c0e0c001f0ac50007c0dfc001f0bed0007c1514001f02db0007c001c001f0ac30007c2b04001f06450007c191c001f05430007c0b2c001f03810007c0e14001f03f10007c0024001f03990007c1d0c001f09cd0007c04cc001f01350007c14a4001f05b7020e4002617620009856180026000e0009831480026158e000983d480026158200098322800260c7e00098356800260cda00098158800260ff60009832380026070e000981c180026158a000981bf8002617da000982a2800260a86000981c080026070a000980878002601fa0009808e80026022a000982bc800260012000f83768003e0ad2000f845f8003e0a96000f81c78003e0c36000f81458003e027e000f832a8003e02aa04628004c0504001300550004c17bc0e0d) (ReplayFast.packedGroup 4 0x13e1586004f81c08013e070a004f81f88013e0086004f81dc8013e000e004f85608013e1762004f83238013e1566004f83d28013e07f6004f83368013e075a004f81c38013e0706004f85628013e06fe004f85f68013e0a8a004f81be8013e0562004f83148013e158e004f831f8013e0ff6004f85b78013e0d86004f823d8013e0f36004f85c38013e0cbe004f816e8013e0632004f83228013e04f6004f82a18013e0596004f8027801660a820059800180166055a005980268016600a6005982bc80166074a005981408016600ae005985e9801660682005982c0801660f6e005983608016607460059808a8016600d205ce802bc2b1c00af02b1002bc078c11fd0053808e8014e12820053809a812ba00070ac30001c0e04000703850001c0fc4000703b90001c001c00070ac10001c2ec4000706470001c2acc000707a50001c0fec000706410001c0e1c000703830001c2b140007037f0001c150c00070bed0001c1514000702cb0001c2314000709970001c04cc000701350001c15e4000705b70001c1694000701110001c1d04000704130001c000c00a7005702324013e1586004f81c08013e070a004f81f88013e0086004f81dc8013e000e004f85608013e1762004f83238013e1566004f83d28013e07f6004f81c38013e0706004f85628013e06fe004f85f68013e0a8a004f81be8013e0cda004f81588013e0c52004f85638013e0c7e))
def a19 : List (Nat × Nat) := [(1,0xaa80e006002a010007103000ec06001d), (4,0x3841800a8050024410007903880f006e030), (7,0x3e01c20c0054028012208003880ec06e030), (8,0x55407c03841800a80500264122071), (10,0xe283e01c80de06a03341760b70578264122084), (11,0xd5e0e0068028012208e04001e40e206e030014009e03c01b80c005a029), (12,0xd0050024411c07903881b809e04d01e00c005a029), (15,0x1f00e006002c41500a004881c40c003c), (23,0x7903701a00ce04601b80c0052024), (27,0x55407c03001500710300084030010), (28,0xcba1c507002000f2071037019c0c005002480c0052024), (33,0x7c83841800a80500264122071), (37,0x1d58e065540b881c407803b01b80c005a029), (38,0x10007c830014009904881c40d2029), (39,0xaa80f906002a014009904881c40c003b), (41,0x7103701a00a004d01800b405201d), (43,0x7142000ff07c82dc15e099)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d82308017602b2005d80ab80176127a005d8197801761536005d81d080176061a005d818480176038a06ba8024c2ec400930ac30024c001c009306290024c2b1c009307a90024c19b4009302b10024c18fc009307fb0024c142c009308ad0024c086c009303190024c2dbc00930bed0024c1b0c0093047b0024c1e6c009306ad0024c0e04009305790024c0e94009302810024c1ca4009307c50024c22c400930aeb0024c07d40093032b0024c0c44009304410239400a6176200298139800a6000e00298563800a6158600298314800a60f5200298456800a6055a002985b7800a60cfe002981c4800a6159e0029815a800a60702002981c2800a60e9e00298336800a617da00298361800a608f6002983cd800a604f60029831f800a60d5a00298158800a60ff600298323800a60c6e00298560800a6070e002981c1800a6158a002981bf800a60a8a002981be800a607e2002982b6800a6155200298024800a61536002984a9800a615c200298330800a60cbe00298327800a605ba0029802c800a6050200298324800a60e520029800a800a604060029854c800a60ff20029813f800a600b60029845f800a60fca002982a5800a60bb2002981db800a6051600298050800a6027e00298014801760a2209ec802dc0ab400b70ac3002dc2ec400b70007002dc246400b7063f002dc2b1c00b70387002dc0e0c00b70ac5002dc0dfc00b70543002dc2fb400b70545002dc0b2c00b70b6f002dc122c00b7038d002dc077c00b705c5002dc23dc00b703af002dc070c00b701f703534012616de004985548012617620049813980126000e0049856380126158600498314801260f520049845680126055a0049833f801260712004983368012617da004983618012608f6004983cd8012604f60049831f801260d5a00498158801260ff60049831b8012615820049815780126070e004981c180126158a004981bf801260a86004982a2801260596004981be801260702004981c28012607e2004982b68012605b60049802c80126050200498089801260c92004983948012604060049813f801260092005b845f8016e0dce005b83f28016e0a96005b82ec8016e0cbe005b81db8016e0516005b82ab8016e027a005b82318016e029a005b80a78016e0a26005b82de8016e0b4a08228024c001c00930ac70024c2ec400930ac30024c19b400930b6f0024c2fb4009302730024c1b0c0093047b0024c1e6c0093063f0024c1ab4009306290024c1ea4009302b10024c1fec00930aa90024c0e1c009303830024c2b140093037f0024c1514009302db0024c0164009302810024c1924009307290024c080c009304430024c150c009301130024c0104009304230024c0b64009308ad0024c0ab40093067f0024c0e04009303850024c1d3c0093027b0024c245c009306370024c190400930ac10024c0b2c0093037d0024c13b40093048b0024c0e34009309010024c0bac009306610024c21f4009303bb0024c1f9c0093064f0024c1cfc009303790024c0ecc009303c30024c0a5c009305c50024c0ddc009308530024c1504009303150024c26cc009301e30024c11fc00930049002dc0dcc00b703d1002dc0f4c00b70375002dc030400b703bf01e04012606d2004981b580126078a004981b7801260792004981e680126079e004981e5801260092005b81b88016e077a005b81e380db200b30bb1002cc001c00b30ac7002cc2b0c00b30629002cc1ea400b308ad002cc0ab400b30381002cc0e1400b30b6f002cc1d3c00b306c3002cc09ec00b3063f002cc1ab400b3066d002cc0ac400b307fb002cc0e1c00b30383002cc2b1400b3037f002cc2fb400b30545002cc150c00b3039d002cc15e400b30359002cc086400b3018b002cc154c00b3054b002cc115400b3028f002cc0e3400b3076d002cc098400b302eb002cc1be400b301650200401061762004181c3801060706004185628010606fe004182a18010605b20041800380106158e00418561801060c52004183d480106115a004181568010616de0041833f801060712004181c080106070a004183a7801060d860041813d801060cda00418158801060c7e004183fd801060c6e004181578010617da004182a2801060596004181f8801060ada004180208016602260059805580166015a0059826080166029a0059831e8016608c6005982eb80166117e005983f2801660bb20059809e80eda00830bb10020c001c00830ac70020c2b0c008306290020c1ea4008308ad0020c0ab4008302af0020c0e1c008303830020c2b140083037f0020c2fb4008305450020c150c0083039d0020c15e4008302190020c02d40083063b0020c02dc0083054b0020c05940083038d0020c0bac080100378003800de158e003785d8800de158600378336800de16de003785f6800de04e6003781c3800de070600378566800de158a003781bf800de06fa00378331800de0d860037823d800de0f360037813d800de056200378314800de0c7e003783fd800de0c8e00378560800de0a8a003782a1800de0702003781c2800de07e200378322800de006e0041818c80106170e0041832f801060086004181dc801061566004183d28010607f60041802780106157e0041802080166055a005984db80166009a005985e98016600a60059818e801660682005982bc80166074a005982138016605020059835c8160200830bb10020c0e1c008303830020c2afc00830ac30020c0e04008303850020c0fc4008303b90020c001c00830ac10020c191c00830ab30020c1e94008303fb0020c19b4008303ad0020c156c00830ac50020c0dfc00830bed0020c1514008302dd0020c191400830ac70020c2dbc0083047b0020c1e6c0083027b0020c18fc008306ad0020c0ac4008306290020c1fec008302730020c150c008302cb0020c2314008309970020c059c008305790020c0e94008301110020c2dd40083060d0020c1b8c00830041002cc0b3c00b302d5002cc100400b30541002cc242c155d) (ReplayFast.packedGroup 3 0x545001bc150c006f0079001bc001c006f0ac1001bc2b0c006f0381001bc0e14006f011d001bc1bb4006f0579001bc048c0195002985d8800a6158600298003800a60cda00298158800a60c5200298563800a60c7e002981c3800a6070600298566800a60ff600298139800a6123200298562800a606fe002982a1800a617da002982a2800a60596002981be800a616de002981c0800a6070a002981f8800a60ada00298331800a60d860029813d800a608f6002983cd800a6006e00298567800a60e9e0029855a800a60f5200298456800a6055a0029801480176054a005d818c80176170e005d85ce801761236005d8285801761182005d832f801760bb2005d802480176050a005d84af801760c92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66d002fc0ac400bf0629002fc1fec00bf0647002fc0e0400bf0385002fc017400bf011d002fc00dc00bf0579002fc22fc00bf061b00654017605b6005d803c801761582005d8165801760702005d81c28017601fa005d81cc80176139a005d809a801760dc6005d82db82f02006f0bb1001bc0e1c006f0383001bc2b14006f037f001bc2fb4006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb1002fc2b0c00bf0ac1002fc191400bf0387002fc0e0c00bf0ac5002fc0dfc00bf0bed002fc151400bf0543002fc01e400bf02d7002fc2b1c00bf063f002fc1ab400bf) (ReplayFast.packedGroup 0 0x2fc001c00bf))))))
def a20 : List (Nat × Nat) := [(20,0x15501800a80300084030010), (27,0x3f01800a804001c40da019), (32,0x1c20c0054028013209103c81c00a203c), (36,0x7c83841800a8050026412204c), (44,0x1c20c0054028013209103c81c009003c), (45,0xed672c08083f01f00c706002ec15e0a805301e406e030), (46,0x32e87141f00d0050024411c08003881b00c805001d80e005a029), (47,0x1f00e106002a014009104001c4076019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8559800b60f4a002d81fd800b60cda002d81d6800b60c8a002d8562800b606fe002d85f6800b60a8a002d82a1800b600f2002d816b800b60c52002d85b7800b600e6002d8557800b600d2002d8140800b6125a002d8005800b60222002d8324800b60266002d8044800b60162002d8257800b60856002d8054800b60746002d814b800b6014e002d8360800b60882002d826a800b60f2e002d8145800b6005a00558432801560eae005582a0801560546005581668015600aa00808034c01cc00d30aaf0034c0d0400d30ac30034c0e0400d303850034c0fc400d303b90034c001c00d30ac10034c2ec400d306470034c2acc00d307a50034c0fec00d306450034c0e1c00d303830034c2b1400d3037f0034c2fb400d305450034c150c00d300790034c2b1c00d3063f0034c1ab400d3066d0034c0ac400d306290034c1fec00d302cb0034c2dbc00d3039d0034c15e400d303590034c047400d3006f0034c12bc00d302990034c041c00d307410034c185c00d3029b0034c16dc00d30069003dc218c00f7043b003dc22a400f70797003dc0a9c00f7015d003dc11ac00f70439003dc13dc00f70aab003dc0c7c00f7032d003dc219c08a100738561801ce0702007381c2801ce07e2007381dc801ce000e00738560801ce176200738323801ce1566007383d2801ce07f600738322801ce070e007381c1801ce158a007381bf801ce17da007382a2801ce0a860073803c801ce158e0073831f801ce0d5a00738336801ce056200738314801ce0ff600738165801ce023600738037801ce095e00738088801ce020e007382bc801ce0e82007383b1801ce0b7200738034822a200d70ac30035c0e0400d703850035c0fc400d703b90035c001c00d70ac10035c2ec400d706470035c2acc00d707a50035c0fec00d703870035c0e0c00d70ac50035c0dfc00d70bed0035c151400d705430035c01e400d702d70035c2b1c00d7063f0035c1ab400d7066d0035c0ac400d706290035c1fec00d706410035c0b2c00d7037d0035c2dbc00d708c50035c032c00d701330035c04d400d705790035c047400d709970035c197c00d708590035c11ec00d7006f0035c2afc00d700710035c2abc00d7090b0035c150400d705290035c17c400d707410035c104c00d70a330035c01ac08b90071808e801c600f200718560801c6118a007180b3801c6026a00718157801c605960071816f801c60df200718371801c6017200718083801c608e20071845181d0200df01350037c04cc00df00790037c0b2c00df02db0037c271c00df01070371401b61586006d81c0801b6070a006d81f8801b60772006d8003801b61582006d85d8801b60c8e006d8559801b60f4a006d81fd801b604d6006d8314801b60cda006d8563801b6070e006d81c1801b6158a006d8552801b600ce006d8156801b61796006d85e3801b611fa006d83d1801b60f3e006d813e801b600da006f855f801be136e006f84a7801be03c2006f85e68150200db00070036c2b1c00db0bb10036c2b0c00db066d0036c2f1c00db079f0036c0ab400db063f0036c1ab400db02b10036c18a400db07fb0036c09cc00db03870036c0e0c00db0ac50036c0dfc00db0bed0036c151400db05430036c0b6c00db001f0036c114c00db04570036c2e2400db02610036c097c00db0bd50036c25640ce5006780038019e1762006785618019e1582006783228019e070e006781c18019e158a006781bf8019e17da006782a28019e0a860067803c8019e158e0067831f8019e0d5a006783368019e0562006783148019e0ff6006780658019e00ca0067808e815e2006f0007001bc2ec4006f0ac3001bc2b04006f0645001bc0e1c006f0383001bc2b14006f037f001bc2fb4006f0545001bc150c006f0079001bc0b5c006f066d001bc0ac4006f0629001bc2b1c006f063f001bc1fec006f0273001bc191c006f0637001bc1904006f02cb001bc0df4006f0b6f001bc0e04006f0385001bc1ea4006f0063001bc2e74006f085f001bc142c006f07ff001bc186c006f02ad001bc0a3c006f00370033c032c00cf04a90033c0e7400cf05790033c04cc00cf01370033c04e400cf09970033c197c00cf07dd0033c216400cf09250033c07b400cf047b0033c198400cf07ad0033c1f9c00cf08250033c0a0c00cf00c30033c12d400cf0a330033c000400cf02bb025f4018e1762006385618018e000e006383148018e158e006383d48018e070e006381c18018e158a006381bf8018e17da006382a28018e0a860063803c8018e04d60063831f8018e0d5a006383368018e0562006383fd8018e04e6006383238018e1582006381658018e06fa006381c08018e070a006380318019e00be0067855f8019e00ce006d845f801b60a96006d830d801b60196006d81ce801b60af2006d85ca801b6128e006d8435801b603f6006d80fc801b6132e006d83cd801b608aa006d83d6801b60cbe006d83f7801b603fa006d8571801b60f2a006d8279801b6037e06a08033c001c00cf0bb10033c2b0c00cf0ac10033c191400cf03870033c0e0c00cf0ac50033c0dfc00cf0bed0033c151400cf05430033c01e400cf02d70033c2b1c00cf063f0033c1ab400cf066d0033c0ac400cf06290033c1fec00cf02730033c191c00cf02af0033c0b2c00cf03810033c0e1400cf03f10033c15b400cf07890033c00dc00cf00650033c0e6400cf039b0033c273400cf05750033c0b7c00cf01350033c059c00cf06e30033c1c8400cf060d0033c24bc00cf0bc10033c15e400cf00b90033c0ba408e10065803c8019605ae00658139801960596006580878019601fa006581a68019605a2006580998019602aa0065826080196006a04ba8031c2ec400c70ac30031c001c00c706290031c2b1c00c707a90031c19b400c702b10031c18fc00c707fb0031c09cc00c703870031c0e0c00c70ac50031c0dfc00c7037d0031c0ab400c708db0031c2c1400c70bd70031c125400c70bb70031c2f5400c706490031c088c1785) (ReplayFast.packedGroup 3 0x69818e801a6000e00698561801a6158200698322801a60a860069803c801a605ae00698563801a60c7e00698356801a60cda00698158801a60c52006983fd801a60c8200698165801a606fa006985b7801a600a600698257801a60cbe00698099801a610b200698416801a6098200698264801a608f6006983cb801a600020069813a801a60e62006985dc80d9a00ab0bb1002ac2b0c00ab0007002ac18a400ab066d002ac2b1c00ab02b1002ac2fb400ab0b6f002ac1f4400ab08bd002ac11ec1711002d8139800b61762002d81c3800b60706002d8566800b60052002d801b800b600da002d8035800b6055a002d8561800b60702002d81c2800b607e2002d81dc800b6000e002d8560800b60c8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a50034c0fec00d306290034c19b400d30bed0034c0e1c00d303830034c2b1400d3037f0034c150c00d30b6f0034c0e7400d305790034c0d6400d30bdb0034c01a400e701070039c1d0400e706170039c0a6c00e708630039c10ec00e707970039c094c0941006985d8801a6070e006981c1801a6158a006981bf801a617da006982a2801a6023a) (ReplayFast.packedGroup 1 0xd3031d0034c0d0400d3006b0034c0ab400d30ac30034c0e0400d303850034c0fc400d303b90034c001c00d30ac10034c2ec400d306470034c2acc00d3))))
def a21 : List (Nat × Nat) := [(22,0x2aa030015007103000ec042010), (27,0x2aa03841800a804881c4042019), (42,0x2000ff07c83801800bb0540260122021), (49,0x7c03841800a804881c4042019), (50,0xd0048823810007903881b00a004f01680a4042019), (51,0xc0054024410007903881b8042019), (52,0x55407e83e41c00c005d82a01400910388180090019), (53,0x15501f20e006002a014009104001c40c0019), (54,0xf807003001500910388180042019), (55,0xeac7032aa05c41a00a004882380e206c01d80e005a029), (56,0x197438a0e0068028012208e04001f40e206002680e005a029)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4de8035c0c7400d70bb10035c2b0c00d700070035c18a400d70ac70035c1ea400d7066d0035c0ac400d7063f0035c1fec00d7054b0035c1ab400d70bed0035c2dbc00d703590035c2e5400d701fb0035c21ac00d701f90035c1eb400d704550035c094c00d70b8d0035c07f400d705490035c10ec00d7031103c0401a61586006981c0801a6070a006985d8801a6000e0069831b801a61582006982ab801a60c8e0069831f801a60c5200698563801a6070e006981c1801a6158a006981bf801a60a86006985f6801a60a8a00698165801a606fa00698034801ae0016006b8045801ae0b7a006b830f801ae027e006b80b8801ae0962006b82a0801ae04fa006b804f801ae0fa606608034c2ec400d30ac30034c001c00d306290034c2b1c00d307a90034c19b400d302b10034c18fc00d307fb0034c152c00d306ad0034c246400d30ac10034c0e1c00d303830034c2b1400d3037f0034c150c00d30bed0034c151400d302cb0034c0e7400d305790034c2e5400d301fb0034c21ac00d301f90034c115400d307ad0034c098400d301fd0034c1c7c0741003585b7800d6155200358135800d600aa003585d8800d6158600358003800d60c5200358563800d60f5200358567800d6056a0035831f800d60d5a00358336800d60562003583fd800d604e60035848c800d6070e003581c1800d6158a003581bf800d60a86003585f6800d60a8a00358165800d606fa00358558800d605d60035801a801a615d20069854d801a6073a006981ac801a615da0069832f801a610b200698457801a6137e0069823d801a615c60069854c801a611ba006982e2801a608aa0069839f801a6075e006980c6801a60fde0069814d801a603de006980df801a60f5a006985dc801a607ca00698192813ba00ab0bb1002ac2b0c00ab0007002ac19b400ab02b1002ac18a400ab0ac7002ac18fc00ab07fb002ac2fb400ab0387002ac0e0c00ab0ac5002ac0dfc00ab037d002ac2dbc00ab027b002ac1d1c00ab0b9f002ac1e6c00ab0aef0443400d605d6003585d8800d6070e003581c1800d6158a003581bf800d60a860035816b800d6000e00358157800d617da003582a2800d60596003585b7800d6158600358574800d610fa003582bc800d60e7e00358084800d600020035803a800d6029e00358260800d6006a063c8000c0b5c000302cb0000c1be4000309a90000c28cc000301630000c0004098100378090800de0c760037805a800de02ca04008016c00a4005b026b0016c2ec4005b03870016c0e0c005b0acd0016c09cc005b0ac30016c001c005b06470016c19b4005b0ac10016c2b14005b037f0016c2fb4005b05450016c150c005b03810016c0e14005b03f10016c01e4005b06450016c00dc005b03b90016c2acc005b03ad0016c1e94005b006d0016c01ac005b02ad0016c00b400ab0abf002ac015400d30bd30034c01a400e702810039c24b400e701110039c192400e701330039c140c00e7042b0039c09440745) (ReplayFast.packedGroup 2 0x2e06fa000b81c08002e070a000b81f88002e0ada000b801a8002e117e000b82a58002e0bb2000b81458002e0cca000b80348002e1536000b80358002e073a000b82338002e0016002b8089800ae0652002b82de800ae0de6002b8030800ae029a002b8330800ae0976002b8015801b605a6))
def a22 : List (Nat × Nat) := [(0,0x2aa04b010007d03a01a009a04501800b4052019), (5,0x7563a01c08d1065d2fc15501f00f007203841bc0d4068033c18a0c0054028013009104202000f2070032013c0700300148090042019), (22,0x15501800a80388180042010), (27,0x10007d03a014409a04501e00c005a029), (42,0x3841800a804c0244062021), (52,0x1d00e040fd07083001500a004882000fe07903700ec060019), (53,0x7e83841920c005d82a0140091)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1545 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1545 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1545 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1545 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1545 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1545 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1545 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1545 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1545 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1545 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1545 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1545 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1545 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1545 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1545 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1545 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1545 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1545 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1545 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1545 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1545 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1545 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1545 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1545 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1545 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1545 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1545 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1545 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1545 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1545 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1545 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1545 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1545 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1545 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1545 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1545 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1545 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1545 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1545 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1545 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1545 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1545 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1545 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1545 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1545 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1545 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1545 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1545 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1545 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1545 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1545 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1545 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1545 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1545 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1545 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1545 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1545 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1545 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1545 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1545 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1545 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1545 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1545 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1545 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1545 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1545 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1545 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1545 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1545 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1545 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1545 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1545 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1545 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1545 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1545 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1545 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1545 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1545 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1545 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1545 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1545 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1545 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1545 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1545 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1545 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1545 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1545 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1545 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1545 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1545 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1545 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1545 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1545 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1545 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1545 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1545 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1545 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1545 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1545 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1545 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1545 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1545 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1545 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1545 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1545 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1545 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1545 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1545 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1545 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1545 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1545 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1545 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1545 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1545 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1545 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1545 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1545 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1545 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1545 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1545 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1545 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1545 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1545 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1545 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1545 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1545 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1545 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1545 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1545 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1545 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1545 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1545 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1545 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1545 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1545 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1545 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 63, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1545 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8767) : outRef i%2≠0 → outRef i/2<1545 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8767 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8767 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8767 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8767 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8767 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8767 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8767 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8767 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8767 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8767 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8767 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8767 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8767 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8767 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8767 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8767 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8767 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8767 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8767 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8767 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8767 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8767 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8767 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8767 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 9, newAt (1536+i.val)<8767 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1545) : newAt i<8767 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
