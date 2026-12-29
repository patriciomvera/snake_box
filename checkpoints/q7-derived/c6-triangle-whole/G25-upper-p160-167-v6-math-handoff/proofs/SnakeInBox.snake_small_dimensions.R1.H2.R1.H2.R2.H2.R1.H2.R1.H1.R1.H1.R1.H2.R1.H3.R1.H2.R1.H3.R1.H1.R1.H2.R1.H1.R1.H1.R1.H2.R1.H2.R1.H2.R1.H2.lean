import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x50992384d4aacaaaf542516ac5ad450eabcaaa046a11a2a7d0ebd2c40eb92be0ead2bdab22aa70c8021d452821b450513faaeaaa616745a02890599aa94460aa2039d0e70c7c0e6c39a31e4c780e64a2c28802062874a1c08145b216985a307941e40ddc3750dd04630d8c31b0c681d0 else (if page < 2 then 0x15f45bd16f1b656d39b466aa0471674c46f673da660ed19cb6702ab4a9f818506119d867481806732b09ac0eaf9abbeae1ab36ac0aab0f183c64f623c6d5475b955295fe4eb8511ce9f596cea950d57783ac143d58aeaeeab32abfaaacc464a90c84ab2eabeaaa89e227f55374989376 else 0x7026b16abf6ad25171459516945b51d146f6dc54716dcd38c4e6dabc73d2ab84a4528cacdab15ac2ead1ab0eaaf704dba37048ec93b18ec73b70ec86d88ed86d74eda6d82b1caadcdbd3724dbc3720dbb371daadac6eadbaad8c073060c06304cc126a9db476a86b14ab41b4415e857b)) else (if page < 4 then 0x58315fe57d634b8d3e364852e1498522718851e715851a7149a0e0128046010803e00e99ea00d8cd62fd8bf23128c462f08f6e1307ff233782861be86f6095892a098891a24e7f6a1ba870a1038295f0f7f11fc3647d920648592e64d6b19ab56b1870eeb4770b17a7ac5d67259f9671 else (if page < 5 then 0xa85a89aa29a8a9a85ea6da0ae834a7fa9fda0de9ffa93a6f89bda62a98a25d9a7029c495f6586962697d8e6e240a50693fa4f6152854614ea61e97ea4ee9318066018a56201567959ee67b59eb667999a666d99c66765be9e3e5c19e5681396f278ba20573b5d0573c9c86509a0815f4 else 0x2c00afc2be4af62bd4add2b70ad22b44ab92aa0a9723c98f3a4b19be7665d957639d7875d1d5b7451d0273b9ce27321c9c714dc3c70c1c1d6fadbb56af5a7061f580c569d58d51f139d4b5129345710f43b88dcc3254a4126bc87117004750ee432b08a2a34a8daa6fa9baa1da26e8a7))) else (if page < 9 then (if page < 7 then 0x68b170f57555af50053f94fe13f74fd93ef4fb53db4f693d64f513d04ca931c4c213074b951e847791cb46d51b446ad19741f907241310413978e5c396ce523944e353768d413500d3e34ecd3534c8d24346cd163410d0333eccd03304cc02c54b142c4cb122c38b0c2c2cb052c10b03 else (if page < 8 then 0x3248c9170a1c2428f9c016ffd9d7675891870081165fe0db44e0575d5b90bfb49b962626b89a2602c9a8269d0ec56989a6568d5a2568105540f103240c499622e08a8229c39f0dc83680d943620d7420a0748172056013c04c41d504c811aae4ab84749dd1f7479c7571bdc666a11a2d else 0x312e22aa6ce9813d0cf0f2714e80507696e5070fc93f1150c68fea6b9c9a724a92e65ba52e94aa84a98ca7e2948a51defe95c67559566877959274f9baa80c9b8a65ea3328669fe26589fc664f85321347f35f08754dd4a751dd464b4d2d1455915843b99de677507b41e907972dcc93)) else (if page < 11 then (if page < 10 then 0x517c00698e005139ec88b00448a4225401c006c016005401e585d4084d0d1f35d51c8d6f09b3e352cb24735dcb47089c216f61a9e74f1cf173c007168e5d7075c68f56c99d947626b91ae2eb83ae0ab7fadfab7dadf2b7badeab79ade2b77761c0412e3c1633bde22914ae993860c4fd else 0x965a42a818667383d685fa88651e947e01e8894434a391fba817e62ea596996864e63c7746a18764df8534dc3f7ae3d69784440b35f05386505d259a508c4d6adcc49728eb8839fcb1c8291fa37cf6226019403a35bcf61069619151954f24a5db6c69f9052406d3577392b854058ecb) else (if page < 12 then 0xd11c1f0d1c34806f01bba0d66afa2560da7a3e8a03cf099949c8d8a2d1cbc2251d4f9248544f28f16c105a89450e390b825a208e7eec3ef064d1c9688c53a3f1d092107c2c660c84d713844fe14d1519543951013585321538283248c27c0f89f759d4684d9656593965e9cea3ee8c2 else 0x24888d40255bb62471d4cae418236ef1b591449b54a0b8513807df8b732d3b272d9aa04d151f56d01756586540a68edbc371683b324de569a289bbb6f157e5a2603f54fa4c5aa66d06a7e1c3a30a5d111a1fd35c254508e2cd0353319c35425643739bce00b8491044058a16b81ac296)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x74ad3fd422c54b521c03e1488bff0e3c4f414185661468964137d0bda36d45e05e96e36d542aa51ac3910e95d3854f629272890b153f05490bd2b89422091d3ef634754da63685aa168454915106d9c8b6f200e038d266f685da185face8d24688b65805089ae3488f02443ea00b1ca1 else (if page < 15 then 0xa50c0206429ee13515ff149c0ba10c576e535d4db3e8df285058fa06d5925f4578175518db6a729cf632f183c93d409b92d7d27313981a347dd0190a189e5490021169f4b762800392257894313dcdc43b4a14284f021034e11ea26ea0638d226e505b0b2f74c4a8c2c44d4632bca6b else 0x3f44f2da0b5855351ce6839651e52c98b2071f4e6e35344f940bd030373e06a753857309804d355b237b9575bf8234421480963423ee4ec413f156e1335500a7c0f146d31d65a5851226fc09e67325b50a92206524f018e5cf9f895b1d57281e26463d81b4a1025bee36ac5bf0800c17)) else (if page < 17 then 0x78ac8a67680f5f90184e3a3956b214f84cf36fe0c15228546a78676a4f49b424a390f58d7899f255dc5655b4f2655a852964ad4531558f4249fa7045f79f6c273cb2c8ff1d3a0619c9e997cd714aa8b453100d57a0c04f2a2d84e0a91990f0fb5a0c52103673cc88cf233851f6db8fba else (if page < 18 then 0x255527c30996a09d3a8d72d492290e58db86688944a5ecc156d4e58c5d259164e54b6499019a32dc1c6c75be7767490e65397cd3f71adc70027c9b013ec19b6ea44080e5e34d7771bad27e016566b4d9066d5dda5d4a0918ce4f4c0198cde2be8e3d2c593fc4fd53349cddf978242818 else 0x75b4fbb3e5493d362d58954d2073867558a55c4c3e2ff42905498bed0b69cd2ae19c5d6a2ea3b957021f73301a40b7141f021937001d00f72e3925c252ce8b1578b7d3c14bfe3c18f5b2e566f02ea124d2d20ef824ac9b40ad96ac13a495da37e8de2ca0371393cd6b368415d63e8c1c))) else (if page < 22 then (if page < 20 then 0x9c06b9355ecf75990992a2478c2ba03d60b37012a33da84db0a00b78a1d687c06b02025245854563820f550158c9cd92784d9d964011596f66853a165a13cb9ace1bf5260a3b448dbf605ee6c957f61a37fad25b74e5d3709fa8b58f38c647bb8bc367a68dc06267eb00b492866414d5 else (if page < 21 then 0x55ad5733b3eb7636a0b6f4a2c4da3adc10d0a4d4cc654d4ce6b500b950794610275cc351ed5f65cf558f02d4c4713d537172b1ee7766a8396baa114a35a76ca3568d4850d971586dae99e05ef09e5a7717b5402f00d5e1b7bd29bd99f1d4575129bea72a9f2a80a7a597569dba8e282c else 0x45c16bf3b5e8113b0c5050bccd8808a409693c19616570c3709fcc7b753dc7e25b680e6d25b63062818d731c5146004f128454eca272e87d74bdc6a66c49bd39f8c941075f776b859626499974659a8976c89b27a10992465c0d2f61118587a226773d60d7f55dd541946956854fd429)) else (if page < 24 then (if page < 23 then 0x24f893007842132ece8783e6cef22e98ef32c242e06b489675ba1d2d74b021252fe662a58df88615a7efa1edd90661dc9f0cb8c193d915e3a2d1b8054a88c16fc99dc252122c83945476f8e80a6fb428f13957fe6c6281094599003a3d80d1435d3b5c78b3d946c936252516f57e4bb4 else 0x24cf3b3ce8558150db0566519566596772733966498c1663648953535b4dc11429d3674c2793646991964f0b29a056930a0a297771a515d02f44ea13b8d4474a9c895a7d36925710c74de42d332e5a0b6904111a211b396148f4b53d4b2319a016d24d008322d45576c710513528c51) else (if page < 25 then 0x51754c8253585056a5edc49f496a64e00ef21e55bb27715b35c8c87b5cdd939656634a26c49b726ce8140184ff40b11fb338d85e678640a77170c5f440195f6520a0b102d4da3ce40677e823685a7004d057a0822ce567a391a6c82db5a162c067380631e0002c40086a1d93a71d04e4 else 0x2b9636b12575cfc39e414d25601b94a501b087808380ee31dc1963a1dedb52980640648ea222cc20d153c5fa5050b376514c1e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xb02ec0bb02d1d42df033f2dd81bc8f003a1631c4df278cb731414bfa30f14820e88dff52246005210e05159c50d2dc45885220b7b827050c1441cdeb02cc3b294ac0b2f6c06b3dd6c0b0232c0b46a834a2a815a603c8487b02d485b02c0003bdd53c1a90eef320d8890e715a22581a05 else (if page < 2 then 0x3be6c0bb02ec0bb02cc3a3dc8999b02d9ca61b59c467352600e023bf5eb140b5030b92b02c1135464c3eb02ec0b36a0167b02ec0bb02cba856b8c56380ec0b2e9c085304d986022cce314a08b14a4c8e234363c817b8e685334ba93cb88b23bb41665460bd722a05292dd2c0b2f58f25 else 0x502ac0b3800e593c12c0bb02ec0b30d4b75b02ec0bb02cbbc5026c0b4b9c59130d8f03b02ec0bb02ec0bb02ec0bb02ec0b2f4cbbf13f051fb02ec0b30e2c0bb02ec0bb02c065b02c572b02ec0b521d49ab02c5db25b4e02b02cb6bb02ec0b03aec0b36f2c0bb02ec0b670099c30dd4ca)) else (if page < 4 then 0x14b0aff14c2c0b929c098b02ec0bb02ec0b05244fd15cc57d2294f433d1ec0bb02c5bf1422c0bb02ec0bb02e88cb02ec0b66e44898f783402eed4834ad0bda8f0c53bb02cbba9902c0bb02ec0bb02c52b2e5ec0bb02ec0bb02ec0bb02ec0b30e6c0b1510bd42dfec0bb02ceec3c0820f else (if page < 5 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b4036c0bb02ec0bb02ec0bb02ec0bb02ec0b0106c0b2e14964b02c5903c92c0bb02cb87b02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b))) else (if page < 9 then (if page < 7 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else (if page < 8 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b)) else (if page < 11 then (if page < 10 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b) else (if page < 12 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else (if page < 15 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b)) else (if page < 17 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else (if page < 18 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b))) else (if page < 22 then (if page < 20 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else (if page < 21 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b)) else (if page < 24 then (if page < 23 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b) else (if page < 25 then 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b else 0xb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0bb02ec0b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x7102080c405f0406202f014c101880bc05b2f08fcbc23b0407e031017ef017809c01fbc05e02b007e202f015809e5a11d968467680b405600dc405a02b006cac21bac05e02b005eb01d80bc057d80bc05600bd602f01680aef01680ac017d80bc05a02b94847e52119d20290138027380dc04e007ce037017809f7017809c00f9c06e029013e701780a404f1f08ec7c2337c03e017007df00f806c01f7c03e01b00bfc036017007c742337403a01b006c6c21f6c03e01b005f601f00d802ed80ec03a01bb601d00d802fb00e806c0176c03e01d00df601f00e806fe01d00d802eb80dc03e017ae03700c805f700c805c00f5c03e01900bee01f00c805fe01900b801f7813c05e00fbe04f00f803e780bc03e00f9e01f007801ef00f803c00f3c05e00f005cf00f803c0177807c01e00b9a02d00e8036d00e803401764092019004c9014806401348064012007,0xa630a350a0709d909c309ad097f0951092308f608e008ca089c086f0859082b07fd07d007a2077507480732071c06ee06c0069206650637060905f305dd05af058105530527051104e304cd049f04720444041603e903bb038e03620334030602d902ab027e0252022401f601c8019a016d013f011100e400b60089005b002d0000) else (if page < 2 then (0x14e06701b80bc04f025011801d9e06f027803f3c0be04f007e781bc0be04fcf037814409f9e05f028813f881b40a204dda04d02280376817409a045a204d0228036e814409a045d605b027812e7813409600bd20590248116c812408e045a2846e8a10dc5032811400b8a0550228017140ca055022e2815409a045c5024811400b8a06502481168213ba084de8212fa084b682129a0847e8211da084668008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c0082800c00400104078038018008304102041018e08204082039c102080e40638208102080f7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80de7612d9d847e7611d9d8466740ba01f00f0076032015006a740ba03d00f807803b01900abb01980ac0373708fcdc23b3708ccd816c03e01c00dc06402600b4d816c07601f00e006e03200b4081c4082031e204101880a78810406202d,0xbdd0b790b4a0b1b0aec0abd0a8e0a600a320a0409d609a8097a094c091e08f008da08c4089508660837080807d907aa0794077e07680752073c0726071006fa0696063205ce056a053b050c04dd04ae04800452042403f603c8039a036c033e031002e202cc02b602a0028a022601c20195017f0169015300ef008b005c002e0000) else (0x1fc0f207702bdc428371097dc423ffc0de04f017ef033813c05fbc0d604f017f1037813c05ffc0e206f017f1037819c05fc40de067027f103781ac05fc40de06b027f1036813405bf40e206d016fd03881b409bf40e206d035da4237e40e2069014f1034819c053610a7d842836109dd8423f6108ed842330206102e81670817c0ba051c205f02e8167f817c09e01fbe057027807ef816c09e01ffe06102f807f0817c09e01ffe06102f813f0817c0ae01fc205f02b813f0817c0b601fc205f02d813eba145ae846fe817409a01dfa06102e80770817409a01dfa05d02d8076e816c09a01dc205d02d8077081740b604dac8516b2127ac846fc8164092019f206102c806708164092019f205902b8067081640ae019e20610288137881840a204fc205102781369e141a7847f0817c0a204fa701b80bc050027812808c00ea703380bc050027812808c00e,0xa550a270a1109fb09e509b70989095b092d08ff08d108a308750847081907eb07bd078f0779074b071d070706f106db06c506af0699066a063c060e05e005b205840556052804fa04cc049e04700442042c041603e803ba038c035e0330030202d402be02a8029202640236020801da01ac017e01500122010c00f600c800640000))) else (if page < 4 then (0x7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806d620ad0548246c415e0a9048d882bc15a091eb05d82ac117760af055822fac15a0ab045f582ec15a0abbb05682ac117d60af05682aebc15a0ab045dd82bc15a0abbf05b82bc14fce0b7053821f9c15e0a7043db82bc14e087e7054829c10f6e0a9053821f9c15e0a9053d782a414e087e10608284123c20a104e82470414209d048f0828413e091c1050827c1234209f04e82477414209d04add827413608bd705b825c10fc20d10508246c4142091044e8828412208db1050824411b420910468226c4142091047d0824411e089a104f824411f9e0af048823f3c12208f043d0827412208dcd056824411b5a091046822f24152091044d48244112085c9048822410f52091044821e040e2061020c081e40c20418103e81840830207d0388106040fa079020dfc2837f08fdf42830207d03d8176f615dfe07b035816fe81ec0d603bbc8507f81dc0ae037fe07703380dfc81dc0ae037,0xbb30b5d0b070ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a05eb05bc058d055e052f050004d104a204730444041503e603b703880359032a02fb02cc029d026e023f021001e101b20183016d01570141011200fc00ce00a0008a005c002e0000) else (if page < 5 then (0x3fc1f60eb06dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb06dc041fe0f907bff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839fe41d20c9054f4839c1920a98083841b20a1e106e8364143fe0df067827ffc1be0d7067ff83841be0cffd06e833413bfa0dd06a8277f41ba0db04efc83841b20c9d10678324123dc0de068033c1940c604776837419a0c5ed068833418bda0cd0658317ac19e0cb045ed833c19608bcf066832c117b60cf066832fe41d20d9064f483641920c5d9064831c18bce0cf063821f5c19e0c7043f3835c19e0c7cf064831c10fca0c50428117941aa0c5022ea833418a045d5064831408b010608284083820b10508107041720a1020e082f4142041c105f8284083fe0bf05b827ffc17e0b7057ff82fc17609fff05f82ec15ffe0bf05d82defc1760b704fdf82ec16e0afff07d82fc1777c0bc05d82c815409a01d7d02f81780bb0590268075f40bc05d82c815409a01d7d82fc1760abbf05d82ac137fe0f705f82def81700b7059029812c036,0xc860c570c280bf90bca0b9b0b6b0b3c0b0d0ade0aaf0a800a510a2209f309c4099409650936090708d808a9087a084b081c07ed079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041903ea03bb038c035d032e02ff02d002a102720243021401e5018f013900e300b4008500560000) else (0xfe06602600fc04c00c7803301300700260063f819009803f0120031e00c804c01c0090018e006402600c004800c7802e813007001d00638017409803000e8031e00b604c01c006c018e005b02600c003600c7802b01300700160063c015009803800a0031e0098038008c031e00ae03800b80279e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efde06fed036f481a79c0cfca065e1030ef817f740bbb605bd902cea8157440a39a04dcb025df80fef407b66033b1018d780beb405b5602ba9014d3809e9404b3e01f9d00ecd806e5c02f2a01591008c7803e3401b1600b89004c3801e020ff07c8386020ff07e8386020ff07e83e6020ff07d83de020fd0768377fc1f60db05dff83ec1d60bb,0x8bc0873082a07e10798074f070606bd0674062b05e20599055d052104d804c204ac04960481046c04570442042d0418040303ee03d903c403af039a03850370035b03460331031c030702f202dd02c802b3029e02890274025f024a02350220020b01f601e101cc01b701a2018d01780163014e011e00ee00be008e005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3c01900730380123c01c00ba0380180075e00e005b01c00c0036f005d02d80e003a01b7f02b80fc0730177f03c015c07e03800bbf01e00ae03e01c005df00f005701e00e002ef005701cc0e002ee005701cc0c002ef007002b80e006001778033015c07002600bb801980ae030013005df00c805701e009002ef006402b80e004801766032015c04c02400bbf819c0ac03f0138059fc0c805601f809002cf005d02b00e003a0167002e815806001d00b3c015c0ac03800b8059fc0f005401f80e0028f007002a00e006001478032015007002400a3c01740a803800e8051c00ba0540180074028f005b02a00e00360147802b815007001700a3f81e007e038008f8019c060027008f8015c060017008fc0158070016008ff81e009e03f01c003df00f004f01e00e001ef004f01cc0e001ee004f01cc0c001ef007002780e006000f66032013c04c024007bc013c070011807bf813807e0398073e01380780398073f81e009c03f01c0039e009c03981c0039f80e004e01f00c001cf007002700e006000e7803301380700260073e019009c03c0120039980c804e013009001cf005d02700e003a00e7002e813806001d0073c016c09c03800d8039e00a804e01c005001ce004e018004601cc804e012004601cfe07802600fc07000c7e03c013007c0380063e01e009803c01c0031e009803981c0031f00e004c01e00c0018e004c01cc0c0018f007002600e006000c7c03381300780270063c019c0980380138031c00ce04c018009c018,0x1156111a10d11088103f10030fba0f710f280eec0eb00e670e1e0dd50d8c0d430cfa0cb10c680c1f0bd60b8d0b440afb0ab20a690a2009d7098e0952091608da089e0855080c07d00794074b070206c6068a064e060505c90580053704ee04a5045c041303ca0381033802fc02c00277022e01e501a90160012400db009200490000) else (if page < 8 then (0x5f02d806ee816c037ec0ba05bbe05d02dd902b805fb81640af7c0b2057ba055022d902a81179804ed815e8806402a01300900450027d02080f6080f403b0407a02d8203d01df902080e6080e4033040720298203901bf500aca015ea03df402bc80579012f5019e6015f4067c80cfb01b80cf3011d60239c0472808fa01900aec0277009d40275806c017b007802e5803401758034017b006802fc01a00b9c02e0079c0120078a025002c500a80162803400b14012005b003d80178017a01cb7611abff81f80f003f01f00e1f80f807801f00f0070fe07801f80e6070fe07e03800fc07c0307f03800fc0730307c03c01c00780380183c01c00cc0380180099f00f006401e00e0048,0x8430822080107e007bf079e077d075c073b071a070606f2069b067a06590638061705f605d505b40593057f056c055805450532051f050b04f804e504d204b2049f048c04790466044704350423041103f103d203b10391037203540334031402f302d202b10290027f026e025e0246022e01e5019c0160011700db009200490000) else (0x27407a01f00f007602a00d7702f81600af053023b8a0e5066f141ca0c9a0030010004101f00c004140060020008203c01c00bc0411e02780f804001f00d005ac0080030817009e04d010007ee008003881b00c204f01800bf8a0cd064dc0100071034018409e030017d8010006102f01700a0020b001840bc05c02c01400417004001c40d806802800c38a04d024fe83e41ebf60eb055f683ac157ee0e9073f2831414bda0e5062f4839418bf60dd06dee836c197ee0d906bfa835418bba0d5062f203501980c80628213f417a09dfd05e82b6f415a09dfd05e82eef417609dbd05d82b7e41720a9f905c82dee416e0a9f5052fa82f7d4173ea0b3b3052dd82dc1675a0a9052e582ac1175609b045c5821e1c10bf40f2075f6073ee073ea073f606b015ed03580af3811c04fa40ce027ca045012ed03281174819408bac0479c047940479c0cbec0b601b,0xa5209fb09b2098f096c091508b1085a07f60792076f070b06b4065d060605e305c1059f057d055b0539051704f504d304b1048f046d044b040203e003be039c037a03580336031402f202d002bb02a60291027c026702450223020101df01ca01b501940180016c01580137011600f500d400b300920071005d0049003500210000))) else (if page < 11 then (if page < 10 then (0x74038b81bc09e02f9802c011004802000d0050018009ce0c705c02c01520a4860130058010006802800940060020008203c01b808003fc80d406603201680ac054011004b901680ac05401100480140060025ec0e405a02b01500251b03901680ac0540094ac0440120050018009270110048014006002434044012005001800909011004801400600251404401200500180098d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c72c38b83980cdc58dda0e403270236c83680b5bb0d860da02d6d835783500a9ac0d0e0cc0267563a083c00e1d00e2e0ea03573e38a83a80d55501140840050013441974190048ed20fe07c01f80f1dac1f0078e28338181c5060013bb583f80fddac1f807ce7c717e046dbd60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b4c57fed20fe07e01f80f955010c08400300128013606002d8082037018009803e0198e011407802000e806800b40038818408203e01e00a4041dc0bb05802bc14c08e9701b807c02f011803a000fc07083781b40d806a0340199b80b904e82681190006102f01600a003e010007c03400e,0xe770e380dc90d800d290cc50c560be70b9d0b530b090abf0a750a2b09e109af097d094b091908e708b508690837080507d307a1076f073d070b06d906a706750643061105d205a00561053c051904f604d104ac0494047c0464044c0434041c040403ec03d403bc03a4038c0374033502f60278022101bd0174012a00b9007d0000) else (0x3f81800bf05d02b813dc00c00508278138098e805c02a414c0a40447b03b81d00e7063029b2815409a04702301170007c83d81e80e805c4001fe0fa07b03b81bdc00dd06d035019809cfc06e83681a80cc04e6802c012208e0460223b81600af055029811d2c03600c005a02a0064001fe0f6077037817d8c0a604b0238110087b805802a414c0a40447402e01600a90530293e01e00e90730390191f80f007683a81c80ccec05e02b41540a40467602f01600ad05502933015809c04682281090007e83e81d80dced610007d03d81dc0de03f714192085e283801aa09c03000723803b00f807403200ce80703e282dc06f940bb056827411c08baa802f00f803c009c505d80efab1c0c0e206d033011405bd58e0617004001c40d805002280c005fd58e0617004001c40c804f02680c00530007f83841aa0d00678316740ba03d00f807602a00d7140ca04d9d02e807c03b01c80a8035d00dda06a0330193811ac6c0080030816009e049010007f8a0f8066032013007800c7203501980c50548244113ac09e04c025c10d6e0af054824410bdc0be05782a814c08ee405a02a00dc04401900b80280095500140060024700c205501d807c03b4006001c408203e01e00e004155010a00a0035e02c015a0aa0520233ab1c0c0e206f03200bee008003881b80d004d0184b00e206501e00c005a02aeac70303881bc0c804fae01f00c005d02d01500992e03700f806002f011fe03e01ec0d406603201680452c038819407602f016f5638183900f207103501a7761abfc01c80d406903301900900280116ec361817c09e01f,0x125a121111c8117f113610ed10a3105910100fc70f7e0f350eeb0ea10e580e0f0dc60d7d0d340ceb0ca20c590c1c0bc30ba00b560b0c0af40ad10a880a490a2609cd094d08cd0876081f07fc07a50766074e06ea0693063d060105c5057c050d04db0491042d03fb03b20366030f02b8026c021501cb0169011f00c600ae003f0000)) else (if page < 12 then (0x11a02d00e803c01b0055e80fc07c03d81a80b52a03500b805802b0054a80d403a01600ac0152603300d805c0270034980cc036014009c00dfe0fd07c83a016fd80bb05782b4153fe0fd07c8334177b409e04e026c115a809c04c02541090007f83f41e80dc05de002000c205e02e014008203e0180082e810007a02080f8076030010006802b8008003881b80a004902080f8078029b002000e206102f013404001dba03d013c07603700f80740336004001840bc04f024808003318034812408a03801000640297006782000e206c02f813c0611802480e004001900b0052e0071034018409e041017de010007903a015c070017bc02000f207402f815c0711c03e818408a02000e80163006102b80dc04001900a4700b803c010007402800b9601c40d803b01780b40491c03d816c07802000e8053e41ce0d8068033c192088cf064829812c08e044021e3807d030808003a01400643809c01e008003c014006b401e00d206603201200515803c01800b205602a01225c06e01f00c005e02600758010006102f01600a00209401a007003001480980492c01e00c005a02a01200325006801c00c00520240045f810007f03d01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03e01780a804c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a3005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a0033141780b005682a810b0007e83d01d60bb056c001f20f607a0324171fc0c005f82d815c09ec005f82e816c0ae04f7f030017e0ba05b027a000e106f03701b00d08083f81f80f80780302000fd07a03b01b80bc,0x151514cb1481143713ed13a31359131d12e112a51269122d11e3116610e9106c10080fa50f410edd0e790e220dcb0d740d1d0cc60c6f0c180bc10b6a0b140abe0a670a1009b90962090b08b4085d080607af0758070106aa065305fc05a5054e04f704a0044903f2039b034402ed0296024d020301b90170012700de0094004a0000) else (0x8003081780b005001c008003201600a4d816c03e01c00dc04c013eac7032aa04b80dc06401f00c005e02d00700135783800c005a02b0153811abc027c08d5e073ed4703bf02000fe07302780fb5881680ac054e046af03f817c0a804f8f016c09e03e01d808003e00ee046af030817c0a804fff07e83e41b00b78f01840b603e01d808003e00ee1058024411c08c0446ae0e282175707140cb8d816c0ae01b00bb8a03900c9ab819804cbf00ac0165f805400a357033809d97017403ac680b601b63405700bb430320091ac41ac0d402b01538b03901c00640304e80d605b01f00f007600bc0040016008203c01b807c0320148003f41e80db05d8277fc1fa0f906e02ef811abc0b405602a702357835c0b4054be02000fa07a03c81700790007e83d01c20db05dc7007802000e806803200cd600ce057013805dc509d01e807c03c01d80dc0350007e83841bc0d806783378a0f00380130090023e2833410b4101d80c005a02000e802e30079030810403a0190044b809e03e01800bc054026ff07e83e41ec0ee05f02eee0080038813c09a02f016c7009a03c010007403401494012407003001480980491e027810406e01f00d00663a04a015006801c00c005c7c0f405e02e016c09401a8f812805401a00700300171c02e00ec04001f00e805238025010007401e00b8003e41e80d806482a7a01700b0054829010f760b0056829012208b9601b0078030016808e3802d0100074034005ec05e02b41520910467382e01600a90520222300580208074032008,0x11a4112710d010360fea0fc50fa00f880f3e0f0c0ec00e5c0e100dd40d700d270d020cdd0c9e0c790c540c2f0c0a0be50bc00b9b0b760b510b120ad30a7c0a0c09c209860947090808b10867081007d1076d071606cc06a9065205fb05a4054e04f704a0044903f2039b034402ed0296024c020201b90170012600dc0093004a0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x1cfc1f80f003e01c3a083c015c070017703011e002000dc04101f00f007003001780a801d8008003881b80d805002080f8078038018460210038014008003a01900b004000c004c004001b808203e01800bc04c0200076002000c205e02e014008203e01e0066e807803b01900bc04001f00b002e3c05702780f804001f00c803a3c05e01f00ec04001f00e803a5c07103580f8076030017803a5c06e01b80c005e02900f803a3806102d80ec04001d00a4780bc03b010007c02c00e9601c40d603b01800b4049fe0f907b03b81c20cf05f73e38a81bc09e02f9601b008a03c01800b400be00b604c01c0082039d6206102f815009f18030815407002000c8023a01bb40fe06f03200be3803b016808003a019005cb0076030016809003a00bd620f00385fa05602a00e2041018ee02f013a09a04a02475881a80cc0649401c40ce04101b80a40497004001c40d0067030813c0612e03881b807c03701780a401d5500520190050027ab9ac758808f58804ec008003881840b805b0278083b01760ad05502a4123fc0f005602a00fc07002080c7e41ce0b705802a4149780ad05502a412208cbb05782b414809104663405702a006e027c6c5d105702a006e027aa811c01d80b405602000e806800dac41c0060e046af03f81840be054e406402d01580a804c0240114024004e283c013c070026012003df20ee073833c1920b70536b032e8714098048d5c1c50260122f808003e81cc0d803c9b019c0ae03e01c00dc06402600fd54009c600b00380100064027f20e705f02ec16e09601b740376808f9f1bb7c01c80c005a02c81580a8048009756381955025c06e03200f806002f01480380091c030813407802000e8050019a807402e015804801400600276a35781a80cc064,0x143d13fe13bf13a7131d12931208118b110e109e103a0fd60f720f0e0eb70e600e090db30d740d1d0cd40c950c3e0bf20b9b0b440b1f0ad30a8a0a580a01099d093908fa08e208ca08b2084e080507a20759071006c70688063c05c905a4055804dc0485042f03f003be0374030302eb02a1024b0226020e019f010500a1003f0000) else (if page < 15 then (0x18005802080f806001d00c8023c81d00d006102f0140082019d5c1c5002eb032e87141ab780b004101f007c03a01900b003bfc1f20be05c02dc16409601b58029c0ce04001b80c205e027812408a02000755402780bc01e0049601b007803001680a4019d00e046af0bf02000fe06e03201780a803e01ddc0100071032814008a030b802000e206e03281140616004001840bc05502280834018a0b0048823810babc2e00fe04001c40d805002280c005f6004001840aa05002280837601840be054027f5638185c010007d03881b80a0030014e3405b02b8150027940114070030014809800babc1fc071037819005fabc1fc071037819009fd58e060e607201980c98007d03081780a004d02080f8070020e046af0b002000c205e0280134040019bc05c01f00f004001f00e806801c00ca082000e206e030817809a0450180083811abc23006102d00dc03a01900b6001d008203e01900c004801d00ce001e40e206e028010407c03c014dc01f00f006e01f00e806803200eaa812801800a404c019005001afc03e41ce0b805b82c015a028f807803a81a80cc06402a008b0008203e01800740320160044d816c04101d80dc04c016b802000e206702800bc0532801b80c005202400c801fc019807002d01580a804cb002000c20550280074033c509b01d808203b01b805a3804d01d808003a019005c700fa04d016808003a0148c01600ae03701000640291e02f010406e01f00c803af808003e81b00aa01dd5e0e003f817c0a801feb06682c015a0a4045dd82c015a0a404e822e300570248080032007b5055507002700c001cbf45a707802a00e00288c016008201d00c805be41920a905302901119a0bc05682a81520918003fc1f20e505b82a65803001680a803a0058e017008201d00d00679f83f81e007e0385d204f026003c018aaa0e004c01800315fc1f809c03e0072e9027813801e00e5d204e0260038018,0x1601159e153c151714e514761413137b133c12e5124b11f4119d114610fd107d10260fe70f670f280ed10e850e390ded0d700cf00c740bf60b830b130aa30a3409ce0968090608a3084c07f5079e074806f1069a064305ec0595053e04f404a8045f041603cc0380033402ea02a10258020e01c4017a013b00fc00bd007e003f0000) else (0x197438a16007002000bc0550105000f206102080f80780300104001fe0f907a036016f8d015c09e02080feaa83f813807e00e55507f02780fc01eaaa0e004f018003d5541c00a803000a2e802600315541fc09803f0062aa83f81c007e0305d004f007ae8027003974023c09e02b813c07c022010006401d740b4e022ba45a90115d22d3827804401ef807803901900b805802a4148088d62073cb812e05d02b815806e01f00c001d7807c038010007c03201600a0038011780b803e01d808003e01d00a003afc02b0150041018ff83781a00cf065031815e0918003f41e80cd05682777607140b40568f017807c02000f804e5c06e01f00c005e02900f801f4019e0af0568244118088ff06782ec15e0a90530246c008003081700b004f010702357817c0a804f00fc780c204f01f008003e01a00763405702a00820318f00f804001f009803b5707142e008003881b80d804f0186ae0e28356800c002080f807803701800835707140c2051027f6b076037018207c03c6b032e87141980c89b02d80ec03e01d80e006e026d5c1c502acd816c07601f00dc04c016d6065d0e2819758197438a071028813f5707141cbce0c905802bc1520a40444600b00490148080032014d6065d0e28017e817c0bb0550268075ac0cba1c5042de010007d03c81a00b0038c680ae0560104063d00b805802b41520888003f41d80eb06e02c015a0a4c004001fc0ec06e02f010407c03c01c008358197438a061028813e3805c010007403400cd6065d0e2815680080030810407c03801800778a0c0028803e3005801c0080032014003eb103c81680b2019,0x1295122f11cb11811142110310c41085104610210fe20fa30f7e0f590ed90eb40e8f0e500de00dc80d550cd90c6a0c2b0bc80b7e0b4c0b020a9e0a4809f2099b094f08eb08ac086207ef07ca0766072706db069c0638061305bc058a053e051904c3046c043a03f103bf0368032902e0027c01f201a6015c012a00c60096003f0000))) else (if page < 17 then (0x19e0910478212bf15540251408604250018008003f81040760380107f839c1bc0d806b831812d1e030817808203e00f805801dfe0fa07c83b81bc0bebc02000f206502c01140712e03700f805e02a014803af012406e02f010007c03201400758010006102f01600a001dbc05d02c015c0ad052023011540060018408203e01e00e00612e033813c07c03001780a401db0838a0d4ff07e83e41d80dc056eb00e282b813806102e812005dc507f83e409dd00dda07103501a40537e8ba20ac0540097fc19e0be05802bc154091ba409e04e026003c0158e013407602000f8074029abc1c006a03301900c18d8ba20ae05401040638d01740b605702b010007a02080ec060020e283c01ca0ac05401040632e01f00c005e0230075e010007903981a0083c0c2e00fe07801b00d0041017e34097030417609a04b00f807403601800bc01d8008003f81d80dc05e02080f8060020d6207103501a408a029e506282f01600ad0555f010007d03881940b803cc505c02c01520a6042f0235784780c205401f00ec03e01d00b47009a03b0100074034019e283d81700b7059029812dc0c1e0070e2813400bc0c0e406a03301932418a0b805802b41520a6cb813a05d01cc07c03c00f80772e04e817407301f00f00553c09204101d80dc03e01d00cce817403e01e00ec04601a8e015408a03b010007c03b0007f83e81dc0de05bc780bc037017808003e0190074001fa0f4075832c179abc23c0e006a015009e03e010007c02c00ed6065d0e283970017e06102a81063805c020808003a0140067141e00e5038013009140060018408203e01d80e00613a05d00f807803b01900340178008003081540a004502080f8060020c0040013c08203e01e00e004001f009e0013c08203e01e00e006002000f804f0008203e01e00e006002f011808001dd58d5e0f003f81bc0c804fd6065d0e2858010006102f016009e020,0x15c9159a1575155314ef1499143513ec1395133e12cf1278121511b1114d112810df107910490ffd0fbe0f680f1c0ec50e790e2d0da00d490cff0cb50c4f0bb50b380aec0aa30a4c0a030983092c08d508b0088d084e07f80792073906d70680062905df057b053104a40472043603df0395033102cd025001d3015600d900800000) else (if page < 18 then (0x23807d030808003a01a00a5c00f207103701400820298e01840aa03c01000740354005f828410004101e00e38a0ff07582f81760b2056c001fe0fd072035019e0be8e018409a02d01000740337003e81e40e204f01680a63c05e01d80bc03e019005df00fa074038813408201ddb06082f81760b205501063005f02b80dc04001900a7f83f41f20e706c03275783800f205a02c80675783f80c205f02a013e000ff07e83d01b609dff06d82ec15409f01d5f00fa079036016c083abc1f8071036819805b18030812405201d00cfe83ac1600af0568293e81820bb05b82a80831c030816c07601d00cf4107803800e0060e7e0fe07c01f80f1fe0fd07c83ac15bcfc1f00f003c01c3a083e013c07800f55507802780e001eaaa0f004e01c00395541e00e003801835783800e6060eac7032aa04b80e206401f00ec06002f0070012760d0058024411c03c01c008003a01a00c805a3c05e01b808003e01a0075d0016809402400a0036b032e87140e2061028c001840bc05c028008003a01a0064e817403e01d80c805a01a005fe833415a0a9048f403601a00cf06482a4114084d6065d0e283000c2051e2830010007602080ec06e03000b7141ca09c00e0017fc1fa0f9066830417c041d6216007c02000c205e028008003b97c38a041e806282dc1600a90488228109dc0c505f02ec1600af05680eb2412208a044f402ec1700ad0548290123f80f9078030408203001057e01b806402e00a0025602700d406603200b00395541900980240062aa832013c04800f5d22aa83c013007000c6362aa83c015c07001755507002b80c002eaaa0e00560180059dc0cf06282ec16e0b005782b6b412208d0436282a412208a044c001fe0e406a033c17c0b7,0x13e2138b133412dd1286122f11d81181112a10d3107c10260fcf0f860f3a0eee0ea40e5b0e110dc50d7b0d320ce90c9f0c600c210be50ba60b670b280ae90aaa0a7809de094608ef08a3085707e70783074706e40698062705ea0594052104fc04990436040703b1035b030f02b9027a023b01ef01a30164012500c2009300570000) else (0x3b584001dc0e406f035017c07e03c58019e08003781840b004f0106af0b003f01e00d404001c00c2054027812408a020b80460100071027812408a03801800bc04001900a5800fa071030816009e02000ef1419a09f04880c7c01c00ae0560180082031e805802a414c088ec05802b415408cf006002b81580a8018e362e882b8158041018dd004e026010006102f016c0a003c010006bc01c00c805d01c00b203a00cdd008c027013003801000580118d816c0ae056010406c031a002000c204101f00f0060019e284a01f007103501a409803801780a4011cf838a06a03376a3a09abf2e87141c006a03301832e87141f007103501a40cc04ce2c6b032e87141c9fa0d0066832815a09d9701b809e03e01800bc052007cba1c507801c00d4066cba57e0e283c0158070016002800dabc2500fe07801f80d403801780a4011d58e066b032e87142e008003c81c40dc05001800bfa004780e405e02a00f806e02000f807401c004eac703358197438a17004001c40dc04f01800b6aa01780b803e01e007c03a0190070030009ac4aa811e042015009e03e01b808003e004b6040010407c03c01b80c806002600f8067ab1c0cd6065d0e285c010007102780c00537808c02000f2074024811404001900a6002000dc061027810406002f013007fab1c0c25c07103200ec06e030017803a6c11805b01d80b003e01b808003e0198003881b80a004d02080f807002d0106002000c205e027812408203e01e006700100071037013c09a04101c00b40418007f03c81b80bc04101e00dc0414008c030010005802080dc03e0198003fc1fa0f907703781ae0c5054ca023005102481140600290100067e81e80f207103701b0078030014eb032e87140bc03b01b807c03a019fa079038813408a04101f00a404130058027810406e01f00d00640293c09a03e01d807c03a01900b6002000d004101680a4040008d6214103e81e40c205502080e2f017007c03b00f807403200efa079026810405a02000e8052000ff07e83b81c80de06a02fa000ff07c83b81c80de06a02fa7813408203700f80740340198e00ec04001d00a003c0173c09803c81840b405900f71427406b01d80dc03e01d9601b009a03001680a403b1801b80a404001f00c8016f807d03a01c40c204d020de010007903b01d00c2019,0x1a7219ff199b18f4184f17eb17ae1758171c16e01697164b15be155b14f5149c143813ad137b1356130a12a41265121c11b8116c10f910790fd20f380e9e0e110d840cfa0c6d0bef0b720af20a7409f7097a08fd088d081c07ab073a06cb065805e90579051704b4044e03ec038a032602c20260020901b3015c010500ae00570000)))) else (if page < 22 then (if page < 20 then (0x3e41d40e9054f6839ff803801800ae05401c00c0031e046af06001e40c204f026810407c03c0107e83981c80bb05802b4149d58e0617c04001f40f40790388198083bb00278d42740ba01f008c03a01aff07583901ae0cf05f02ec16fc506b82f81700b7059029806dabc1c007d02e81580a801dbf45d109602b015004d01e00c00550007903b01d00c205e02c01340700208f00f807602000f807402c00ec0040010407803700f8064028008e7e0f8078032013c07002c8078033fe0fd07a03b01b80bc05dff83f41ec0e106f02f8177c08d5e55408f03140ac04f024811407c02000f803800d55025011801b80c005202000c805800f8d02820b605702a010806e02780f8070030cbc63605d02b813c04101fff83bc19e031cbc5d005d02b813c04f026810407601d00c801f1b02b815807102080c72e030015c0ac018fe83b01ca0ba05802b815b7004001c40dc04f0248104053d58e0617007202000e206e027812406002ddda0f80780380102041ba411804f027013003801b808804001e0050020009cfc1f80f80780204083820ad05481072f02e816c0ae01980bbb51bb41e00e00408107f81e00e005702040fc0410177141ca0bc05c02c015a0a9b805b82c015a0a90488236e80278138098040017008203e01e00ec06174013c09801b805f2f04d81740b604f02600ec03e01c00dc04dc08cba1c502d015b2e87142e00f007003380d00410178016000f907b039c1700b005782a79c17c0b805b82c812c036e506282f01600ad0465c02dc1600a9052024410fabc2e00f804001c40dc06d02680c0053da8dda0f003876a35783c00e11801c00dc04001f00c80500110007e83e81ca0c505e7283141780b80590252e804701820a1048817008201ae406782f816e0b00578212c006102f01700a00490100066000ff07e83c01c80cf06282f81780ac022eae0e284001fe0fd06782fb2e871419c04e002f141ce0c705f02e016e0b2b405602a00cc02400a0030013081780ae03e01c008003e01a00c80538a0cd05d82bc15a091020dc0100071032813c08a030,0x17be178f177717141687163115b11599154014dd1479142013ad133012cc125c11e91193113d108910090f7c0f230ef40e5a0e0e0dcf0d790d150c880c3c0b950b490b1a0ace0a820a1f09c8097208e508a6081907da075a06f606a0065706010581054f051d04b9046f042603c0036a0306027b022201e3018c012a00ae00570000) else (if page < 21 then (0x2fd17441580a802080c6e8830415c041018eb1030817c0a801fd625d02aadf010007d03c81c40c203c01680775884700c205901d8074033abc1f007103501a40cc0298f018407c01f00d005801d7e04001fc0e606101f007fab1c0caa812e05702100c804f01f00ec06002f00279030810407c03c018008003a0190047c83c01aa0c10540104061e00e006a8304150081020fc83541820a902080c343871419c0cc035019809dc009e030013c05e00f0027563819ac0cba1c50b802000f2071037013c06002ff007001fc0de06403000bfa01bb4aa812e037019007c03b01800bc01c004cba1c50428197b5197438a0ce03780bf1b17e417c0b8059029812c036cbc63507d02f01640aa04d00eb5884d816c05a02c811407c03801b80caaa013c03e00f00271427403e01e00ec06402a00d6ec2aa071423c05e01f008003e0190076b10b802000f207103701900a0030016df907f02b80e206f03272033c17c0b005782b4109f20e406f034019e0cd06402c015a098047022410c0848003f41f20df06a02f0171fe0e406a033c192091042013be41c80de068033c19a0b005682a411c08bff07e83e41c80d406782fbb584001fe0fd07d03e41dc0de056ff83e81ec0e406a033c17dfe0f907203841a80cf05f72033c1600af0568298117cfc1fc0fc0780204083fe0f907203781a80c105b80dbb81c80de06a033c192091042013b8a0cf06682f816e0b0057f2033c17c0bb05802bc1090007f83e41a80cf05d82bff41da0e6056f2033c17c0af0550298109e007203801680ac054009002800c004d5e07203501980c80220050018009dc0e405f02c015e0a90470213901bc0d0067832818c0af04270837c1a80cfea07202dc1520a7eae072ed47410397f837c1a80cfff077839019ffa0e106e835be41c20da06cf7839019e0afdf06a033c13fb40d606a7503981c9fe0f907a03a01b00b7,0x159a154e150f14d014ab143a13e11388133112da123311b71161110b10c2106910130f6c0f160e7c0e4a0dfe0d980d320cb20c730c0f0b8f0b0f0ac30a6d09bc096509020878082207af0759070306ad066105fe058e053704e1048a045b04050388031502b2024f022001e401cc01a701780149011a00eb00bc008d006b00490000) else (0x2fc030408202c0145e010007903401840aa038e046af070017c0a801f8003fc1dc0e406f02f81760b7d5e0fe02f815009e01fd5e11e070015009e03e01d808003e01d007554022805c014009b001840bc058028013404001dba0555003d5409701b80ce03e01800bc05a00e0027141f40be05e02ec16409ae7e0fc0780304102041dda0ff07e83901c00de06a02f81780b804081075715f838a13b02f013c08203e01e00e004001f00d46006e02000f8064028008f007203001640ac05402400ec03a01bdd8073e820fe07001f80c174023809e04e013407602000a7f839c1c80db06a033c17c0bb05bf80330190061028813f8a0d504f01840be04fe283801aa0ce02f80175807141980c8002e5d0e28330190065d6217e08f02000fe06e02c815009e04101f008003e00ecbc1c507f83d01b80cc064030413804101eeb10e283f01980c804e02000f206c030810407c03801b80c0041dc0eb06f03581a00cf0640238117c08d860e002f813c03f6c04f01f00ec070037013008003e01d00b4001fe0fd077037817c0bbe283f81e00cc06401f80e1c507803801980c803801838a0fc07c83c019e0c1020c600aa04501c0080032016e046af0b002000c205c028011404001fba009e04e016c037740138098040017008203e01800800198a0bc05d02c015c0ad042f1410204edda1c507f83f01f00ec074033c1980c80408107f01f00f00720380102064020f6b07e03e0102041dda0fe07803801020418003f41f20e106c82ee000fd07c83a01c80d406783301900c506082dc09d0007f03f41f20e406a033c1980c9062830409d0007c83d01ae0c705c73f07c03c0102061020f3f07f03e01e0081020e603201380710308144039c5066032017409e03f810407f97017409e02080ff901a80d10678314122084c705b02a014fac41fc08003c81c40d006403081500a004d0180082e804701820a1048813407602000ef1409c031c105701c40820318003f41ca0e006a033018a0bc04e63605702b0150041018e3605702a00e2041018df8060810406202f,0x17961757170016b4165016041577153814d414af142f13d8138c12f2124b11f411781160112110bb104b10020fb80f6e0f2f0ef00e3c0daf0ce10c710c250b9b0b440aed0a960a3f09e80968092908a9085308300796073306f406a8065e05b9052104d7048b043f03e90385034602f002c1021a01a70184014800d7008b003f0000))) else (if page < 24 then (if page < 23 then (0xa082000e206e028012408a0380180080032014aa814101f00ec07003001780b404001d00c805230038010006402800f003f1426c04101d80dc05e019003c001840bc050024810407c03c01800800330007f83901bc0d406782f8177abc2c00fe07c03c010007003081500a004d02280832e87142820fe07802000e206e030814009804101f00c0052020b804a023008003881b809204502080c005202000ceb10bf05c02c00fe078038010005002280f80600290105d22aa833813004e00c4a00ca04501c00c0052008cba1c5067019409d1c030814409a04501e008003a014bf40a804c0104073cfc1de0cf05781f80e1c506782f81600af053023810807e0384d816c03e01c00dc06402900c801fb583fc1e00e506a031418209c03c0104061ca0c505c02c01520a6d5c1c506603238a0d5042e5e05d02d813c04101ff141be0d606a02f81780bb0594001fe0ee07203781a80be05df6b0e283f41dc0e006a030417c0bb04f01fb0417c0bb05902a813c09c0450107579740afc55503501980c91c08d00f007402000f007402800c00576b07383040f806102c80678a0c003e81840bc04d02080f8070020ff07203781a80d0067833418c0bb05b82381080368003f41e80e606e0314179a00cf05f02bc15a0a8048822c09f978c6c0ae04581c408203a018c700b803c0100074027ac0cba1c503901a80cc05a02b6b103e81840ba056022c600ae04701c0080032014eac70307201c40da06901680a78a0ea05b82bc14e08ad5e12e07001b80da06403000f806002f014803b8a0e006603200c00558003fc1f20e506282e016fac038a0e502adf806802c013e09c04c024411c08002080f807803001000580118d825c0ae054027813006e01f00dc0600170075fa056027008203de283fc1fa0c105f02ec13c09c0274001fe0ee06f035017c0bb05bf141fe0fd070030417c0bb04f0272000fe07c83c019e0c9060813808374019c0c105b026009c04101f009803f9c03dba00b604c017807c03801b80c805e029010007c01dda8e7e0f003876b0e283501820be05d82700fc07c01d6b132f03501820ad054027010007c03c00f807a03a0180080038019e284001fa0e5070035017809cd626362fc83f41c00c506082f01760a104001fc0f207402f011408203e01d00e006001f00c80531b17e41820bb04001fc0f207403081780b803801000640297e8ba20c102080b00518d8bf20c105d829812c036a0020008203e01e00c0040019,0x1c2c1b941afa1aa31a3f19b5195118aa17dc17371683163715e015a1153014f114a5142713b6132912e012ae128b123f11db117710ea107a10210fa30f4a0ecc0e280dd10d610cfb0cb10c4b0bff0ba80b420af80a5e0a1409bd098b08bd082307e40773070f069e062d05ad059804f104bf043f0364030001ca010900bd00640000) else (0xe8055409703800dc06403000f806002f0168038009c08d5e0f006002000fe064030814009e04101f00c0041abc1e00c004001fc0da06403081780a004f02080f8060020c6c5f909703501820be05d82dc0dc03e01b00c005e00eaa814103701b008a03e01e00c005e02d014803bfc1c80d4068033c19208e0274001fa0f907803801b00c105c02b4138041dda0fd07c83c01c80e006f036c19e0ad04081077683f01e00e00408106000fd07d03d01cc0adcba1c506603200d4066e283fc1fa0f906002ec16c0ae0408184082037f907303901a80cc06282e016c0b005702a4149dac38a0ff07e83e41e00ee072030016c0ae04e82040c204101bf141fe0fd07c83c01dc0e506002c015c08103081079f87141de0cf05702040f8078038010406397438a0f0040818408203b00f8077811ac0d0e1c508003fc1fa0f907203500c205d02a00775784781c0054027810407601f00e803aaa87141e00d50385550e283f81e00e403f01c2000ff07703901bc0d405b82beaa07141f80f007002040f8070037817808355038a0fc078027410207c03801b80bc0418103f8106e013c08203700f8074034019e284001fa0f9073835c1760b78003e41b00d7064831c18b0007e83e41b00d705bc001f20e706b83278a0f0068833c1220700306340e2835c17c0b805902b8150027c6c554057027809e00f0026da35783e41c20d906a015009e04101f007c03a019007702357853823806e02f01640a804f024811408201d00c803ae915541f009c03c0072e815541f80f003e01c3579740aaa0e00305d00a003001740ae04f02000c204101e00e35885c0100071032013c09a030016cb023804d022810406002d015008003a014d6065d2e907141800be05d82dc1620af05582a013808e044010407002d0126ed2fd03c01c80d406783241800be05d82dc1620af055023810804d02080e806c02dbf45d109402b01500380180098011ac038a0c9060827010007f03881840bc04d0208080039c507803540e004c02471409c049fe07203801a80c1057027810007e030017808203c01c00c00090007f83901a80cf06082ef8a0f9078033c19a04ec6c0b6057027808203f8003e41e00df06a03041700410180083b587141c80d4068033c19a0b8054823810807802700c3b51abcba455504c0063581974aaa1c50a0813807602f01680420008a04101d80e005e02d010001758997438a11806a01840b405402600e004001f00c8053811abcaa814102f015009203e010007c03200e00246009203801000640278d8bf21c509703501820be05d82c80dc03e01b00c005e00ee2827c09dc509703f81e004c02400f806002f011eb12e9155413801ccbc5f909d02e815c03e01e00dc05a01a,0x1f041e5d1da91ce81c341b9a1b371aac1a1219c6197c1930189818011733168e1601158e14da145a141b13c2135e12d11244122211c0115c110510bb107e10270fb40f5b0ea70de60d9a0d4e0d0f0c820c0f0b840a8f0980090d0859080f07ec072106ca0680063405b6050204b6043603c60312026b02210160013d00bf00800000)) else (if page < 25 then (0x65d0e283c00de04f017dd00e283c01c20a104c02440820308c0300100049022810405a02900c8052e807141a00cf05782b015209e04e024408203fe2834019e0af056827812207e027810407e03a01b67831417c0b705802bc152084d621c50780300102041014eb032e871425811c078030017c0bb05b82c415e08e024010407403601800b403a014e7e0f0070833c17c0b705782040fc07d020eb12e804780ac05402780f804001f00e80132e974038a01f00e806c03201700965c06783141600af05680e806d3605b00f8070037011805b2e033c18a0b005782a410803a01b71419e0be05d82c015e0ac054827013408d0440210075c509d04782380e106782bc15a0a9048813c08203e00f807403401900965c067831415e0ad054824407597438a0f0070834019e0be05d82dc15208103f010758197438a0f0070834019e0be05d82dc102041c505d82dc1600ad054824758197438a14101e00e004001d00d006402dac0cba1c50a0834019e0be05d82c815209a04401f808203a01800b403a01900b55408f046009e03e01c00a404001f00e806402d0007f83901a80cf05d82df2e974038a05a00f806402e0120050012080875885040e204501d80e006002d01480900119e0c505c02dc15e0ad054821b8a0d504f013009001ebc04a0100079038819009804802280e00600290120060021c80cf06582e81600af05602a411c084eac70331a155025c0b605701b80c803e0180038009c507803800e006a03301832e07142740ba05b01e807c03c00d6af09403c01c006a0330180070030014809b9f83e81f00f40780370178081020eed07803801b80cc064031412a081020e5c0e284d81740b603b010402d8d81740ae056026008203e01e00ec07203000d00335785c01e00e004001b80d40660300114061abc1e00e006001fc0e407103681900a8050027810407c03001057e01b807c02e00a0027602ec1600ad048821a000fd07083341600ad048dd00a0033c18a0c0056827812208002080f8078038ed66af2aa071423c0f9030815009c04101b808803e01900900240091802280dc04001f00c80179c1b00d00678324152088aa81c508f046016c05402780e005202000f8074036019ba011804f027013005801bd55066027809801ee506282dc1600af054eb106002000c2050027810407c03800e8066aa833019004c0245550660260098018e283fc1dc0bb05802bc15b97438a0cc0640017fc1f20ee06783141600af05682a412208e0425d2060828409e02f011004801e0049c02200f004802000f0050018009740aaa0ed07002b40f80600267f03e01e00e004081f8083d041f00e003c0183811974aa81c50a701b80a004f00f806c02e00e,0x1edb1e8f1e1c1d9e1d041c5f1bfc1ba31a941a07197a190718a1184a17d71725163f15d915321498144213b512b3121911c21142112e10a1103e0ff40f350eb80e110dba0d470cba0c470bc70b610aba0a2d095f091308ca087307cc06f1069a06440590053704f804af042203e303a4034d030e027702040195012f00d9009a0000) else (0xcba6362fc955038a17009604a023c11807803901800af034811407c03c01c00c005a029012008003e0190057141e00e1050826012204101f00c003b97438a170078039418004101800a7ac1960bb05802bc15a09a01d4b0078030016809003600bbf45d10e284b02500ac05400f0070030011e5d0e285c01e00c005d82dc1600af0470210082030014e5d2aa071423c08a02780f804001f00e802800974438a0f007083401800af0548278138098048810407c030d5e55408f04601fc04f02280ec07002000f8064014004cba5550e283001760b0057827010804101f00e006e03000e0058025800b602080f80760370180074032007bf25a80e284e823c0c005d02c015e0a904c023810805f02a010407c03c00f806800997438a14106002ec15e0a904c024410804101f00dc03e01d00dc6008a03801b80a004402000f80740320160090040014006cba1c509b02d80b403e01c00dc04601fcf06282ec16e0b005782a4109c5078038415c0a104c024408203e01855408c00e005202000f806402800a00265d0e284781780bb05b82a8134098037016809e04101f00f0074038018007c01c00a0037f03d01b809e04101f00f007003000fe5d0e285040780380100074034019009e0010407c0300138074032007cba5540e284b80dc03e01b80c005e02d00765d2bf07142820ba026010407c03b01b80bc05802200e806803201097034018a0bb05682a412208c03700f806002fa081b809e04501f00e806e030017808003e01c00d80672e87141fc0f007082b41520910408106820ba037013c08a03e01e00ec06002f010007c03a01a,0x128c112f10b1103e0fdb0f840ef70e430da90ce80c340b590adc09cd08ff084007c0075d06df065f054304c7044703e40357027c01e4013200b20000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1629 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11158 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000040000000000000020000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000100000000000000001100410000000001001000000001000080000000000000000200000000205101221182000400
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11159 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11159 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11159 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11159 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11159 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11159 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11159 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11159 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11159 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11159 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11159 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11159 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11159 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11159 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11159 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11159 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11159 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11159 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11159 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11159 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11159 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11159 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11159 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11159 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11159 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 29, refAt (1600+i.val)<11159 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1629) : refAt i<11159 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11159, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1629) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11159, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1629
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398171800e605c2003981db800e601c20039862c800e609be003980bc800e6026200398298800e60d7600398366800e60ce6003983ef800e6130200398310800e612f200398258800e6092a00398623800e604b20039843e800e6007201b781cc806de196201b78248806de054a09a28098c1294026304a70098c14140263068b0098c0b84026308170098c1de40263011f0098c267c0263070b0098c314402630a350098c0a2c026304b70098c12bc0263072b0098c107c0263093b034f4047e05c2011f83108047e12f2069a8070c0edc01c3029f0070c074c01c303e50070c0f7401c30c4d0070c070401c304b50070c126401c3049d0070c128401c30c5d0070c11d401c301910070c05f401c300cb0070c030c01c300c50070c12cc01c30c7f0070c073401c302c90070c228c01c304a30070c127c01c3049b0070c0b8401c301bb0070c06fc01c301b70070c07e401c304df0070c05e401c301df0070c14c401c306bb0070c1b3401c306730070c1f7c01c309810070c188401c309790070c12c401c304950070c311c01c302590070c21f401c300390070c0ea401c303b10070c00bc01c305cb0070c15a401c303f10070c058c01c303e90070c04c40a1d00398298800e60ce600398164800e60a42003983c1800e607de003981f4800e601c20039808f800e6168e003982ff800e6007201f381f5807ce080201f38324807ce0b7601f38139807ce0c7201f384ee812ba03bf043700efc10ac03bf049d00efc128403bf08a300efc128c03bf081700efc315403bf029d00efc295403bf01d900efc285c03bf087b00efc07cc03bf024502bb405e605c601798170805e60c56017982a8805e60f320179852c805e6045e01798298805e60d7a01798366805e61762017984e380cd2023b0c7d008ec1264023b049d008ec1284023b01c1008ec0734023b01d3008ec0744023b02c9008ec228c023b04a3008ec127c023b049b008ec0b8c023b02e1008ec3134023b0c97008ec0abc023b0ca9008ec2d8c023b04dd008ec32dc023b0701008ec1c0c023b0179008ec0e54023b079d008ec0e84023b039b008ec0354023b039f008ec036c023b06cd008ec31cc023b0477008ec030c023b00c9008ec308c023b0595008ec1664023b0759008ec16c4023b001f008ec1044023b015b008ec17dc023b011d02dd405e603be01798451805e609460179824f805e609ba0179825a805e603620179824c805e6093a01798259805e605c601798626805e6056a017980fa805e60eca017980bc80c5609c60315824780c56018e0315818a8178e076a04728247c1284091f04b50247c228c091f02e30247c3134091f04770247c02fc091f0c730247c0f84091f08170247c136c091f0a09044340c5609420315825a80c5609660315845180c56189a0315806380c5602fa0315823980c56196a0315865680c56003e0315852280c5609b60315810d80c5607c20315818a8123e001a048f82d48123e0cd6048f80a28123e135a048f8258819ca02f304a100bcc12d402f304b300bcc228c02f30c4d00bcc152402f3061b00bcc031c02f3008f00bcc05e4091f00bf0247c123c0bc70cb502f1c0f840bc702a702f1c28240bc70489026d40ad6114602b5825180ad6093e02b5826e80ad6093202b5824e80ad6094202b5825a80ad6096602b5824d80ad6189a02b5859080ad6017e02b5840380ad6018e02b5806480ad6019602b580be80ad608e602b5830d80ad6195e02b5865a80ad6003e02b5827180ad60fc202b5850480ad609a602b5843e80ad6149e02b582d480ad601f202b5807a80ad6028a02b580a080ad6135a02b5833980ad6106202b5825880ad60e8a02b5810d80ad6096e02b5813581b7a03bf08a300efc128c03bf049f00efc137403bf04b500efc06c403bf049900efc127403bf04a100efc12cc03bf02e300efc0b8403bf0c4d00efc0a7c03bf03b700efc32e403bf01f500efc1d9403bf01df015ac0ad40bc7079d02f1c22a40bc7039b02f1c03740bc7039f02f1c036c0bc7053102f1c1af40bc706cd02f1c31cc0bc70a4502f1c19cc0bc7051102f1c11dc0bc700c302f1c031c0bc7019502f1c2b8c0bc7059502f1c16640bc704e302f1c00f40bc7021b02f1c2b34096101df814f8077e093a01df82508077e096a01df82598077e114601df82518077e05c601df86268077e052601df80198077e001a01df843d8077e09b601df80f28077e087a01df841e8077e141201df84438077e091201df82718077e152201df80ef8178e140605e386598178e143605e381638178e143205e383938178e0ef205e380638178e18e60476815ac1274056b08a3015ac128c056b09d9015ac138c056b0315015ac0ad40bc703e102f1c136c0bc7021102f1c10ac0bc701e5010640c5609420315825280c56094e0315825a80c5609660315845180c5609460315824f80c5609360315817080c56189a0315805f80c5601860315806380c5602fa0315865a80c56195a0315850480c56148a0315826d80c560436031580f180c56194e031582b580c5617060315846280c5610fa031583fb80c5603d2031583d380c560eaa031583d280c560e8a0315826980c56179e0315850180c561772031583f080c560bc60315834e80c5213b304a104ecc129413b304a704ecc12d413b304b304ecc228c13b304a304ecc127c13b3049b04ecc313413b3054904ecc007413b309d90608c11dc182300bf0608c31cc182303d10608c0f84182307890608c205c182304db0608c282418230c110652c329419770af7065dc1afc19770a4f03eb42766018609d9806482766019e09d98633827660fc209d982698276610fa09d984ec81482197303b7065cc228c197304a3065cc127c197304dd065cc12641973049d065cc12841973049b065cc0b8419730c4d065cc137c19730859065cc2c84197300bf065cc030c197300c7065cc0324197300cb065cc05f419730caf065cc32c419730cb5065cc1f84197304d3065cc21f4197306bf065cc32e40b61) (ReplayFast.packedGroup 3 0x2e3001cc06dc007304df001cc0734007300c5001cc030c00730187001cc04c4007306cd001cc1884007306b9001cc00e401c306350070c03840e1901b780fc8316201c302e10070c0fc401c302c50070c04c401c300070070c14c401c306bb0070c1b3401c306730070c260401c309790070c12c401c303e90070c096401c304e50070c1e0c01c302c10070c161401c3028b0070c0a3401c304af0070c12dc01c3012703c0400e603a6003981f2800e607ba00398626800e603820039825a800e609320039824e800e609420039862e800e608ea003980c8800e6030e003980be800e6019600398061800e6018a0039821b800e609660039863f800e6039a00398451800e609460039824f800e60936))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398098800e60d72003983ed800e6007200e181cb803860c0e00e181ce80386073600e1806d80386102600e185a3803860c0200e182ca8038607fa00e181fb813ba007301d3001cc0f94007303dd001cc3134007301c1001cc12d400730499001cc1274007304a1001cc317400730475001cc05f4007304b3001cc228c007304a3001cc127c0073) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3980e0800e6039a00398451800e609460039824f800e605c600398170800e6189a0039862e800e608ea00398062800e60186003980be800e6030e003980db800e609be) (ReplayFast.packedGroup 0 0x3981ee800e607ca0039824c800e6093a00398250800e603a60039825a800e60966))))))
def a0 : List (Nat × Nat) := [(28,0x2e887141e00e105f02ec16e0a905082440fc04101d00d806002f00f0074032014), (142,0x1c50780384142098048810407c030), (143,0x1ac0cba1c50b8046010007102780e006002f0168080032014), (152,0xd6065d0e285e02e011c08c03c01c20cf05f02ec16e09e04001f809e03801800bc05a02000f0074032014), (188,0x32e87142e00f004f021410006e02780c005a01e), (219,0x18a0bb05b82b4152091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df80618077e019201df80658077e0c5201df86578077e026201df83ef8077e092a01df843e8077e076e0c8e80e1c06c4038701f500e1c1d94148901bb8626806ee102e01bb865a806ee18e601bb80be802ea01c308a30070c128c01c3049f0070c137401c303dd0070c12d401c301b10070c0f9401c304990070c127401c304a10070c126c01c302e30070c0b8401c30c4d0070c150c01c3015f0070c037c01c300bb0070c137c01c308590070c031401c300c30070c032401c300cb0070c05f401c30c7b0070c32bc01c30cb50070c1f7c01c304950070c03840377053100ddc1ae4037706bd00ddc1b340377087d00ddc001c037706bf00ddc04c40377091b00ddc2cc40db500078003806ee196205928098c1374026305210098c1afc026305950098c0e94175100e182a1803860a9200e1825a803860f3200e186388264a013f08a3004fc128c013f049f004fc0734013f01c1004fc074c013f04b5004fc1264013f00ab004fc1374013f02b7004fc1274013f04a1004fc0b8c013f04e3004fc2d4c013f009f0070c037c01c304df0070c216401c301310070c205c01c307990070c0384037701bf0514404c607ba013181f2804c6114601318251804c6093e0131824d804c605c201318626804c60a620131835c804c60d760131835e804c60d9a01318639804c60fbe0131805d804c6092a01318064804c601960131843e804c60e6a01318362804c60a820131836d804c60ede013180038148201c303dd0070c0abc01c303e50070c126401c3049d0070c128401c304a50070c129c01c305050070c1a2c01c304b50070c228c01c304a30070c127c01c302e30070c313401c308170070c1de401c307990070c286401c300030070c02ec01c302df0070c2dd401c30a310070c2a6c01c304410070c118401c30aa50070c18dc01c3062f0070c281401c307af0070c2f2401c305c50070c286c01c3081b05014000e09320003824e8000e0942000383ce8000e10b20003826e8000e05c2000380628000e0186000380648000e01960003839a8000e01c20003834d8000e0006013182ed816c201c308590070c137c01c304dd0070c187c01c309e90070c241c01c303b70070c32c401c3041503414037e03ea00df80f28037e087a00df844f8037e107a0a088055c06c4015702b70055c1274015704a10055c228c015704a30055c0b8c015701f70055c1d9401570c750055c138c01570b530055c02ac01bf0a29006fc205c01bf0531006fc19cc01bf04b1006fc1f1401bf0857006fc075401bf01f1043d402be03a600af825a802be007200af80d8802be07ca00af808e802be056e00af863e802be093200af824e802be094200af8252802be094e00af8282802be096600af80e0802be039a00af80e8802be114600af8251802be093e00af824d802be05c600af8626802be016200af8051802be015200af826d802be18ee00af8271802be09be00af8050802be09ba00af842c802be02be00af85b1802be017600af8064802be02fa00af865a802be141200af8053802be095200af83bc802be0f3200af8656802be037e00af85d6802be144600af8153802be0c3a00af834d802be175604ba8053c14c4014f06cd0053c19cc014f04b10053c0964014f0af90053c0a2c014f028d0053c12bc014f08f1025b4028603ee00a1829383262007303e5001cc0474007302b7001cc31f400730499001cc1274007304a1001cc074c007304b5001cc12cc007301c1001cc0734007301d1001cc228c007304a3001cc127c0073049b001cc0b8400730c4d001cc138400730b9b001cc2754007300a7001cc02b4007300af001cc028400730709001cc2154007303dd001cc00e401bf04dd006fc057c01bf0475006fc031401bf00c3006fc05f401bf0187006fc32d401bf00df0070c137c01c301310070c31ec01c305310070c1b3401c306730070c188401c304b10070c311c01c30c510070c28d401c3028b0070c12dc01c308f102574037e07ca00df81ee8037e189a00df80af8037e08ea00df80be8037e196a00df80c88037e019200df80618037e018a00df82158037e096a00df82598037e05c200df814c8037e087a00df806f80386041a00e181058038603da00e1816c80386140600e181668038601c201bb8298806ee0d7a01bb8366806ee0ce601bb84c0806ee12f201bb8258806ee0a7a01bb8623806ee146a01bb813c806ee096e01bb84fa812ba01c3042b0070c10f401c3020d0070c07ac01c303e50070c0f7401c30c4d0070c057c01c304750070c05f401c30cb50070c032401c300c30070c12cc01c30c7f0070c12d401c307990070c06ec01c3087f0070c21ec01c302bb0070c0384038701a303d74037e055a00df81ee8037e085600df863f8037e07ca00df81708037e189a00df814f8037e0c6a00df83868037e091a00df830f8037e07e200df80dd8037e0a6200df83668037e0ce600df84c08037e12f200df82588037e188e00df81f48037e11ee00df806f8070e140601c3827c8070e15b201c38149817b2037704a500ddc129c0377050500ddc1a2c037702e100ddc31340377077900ddc13140377069b00ddc11b403770b6f00ddc1e7c0377070b00ddc28d413c100e1821e8038607ca00e181ee80386189a00e180af8038608ea00e1821580386041a00e181058038603d600e180f68038202bf04b500afc31cc18b500e1816c8038607ba00e182598038618fe00e181f280386096a00e1817080386189a00e180618038602fa00e1865a80386140600e181668038601c2015f82988057e0d7a015f83668057e18e6015f83398057e1302015f84bc8057e0962015f83638057e0a7a015f86238057e04f2015f851a8057e095e015f825b8057e02be09248070c0f7401c304b50070c313401c304a90070c1de401c307990070c286401c3087b0070c078401c302370070c159401c3029d0070c070c01c307170070c175c01c30a050070c0b0401c304bb0070c0a0c01c3027d0070c114c01c305850070c17140b05) (ReplayFast.packedGroup 3 0x55802a801ae0d9a006b8639801ae0176006b8625801ae073601de802ac313400ab08a3002ac128c00ab049f002ac137c00ab0859002ac01b400ab0499002ac127400ab04a1002ac0f9400ab03dd002ac137400ab01bb002ac129400ab04a7002ac141400ab068b002ac27f400ab04b5002ac1e2400ab079d002ac1de400ab01df002ac02ec00ab02df002ac31bc00ab0881002ac124c00ab0a9b002ac12c400ab070b002ac1fd400ab0673002ac256c00ab04ab002ac1afc00ab01e1002ac015400d7006b00f5c16c403d706e1042d401b60da2006d803681b3a03c3052100f0c1afc03c3078300f0c165403c302c100f0c0fdc03c30bc7026b4077e09be01df824c8077e093a01df82508077e0936))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39863e800e609320039824e800e60942003980e9800e6096a003980e0800e6039a003980e8800e6114600398251800e6093e0039824d800e605c600398170800e6189a003981f2800e6007200558057801560e120055842a8015607ba005580558015609ba0055804f8015601c20055826d80156014a005580dd8015603860055826f8015610b2) (ReplayFast.packedGroup 0 0x39808e800e6056e))))
def a1 : List (Nat × Nat) := [(1,0x6b02fd174438a14105602a007803a01c00dc06002e0100074032014), (3,0x25811c01e00c005a024010007402800b), (28,0x1c50780384142098048810406001d), (54,0x1d80c005a024010007403200b), (80,0x33c18a0bb05b82bc152091), (83,0xd6217007803b81c80e106782f81760b703f013c05a029), (85,0xbf21c5068033c15e0a904f024408203f), (111,0x67831417c0bb05782b412203a), (152,0xbf45d12aa04a02300ac05400e006002000c8050014004), (175,0x32e87141e00e1068030017c0bb05b8204082029), (221,0xcba1c5078039418004101e00e0060029), (225,0x72034019e0c505f02bc15a091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5010035c01ac03c30045040e4021e05c6008781f28021e0fde008781ee8021e096a0087814c8021e0966008783f48021e0552008781588021e18b2008782148021e0c16008783268021e00fe008784188021e0c9e008784d88021e00aa008786138021e05be008784e98021e04b200878043807860a7601e182b380786158201e1814180786169e01e185028078608f601e1822781212017707ef005dc0ee4017703dd005dc0734017707e9005dc00e4017701d3005dc12cc017701c1005dc0744017708a3005dc128c01770c4d005dc02ec03c3057f00f0c162403c301df00f0c273c03c3079500f0c273403c3065700f0c20c403c306cd00f0c136c03c304a500f0c01ec03c3078900f0c1e7403c304a700f0c223403c307c100f0c2efc03c306eb00f0c011c03c3004500f0c1b4403c30adb00f0c148403c3069b00f0c006c0bad01df821b8077e096a01df84e98077e07ba01df83f48077e07ca01df81588077e096601df84518077e05c601df81708077e189a01df82148077e134601df80d28077e101201df86138077e018a01df80638077e01a201df80708077e014a01df83268077e09b601df80148077e104201df84f88077e091a01df82398077e0fc601df800f8077e003601df824a8077e18da01df843e8077e0f3204908070c1fa401c303e50070c313401c304a10070c193401c3007f0070c005401c101a5821b8069605c601a5816f80696023a01a5823d8069608f201a583d18069608aa01a5822b80696165201a582828069613960aac808ec0b8c023b053b008ec0964023b081f008ec10dc023b0429008ec268c023b09b5008ec0474034b087f00d2c21ec034b066300d2c14ac034b072100d2c0904034b0a0300d2c13ec0499011d821480476086e011d8171804760aa2011d80d2804761562011d841c804760fba011d821980476142e011d83fd8047604fe0a0a8070c1fa401c306510070c00a401c303b90070c0b8401c300c50070c031c01c300d10070c208401c30adb0070c123401c309e50070c19ac01c306ed0070c1eec01c308230070c20a401c307330070c006c01c304f30070c18ac01c30293043d402ee0fde00bb81ee802ee039a00bb83f4802ee07ca00bb801c802ee056200bb80e9802ee096a00bb8259802ee038200bb80e8802ee114600bb8251802ee189a00bb8056802ee139e00bb84e6802ee0cae00bb8418802ee0d9a00bb8252802ee00f600bb83c4802ee0f3a00bb83bc802ee0f3200bb8253802ee111a00bb837e802ee06de00bb8173802ee0f8200bb850c802ee10fe00bb85df802ee015e00bb84b1802ee042a00bb81ba802ee179e00bb847c802ee018e00bb82d5802ee18d605a88057c1fbc015f03b90057c0f74015f01cd0057c1fa4015f03e50057c0704015f0c4d0057c26c4015f09470057c1f5c015f07770057c031c015f02910057c0b04015f08f90057c15b4015f02df0057c0a54015f05850057c0b14128500ad8154802b60fde00ad81ee802b60fd200ad81f2802b6056200ad825a802b6096600ad8451802b6094600ad8171802b6053200ad8626802b6085200ad862c802b60c1600ad82c5802b6110600ad8107802b6010e00ad8250802b6094a00ad8253802b60a0a00ad8054802b60a3a00ad8418802b60d9a00ad833b802b60cea00ad83c4802b60f3a00ad83cc802b6142a00ad83e0802b610fe00ad843d802b6098600ad82b6802b6051e00ad8346802b6052a00ad83f1802b6092a00ad843e802b6177e00ad8290802b6004e00ad831a802b6008e05a88054c1fbc015307e90054c228c015304a30054c031c015300a50054c19740153061b0054c0edc013d00a5825280296094e00a583f480296189a00a5803f80296002a00a58418802960d9a00a58376802960f1200a584d6802960f8200a5855a816a2013f00cf004fc031c013f00c3004fc1fbc013f03dd004fc1fa4013f02e1004fc3134013f09b1004fc308c013f061b004fc319c013f0027004fc3274013f0aef06554021e096a0087812c8021e13a6008781588021e0852008783058021e087a008781718021e18b2008781548021e0fde008783f48021e07ca008782598021e0532008786268021e0c9a008783278021e00fe0087800a8021e1362008784188021e00aa0087827b8021e05be008782b98021e010e009f83d18027e136e009f84cc8027e133a009f821d82aa2010f02d50043c26c4010f02e30043c10a4010f060b0043c220c010f043d0043c3164010f05430043c0aa4010f07ef0043c0f74010f07e90043c01ac010f00450043c022c010f061b0043c021c013f07a9004fc0a7c013f02b3004fc0a9c013f0209004fc25c4013f01ed004fc116c1405006b84d8801ae0fde006b81dc801ae07ba006b83f4801ae07ca006b8170801ae0532006b8626801ae183a006b855c801ae0582006b82c2801ae058a006b83a1801ae076e006b855a801ae004e006b80358027e10fe009f843d8027e0ada009f81478027e052a009f864e8027e1026009f80468319a00d7043d0035c0b8c00d704210035c18ac00d706610035c164400d70c2b0035c18ec00d701ed0035c28340ab90055800a8015607ba0055817080156189a0055806180156018e005580678015615720055830d80156103a005583dd8015618ce00558013801560f820055864e801560cc200558147821ea007301d3001cc12d4007304b3001cc0704007301cd001cc0744007308a3001cc128c0073049f001cc126c00730c4d001cc31f400730499001cc1274007304a1001cc1294007304a7001cc14140073011d001cc0adc00730039002ac1c0400ab0703002ac0f7400ab00b1002ac028c00ab00ad002ac02a400ab04db002ac138400ab04e3002ac06c400ab00ab002ac31dc00ab04dd002ac137c00ab0b21002ac216400ab01bb002ac057c00ab0a09002ac02ec00ab00c9002ac05f400ab00a7002ac12a400ab0779002ac1e6400ab0993002ac06fc00ab0bad002ac149400ab02a7002ac187400ab04bb002ac2eac0d35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa98635816aa010f02df0043c2f3c010f0b7501ba401ae0552006b83f7801ae07ba006b81f2801ae0562006b825a801ae0966006b8171801ae0532006b8626801ae0852006b862c801ae0c16006b80358021e0942008780548021e184e0087828e8021e05be008786418021e0d9a008784e98021e04b20087829d8021e102e0b4e8035c0b8c00d702b10035c10a400d7060b0035c220c00d70c590035c0aa400d707ef0035c0f7400d707e90035c0f9400d704b50035c12cc00d702990035c313400d7064d0035c193c00d7007f0035c005400d709b10035c20c400d700550035c309c00d702df0035c2f3c00d700870035c12c400d7099d0035c267c00d707a30035c1edc00d708630035c286400d7) (ReplayFast.packedGroup 2 0x1ae0fde006b81ee801ae0fd2006b81f2801ae096a006b8259801ae1146006b8251801ae189a006b8035802a6139e00a984e6802a60cae00a98418802a60d9a00a98252802a600f600a983c4802a60f3a00a9840b802a60ef200a98253802a605ce00a98446802a60f8200a9850c802a6177e00a98043802a6017a00a98063802a60b52))))
def a2 : List (Nat × Nat) := [(28,0xe283c01c20a104c0244082030), (42,0x38107142820b6045013c08203e01b80bc05001f00e806402c010), (53,0x17e0ba01c507803841a00c005f02ec15c0a904f027013009102080f806201d), (67,0x7803901bc0d406782f81760ae04081c008202e), (79,0x32e974038a14105b027813008a027810407c0370140074024010), (82,0x65d2e8071423c0f004f027009e04101f00c405e019), (86,0x174038a0f007083401800bf05d82b815a0a904f027013009102080f806201d), (87,0x3a01740aa80e106f02fc1600a104c024411c07202f015008203e01b807401c004), (93,0xbf05d00e283c01c20bf05702a4142098048810407c01d), (112,0x32e174038a14107802e815c09e04e021809e04101f00c403a019), (142,0xe284001fe0f007703901c20d006782e816e0b005702b4152091), (210,0xe283fc1e00ee070834019e0ba05b82c015c0ad0548244102041), (239,0x2e807141fe0f007083401800ba05b82b815a0a904f027012204101f00c403a019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad8214802b6184200ad82c2802b613ee00ad8228815ba015306770054c3134015300150054c1f040153001d0054c243c015300270054c207401530045064e4021e0772008782528021e094e008784ce8021e1062008781f28021e189a008780628021e01860087831a8021e1026008781628021e07fa008780968021e135a008782578021e0046008783948021e02260087831f8021e00aa033c8035c0f9400d700390035c0ac400d701d30035c12d400d704b30035c070400d701cd0035c074400d708a30035c128c00d70c4d0035c1fa400d707ef0035c0f7400d703b90035c01ac010f07bd0043c2a0c010f096d0043c1284010f08310043c1b34010f04a50043c12ac010f07890043c1e74010f07790043c129c010f07c10043c2864010f05050043c2674010f06770043c19d4010f0a150043c130c010f068d0043c1f8c010f04950043c21f4010f0bbf0043c021c015304db0054c1f54015306eb0054c0b14015300470054c031c01530adb0054c02f4015304c50054c0b7c01530c290054c161401530bbd05544021e03a60087825a8021e0072008780358021e0f7a008782508021e1146008782518021e1506008783668021e0ef20087850c8021e102e008784b68021e0fde008781ee8021e07ca008782598021e039a008780e88021e189a008780548021e010e00ad81a4802b6014a00ad8063802b608ea00ad816f802b6179e00ad85ba80d52010f04b30043c228c010f04a30043c1b34010f079d0043c20c4010f04a50043c129c010f06770043c1414010f06750043c2854010f04c30043c1a34010f07e30043c1254010f087d0043c2efc010f07e90043c1e24010f07c10043c1de4010f08170043c0f74010f03e50043c12d4010f02e30043c3134010f007d0043c021c015b0c270056c030c015b00c70056c314c015b0c6b02d4402a6039a00a980e9802a6096600a98451802a6094600a9801c802a600d600a983de802a6094200a98541802a60d9a00a983ce802a6106200a98252802a6094e00a9833b802a60a0a00a9833a802a6142a00a98261802a60d1a00a983f1802a6092a00a9843e802a6177e00a9825a802a60f3200a9843f802a60ef200a9850c802a60fd200a983c4802a60f8200a984b6802a60fde00a981ee802a607ca00a98158802a603a200a98626802a6015e00a98054802b6069200ad81a5802b6014a00ad810a802b6018e00ad81aa802b6179e04748054c12cc015308a30054c128c015306cd0054c1e74015308310054c1294015304a70054c19dc015305050054c19d401530a150054c130c0153068d0054c1f8c015304950054c21f401530bbf0054c1fa4015307890054c1f04015303dd0054c0f94015304b50054c0b8c01530c4d0054c01f40153065d0054c0854015303750054c2f3c01530c270054c030c015300c70054c314c01530c6b02d4401ae0fde006b81dc801ae039a006b83f4801ae0072006b8158801ae03a6006b825a801ae0966006b80e8801ae1146006b8251801ae05c2006b8626801ae00d600a9824e802a609c200a98250802a600fe00a9863f802a6002a00a98052802a6094a00a98418802a60d9a00a98023802a6008a00a98083802a6094e00a983c4802a60f3200a983e0802a610fe00a98054802b609b600ad82a6802b615b600ad814a802b60d3600ad8331802b6177600ad814881802015300390054c228c015304a30054c01ac015304e10054c01fc015308310054c1274015304a10054c1294015304a70054c19dc015301d30054c12cc015301cd0054c1fa4015300150054c31fc015301d10054c1fbc015300a50054c01e4015304870054c1f8c015304950054c21f4015306750054c2854015304c30054c14140153068b0054c0f94015303dd0054c3134015300c70054c11d401530bcf0054c1c2c015302df0054c12d4015306cd0054c1e640153087f0054c1de401530a190054c1e24015307c10054c205c0153079d0054c0ac4015301c10054c2dd401530c510054c02bc015300ad04b1401ae0fde006b81dc801ae07ba006b80e6801ae0fd2006b801c801ae03a6006b8259801ae0382006b80e8801ae1146006b8251801ae189a006b805d801ae00d600a9805480386139e00e183ca80386139a00e1832b80386106200e183668038609b600e182528038600f600e183c4803860f3a00e1825380386111a00e183e080386177e00e1837580386008e00e18022803860da200e1856d803860a4200e1834d80386003605d68054c1fbc015303dd0054c0f94015304b50054c12cc015302e30054c3134015304290054c02a401c304a50070c129c01c305050070c1a2c01c300e100d7c309c035f051d00d7c0b7c035f0c8300d7c1b34035f09d300d7c0964035f053b00d7c205c035f091100d7c244c138100e181ee803860fd200e181f280386056200e1845180386094600e1817080386189a00e1806280386018e00e1806880386014a00e183268038609b600e1801480386104200e186478038613e200e18246803860c3600e18239803860fc600e1832e80386003e00e1800d80386092a00e1821b8038618da00e1843e80386134600e183cc81242015304290054c0aa4015307ef0054c0ee4015303dd0054c1fa4015303e50054c0ac4015304b50054c12cc015302e30054c0a6401530c4d0054c1284015306510054c19340153007f0054c0054015300a90070c309c01c30bcf0070c0384035f043700d7c077c035f09b500d7c268c035f04b100d7c2674035f099f00d7c1dec035f07a300d7c1edc035f066100d7c2f5c035f086300d7c21fc035f049100d7c1404035f066300d7c006c035f029103eb40386106200e183f480386005200e183f78038607ba00e181f28038605c200e18626803860c9e00e184d880386104a00e181e1803860c3600e1848780386158600e1834c803860dde00e18022803860c5a00e18026803860cee0c9c8054c1944015307e90054c0ac4015300c50054c03840153054d0054c06bc015301a10054c0a540ad9) (ReplayFast.packedGroup 3 0x8784638021e097a0087863f8021e07ca008786268021e018a00878043803860c6a00e1864180386067e00e18017803860cda00e183c780386030a09ac805dc074c017704b5005dc01fc017706cd005dc1e6401770429005dc0ac40177060b005dc21ec01770779005dc205c017702e3005dc21fc017701c1005dc220c0177056d005dc06ac01770449005dc08c4017704a5005dc131401770295005dc10f401770c59005dc129c01770505005dc1a2c01770a19005dc0aa4017703e5005dc12cc017701cd005dc074401770299005dc31340177058b005dc274c0177020f005dc093401770087005dc02f4017702df005dc02b40177025f005dc09440177023b005dc30e401770431044d402b61432))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2950043c3164010f07790043c2864010f08170043c0f94010f01cd0043c3134010f00bb0043c021c015300bd0054c0b7c01530b7506414021e0d9a008783ce8021e0f320087814c8021e05c2008782598021e0552008784188021e094a008782538021e0f12008782828021e0cea0087850a8021e0986008783468021e10f6008781478021e0152) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7f0043c1b34010f04a50043c074c010f04b50043c1e64010f087f0043c0704010f02b10043c0b8c010f04290043c182c010f08830043c15b4010f01ab0043c1314010f) (ReplayFast.packedGroup 0 0x10f))))))
def a3 : List (Nat × Nat) := [(53,0x174038a0f007082b8142098048810407c01d), (67,0xcba1c507803841760ae05682a414209102080f807003701880bc03a019), (86,0x8003901c20d806a034019e0cc06583241760b005682a4138088)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4d0054c02840153006f0054c02a4015b00810056c1474015b06570056c031c015b04e30056c327c0c3500a98252802a6094e00a98282802a60d1600a981ee802a6096a00a98259802a6189a00a98418802a60d9a00a9833b802a60cea00a983c4802a60f3a00a9840b802a6142a00a983e0802a6141200a98514802a6098600a98244802a6042e00a98346802a603aa00a98385802a60fc600a9843d802a6179e00a9824a802a6052600a9805e802a610fa00a98290802a6018e00a98527802a6003605aa8037c06c400df04290037c17c400df06ad0037c115c00df08850037c282400df01d50244400060fde000181dc8000607ba000180e6800060fd2000182a18000607ca000180e980006096a000180358000603620001801c800060562000182598000603a2000181718000605c2000186268000609420001824e8000600de000183e9800060caa000186348000603ca0001821e800060106000182a48000613620001841e80006141200018054800060912000185e780006054e0001840480006017a000184f1800060c860001806380006019e000181cd80006000200ad81f7802b60c3600ad8044802b60f5200ad855a802b6004e00ad81fa8261a00df04a10037c127400df07ef0037c0f7400df05430037c0f9400df02e30037c00e400df02b10037c070400df01d30037c12d400df006b0037c06c400df07650037c12cc00df01cd0037c074400df02e10037c313400df0c5f0037c319400df06570037c26c400df00810037c01bc015b00bd0056c0b7c015b0bcf0056c02a4015b047b0056c11e4015b07a30056c08b4015b0abf0056c1414015b0a190056c274c015b02170056c289c015b068b0056c2b04138100a980e6802a60fd200a98171802a6007200a98158802a6038200a980e9802a6096a00a98035802a6036200a983b2802a6096600a98514802a6042e00a985eb802a60e1600a98258802a6071600a98345802a6133a00a98509802a60ef600a983d5802a60f6e00a98527802a610c600a9850c802a60a0200ae8037c0b8c00df00a10037c0aa400df03b90037c0f7400df07e90037c150c00df01b10037c1d9400df02e10037c0a6400df0c4d0037c030c00df00c70037c033c00df099b0037c186c00df0c670037c0a4400df029f0037c0edc00df0ab50037c009c00df056d0037c327400df0c630037c2dec00df02170037c1f9400df07270037c1f3400df01450037c1c2c0d15006b801c801ae03a6006b8259801ae0382006b80e6801ae03a2006b8451801ae0946006b824f801ae0936006b8626801ae00d6006f83f3801be0e02006f8381801be0932006f84b5801be109e006f81ee801be093a006f8270801be0942006f803f801be002a006f8252801be1062006f8366801be094e006f840b801be0ef2006f84ce801be00de00a9826d802a6017600a981f0802a6017a00a98063802a60cd600a98376826b200df04b50037c127400df04a10037c01fc00df06cd0037c1e6400df087f0037c129400df04a70037c20c400df04b30037c1e2400df07c10037c267400df07790037c205c00df00150037c10a400df03dd0037c0ac400df08a30037c128c00df02e30037c313400df0c590037c182c00df04e30037c220c00df087b0037c207400df056d0037c031c00df00450037c023c00df01ab0037c112400df02310037c01bc015300bd0054c24ac015303e70054c0b04015304af0054c308413ed006f8158801be05c6006f8214801be0c16006f8441801be0ada006f80d5801be18b2006f850c801be189a006f816f801be1906006f84e9801be16ea006f8126801be041e006f8056801be0ae6006f8160801be05aa09348035c00e400d702b10035c074c00d704b50035c12cc00d701c10035c073400d708a30035c128c00d7049f0035c126c00d70c4d0035c0f9400d7006b0037c126400df096b0037c213c00df049d0037c138400df04a10037c01fc00df0c7f0037c129400df08310037c1b3400df04a70037c1e2400df07a70037c205c00df07790037c267400df06750037c285400df04c30037c01bc015304db0054c02ec015300a90070c1c2401c300150070c1f0401c306eb0070c031c01c301930070c02f401c3076d0070c0f7c01c306d90070c0c4c01c304b70070c274c01c3028d008e402a607ca00a9825a802a6096600a98626802a607ba00a98054802f2017704b5005dc2864017702b1005dc0b7c01770c83005dc274c017701a5005dc162401770913005dc28d4155100a9824e802a6114600a9826d802a6094200a98252802a6094e00a98282802a60d1600a98366802a60f3200a9843f802a60ef200a9850c802a6102e00a98254802a6085200a98156802a6094600a98171802a6053200a98061802a6015200bb8271802ee086e00bb84da802ee134600bb8331802ee10f600bb8148802ee034e00bb8295802ee147a00bb8300802ee097600bb808c8232a015300cf0054c031c015300c50054c1294015304a70054c1414015308310054c19d401530a150054c130c0153068d0054c1b340153079d0054c228c015304a30054c127c0153049b0054c313401530b790054c021c015308c70054c1f7c015305210054c12540153002d0054c1cb419110087800a8021e003a09e48037c00e400df08a30037c128c00df006b0037c126400df04e10037c01fc00df08310037c127400df04a10037c129400df04a70037c19d400df0a150037c130c00df01d30037c12d400df06cd0037c1e6400df087f0037c1e7400df07890037c213c00df096b0037c10a400df03e50037c0ac400df04b30037c070400df01cd0037c127c00df049b0037c0b8c00df0c4d0037c316400df060b0037c138c00df06d90037c220c00df056d0037c0a5400df01ab0037c131400df00870037c1c2400df088f0037c005400df07c10037c12f400df09470037c009c00df00e70037c011c00df008f0037c1d3400df06150037c187c00df01250037c01bc015300630054c0f24015309ad0054c1a54129d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad8504802b6091200ad8153802b6015a00e1832a8038609c600e1805d803860a3a00e1861380386179e070a805dc1fbc017703b9005dc0f74017707e9005dc0a6401770c4d005dc030c017700cf005dc266c0177067d005dc0a440177009f005dc06a40f8d00ad8252802b6094e00ad8282802b60d1600ad81dc802b607ba00ad81f2802b6096600ad8626802b6010600ad8418802b60d9a00ad8385802b60cee00ad833a802b60f1200ad8262802b6179e00ad850a802b6017a00ad8261802b6018a00ad8061802b6018e00ad8346802b60c3e00ad83f1802b6183e00ad824a821f2015307ef0054c0f74015303e50054c12d4015301b10054c0ac4015304b30054c228c015304a30054c0b8c0153) (ReplayFast.packedGroup 2 0xad8171802b6056200ad825a802b6036200ad83b2802b60fd200ad8054802b6094a00ad8253802b60a0a00ad8345802b60fde00ad81ee802b60a8600ad81f2802b6096600ad8451802b6094600ad8626802b603ca00ad84c1802b601be00ad821e802b6042200ad810b802b6107a))))
def a4 : List (Nat × Nat) := [(0,0x32e174038a0f007082ec142098048810407c01d), (53,0x1c5078038415c0a104c024408203e), (55,0x6783141760b005782b4152091), (67,0x23c04f01f00ec06e02f010007c03a019), (84,0x32e974038a0f006002ec15e0a904c024410804101f00c403e01d), (86,0x32e974038a0f006803001760af056827813009102080f806201d), (93,0x1974ba01c50a0834019e0b605782b413c098048813c08203e01b80a004c01d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4970096c1fa4025b00290096c2084025b0c8f0096c27c4025b048d0096c1f8c025b0ca10096c1254025b06eb0096c21f4149d011d825280476094e011d828280476189a011d824c804760cae011d83f4804760102011d8418804760d9a011d833b804760cea011d83c4804760f3a011d850a804760f82011d8261804760d1a011d83f180476092a011d843e80476149e011d83f2804760b52011d855a826b2017703e5005dc0b8c017702b1005dc12d4017701b1005dc1d94017704b3005dc0b24017702e1005dc3134017704a1005dc19440177049d005dc126401770657005dc1fa4017707ef005dc0204017703dd005dc0ee4017700bb008ec02f4023b02df008ec2f3c023b00ad008ec193c023b0c75008ec086c023b0c19008ec1c2c023b04b1008ec2f5c023b068b008ec2674023b077b008ec1edc023b0a4f008ec218c023b0a19008ec1404023b0917008ec1bac023b02c5008ec011c023b0045008ec1614023b06d1008ec0b04023b07830290402b6179e00ad83f7802b607ba00ad83f4802b6005200ad81f2802b605c200ad8626802b6136200ad82ef802b6179a00ad805680476117a011d81fd80476031e011d80c680476121205fc805dc0ee401770651005dc00a4017700c5005dc031c017700d1005dc1b440177054d005dc208401770607005dc11cc01770829005dc019c017703b5005dc007c0177001b005dc14e4017705c705104019607ca0065817180196096a006580d8801960eca006582598019611460065825180196093e0065824d8019605c2006586268019601c20065805d8019609320065824e8019609c6006582508019609b6006581ec8019601520065806280196018e006580688019600ca011d8384804760052011d84108047613e2011d82468047608e6011d83f0804761942011d8268804761176011d8006830b2015304a50054c129c015305050054c1a2c015304290054c12d4015301b10054c0b8c01530c4d0054c1474015300bd0054c1b3401530bcf0054c320c015308170054c1de401530b610054c3034015309c10054c22c4015308d70054c1ebc0153052b0054c1e841405006581dc801960786006581568019607ca006581578019605c20065814c80196189a006580628019601a2006580548019602320065830f801960c620065804a80196091a0065831a80196082e006584068019609f200658032817ea023300cf008cc030c023303c3008cc0f64023308a3008cc128c0233049f008cc126c023302e1008cc0edc02330031008cc00b402330119008ec1aec023b0a51008ec1f7c023b0717008ec1804023b0495008ec21f415e501198016804660062011984518046609460119824f804660936011983c4804660f3a0119808980466112e0119801180466092a011984d6804660df607de8089c00b4022700310089c0edc022700cf0089c030c022703b90089c0f6402270c4d0089c1ce4022707170089c16540227072f0089c319c022703a30089c106c022703f50279402a6005200a8805dc0b8c017704b5005dc038401770429005dc0f94017701b1005dc1d94017704b3005dc3134017707ef005dc0f7401770113005dc1294017704a7005dc14140177068b005dc02ec0233051d008cc309c023306cd008cc2f3c02330c83008cc205c02330779008cc2d8402330c0d008cc2704023308b1008cc235c023307af008cc14ac023307a10501402ee0fde00bb81ee802ee0fd200bb8154802ee114600bb8170802ee053200bb8626802ee018600bb8067802ee015200bb81db802ee156a00bb8014802ee004e00bb8635802ee09b600bb84b2802ee0c9e00bb805d804661936011981d183272022707ef0089c0ee4022703dd0089c1fa4022703e50089c12d4022704b30089c0b8402270c4d0089c1284022706510089c193c022700290089c26c4022708250089c177c0227061b0089c243c02270bcd0089c247c022700a90089c1a64022703fb0089c023c022703f10089c147402270c350089c20c4022703f5031e40386085200e1821b8038613460c488056c00a4015b05df0056c243c015b0bcd0056c063c015b03fb0056c0fc40a1d00a98626802a6018a00a98063802a601a200a98630802a6076a04728000c0f94000302e30000c00e4000302b10000c0704000301d30000c12d40003006b0000c06c4000307650000c12cc000308a30000c128c0003049f0000c3134000305430000c0004015304990054c1274015304a10054c1294015304a70054c14140153068b0054c001401530b630054c29fc015304dd0054c037c015300830054c0844015302170054c20c4015306cd0054c138c0153070b0054c19d4015307890054c1e9c01530bcf0054c19b401530a150054c02f4015308030054c06540153078f0054c16bc015301850054c060c015309ad0054c062c129d0005824c80016093a0005825080016094a00058253800160a0a0005834580016096a000580d8800160562000582598001611460005825180016093e0005817180016189a000580508001600de000582718001609be000581ec80016010200058418800160d9a0005833a800160f12000583d380016102e000584aa80016142a00058504800161452000582618001609120005810b800160726000580eb800160e160005826780016179e00058336800161006000580c181e3a000303e50000c0b8c000300390000c0ac4000301c10000c074c000304b50000c01ac000301b10000c1d94000304b30000c0734000301d10000c0b24000308a30000c128c0003049f0000c3134000307e90000c1fbc000303dd0000c0ee4000300010002c1294000b04a70002c02a4000b00ad0002c212c000b07d30002c1b2c000b0a290002c20c4000b06cd0002c2674000b02110002c085c000b06770002c19d4000b07890002c1e9c000b04b10002c138c000b0a150002c2bdc000b0bcf0002c26c4000b08030002c02f4000b09e30002c190c000b078f0002c24b4000b0c570002c001401c303f50070c2ad40d11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x505008ec0f74023b0c4d008ec0f94023b04b5008ec06c4023b02e3008ec1d94023b012d008ec1474023b0831008ec19d4023b0a15008ec130c023b068d008ec1b34023b0817008ec1a2c023b00bd008ec2f3c023b0b61008ec2874023b0779008ec0b7c023b0a19008ec1c2c023b0bd5008ec1e74023b0789008ec19dc023b03b9008ec12cc023b0499008ec195c023b011d00c1c1fa4030707e300c1c011c0307004500c1c1f040307049500c1c21f403070a4f00c1c02bc0307037900c1c2b6c030706d100c1c1a6c0307052100c1c006c0bad012d8252804b6094e012d8282804b60d16012d8158804b6096a012d8259804b61146012d8251804b6093e012d824d804b6189a012d8062804b6018e012d8068804b6032a012d808e804b6093a012d826d804b6025a0183826f8060e0102018383688060e1062018383668060e0cee0183833a8060e0f12018383ce8060e0f4e0183840b8060e142a018385048060e09860183850e8060e0d1a018380c18062e0fbe018b824a8062e030a018b810d8062e0e16018b85e78062e0cda018b840181db2030b079d00c2c0f74030b03e500c2c228c030b04a300c2c3134030b04e300c2c225c030b0119062b4060e0da2018381dc8060e0c26018380148060e0a9a018382398060e00ce0183800f8060e00360183829c8060e07f60a208096c228c025b049d0096c136c025b00d10096c031c025b00c50096c0f74025b03e50096c12cc025b02e10096c3134025b) (ReplayFast.packedGroup 1 0x23b01d3008ec0734023b01c1008ec00e4023b006b008ec0004023b01d1008ec0ac4023b0065008ec02ec023b04a5008ec129c023b))))
def a5 : List (Nat × Nat) := [(0,0x38a0f007082ec142098048810407c01d), (2,0x5d10e283c01800bb05782a412208402080f8078031), (50,0x1c507803841a00c005d02c015e0ad0548278138098048810407c01d), (84,0x32e87142800f007083001600af05682a412208402080f8078038), (86,0x2e807141a00ba058027813009104702040c004f02080ec06e01d), (93,0x65c0e283c01c20d006002e815e0ac054827813009102080f806201d), (112,0x67831416e0b005782b4152091), (137,0x1c50a082d80a804101f00ec06e01d00d806402c004), (140,0x65d0e2850416c09e02080f807603700f0074036019), (142,0x2fc07141e00e1054828413009102080f803a019), (150,0x197438a14107803001740af05602a413c09c04c023810804101f00c403a019), (194,0x1ac0cba5f92bf07142820b604f010407c03b00f007403200a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8013816a2011701d30045c0734011701c10045c00e40117006b0045c0004011700210045c0474011704a50045c129c011708a30045c128c0117049f0045c2d8c011703e50045c0b8c011702b10045c12d4011701b10045c1d94011704b30045c07440117049b0045c31340117012d0045c1274011704e30045c136c011703c30045c062c011707e90045c1374011700830045c20c4011706cd0045c2674011708c70045c0ccc011707890045c1e74011708170045c1de4011707df0045c2824011701c30045c2864011704c70045c1254011705870045c0b74011701850045c02f4011702df0045c06340117008b0046c025c011b008d004ac0264012b0631004ac0254031f02d900c7c0aac031f055300c7c15ac031f02d500c7c0a9c0f59009781dc8025e07ca009786268025e0c6a009783868025e106a009784068025e058a0097834f8025e012e018f82c28063e0582079e8045c1afc011705210045c270c0117008b05ae406360362018d814f806360062018d8016806360996018d825e8063603ce018d80d4806360486057680c2c228c030b049d00c2c136c030b04a300c2c138c030b03c300c2c0f94030b0c4d00c2c0314030b00d100c2c0614031b011900c6c18d4031b03ab004a4062e0786018b81dc8062e05c2018b86268062e104a018b800e8062e0bbe018b80148062e123a018b82398062e179a018b848f8062e0d36018b80478062e07f60a508096c0ee4025b01d30096c0734025b01c10096c00e4025b006b0096c0004025b00210096c0474025b04a50096c129c025b05050096c228c025b04a30096c127c025b0b630096c0f94025b04b50096c06c4025b02b10096c12cc025b02e30096c3134025b04990096c1954025b07e90096c020c025b08310096c1b34025b06770096c19d4025b07890096c1e74025b08170096c1de4025b0a150096c1f04025b01c30096c2864025b04c30096c1a34025b07e30096c1254025b087d0096c293c025b00af0096c0de4025b00290096c245c025b06eb0096c0b14025b00470096c031c025b00450096c20d4025b0c270096c1a6c025b02df0096c1e7c025b02c102c2404761146011d825180476093e011d85b18047607ca011d8171804760562011d825a804760362011d83b2804760966011d8164804760532011d8626804760942011d832880476093a011d824c804760fa6011d832a804760fd2011d83f780476055a011d8041804760052011d8028804760c9e011d803280476184e011d816f80476179e011d8056804760cbe011d83d1804760f6e011d832d804761412011d80e18047610c6011d850c8047617aa011d80f1804760e16011d81a38047617ae011d8519804760ad6011d8345804760fc6011d843d8047603d2011d828080476092a011d850180476097e011d857280476046e011d8126804760ef6011d8280804760052011d852780476097a011d82d480476008e011d832280476106a011d826480476047e06588056c06c4015b05050056c2674015b068b0056c12c4015b0b610056c0964015b021b0056c11f4015b081f0056c2cf4015b08570056c117c165d006580148019605c20065806280196018e00658068801960a9a0065841a80196091a00658239801961046006581da80196003e0065800d8019609fa0065814980196001a0065843d801960b52006583358019603ba006580a2801960f9a006585af801960d160065810d81c2a00a306510028c128400a3049d0028c126400a307e90028c00a400a307ef0028c0f9400a304b30028c313400a300ad0028c186c00a300c7005e4008600020021817180086007200218158800860382002180e980086096a00218035800860362002183b2800860966002180e68008603a2002184518008609460021824f800860936002186268008600ca0021805d80086094a00218253800860a0a00218345800860042005183f7801460e120051824c8014609be0051824e8014601020051826d8014610620051836680146061a00518447801460052005183c4801460f3a005183d380146102e0051850a80146149e005183e080146141200518261801460b520051850e801460326005180118014604360051838580146179e0051840181db200470c4d0011c20c4004704a50011c129c004706cd0011c1e24004707c10011c228c004707ef0011c12640047049d0011c136c004700290011c1e74004704a30011c127c0047049b0011c223c00470a4f0011c16a40047009b0011c011c004702e90011c1f84004704d10011c0f94004702f10011c1b64004703c30011c2424004700950011c22cc0047094f0011c1a9c00470c2d0011c01441585002180e980086039a002180e080086007200218035800860002002180e8800860562002180328008601760021825280086094e00218282800860d16002181f28008605c60021825a800860362002183b2800860966002181648008611460021825180086093e002186268008607ba00218096800860a3a0021805e800861062002183668008605be002185e7800860956002183c4800860f3a002183d380086102e002183bc800860e16002185b080086099a00218621800861432002185ea800860fa20021808e80086093a002182718008609b6002180568008609be002180c180086118e002180c58008600ce002180108008e0046018d824880636046a04d68033c0f0c00cf03dd0033c0f9400cf02b10033c313400cf08bd0033c025400cf02ab0033c019c031b056b00c6c18d4031b02a700c6c02340e71018b84638062e0a0a018b84188062e0cea018b850a8062e0986018b83468062e0726018b84ce8062e0062018b80168062e0c7a018b82918062e0a42018b80c08062e011a018b80458062a0303073900c0c1cbc0303005100c0c0b540303018100c6c133c031b04b700c6c10ec1351018b81dc8062e189a018b83948062e0e3a018b81608062e0d3e018b82c28062e0012018b81628204a0307078900c1c1294030704a700c1c1f041245) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x83004ac1474012b04dd004ac0314012b00c7004ac0344012b0c8f004ac1534012b0835004ac2084012b048d004ac11cc012b0823004ac007c012b001b004ac31b4012b04fd004ac205c012b000d004ac070c012b06eb004ac086c15ed008d825280236094e008d8282802360d16008d81f28023605c6008d815880236096a008d80d8802360eca008d825980236189a008d824c802360caa008d83f4802360106008d8418802360d9a008d833b802360cea008d83c4802360f3a008d840b80236142a008d83e0802360386008d8261802360436008d80f1802360d1a008d8385802361466008d83f180236179e008d843d80236092a008d805e80236051e008d843e80236018e008d829080236149e) (ReplayFast.packedGroup 2 0x65815680196094a006582538019607ca006581718019605620065825a801960362006583b28019609660065814c80196189a0065804a8019600ca0097805e8025e05be009785e7802b2012b0029004ac0ab4012b04a5004ac129c012b03e5004ac12d4012b04b3004ac228c012b04a3004ac127c012b02e3004ac0b84012b0299004ac3134012b))))
def a6 : List (Nat × Nat) := [(16,0x38a0f007082a4142098048810407c01d), (17,0xcba1c507802e816c098038013c08203e016807c03a018), (40,0x32e07141a00c005d02c013c09804882380c004101f00e006e01d), (50,0x32e87141e00e106803001740b705782b415009102080f8076038018807c03a019), (51,0xee06802e816c0af048823808203e01d80dc06202d00e8068032016), (69,0xe283c01c20b6056828413009102080f803a019), (70,0x65d2fc07141e00d006002dc15e0ad054027812204101f00e006201d), (86,0x35787142000f0070834019e0b705802bc15a0a804881f80e004f), (142,0x32e07141e00e106803001740af054027813009102080f806201d), (192,0x3b59cb0e2e1c509b040016c0b005782a40ae04101d80dc02c007), (193,0xe046b032e871409e03b01b807c03a019), (197,0xcba1c505d02d813004f02080f807603801b807c03a019)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7580d8801d60eca0075863a801d613260075823c801d610960075840b801d6152e00758366801d618ee00758041801d601460075826e81fa2009700390025c0004009700750025c074c009704b50025c0704009701cd0025c0744009708a30025c128c009700810025c13840097004b0045c12640fcd008182a180206056e008181588020605c6008180d88020601be008183b280206145200818425801ae18f2006b805581262009700390025c0004009700750025c0adc009701d30025c12d4009704b30025c0704009701cd0025c0744009708a30025c128c00970c4d0025c2e6c009707f90025c13840097042b0025c1284009704990025c1294009707e90025c1fbc009704a70025c02c4009703b90025c012c00d70a830035c25b400d708310035c1b3400d7088d0035c1bf400d7099d0035c0dd400d707890035c1e7400d708170035c1de400d709550035c2efc00d702590035c2dd400d708f70035c1f0400d704c70035c098400d7028b0035c280c00d704c10035c12bc00d702710035c2b6400d70a370035c281400d704cb0035c0b6400d702330035c21dc00d70ab50035c049c00d700e90035c185c00d7029d02d64012e094a004b82538012e0856004b82a48012e1146004b82518012e09c2004b81588012e05c6004b86268012e18b2004b821b8012e139e004b832b8012e0d9a004b84ce8012e06ea004b840b8012e0ef2004b83cc8012e13a6004b812c8012e16ea004b851a8012e10fe004b81458012e06e2004b82578012e122a004b81b48012e08da004b85a08012e1312004b85018012e0abe004b84f78012e158e08a08000c00e4000302b10000c074c000304b50000c12cc000301c10000c0734000301d10000c228c000304a30000c127c0003049b0000c0b8c00030c4d0000c01ac000301b10000c1d94000300010025c1f9c009707010025c1c0c009704990025c0f740097049d0025c1284009704a50025c129c0097004b0040c136c010300650040c29fc010304dd0040c020c010308310040c1b340103032b0040c2314010307890040c1e74010307a70040c205c010307790040c285401030a4f0040c1f0401030a090040c070c01030a190040c130c0103008b0040c086c0103032d0040c2f3c010308030040c21e40103019503b6401960fce0065824c80196093a006584518019609460065824f801960936006583818019600960065826d8019609420065825280196094e006581ee80196096a006580d88019605620065825980196189a006580328020609be00818040802361062008d8366802360656008d8462802360f12008d83ce802360f4e008d840b802360ef2008d850a80236149e008d83e0802361412008d850e802361432008d8261802360116008d810d80236065a008d85e7802361006008d843c80236032a076c8045c1274011708a30045c136c011703e10045c0f74011704a30045c3134011704e30045c161c011703c30045c0074011707270045c031c0117008f0045c026c011700bd0045c1ce40117072f0045c0b7c011702a70045c0b540117056b0045c15cc011702ab0045c0b640125006581f0801960fce0065824c80196093a006582508019607ba0065825a801960966006584518019609460065824f801960936006581718019605c2006586268019601c2006580548019609c60065806180196018e0065806780196003a006586118019615720065830d8019618ce0065839c80196076e00658019801960fc2006581538019609a60065843e8019612820065825e80196102e0a328025c1f9c009704990025c1274009704a10025c1294009704a70025c0f74009704b50025c06c4009702b10025c12cc009708a30025c128c0097049f0025c0b8c009702e10025c3134009705430025c008400970a7f0025c1374009701e50025c260c0097043d0025c037c009700830025c0c940097083d0025c0844009702170025c23140097031b0025c20bc009700d70025c28240097032d0025c2bdc00970a4f0025c0074009704890025c2f3c009707270025c0a9c009700c70025c023c009700bd0025c0f1c01110021815880086096a002184518008609460021824f8008605c60021803780086164200048000c01ac000300390000c0ac4000301d30000c12d4000304b30000c0704000301cd0000c228c000304a30000c127c0003049b0000c3134000303e50000c0004004300210025c2d8c0097011d0025c1294009704a70025c0194009707ef0025c1c24009704990025c29fc009704dd0025c1274009700830025c136c009708310025c1b340097088f0025c2674009700290025c1e240097079d0025c205c009707790025c293c009707c10025c282400970a190025c1bac009700c70025c023c0097009b0025c02f4009702df0025c2f3c009700ad0025c0bc4009709090025c18c40097094f0025c0b640097004b0045c154c011702d504d74019603a6006580e68019603820065801c8019600d6006580008019600420065808e80196094a006582538019611460065825180196093e006585b18019607ca006581718019605620065825a801960362006583b2801960966006586268019600ca008b853f8022e1096008b83e98022e0d96008b83f48022e093a008b84188022e0d9a008b826d8022e0cea008b83c48022e0f4e008b80c18022e142a008b83e08022e09c6008b82618022e1326008b810d8022e0d66008b85e78022e1006008b805e8022e032a076c8032c074c00cb01cd0032c070400cb00390032c01ac00cb00010032c008400cb011d0032c129400cb04a70032c141400cb068b0032c228c00cb04a30032c127c00cb0b630032c0f9400cb04b50032c12cc00cb02e30032c313400cb008b0032c023400cb049d0032c136c00cb0065004ac1fa4012b04dd004ac020c012b0831004ac1b34012b033b004ac1e24012b07a7004ac205c012b0a15004ac070c012b04c3004ac086c012b070b004ac2f3c012b066d004ac200c012b00bd004ac06540ed9) (ReplayFast.packedGroup 3 0x398171800e6189a003980fc800e60852003980db800e6134a00398357800e60c0a0039838f800e603da00398168800e6110600398501800e60ada00398301800e6059a0039814b800e610fe0039821d800e60cc200398282800e6138a0039823b800e6018e00398066800e602fa0039801c8012e0942004b824e8012e0c9a004b83278012e0932004b86438012e1362004b83f48012e01f205aa801cc15440073062b001cc1e6400730beb001cc1b34007306a5001cc059c0073010d02d04000611460001825180006093e000181718000603a6000180e68000603820001825980006096a0001801c800060562000180008012e056e004b8025801d616a6007584ea801d6152a007582a4801d61456))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83814f8020e0402008380fd8020e0a42008381048020e042a0083816a8020e0db6008384208020e02c6008382588020e0926008384ad8020e04f604c08040c04f401030141033c401d605c2007585aa801d60a360075800d801d6157208188025c031c009700150025c31340097061b0025c1c9c009700f90642400e6087e0039825a800e60966) (ReplayFast.packedGroup 1 0x8382828020e0d16008384fe8020e0856008381ee8020e189a008381f18020e017e008380658020e018e008382d58020e0b520083814e8020e0036))))
def a7 : List (Nat × Nat) := [(0,0x7141e00e10508260122041), (16,0x5d10e283c01800bb05782a4138091042010407c031), (28,0x1c507803801a00c005d82b815a0a904f0274130091046010407c030), (37,0x141067813c08a04101f00e806e030017807c038019), (50,0x7141e00e106002bc15209e04e024410804101f00c4038019), (53,0x7141a00cf05782b015209e04e024408203f), (58,0x1abcaa81c508f04601c008502780f807002000f806401c00a), (64,0x1abc1c005f02b015009e01f), (65,0xe2e6af2aa03001780bb05c02dc1540a604001c40dc06a02f011408203e01d00d806002d00f806401c00a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3840e8028e0b5600a382d48028e09c600a3800d8028e014600e9823b803a605be00e984e2803a6154e00e985f7803a60e2200e9810a8263a01470c7f0051c0334014701550051c21240147059b0051c1f8c014703b10051c12540147087d0051c2534014705210051c02c4014700ad03ce4004e0fde001381ee8004e094a001382538004e096a001382598004e1146001382518004e189a001381f18004e017e001384038004e0186001380638004e019e001380518004e0152001380748004e0f0a0013807e8004e01f6001380068004e002601278093804b60d9a012d8446804b60f3a0bbe8093c0f74024f0c4d0093c0f8c024f00bf0093c0554024f04a50093c129c024f04b30093c0b84024f00b10093c049c025b05210096c29e4025b0bb50096c067c025b074b0096c24c40d35012781ee8049e189a012781f18049e017e012780658049e0186012782528049e094e012782598049e05c6012781708049e0f3a012781cd8049e01ba012781cf8049e0db6012782988049e0fb6012783528049e0b32012780b18049e185e012783398049e05820127808b8049e095e012782588049e0cce04b68074c028c01d303dd0074c313401d303e30074c02fc01d300c70074c12cc01d308a30074c128c01d306ed0074c025c01d305ab0074c16a401d3001b0074c03a4024f08310093c1b34024f088d0093c26b4024f079d0093c00d40a4100e98626803a607ba00e981f1803a6017e00e98063803a6096600e98376803a6012e00e982d5803a6003600e9814e803a60b5200e980aa803a6019600e98403803a6094a00e98253803a605c200e98058803a6015a00e98055803a60f4a00e985da803a610fa00e980cf803a6092a00e98498803a608d200e983f1803a60d3600e980778182201630c4d0058c1e24016307ff0058c067c0d4900ab821b802ae085600ab82a4802ae02aa00ab8252802ae094e00ab8056802ae0f3a00ab83d3802ae0f3200ab8290802ae092200ab8055802c603b200b183aa802c6042a02008056c3134015b06a50056c19bc015b019f0056c0ff40d6d00ab8065802ae07c600ab81ee802ae094a00ab8253802ae05c200ab8626802ae075200ab81d8802ae006a00ab8658802ae0ad200ab8337802ae0cf200ab81ea802ae02ca00ab83d2802ae033e00ab85bf81a6a015308a30054c128c01530095032e4028e07ba00a386268028e07c600a3805f8028e02fa00a380668028e018e00a382598028e100e00a381718028e05c200a3863f8028e002a00a384028028e0b7200a382cd8028e0dda00a383f18028e00b600a3802e8028e092a00a3843e8028e012e00a382d58028e003600a382908028e0f3a00a3806e8028e0d4a00a383638028e082200a383668028e033e06c2804bc1294012f04a7004bc04f4012f0081004bc1a940f11009583f78025607ba009584518025609460095817080256189a009584d88025618460095855c8025618ce009583f180256092a0095843e80256177e0095837680256010207268049c00040127057d0049c10fc012702a10049c12d4012704b30049c150c012702e30049c0b8401270c4d0049c12740127064d0049c1264012706570049c1fa4012707ef0049c0f8c012700150049c0f74012700bf0049c201c012708050049c031c012700cd0049c1f94012707e30049c12540127087d0049c012c0127064f0049c10dc01270093004ac05c4012b008d004ac16e4012b008b004ac06fc012b02a7004ac2d6401050093821b8024e0856009381708024e0a86009382598024e096a009381508024e07ba009386268024e07c60093805f8024e0096009384038024e002a009384028024e0fc60093824a8024e10fa009380668024e018e0093821f8024e01260095832f802560f46009583db8025601160095832d8025602ee0095807c802560dba00958385802560b56009582d480256042a0095862880256053a0095814f8025603fa0095814382baa012708310049c10dc0127042b0049c0b84012705430049c12cc012704b50049c0a84012703dd0049c3134012703e30049c02fc0127004b0049c201c012700150049c2014012707e30049c12540127087d0049c0554012700c70049c10fc012702e30049c0e44012705050049c2674012706750049c2b14012704d90049c2854012705ab0049c16a4012704c30049c0a740127001b0049c276c01270093004ac11ec012b0479004ac265c012b0811004ac2b5c012b01c7004ac30dc0e9d0093814f8024e0a0a0093821b8024e0856009386268024e0966009381f18024e100e0093800a8024e100a009383f18024e092a0093843e8024e017e009380658024e0a8600938049802560c7a0095840a802560402009581068025615d60095822f8285a0127029f0049c10ac012703e30049c150c012702e30049c0b84012704010049c00d4012705210049c22e40127039d0049c0374012705b30049c1334012702ab0049c13fc0127020d0049c324401270215025840236086e008d8170802360a86008d825980236096a008d81508023607ba008d86268023607c6008d805f802360096008d806680236018e008d800a80236100a008d840380236087e008d81718023602e2008d82dc80236054e008d8045802360106008d822a8023608b2057a8045c00540117059b0045c01740117005b0045c0aac0117042b0045c10fc011705430045c197c0117077b0045c1eac011706610045c2bb4011705210045c12f40117001b0045c0714011704730045c16ac0117020d0045c0ffc0117013d0045c0514011702150045c0e1c09e90083825a8020e05c6008381708020e0a0a008380418022e05be008b85538022e17de008b810a8263a010705050041c0f7401070c4d0041c0f8c010700bf0041c0334010704b30041c0054010701710041c166c0107005d0041c016c010702ab0041c16e4010702a70041c05f4010705430041c0b8c010702e10041c2604010704cd0041c020c0117013d0045c0204011708510045c036c15d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4770051c0334014700c70051c12cc014708a30051c128c0147049f0051c126c014702e30051c0b84014700a30055c1264015704df0055c138401570c7f0055c0054015708490055c1bcc0157059b0055c1eec015707e10055c0a9c0157005b0055c02ac024f04d10093c21f4024f0c8b0093c138c024f042b0093c10dc024f00970093c16ac024f029d0093c0e94024f0a550093c20cc024f05210093c0854024f02d50093c20bc024f00d50093c2104024f02ff0093c11b405f5009780a18025a01570c4d0055c11dc015700cd0055c12cc015700150055c31fc0157059b0055c016c015702ab0055c1bcc015702a70055c0f8c015701550055c031c015704a50055c129c015705050055c1a2c015704b50055c150c015708a30055c128c015702e10055c0f740157004b0055c1bb4015704e30055c025c0157042b0055c10dc015705ab0055c16a4015707ff0055c0a740157001b0055c0a7c01570a550055c20cc01570c930055c0854015702d50055c0ff4015708410055c1c2c015700ab0093c1adc0fd500a384518028e094600a383f78028e002600a3832b8028e014604e08074c10fc01d302df0074c271401d30aa70074c2fbc01d3043b0074c18fc01d302790074c095401d302530074c266401d30a410074c281401d30a0f04944028e096600a3800a8028e0cae00a382528028e094e00a382828028e096a00a384518028e094600a381718028e05c200a386268028e0f7600a383768028e012e) (ReplayFast.packedGroup 0 0x51c31340147))))
def a8 : List (Nat × Nat) := [(9,0x32e974038a0f007003001760ae054827813004101f00c005a01f), (65,0xd5e5540e283c01c80e006002f01760b805b82b00e205602080f806c03001780b403e019), (69,0x6ae2aa071425c11e07002ec16e09d037015809e03e01800bc05a022010007c032012), (70,0x2aa07141e00e006002ec16e0ac054827411007102b010407c03001780b403e019), (73,0x18d038a0f006002ec15c0ac054828413c098048810407c030), (74,0x6af2e8071426c11e08c038016c0ae04f026009e04101f00dc03e012), (75,0xcba1c5070017c09e01f), (81,0xcba1c507803801800bc05d82b81580a904f026010004101f00c003e01c), (84,0x6af2e8071426c11e08c038016c0ae04f026009e04101f00b803e012), (86,0x6b10b003800e205602a013c08201b), (88,0x32e87142c00e003881780aa041), (116,0xdda0f0070033c18a0bb0548274102041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64d00c1c0054030702a100c1c12d403070c4d00c1c060c0327065f00c9c1dec032707a300c9c1edc0327086300c9c063c0327047700c9c02fc032702df00c9c2f3c032703c700c9c0f44032703e700c9c064c035f01a500d7c3144035f0aa700d7c3014035f01af00d8c0e3c0363046100d8c163c0363064100d8c280c03630bcb0502406be15be01af85e7806be096201af8509806be05be01af800a806be189a01af80cf806be02e201af8323806be0fd601af81c4806be149601af8230806be008a01af803c806be0b1e01af864a806be10de01af803181302034b049d00d2c1264034b0b1303274064e05be019381638064e158a019382808064e0ce6019384e28064e154e019385f78064e141e0193813c828e2031f07b700c7c218c031f07a300c7c1274031f049900c7c1fbc031f04b300c7c1934031f001500c7c12d4031f054300c7c0b84031f0c4d00c7c031c031f00cd00c7c0554031f017d00c7c028c031f004b00c7c1eec031f084900c7c1f8c031f049500c7c21f4031f018d00c7c0b7c031f0c5100c7c2a9c031f05010525406360966018d800a806361092018d843280636189a018d8376806360f76018d825a806360cc2018d843f806360f6e018d8431806360f56018d83bd806360cbe018d80c2806360b56018d82d480636053a018d800d806360a42018d8248806360526018d81d880636006a018d8437806360c4a018d80b98063602e2018d815380636187e018d827a806360bba018d81bf80636113a05c280c2c10ac030b001500c2c3134030b00f900c2c2b14030b00f500c2c0514030b06f300c2c19cc030b083100c2c23f4030b04b100c2c0a9c030b04b700c2c0854030b026b00c2c10e403fd0183821f8060e05420183825a8060e0966018381718060e189a018382828060e02ee0183823b8060e05be018385e78060e138a018385538060e1376018385f78060e0c7e0183813c8060e08c20183812a8060e04a6018384cc8060e17da018385028060e1422018385078060e04da055280bbc141402ef049d00bbc126402ef07ef00bbc193402ef001500bbc150c02ef02e300bbc0b8402ef0c4d00bbc031c02ef00cd00bbc028c02ef004b00bbc1eec02ef084900bbc1f8c02ef049500bbc21f402ef016500bbc0b7c02ef09c500bbc2a9c02ef0bef00bbc10e402ef021500bbc2ca402ef026b00bbc283c0c450165800a80596019a0165843280596018e0165837680596032a016580be8059602aa01658064805960a0a01658345805960a86016581718059605c201658049805960b56016582d480596053a0165800d80596028601658418805960cea0165826c8059613b60165850a805960ece01658261805960c7a016581c98059608020165801a8059607fa0165835f8059608d201658238805960f86016585b48059601ee0165840880596022e016582d780596099a01658465805960e160165826780596042a068e80a1c0a7c0287042b00a1c14140287017100a1c21bc028702ab00a1c0ec40287020d00a1c0824028706bf00a1c0854028702d900a1c16bc0287094b00a1c12c40287041500a1c19cc0287046f026c4024e002a009380668024e10ca009380be8024e07220093807c8024e158a0093809e8024e10de009384188024e18620093820a8176200730001001cc15f4007301ad001cc10fc007302a1001cc12d4007304b3001cc150c007302e3001cc0b8400730c4d001cc024c007301f9001cc06dc007309a5001cc1abc00730605001cc00e4028701ed00a1c0b440287024900a1c0af40287024f00a1c280c02870b5700a1c0b340287050500a1c03a40287047700a1c05f40287014300b2c128402cb049d00b2c028c02cb049903f44050e0f5e014385f58050e0d9a014380b3816820147049d0051c19340147064f0051c12640147004b03f74024e0552009380008024e0afa0093821f8024e05420093825a8024e0966009384518024e09460093824f8024e0936009381718024e05c2009386268024e012600a382508028e094a00a382538028e0a0a00a380748028e08ee00a380658028e019a00a380be8028e0146014383f48050e0e120143824c8050e09be014382708050e07c60143863f8050e0a1a014383ef8050e092a014380558050e0f0a0143807d8050e024e014385df8050e0f3a0143806e8050e0db6014382988050e0d9a014383528050e1492014381688050e02c6014385fd8050e0ce6014382f38050e096e014382578050e0962014381628050e08c209de8055c228c015704a30055c127c0157049b0055c3134015704770055c0334015704b30055c31fc0157050d0055c1f7c015704950055c0f8c015707090055c166c0157005d0055c02ac0287012700a1c050c02cb06cd00b2c253c02cb079d05764050e189a0143823b8050e019a014382cd8050e00ba014383798050e07c6014380be8050e0966014381708050e1302014383108050e025a014382ea8050e1262014382088050e0d8e069a8096c1294025b04a70096c1414025b06a50096c2304025b04d90096c1e74025b0a15033d4049e189a0127823b8049e0966012781708049e0fe6012784638049e10fa012783a58049e12620127835c81a6a01570c4d0055c11dc015700cd0055c12cc01570c7f0055c166c0157005d0055c1bcc015707e90055c12640157017d0055c030c015704a50055c129c015708a30055c128c0157004f0055c138c015700ab0093c20c4024f06cd0093c0cdc024f07890334402ae096600ab825a802ae01ea00ab8252802ae094e00ab8170802ae130200ab8310802ae0bb200ab82d1802ae059e00ab8208802ae12ae00ab84ac802ae0d0200ab846d802ae0be600ab809d812c2009f0c7f0027c166c009f005d0027c228c009f04a30027c127c009f049b0027c1434009f07df0027c1254009f07090027c0f74009f02e10027c3134009f0c8b0027c013c015707f30055c231c0157087d0055c1754015701330055c2604015703ed0055c1a4401570b8b0055c242c0a05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18f82158063e0a92018f80aa8063e0ffe018f80ca8063e02fa018f82528063e094e018f831e8063e0cf2018f83398063e127a018f82348063e0b6e018f850a8063e058a018f808b8063e14de018f82418063e096e018f81bb8063e042a077480c1c31340307009700c1c031c030707cb00c1c0554030700cd00c1c31fc0307001500c1c25440307086f00c1c1434030706ed00c1c16a4030707e300c1c0ec40307049500c1c21f40307052100c1c1e74030700ad0366405de114601778251805de093e017785b1805de087e01778150805de096a01778259805de189a0177824e805de0caa017780c1805de0cae017781f1805de017e017780bb8063a0307049d00c1c1264030707ef00c1c12cc0307) (ReplayFast.packedGroup 2 0x31f0c4d00c7c12cc031f009700c7c031c031f05ab00c7c006c031f05a900c7c1bb4031f015500c7c1ffc031f04a500c7c129c031f00ad00c7c1e74031f07a500c7c063c0327003500c9c0ff40327052100c9c179c1769018f83d28063e012e018f80638063e0b52018f814f8063e0b56018f814e8063e0dda))))
def a9 : List (Nat × Nat) := [(28,0x1c507803001760ae054828413c098048810407c030), (39,0xcba1c50b804b82300f0070027813008002f813c08203e01b80c005e02d014009c03c00e), (73,0xd5e141078038019e08002f813c08a03e01800bc05201f), (81,0xc6814106782d815c098027811408203e01d00c003e01c), (85,0x32e87141e00e0060027813008002080f806002f01680a003c00e), (147,0x65d2bf155438a0f0070030013c080037017808203e01e00c003c019), (150,0x65d2aa071425c0e003701900c003e01800bc05a00e), (161,0x35795502fc17009704a01e00e005e02ec16e080038817809e03e01d00e006002f014806c03200e), (178,0x6af2aa07142820f0070033c1780bb05b820009e03e01c00d806002f014808003e019), (187,0x18d038a0f007003001760ae054027413009102080f806001f), (193,0x1974ba01c50a083c01c0054027810407c03001780a403e019), (194,0xd86170078038019e0c005d82dc10005f027810407c03601800bc05201f), (198,0xd5c5540e285c02c012e08f03c01c00c005d82dc12208002080f806c03001780a403e019), (199,0x65d2e807142820e006002ec16e0ae04e823010007102080f806002e014807c03200e), (210,0x31a02d813005e01f00e006402f014808003e00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc700e3c3134038f07bb00e3c1f8c038f049500e3c21f4038f07e700e3c1fbc038f03b900e3c0f74038f00c300e3c0b84038f09b100e3c3074038f0c2300e3c2b8c038f08e900e3c167c038f0ab900e3c2ad4038f0afb00e3c19e4038f08e500e3c19cc038f0c25025b40716019a01c5842480716018e01c58626807160f7601c5824e80716093201c583f78071607ba01c583f38071615fe01c580618071605c201c582cd807160b7201c581558071600b601c5815380716038201c5832780716085601c585a580716040201c584f6807160846052880e0c1fbc038309b100e0c013419390145824e805160932014583f380516019a01458063805160a860145800a805160dda014580a2807060b5601c182d480706103a01c1814e80706053e084280a2c0ee4028b019100a2c05f4028b00c300a2c0b84028b013d00a2c05140383014100e0c1f34038304d900e0c152c0383067300e0c20c403830add00e0c18840383097900e0c2c6c0383069900e0c12bc0383008100e0c058c0e4900398000800e6114600398251800e6093e0039824d800e6189a0039825a800e60afa003980d6800e6007201c185b18070602b201c183f4807060e1201c1824c8070609ba01c1824e80706094201c1825280706094e01c1828280706037e01c1823b80706017e01c1816f80706138a01c1855380706137601c185f78070618e601c181f18070604f201c1840b807060ef201c1826f80706141e01c18508828e2037f07e900dfc1264037f049d00dfc1284037f04a500dfc129c037f050500dfc228c037f04a300dfc127c037f04dd00dfc12d4037f017d00dfc32d4037f01b100dfc0b7c037f09c500dfc2a9c037f0bef00dfc31cc037f0a0f00dfc1184037f027900dfc1de4037f08e100dfc2844037f0a0500dfc09a40ae501b183f4806c6093201b1824e806c6094201b18451806c6094601b18270806c6093e01b1826e806c6096a01b18259806c6027601b18031806c60f0a01b180d7806c60d9a01b18463806c60f3a0bbe80d7c018c035f019500d7c05f4035f015500d7c0324035f00c300d7c1fa4035f049900d7c1274035f04a100d7c31fc035f02e100d7c3134035f0b6f00d7c23f4035f019300d7c14c4035f06bd00d7c1a94035f0b6d00d7c152c035f067300d7c1d74035f046900d7c2324035f04af00d7c0b140c7d019381708064e0f3a0193834d8064e0e960a608031c1fa400c704990031c127400c704a10031c31fc00c700cd0031c254400c708650031c166c00c701930031c1b3400c708c70031c253c00c7079d0031c018c0a41019380668064e0b36019384328064e02fa019380648064e0186019381708064e189a019384c08064e16de019380c78064e0d4a019383638064e082a046e80c7c05f4031f02e100c7c2604031f00cd00c7c1294031f04a700c7c1e94031f069b00c7c1684031f074b0596404ee019a013b83f4804ee0932013b824e804ee0942013b8252804ee094e013b8451804ee0946013b8270804ee18fe013b824f804ee09ba013b807d804ee0b72013b8354804ee09c6013b809d8063e1062018f83668063e066e018f83c4819a2027700cd009dc31fc027700fb009dc16e40277059b009dc2194027700f5009dc06440277017d009dc0324027700c3009dc1294027704a7009dc0b8402770c4d009dc2604027705d9009dc2dbc027705a3009dc2cb402770415009dc0b3c02770053009dc04ec031f013700c7c04cc031f06c700c7c1a04031f094b00c7c29cc031f05f300c7c2cdc031f069b00c7c12bc031f0419048140566087e0159825a8056609660159817180566189a015980bb8056609420159825280566094e015982828056602b2018f80c18063e08ee018f816f8063e179e018f84e28063e154e018f84dd8063e17de018f82308063e0c7e018f813c8063e11c2018f812a8063e1332018f85028063e1422018f85078063e04d2055280c1c228c030704a300c1c13840307001500c1c128403070c7f00c1c1294030704a700c1c14140307068b00c1c025c0307054300c1c0b8403070c4d00c1c031c030700cd00c1c05540307017d00c1c0654030705ab00c1c16a40307059b00c1c2c8c0307029f00c1c0aac030704e300c1c10ac03070a5300c1c0834030702d900c1c085403070aa700c1c16bc030704b100c1c1c2c0307067300c1c14c4030704d900c1c1e94030705d500c1c16dc0307074b00c1c03940d350159825280566094e015982828056611460159825180566093e015985b180566096a015986268056609320159832a80566001a0159823b80566017e0159816f8056618e6015984e280566154e015984dd8056617de015981f180566102e015983bc80566141e0159813c805660cae01598508828e2001b07ef0006c1294001b04a70006c1414001b04b30006c025c001b04b50006c3134001b00c30006c031c001b00cf0006c05f4001b07cb0006c32d4001b000d00acc0b7c02b30c7300acc2a9c02b3078900acc1de402b3018300acc31440151000d80be80036196a000d8626800360966000d804b80036018e000d83e58003602aa000d8067800360186000d83f780036094a000d825380036096a000d8451800360946000d83ff800360306000d805480036031e000d83c28003601fa000d80068056602b2019383668064e111a019383ce82efa02b3019500acc05f402b3015500acc032402b300c300acc129402b304a700acc228c02b304a300acc0b8402b30c4d00acc260402b30b6f00acc168c02b308fd00acc05640327019300d7c29e4035f0bb500d7c1d2c0d35019382a48064e05c2019385df8064e0d7e019383ce8064e073e019382ca8064e0a620193835e8064e16da0193814e8064e0ce6019383a98064e042a01938347812da031f04b300c7c0554031f0c4d00c7c025c031f07ff00c7c060c031f00c700c7c228c031f04a300c7c1bb4031f05ab00c7c16a4031f001b00c7c063c0327083100c9c1b340327088d00c9c26b40327079d00c9c00d40a41) (ReplayFast.packedGroup 3 0xb2100eac089c03ab022300eac087c03ab000100eac313403ab01d500ebc010c03af004100ebc165c03af099500ebc181c03af061f00ebc051c03af054500ebc2ed40d3101d5816380756019a01d5814c80756109201d580e28075605a601d580e88075603a6065280e8c0b4c03a302c700e8c127403a3049900e8c141403a301c700e8c074403ab068b00eac193c03ab083100eac073403ab04d900eac04fc0e1501d385d18074e094e01d383d18074e0f6e01d383308074e145a064a80e8c05bc03a302d300e8c0b1c03a3049d00e8c126403a302e300e8c0b8403a301c700e8c193c03a301cd00e8c1d5c03a304b100e8c036403a30673057d4073605c601cd81708073615f201cd811682c72038f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xba300eac073c03ab049d00eac126403ab07e700eac1fbc03ab03b900eac0f7403ab02a900eac2bfc03ab00c300eac031403ab08a300eac128c03ab049f00eac26fc03ab) (ReplayFast.packedGroup 0 0x1d780668075e018e01d782d58075e0b5201d7840e8075e053a01d7814f8210a03ab))))
def a10 : List (Nat × Nat) := [(6,0x1974ba01c50a083c01c00c005d82b813c09d04c023008203e01c00c005201f), (28,0xe283c01800bb057028413c098048810407c030), (49,0xe285041e00e004f02000bc04f02080f806002f014807803200e), (157,0x1c50a083c01c00cf05702a013c08002f813c08203e01c00c003c019), (162,0x31a07142820f0070030417c0bb04f027010004f01f00e006002f016808003e019), (172,0xe283c01c00c005d82b815009e04e826012208c02080f806001f), (193,0x6352fc87142820f007002f01760ae054027813004f02080f806001f), (199,0x6b032e87142820e004001c40dc05e027812007c03001780a404000e), (201,0x358197438a1410700278100071037017809e04801800bc04000f), (215,0x38a141078038017609e04001c40bc050027810407c03001780a403c019), (216,0xe285041e00e006002ec15c0a804f020008203e01c00c003c019), (223,0xe285041e00e006002ec15c0a804f027408203e01c00c003c019), (224,0x5d008c027813004501c00dc05e028013808804001f00e804802000a), (226,0x18d038a14106082f81760b804f027013006e02080f806002f014007c02000e), (227,0x357974038a141070027813809802f813808203e01b808803e00e), (230,0xe284001fe0ee06f02f81760b7), (232,0x6af31a0714282100078038017c0bb04f027013006f02f813808203e017808803e00e), (233,0x1ab838a0ee06f033c12204e), (234,0xc681c50a083c01820bb054828413c098048817c09c04101f00c005e01f), (235,0x6340a0830417605e01f00e806002f010007c03200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7185cf81d5a007b0545001ec0314007b0c4d001ec00f400e306cd0038c230c00e308f3034d400f60772003d81ee800f60196003d8062800f605c2003d8626800f6007a00718038807ce02da01f380b4807ce175e01f38289807ce0d8e069a801ec0ee4007b000b001ec0044007b017d001ec0334007b00c3001ec0314007b050d001ec1da4007b04e5001ec139c007b03e9001ec1bd4007b003d030f407c607ba01f18451807c6094601f18171807c605c201f18626807c60f3a01f181ce807c6074201f181cd807c6073e01f1836d807c6184601f18298807c60d9a01f18352807c60b6601f182cc807c605a201f180b1807c609c601f18339807c6055601f1808b807c60f6201f18257807c6168a01f1846a807c6089601f18585807c604f60a0280ecc129403b304a700ecc055403b302e100ecc1f9c03b301d900f8c07ac03e3054500f8c29e403e30bb500f8c21f403e3069b00f8c125403e305e100f8c0d040fc501eb83f3807ae018601eb8062807ae073601eb8246807ae007a096480ecc1f9c03b304a500ecc129c03b300c500ecc0b8403b301d900f5c151403d70a7900f5c2ed403d708f3034d407a6001601e98008807a6174601e98252807a6094e01e980e7807a6114601e98251807a6093e01e984df807a6164201e98113807a6000201e9824d807a605c201e98626807a603c201e980ef807a6008601e98020807a603d201eb8380807ae091a01eb82a2807ae112601eb8383807ae16d601eb823c807ae027e01eb85cf81fb203d30aaf00f4c073c03d308a300f4c128c03d3049f00f4c26fc03d30b2100f4c0aa403d3021f00f4c150c03d302e100f4c313403d303dd00f4c2ae403d30afb00f4c1c8c03d306fb00f4c19cc03d304b100f4c2c3c03d3085d00f4c12dc03d3041f00f4c174403d301e900f5c2c1403d7016300f5c1b6c03d7069700f5c237403d704f300f5c23940d2101e980e7807a60fce01e984f582652009b0aaf0026c0644009b01550026c0334009b00c70026c228c009b04a30026c127c009b09bf0026c2c84009b02a90026c150c009b049b0026c3134009b07bb0026c2124009b07e10026c013403d307ef00f4c1c0403d304d100f4c126403d30b0500f4c21f403d301e900f5c16ac03d705a900f5c1ffc03d7029d00f5c0a7c03d7002700f5c00ac03d7002500f5c138c03d70b0300f5c10ac03d702a700f5c083403d702ab02ce40096185a00258012807ae0cde079c80f4c150c03d308a300f4c128c03d302e300f4c0b1c03d301e100f4c077c03d301e700f4c0b4c03d3016d00f4c05bc03d3016900f4c256403d3013900f4c04d403d309ad00f4c19cc03d304b100f4c2c3c03d30b4f00f4c29dc16b501e7864580792009b00c70026c3134009b07bb0026c0334009b05430026c228c009b04a30026c013403cf05ab00f3c16a403cf081d00f3c0a7403cf029f00f3c078c03cf049900f3c138c03cf0b0300f3c10ac03cf02a700f3c083403cf02ab02ce4078e18d607e68026c0f74009b00c70026c3134009b07bb0026c2abc009b00cd0026c030c009b02a90026c150c009b08a30026c128c009b049f0026c0b8c009b02990026c0b1c009b01e10026c077c009b01e30026c1264009b0b050026c0074009b02d30026c05b4009b016f0026c05a4009b09590026c04e4009b01350026c26b4009b06730026c12c4009b0b0f0026c2d34009b0b1d0026c2d3c009b0b5b0026c058c009b04e30026c11ec009b04790026c2b24102d001d824f800760936001d8424800760fc2001d8170800760b36001d82dc8007600b6001d80f280076003a004d864580136009a01e7864e8079e09a6087c80f2c2fe409c501e380ef8078e03c201e381638078e019a01e384248078e018e01e386268078e0f7601e385d18078e155e01e382528078e094e01e380be8078e018a01e384df8078e055201e384518078e094601e383f38078e0fc601e380e38078e092a01e3843e8078e036a01e3857f8078e09c601e385fc8078e05a601e380b78078e039a01e381ae8078e06be01e3823c8078e0aa20a2c80efc0afc03bf077900efc29ec0d4901b580f0806d603be01b480f0c129403c304a700f0c20c403c306cd00f0c1e2415f501df81718077e05c201df80b68077e02d201df84ac8077e027201df84798077e026a01df834d8077e0d8e01df806c819ba036b02e100dac166c036b005d00dac06d403bf040300efc1da4129d01b58171806d605c201b58096806d6027201b58479806d6026a01b5834d806d6135a01b5835e806d60cde01b5806d819ea01ff02a9007fc088c01ff021f007fc089401ff0221007fc150c01ff0001007fc228c01ff04a3007fc127c01ff049b007fc0b8c01ff02e1007fc313401ff02e5007fc005401ff0097007fc31fc01ff07bb007fc212401ff05ab007fc16a401ff059b007fc16e401ff07e1007fc0e9401ff029f007fc0ec401ff02ab007fc0a9c01ff020d007fc10b401ff0561007fc158c01ff02cf007fc06d401ff01b9007fc220c01ff09ab007fc15dc01ff0521007fc13ac01ff02b9007fc21f401ff00ff00efc134403bf041300efc20740be901d5815480756007201d5811180756043e01d580e7807560a8601d5800080756053201d5862680756093a01d5832680756093201d583f78075603aa01df800a8077e038a01df80eb8077e02e601df80ba8077e02e201df809e830fa03ab01cf00eac127403ab049900eac1f9c03ab07ef00eac0ee403ab03dd00eac0aa403ab0aff00eac032c03ab00c700eac031403ab08a300eac128c03ab049f00eac26fc03ab0b2100eac087c03ab054300eac000403ab02e100eac313403ab0ba300eac075403bf07cb00efc075c03bf01d900efc151403bf087d00efc125403bf07e300efc0efc03bf060900efc077c03c30baf034c4077e080e01df85d18077e0fce01df80668077e018a01df85da8077e11e601df85c28077e0c5a01df858f8236a03b307e700ecc030c03b300c500ecc181c03b3039b00ecc00f412c9) (ReplayFast.packedGroup 3 0x1f18236807c60bc20c128038c150c00e302e30038c0b8400e30c4d0038c1e7400e3039d0038c0e7c00e306db0038c181c00e3070f0038c14c400e306bd0038c1b3400e306a50038c204c00e305c10038c0a7c00e302ab0038c19cc00e305410038c0b1400e304af0038c083400e302cd0038c10bc167d003d80aa800f6189a003d8557800f60ffe003d8063800f60f96003d85d1800f6094a003d8253800f6019a003d8065800f60186003d8451800f60946003d824f800f6137e003d8590800f60552003d824d800f607ba003d80ec800f60932003d8582800f603e2003d82a2800f610fa003d801e801c609a600718462801c61706007183f0801c60f4e0071840b801c60ef20071826a801c60a1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d8065800f6018e003d8061800f6018a003d80e7800f61146003d8251800f6093e003d84df800f61642003d8154800f6044e003d810f800f60442003d8000800f60936003d814c800f6189a003d807f800f6155e003d85d1800f6009a003d80f4800f6007a01f183f7807c60e0201f18582807c600e201f182a2807c6112601f18383807c6111e) (ReplayFast.packedGroup 0 0x3d80c8800f6030e003d80be800f602aa003d8084800f6019a))))
def a11 : List (Nat × Nat) := [(14,0x32e98d8bf21c509704601a80c105f02ec13806e01f00e006002f01680a004001f00c804802000e), (18,0x65d2bf07140b405401b807c02e00a), (30,0x32e87142820f006082ec1520a104f026012204101f00c005e01f), (56,0x32e871425811c08003c01c00be05e02ec08203c01800b403a005), (218,0x32e955038a17009704701e00e0040017c09003e01800bc05a02000f807403200e), (234,0x18d038a14107802ec15c0a9050827813009102080f806001f), (236,0x32e974038a141078038015809c04c02000bc04801e00e005e02000f806402400f), (239,0xcba1c507003540be01f), (240,0x197438a0f007001c00be01f), (241,0x65d2e8071413801f00d806402e012), (242,0x6362fc84b81a80c105f02ec0dc03e01b00c005e00e), (243,0x32e98d8bf25540e284b81a80c105f02ec0dc03e01800bc05a00e), (245,0x174028209c04c0114078038010007c01e005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e1001fc0784007f01df001fc00fc038f049900e3c1374038f01b500e3c05b4038f016900e3c2564038f020f00e3c04e4038f013500e3c056c038f011700e3c211c038f0afd00e3c21c409e901b5837380792007f01df001fc0784007f02c7001fc1294007f04a7001fc0334007f0849001fc2e8c007f0aaf001fc031c007f0c4d001fc1eec007f0187001fc05f4007f00c5001fc228c007f04a3001fc127c007f0b63001fc0b84007f07e7001fc1f8c007f01c7001fc1254007f087d001fc06d4007f003f00e9c138c03a70bf900e9c10ac03a702d300e9c05b403a7016900e9c07dc03a70af900e9c256403a7075700e9c083c03a701170438400fe019a003f8424800fe155e003f8063800fe189a003f83dd800fe030e003f8451800fe0946003f824f800fe16c6003f82a1800fe05c2003f832a800fe0cae003f801f8074e02da01d380b48074e12b201d381078074e027201d3809a8074e02b601d3808b8074e108e01d3857e8074e10e204f4801fc031c007f0c4d001fc1eec007f00cd001fc2124007f07e3001fc1254007f087d001fc1f9c007f03e5001fc05f4007f00c3001fc0314007f059b001fc16e4007f02ab001fc074c007f042d001fc1564007f0519001fc0b44007f0295001fc1694007f0635001fc014c007f003f04b24074e077201d381f28074e018601d380628074e189a01d381068074e169601d3814f8074e052601d382468325203a300cd00e8c212403a3054300e8c313403a301d700e8c082403a3064f00e8c10ac03a301d100e9c166c03a705b900e9c0aac03a702a700e9c2f0403a70b4b00e9c080403a70423029440746058e01d181698074603a201d380e98194a0423059b0108c16e4042302ab0108c2f04042308eb050240826058e0209824e808260caa0209824c80826019a02098424808260a9202098355808260dce020980e380826162e020981698074a028308a300a0c128c0283049f00a0c2d8c028302e300a0c0b8402830c4d00a0c0b9402830b1500a0c082402830141032640826018e02098626808260942020980c180826012e0209824c80132028300cd00a0c2124028300c700a0c1bb4028307bb00a0c030c028300c500a0c150c028302e100a0c1274028301d700a0c12640283065500a0c04f4028301410104c1f9c041307e30104c1f34041303b90104c1254041304d90104c21f4041308310104c314c041301710104c00fc0413059b0104c1234041306350104c0eac1929003d801c800f6044e003d8111800f6043e003d8110800f6039e003d8000800f61146003d8251800f6093e003d824d800f6189a003d8154800f6137e003d8590800f6007a020980f88082609420209825280826094e020982828082603aa02098060808261602020981ec8082607be020983f7808260932020982708082609c6020982158082603ee020980fe8082604120211814b80846002a021185d18084604220215844980856172a021585b580856049e021585fa80856163204b68108c002c042300110108c0054042302970108c0b8c042305450108c146c0423079d0108c262c042305310108c314404230a930108c19cc04230b970108c12dc042304490108c2a841575020980fe80826114602098251808260fde0209824c8082609c60209821580826189a020980ff8082617460209810580826041e020980fd8082600f2020985c48082605a602098104808460d9a0211817c80846060602118187808460f32021185cc828b2041304a50104c129c041305050104c1a2c041309fd0104c3134041302090108c05bc04230b990108c2d44042303050108c096c0971020f809f8083e0272020f809a8083e135a020f83398083e0962020f842e812da04170ba30105c1a94041702f70105c0c040417030b0105c1e6404170a3f058c4082617460209825280826094e02098282808260d16020981698082602de020984bf80826169e0209852b8082605f60209858c8233a03ff04e300ffc025c03ff0c7f00ffc07ec03ff007905fc407f605c601fd8170807f614ca01fd8114807f60456052c80fdc138c03f7042b00fdc150c03f705ab00fdc16a403f7029d00fdc0a7c03f70b0300fdc2bac03f7020d00fdc117c142d01f78171807de05c201f78117807de045a01f782f58265a03e30c4d00f8c127403e3064d00f8c126403e30aff00f8c1fbc03e307e700f8c0f7403e30b0100f8c0ee403e30aaf00f8c005403e301d500f8c141403e309f300f8c2b7c03e3065f00f8c1dec03e307a300f8c1edc03e30a1500f8c218c03e3050100f8c07a403e3004700f8c011403e3007900f8c054403e3084900f8c1f8c03e3049500f8c21f403e301f100fbc130c03ef01f500fbc1ecc03ef08f300fbc1a6403ef05d700fbc264403ef001f00fbc048c0f9901f58323807d609fe0bfe80f8c2abc03e30bcf00f8c150c03e3019f00f8c066403e3017100f8c2ffc03e30b0f0509407a60a0a01e983db807a610c601e98280807a60dda01e982d4807a6005607cc80eac2a9c03ab0b1b05f7400f60072003d80e7800f61146003d8251800f6093e003d84df800f61642003d8154800f6044e003d810f800f60442003d8000800f6189a003d8062800f60186003d8063800f60196003d80aa800f60322003d80ea800f60942003d801e807a609c201e9824c807a615fe01e983f7807a60fce01e98038807a607ba01e981dc807a603d201f18026807c616f601f180f8807d6174601f580f9807d60a4201f58445807d614f201f5847981a6a03e706110003407c6114601f18251807c609c201f1824c807c6189a01f18527807c6111601f18446807c614f201f18479807c6033e01f182ee81a6a03d3054300f4c025c03d301e100f4c077c03d30aaf00f4c03fc03d3053100f4c1a9403d3067300f4c04fc03d30a7b00f4c2c3c03d301630392403fe03be00ff804b803fe094a00ff8253803fe0f1200ff840b803fe0c6600ff857d803fe0e4600ff85cf803fe096206728026c1eec009b05ab0026c078c0b51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x141830f8050607e6014181fc80506028e0141833c81a62007f00c7001fc228c007f04a3001fc127c007f0b63001fc150c007f0c4d001fc0504007f003f00e3c1384038f064d00e3c1264038f04a100e3c0134038f00ff00e3c077c038f053100e3c1a94038f067300e3c083c038f013f00e3c29ec038f09190587400fe0282003f8063800fe0a86003f8451800fe0946003f8626800fe03a2003f8250800fe007e01c780268071e103a01c782d58071e0b5201c7824c8071e09c601c7814e8071e053e01c782158071e134e01c785758071e041a01c780fb8071e08be0a02801fc0334007f0849001fc2abc007f00c7001fc3134007f07bb001fc061c007f08a3001fc128c007f049f001fc2d8c007f) (ReplayFast.packedGroup 2 0xe8c102403a3040700e8c2e8c03a30aaf00e8c055403a300cd00e8c178403a3069900e8c2e1403a3085d05394071e080a01c7852e8071e068a01c7862882e82028f0549049f40506039e014183f3805060772014181f28050605c20141862680506008601418020805060e2e0141855c80506132a))))
def a12 : List (Nat × Nat) := [(30,0x1c507802ec15c0a9050827813009102080f806001f), (31,0x71428210007803801820be05e02ec1700b005702a013c09c04c024408203e018007c03200e), (38,0x1974ba01c508f02700bc03e010007c03200e), (127,0x1ac0cba1c508003801820bb057017c05c01f), (160,0x174038a11c08c03801820a1048817c09004101c007c03200f), (163,0x71410004101f00f006e032018009803e019), (218,0xc6c5f909703501820be05d81b807c03001780a403e00e), (227,0x2000f007203801a80c105d82dc15c09e04001bc0c005e027010407803801800bc046004), (232,0x7142820f003881a40c205e02700f806002f014808c04001d), (234,0x1bb438a0f0070030417c0bb04f0270102041), (244,0xdd81c508f013c07c02000f807403200e), (248,0xc681c50a003c01c00c105f02ec15c09e04e026008203e01e00c005001f), (249,0x25811c01e00c005a02000e805001e00b), (250,0xe8055409703901c0064030013c07c03001780b401c004), (251,0x7141ca0bc05c02c8138098), (253,0x31b17e438a11e072030417c0bc05d82a40bc03e01b008003e00e), (254,0x1c506a830415209803c0104060018), (255,0x65d31b17e438a0f007203801a80c105f02f01760a902780f806c030017808003e00e), (261,0x197438a10007803901c00d406082601220780300138082018), (263,0x197438a078030817c09c01f), (264,0x6340e284b81a80c105f02ec1700b205702a00dc04101f00c005e00e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x101832680406093201018250804060fce010182528040607ca01018253804060182010180ea8141200af08a3002bc128c00af049f002bc2d8c00af0227002bc087c00af02e3002bc0b8400af0c4d002bc00fc00af0aaf002bc2e8c00af00c1002bc0f9c00af03e5002bc1f9c00af0499002bc137400af049d002bc128400af0043002bc015c020300e30080c0afc02030a690080c1de4020302290080c08ac0203044d0080c112c020306cd0080c0c8c020303210080c2b3c02030a990080c2b2c0203015b05474038e114600e382518038e093e00e381f28038e0fce00e3826e8038e093200e385908038e07ce00e3858a8038e07a600e381e88038e155e00e381138038e043e00e381108038e0a8600e381718038e05c200e386268038e01c60101829880406161a0101833980406161e01018584812ba01c707e70071c126401c7049d0071c128401c704a50071c129c01c705050071c1a2c01c70ba30071c2abc01c708a30071c128c01c70c4d0071c12a401c708170071c1a6c01c704bb0071c2e7c01c70b190071c038c020308310080c0cb4020308cb0080c2c1c020301170080c279c020301210080c05fc135900e383f38038e093200e3824e8038e094200e382528038e094e00e382828038e0d1600e386268038e116e00e385d38038e119e00e380ad81df200af07e7002bc126400af049d002bc128400af04a5002bc129c00af0505002bc228c00af04a3002bc1a9400af054f002bc230400af04d9002bc074c00af0327002bc1e9c00af0a15002bc145c00af017b002bc1b9c03c9004383f38010e09320043824e8010e0942004382a18010e03be004380218015e027e0057809c8015e026a005785878015e0ce609ac8021c1f9c008704990021c1274008704a10021c1294008704a70021c1414008706a50021c1364008703290021c1e240087054b0021c2c6c00870723056e400fe1146003f8251800fe093e003f85b1800fe05c6003f8170800fe189a003f8172800fe162a003f8060800fe14ce003f80ea800fe10c6003f8282800fe13e6003f8280800fe094e003f83bd800fe094a003f8250800fe093a003f80f8800fe0932003f83f3800fe0772003f80f4800fe008e003f8022800fe00ae003f803c800fe020e003f8424800fe0fc6003f824a800fe10fa003f864a800fe004e003f830f800fe0c6a003f834c800fe075a003f8493800fe0f3e003f807180402002f08a3000bc128c002f049f000bc00f4002f0b63000bc00e4002f0227000bc088c002f021f000bc0894002f0221000bc073c002f0001000bc0b8c002f02e1000bc3134002f00c5000bc030c002f0155000bc061c002f003f000bc071c002f04e1000bc1934002f0499000bc1954002f04a1000bc1f9c002f04a5000bc0f94002f03b9000bc129c002f01eb000bc2dec002f0505000bc0754002f00170021c2e8c008700430116c1ffc045b021b0116c085c045b0a690116c1de4045b02290116c08ac045b08a50116c1b34045b010f01b04086e0c9a021b82508086e0d4a021b84458086e0d36021b82908086e004e061e800bc1934002f04a1000bc1384002f0499000bc293c002f0017010dc222c0437088d010dc29e4043708d9010dc17840d3501c780008071e007201c780e78071e044201c781128071e043e01c781118071e044e01c7801e8071e007e01c780c38071e02fa01c780aa8071e019201c780638071e018601c784518071e094601c7824f8071e16c601c7824d8071e05c201c786268071e002a01c785578071e174601c780e38086e0942021b82528086e094e021b80e88086e0932021b826e8086e0086021b83e58086e0436022d843e808b6045e022d80e9808b6045a023181f3808c607ca02318382808c6118a023185c1808c61636023183d3808c60d36023183ab81d2a045f02e30117c0b84045f07790117c08a4045f022b0117c2f64045f06a50117c2e0c045f05e1060a408b602aa022d8626808b6155e022d83ff808b6094a022d8253808b61746022d80be808b61146022d8251808b6093e022d824d808b603a6022d810b808b6118a022d85c1808b609a6022d834d808b6116e022d83f0808b60df6074e810dc002c04370011010dc151404370741010dc1afc0437039f010dc2414043702a7010dc16540437029d05814085e02aa021780618085e018a021781708085e189a021781dc8085e04120217810a8085e0252021785b2811a2042b0b8f034d4082600560209809181c3203a704a500e9c129c03a7050500e9c2e8c03a70aaf00e9c1a9403a708c100e9c136403a704a900e9c1e9c03a7081700e9c1a6c03a704d500e9c285403a7067300e9c20c403a704bb00e9c2e7c03a7051700e9c2c6403a7051500e9c056c096d004382528010e094e004385d18010e155e004382a18010e05c2004386268010e008601d380f08074e03be01d3855c8074e0e4601d3857d8074e0ce601d382588074e161e01d3842e8074e096e01d380ad8074e124201d383cb8074e0d3601d3808b81a9203a304a500e8c129c03a3001500e8c2e8c03a30aaf00e8c055403a300c300e8c031403a301cf00e8c0b8403a30c4d00e8c1f9c03a3014100e8c0f9403a303b900e8c07ac03a3054500e8c29e403a30bb500e8c1a6c03a3012900e8c2d9408d101c780008071e007201c780e78071e044201c781128071e043e01c781118071e044e01c7801e8071e007e01c7800a8071e174601c785578071e001601c780668071e019201c780638071e018601c780628071e114601c782518071e093e01c785b18071e05c201c786268071e093a01c7824c8071e0caa01c783f38071e07ca01c781dc8071e03d601c7864a8071e028201c783e58071e10fa01c7824a8071e0fc601c781dd8071e077a01c781e08071e080e01c782048071e0a1a01c782da8071e028e01c783278071e085601c780fb8071e03a201c7861d8071e0f6e01c680e8c2e8c03a30aaf00e8c055403a300c500e8c0b8403a301d100e9c18b403a7012900e9c2d9408d1) (ReplayFast.packedGroup 3 0x49d0021c1284008708a30021c128c008701e10021c077c008701d30021c06d40087020f0021c04e4008701350021c05b4008701690021c056c008708470021c2bf400870a7b059b4005e1146001782518005e093e0017801e8005e16c60017801c8005e043e001780e78005e00020017824d8005e05c6001781708005e189a0017800b8010e02020043802b8010e002a004385578010e0182004381f38010e07ca004383f38010e008600e3824c8038e093a00e382508038e024200e38071805ee0ef2017b8114805ee0456017b85c1805ee181e05448090c1f9c024304990090c1274024304a10090c1a94024303170090c1e74024307e10090c1c6c0a8901018451804060946010186268040609c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2780be8009e02aa002780668009e018e002783f78009e09320027824e8009e0942002782a18009e1146002782518009e093e0027824d8009e1092002783f08009e09a2002780218009e0ffe002782d58009e0b520027814e8009e053e00278013800ae0056005780128015e09c6005785818015e0856005781538015e041a00578155816720087) (ReplayFast.packedGroup 0 0x2781f28009e189a002780608009e030e))))
def a13 : List (Nat × Nat) := [(11,0x1c507802ec15c0a104f026012204101f00c003e019), (19,0x1c508003c01c00c105f02f0176098040013808203e01c00c005e02900f807403000e), (31,0xe285001e00e006082f81760ae0540278138098027810407c030017807c03200e), (232,0x1974ba01c50a083801820a104c0244082038017807c03200f), (233,0x197438a17008003c01c00d406082ec0c004e02080c005e029), (260,0x4700c205b020807c03a019), (266,0xcba1c508c03500c205a02a0130090038010007c032014), (267,0x197438a14106a02000c205e02a012008203c01c007c03a019), (269,0x38a11c07002b80c004801e00b804001f00e805000c004), (279,0x65d2e9155438a16007803801aa09c0400178090020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398251800e6093e00398171800e6094a0039863f800e6012e00398253800e60b56003982d4800e60a0a0039826c800e60f1a00398600800e610fa0039801b800e6092a0039807481c62006f078d001bc1294006f04a7001bc0b84006f0801001bc2adc006f03f7001bc0ff413590027821f8009e05620027832a8009e0cae002782148009e036e002783578009e0c0a002784d28009e0e3e002782c58009e08ba002781038009e040a002784418009e13a6002785018009e0c06002782418009e0896002781258009e1422002782ae8009e04a6002781428009e140a00278137815ca002f0543000bc0004002f08a3000bc128c002f049f000bc126c002f02e1000bc0a64002f0c4d000bc00e4002f01cf000bc0884002f021f000bc089c002f00170013c1fa4004f07090013c1c0c004f08550013c1264004f03dd0013c0f94004f049d0013c1384004f04a10013c1294004f04a70013c1414004f01d50013c0304004f00c50013c030c004f01550013c05f4004f0027001bc00f4006f08d9001bc0104006f0b7b001bc015c006f0043001bc1ae4006f06bb001bc038c006f0c09001bc16fc006f039d001bc00dc168d00e381d78038e074e06348038c20bc00e301290038c172c0a41005784518015e09460057824f8015e0936005783818015e07ca005781ee8015e189a0057810f8015e0fd20057824c8015e093a005782508015e094a005782538015e0a0a005780ea8015e0182005780618015e044e005780be8015e007a0057846c8015e019a005780628015e0a86005781718015e05c2005781728015e0032005782868015e00ae00718298801c60d720071835e801c60d9a00718339801c61816007184c0801c6021a0071829e801c60eba007185b8801c6035e00718569801c605ba0b0e802bc1e7400af069b002bc302c00af03b7030f4010611460041825180106093e0041824d801060e06004181f28010607ba00418626801060fd20041824c80106093a0041825080106094a00418253801060a0a004180ea801060182004180618010609c2004180be80106007a0041846c801060322004180aa80106019a00418062801061092004183ef80106092a004180208015e0086005782988015e0d720057835e8015e0d9a0057843e8015e009e005786238015e0ce6005782a18015e00ae007180b7801c60a2e00718587801c60256083a802bc1b0403c9004f84178013e0a6e004f828b81a1a008704a50021c129c008703e50021c0b8400870c4d0021c12a4008707890021c205c008707790021c13540087069b0021c12ec00870b9f0021c2d94008706850021c2c64008700f10021c1d8c16e50041815480106019a004183f48010609320041824e80106094200418451801060946004182708010618fe00418031801060b720041856a801060d5201e4801ec1fa4007b0499001ec1274007b04a1001ec1294007b04a7001ec1414007b06a5001ec0cdc007b0339001ec1364007b0041001ec28541279002784518009e09460027824f8009e0936002783818009e07ca002783848009e07ba002786268009e0fd20027824c8009e093a002782508009e094a002782538009e0a0a002780ea8009e0182002780be8009e0196002780618009e018a0027842a8009e05c2002785828009e00e200278013800f616f6003d80f9800f60a42003d83f9800f6118e003d8479800f61836003d8236800f61122003d84bc82e8a004f07e90013c228c004f04a30013c127c004f0b050013c126c004f07030013c0f94004f07090013c0f74004f0c4d0013c1264004f049d0013c1284004f04a50013c129c004f05050013c0754004f00c10013c0644004f00cd0013c0314004f08550013c150c004f08490013c1f7c004f04950013c009c007b0ba3001ec00ac007b08f3001ec1a6c007b0c47001ec1a7c007b0531001ec1ae4007b06bd001ec19cc007b087d001ec079c007b016f001ec145c007b0b0f001ec04ac1075002b83f4800ae0932002b824e800ae0942002b8252800ae094e002b8282800ae0d4a002b819b800ae0672002b83f9800ae09b2002b83d3800ae142a002b828b819ea004f08a30013c128c004f049f0013c126c004f03e50013c1c24004f03dd0013c3134004f00c10013c0334004f08490013c1f7c004f04950013c1fa4004f0b050013c05f4004f01550013c030c004f00c50013c1264004f049d0013c1284004f0c7f0013c009c005708f30015c00ac007b05dd001ec1a6c007b0c47001ec1ae4007b087d00f3400ae0fd2002b824c800ae093a002b8250800ae18fe002b82dc800ae1146002b8251800ae093e002b8582800ae009e002b856a80792004f07e90013c1264004f049d0013c1284004f06a50013c047c066d0017801c8005e044e0017810f8005e0442001780e78005e0002001784518005e09460017824f8005e0936001781718005e05c20017814c8005e189a0017801e8005e16c60017800b8009e0fde002783808009e09320027826e8009e07ca0027824e8009e09c2002782508009e094a002782538009e0a0a002780ea8009e0182002780628009e018e002780648009e02aa002780be8009e030e002780c18009e174600278013800ae0056004383e58010e0082004380218015e0a620057835d8015e0d9a005783398015e0fc2005782f08015e09a20057843e8015e0a8a005784c58015e0742005781cd8015e01ba005783ac8015e0b9e005786228015e0b62005783548015e096e005781678015e09c6005785348015e173a005782578015e0a86005781718015e161e0057816e8015e16160057858c82a8a008707ef0021c12640087049d0021c12840087079d0021c1a6c008705450021c1784111d00418352801060ef201d28015c2e8c005707ef0015c12640057049d0015c1284005703e50015c228c005704a30015c127c0057049b0015c0b8400570c4d0015c0104005701df0015c1234005701d30015c15140057013f0015c224c00570b6b0015c1fb4005704790015c1544147d) (ReplayFast.packedGroup 3 0x4381718010e0ef2004383cc8010e10fe00438549815b2008307ef0020c0f7400830c4d0020c02f4008303d10020c0f1c008309b10020c20740083086d0020c01140083008f0020c24ac008300890020c045c008302a70020c0e040083026304b8400f61062003d826c800f61786003d8282800f60ada003d8330821fa0073007f001cc20c400730a8b001cc00540073007d001cc12d4007302e3001cc3134007300c3001cc031c007300cf001cc1eec00730039001ec1284007b09cd001ec1274007b07bd001ec06dc007b0499001ec193c007b07ef001ec0254007b081d001ec1edc007b0ac50431400e6002a00398626800e6018e003983dd800e602aa00398084800e60d9a00398418800e61146))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b50013c0ac4004f02e30013c1264004f06550013c195c004f00270020c10a4008301b70020c1abc008306050020c26940083071f0020c1174008308830020c280c008306030020c10ec0083003d0020c04f4008300430020c12840083064f0020c010400af02df002bc2f3c00af00e9002bc301400af019b002bc067400af0505002bc26340719) (ReplayFast.packedGroup 1 0x4f00390013c01fc004f06cd0013c2a2c004f00150013c01ec004f007d0013c10fc004f))))
def a14 : List (Nat × Nat) := [(11,0x7141e00bb057028413c098048810407c030), (19,0x5f80e283c01c00c005d82b813c09d04c024411804101f00c405e01f), (21,0x1c509703c01c009e03000f806002f016807801c004), (27,0x702358197438a16004001840bc04f010007c036017), (28,0xe285041e00e006002ec15c09e04e826012204101f00c405e01f), (30,0x38a0f0070033c16009104602200e0060), (33,0x6b032e87141c80cf0580244118088), (39,0x3ab1c0caa81c509701c409a03e01800bc05200e), (56,0xaa81c508e018409a03c0100074028006), (113,0x47007802000e806401e00b)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe30044c1dc40113039d0044c0e6c011300db0044c123401130b470044c2acc0113073b0044c1dfc0113011b0044c0ff4011303f70044c23940b750057800b8015e170e005780e48015e0932005780e58015e0fce005781f28015e189a005783f78015e07ba0057805f8015e02fa005780b88015e05c2005780618015e0772005784bc8015e011e0057825a8015e0a86005780008015e0de60057802b802260caa0089804481d6a011f02e10047c3134011f07b90047c1a64011f00ef0047c03c41565008980b88022602fa008984c080226032a00898066802260192008980628022609320089828280226176a0089846080226165a0089826c80226142a008982ec8022617ee00898343802260cae0089824680226087a0142802bc2e1c00af0171002bc072c00af01c9002bc126400af07e7002bc0f9400af0c4d002bc1fbc00af03dd002bc02fc00af00cd002bc166c00af02ab002bc0b8400af00c3002bc05f400af03b9002bc25e400af00570044c1ee4011306990044c0b440113092f0044c1ad40cad005785c38015e02e2005780e58015e03920057824c8015e0fce005781f28015e189a005783f78015e07ba0057805f8015e019a005782cd8015e0556005783798015e054e005780be8015e05c2005784c08015e0d4a005780658015e018a005781518015e0a86005781718015e0a0a005785da8015e11820057826c8015e142a0057802b802260cae008980db8022618820089821e8022605c2008981cd8022603f2008980e4802260932008983f38022607ca008980e580226096a008980d980226189a00898357802260e26008980de802260372008984428022615a20089859280226053a05c2802bc05c400af059b002bc0b8400af0981002bc1fbc00af07e7002bc0ee400af03e5002bc0b8c00af0c4d002bc188400af067b002bc016c00af039d002bc036c00af048d002bc1b6c00af0b47002bc2acc00af0163002bc04bc00af03fd02874009e0556002780b88009e05c2002784c08009e01ea002782ec8009e0b46002781688009e082a002782088009e0d6a002784288009e0cae0027831081a62002f0001000bc228c002f04a3000bc0b8c002f00170013c0ac4004f0027002bc1fa400af0499002bc25ac00af084f002bc29f400af049d002bc138400af0429002bc10f400af04b5002bc15f400af04a1002bc01fc00af071f002bc06b400af06cd002bc220c00af09a500214009e002e002785458009e0002002784518009e0946002786268009e004e0057805c8015e039e0057853e8015e15120057805a8015e0fde005783f38015e1062005783668015e07720057801c8015e0c9a005784468015e06d6005782508015e027a005783c68015e094a005783ce8015e0f12005783bc8015e094e005785df8015e009a005780238015e008a005780a88015e0412005782ee8015e0e9e0214801cc1f9c007303b9001cc2a2c007302e1001cc0b8c007302e5001cc02d4007300b9001cc313400730a81001cc00540073049d001cc1284007304a5001cc029400730c7f001cc025c00730789001cc1de4007304a7001cc011c00730045001cc041c00730151001cc1414007304d9001cc082400730773001cc1e340073074f010a4009e002e002785458009e0562002780008009e1146002782518009e05c60027825a8009e0afa0027821f8009e035a00278013800e609c200398326800e6093200398250800e60fde00398252800e6012e00398253800e60a0a0039801c8015e1506005784fd8015e12da005783668015e111a005783c68015e134a005783ce8015e0ef2005780218015e177e0057801a8015e05be005785e78015e1372005784e28015e17de005786288015e17d2065c801ac0a44006b064d001ac1284006b06cd001ac1e64006b079d001ac228c006b04a3001ac2234006b0831001ac0f74006b0c4d001ac0104006b00bd001ac0f44006b07d7001ac007c006b001b001ac26b4006b0491001ac1484006b01a3001ac00d400af0363002bc04540901004183c4801060f3a0041825280106094e004180aa80106171a004183a781a6a00730027001cc1934007304a1001cc1294007304a7001cc1414007308a3001cc128c007304e1001cc1264007307ef001cc0f7400730a8b001cc025c0073043f001cc12d4007302b1001cc0b8c00730c4d001cc03a4007300390020c02f4008303d10020c0f8c008306570020c10a4008301b70020c1abc008309a50020c1c7c0083065d0020c07b4008308830020c26c400830a030020c010c008306030020c14c4008306cd0020c1a940083043b0020c19cc0083010d0020c12dc00830117033f400e60c9a00398250800e6094a00398253800e615160039804b800e6114600398251800e609c20039824c800e60fde00398158800e605c600398626800e6018600398063800e6019e003980aa800e60f9600398054800e618b2003984e7800e612e600398418800e60d9a003983c6800e60bba003983a781a6a004f04b50013c2a2c004f02b10013c228c004f04a30013c01f4004f007b0013c01fc004f00150013c20c4004f06cd0013c00e4004f00270020c1274008304a10020c1294008300970020c205c008307790020c010c008304a70020c14140083099d0020c136400830041002bc0b7c00af09c5002bc2a9c00af0bef002bc274c00af0c51002bc2f9409c500418366801060f1a0041841880106094a00418253801060cee0041814880106096a004183cc8010610fe004183bc80106102e004183ce8010611460041825180106093e0041817180106189a004180208015e16c60057838c8015e05d60057805e8015e092a005781e88015e10fa005783eb8015e003e0057800d8015e135a005782488015e0a42005780d18015e006a005781a88015e022a04808020c0a44008306cd0020c12a400830c4d0020c069c008308830020c14ac008304bb0020c0904008305470020c0bb4008303dd0020c1774008309310020c04540083014d0020c0f440b31) (ReplayFast.packedGroup 3 0x690044c148401130b470044c0e6c0113015d0044c29ac0b790057800b8015e0396005780e48015e0932005783f38015e07ca005786268015e0fde005781ee8015e017e005780668015e018a005785c38015e00020057802b802261062008984618022611a20089826c802260a0a0089832f802260ef6008983d1802260ee2008983238022609fe00898379802260b3600898646802260a42008981d88022607560634802bc005c00af01cb002bc072400af0499002bc1f9c00af03e5002bc313400af07ef002bc0f7400af00bf002bc05f400af00c3002bc031400af03b9002bc2e1c00af02a3002bc150c00af0001002bc0b8c00af02e1002bc05c400af0979002bc023c00af0bb5002bc015c0113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5383f18014e092a005380628014e0546005383798014e0b36005381538014e191a005382088014e082a005385a48014e00b60053832a8014e0eb6005383558014e00a600698539801a6085600698109801a60e760069821c801a6053a0200802dc0aac00b702d1002dc0ee400b703e5002dc313400b702a9002dc1ad400b70657002dc016c00d3) (ReplayFast.packedGroup 0 0x14e0932005381f28014e189a005381ee8014e017e005380668014e0a1a))))
def a15 : List (Nat × Nat) := [(11,0x38a0f005d82b814209e04c024408203e), (19,0xbf01c50b8038019e0bb0548244100071030017c09e04801800bc056027), (26,0x1c5078030015c09104482000e006102f014008203e017007c03200e), (28,0x1c08d605d00e283c01c00c104f027008203e01880bc03e019), (32,0x1c08d6065d2aa071428208003081780a003e010007c03200e), (41,0x6af31a17e01800bb057027c12208003881b80da069032018409004502080f8074030017807403200e), (43,0x18d0bf01c507802ec15c0a104c024410006002080f806002f), (71,0xd5c5d00e285c013809804001c40dc04f024010407c030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16383b88058e128a0163849e8058e14be016382d18058e0fe2016384448058e1806016381678058e0876016382148226a02bb0c4d00aec0b8c02bb04b500aec129402bb04a700aec141402bb010700aec11dc02bb017d00aec033402bb0b8700aec31fc02bb02a300aec150c02bb08a300aec128c02bb049f00aec126c02bb059b00aec16e402bb011b00aec0aac02bb015d00b1c058c02df070100b7c05bc02f7083100bdc1b3402f7078900bdc1e9c02f7077900bdc1e3402f7066900bdc131c02f70bfd00bdc179c02f7031300bdc048c02f708df0265405be0556016f8626805be08ee016f80be805be02aa016f8062805be094a016f8253805be096a016f85c3805be05c2016f84c0805be021a016f8237805be08d6016f8405805be082a016f8208805be0d02016f8363805be02de017b8471805ee17f604b080b7c1de402df081700b7c2e1c02df054300b7c0b8402df021900b7c05bc02f7069b00bdc255c02f700e500bdc28ec02f709770257405be0252016f8078805be02c2016f83c5805be095e016f814f805be04f2079a80b1c313402c7047700b1c055402c704a500b1c129c02c70b8700b1c31fc02c7016300b7c20c402df06cd00b7c1e2402df078d00b7c19a402df05dd00b7c1d3c0d35016381538058e0556016386268058e08ee016380668058e0a1a016380ca8058e030e016380be8058e02aa016382528058e094e0163825a8058e170e016382a18058e05c2016384c08058e021a016382378058e08d6016384058058e082a016381678058e0822016383408058e0d8e0163840b8058e0ef2016380b1805be02de017b8416805ee0cd2017b83a5805ee0bba069a80b7c281c02df041900b7c106c02df067100b7c0cc402df090100b7c086402df08df00b7c2dd402df0a0f00b7c12dc02df0a0500b7c09d402df087300b7c0a0402df0a0300b7c08cc0af1016386268058e08ee016380be8058e05c2016384c08058e0d8e016383ce8058e07ba016380618058e018a016382528058e094e016381f28058e0772016386468058e00b60163808f8058e143e016382fc8058e07da04ec80aec129402bb04a700aec141402bb0c7f00aec0b8402bb06a500aec230402bb04d900aec285402bb083100aec251402bb093d00aec1e9402bb04df00aec137402bb053f00aec0b440d690057800b8015e03960057825a8015e0392005785c38015e0546005782a18015e0002005786268015e0932005783f78015e0fce005781ee8015e07ca0057807a8015e00ae015d8250805760236015d83c28057601f6015d809080576182e015d83788057616ee015d809481a6a025f03b90097c0b84025f09790097c17840d350121825280486094e0121835280486176a012183ce81dc2023707e7008dc0f9402370c4d008dc1fbc023703dd008dc02fc023700cd008dc31fc0237050d008dc1f8c02370495008dc166c023705b9008dc046c024300890090c20c402430c8d0090c3134024303e50090c0f74024300bf0090c03140243005b0090c1294024304a70090c05f4024302e10090c26040243010d0090c11bc0243046b0090c305c024304150090c10440243079d0090c2d240a41011b82528046e094e011b83528046e176a011b83ce802d201eb07e7007ac0f9401eb0c4d007ac0f7401eb00bf007ac033401eb04b5007ac2e1c01eb02e3007ac040401eb050d007ac1f8c01eb0495007ac03d402370107008dc1414023709f3008dc1dec0237087d03b84041e05be010784e28041e154e010785f78041e04ba0107810c8041e0882010782308041e0bd2010785608041e0bde010782258041e150e0a0e8080c2f3c020302df0080c2e1c020302d30080c05cc020301750080c05c40203095d0080c30fc0203070b0080c2c440203019b0080c0974020302190080c2b04095d00f581f2803d6189a00f581ee803d6017e00f58066803d6018a00f582a1803d605c600f582cd803d60b7200f58155803d600b600f58646803d601ea010182828040613e6010183bd8040610fa0520807ac0b7c01eb09c5007ac2a9c01eb0bef007ac237c01eb0461007ac17a401eb05ef007ac112c0ae10057800b8015e0396005780e48015e0932005783f38015e07ca005786268015e0fde005781ee8015e017e005780aa8015e096a005785c38015e0546005782a18015e00ae00f58029803d6106200f58044803d60f0a00f5807d803d60e6200f58498803d60bce00f58435803d6025200f58091803d6022200f5831e81a62011307e70044c0f9401130c4d0044c1fbc011303dd0044c02fc011300c30044c0314011304b50044c2014011307e30044c125401130089007ac1dec01eb07b3007ac029401eb087d007ac02d401eb00f9007ac24c401eb05e7007ac04a40d3100b581f2802d6189a00b581ee802d6017e00b58066802d6018a00b58379802d60b3600b58646802d600b605208052c0ee4014b03b70052c2e2c014b061f034c402260fce008981f280226189a008983f78022607ba0089805f8022602aa0089825a8022605c20089833b802260cea008980348022601f20089807b8022612fa008983b3802260bce00898088802260246063c8034c1fbc00d303dd0034c1f9c00d303e50034c313400d308050034c1f8c00d304950034c21f400d300bf0034c033400d300c50034c0ee400d302e30034c0b8400d306f30034c166c00d30c8d0034c016c00d305210034c0e7400d3039b0034c036c00d3048d0034c2d1c00d30ab30034c1cec00d3077f0034c0ff400d303f702774016e0762005b81d5818d200a704990029c1f9c00a703e50029c313400a707ef0029c0f7400a700bf0029c05f400a701550029c030c00a703b90029c12d400a70b870029c150c00a702e10029c260400a7010d0029c11bc00a7046b0029c05c400a709790029c1cc400a7008f0029c014c00b700fb002dc179c00b7086b002dc2fec00b702c5002dc048c00b7012b002dc045c00b70111002dc18f400b70673002dc12c400b704af002dc18fc096d) (ReplayFast.packedGroup 3 0x15500bdc16dc02f7017d00bdc129402f704a700bdc0b8402f7098100bdc11bc02f7046b00bdc2fec02f700e500bdc1a6c02f7053100bdc229402f7067300bdc12c402f7063f0257405be189a016f823b805be02aa016f8252805be094e016f82ee805be02de017b8418805ee0d9a017b83a781a6a02df0c4d00b7c11dc02df015500b7c16dc02df011100b7c045c02df05dd00b7c179c02df02c500b7c05f402df04a500b7c129c02df0c7f00b7c0b8402df098100b7c11bc02df074b00b7c2fec02df069b00b7c14c402df0b3500b7c19cc02df04af00b7c12dc02df063f02584058e094a016382538058e0a0a0163863f8058e0d4a016384608058e09b2016383ce8058e142a016382a58058e1062))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5784518015e09460057824f8015e0936005781718015e189a0057802b8058e093a016382508058e094a016382538058e0a0a016380838058e08ee016380be8058e02ba016383c28058e01f6016380b1805fe02de017f8380805fe02f6017f8366805fe111e017f83ce81dc202f70c4d00bdc179c02f7012b00bdc04a402f702c500bdc11dc02f7) (ReplayFast.packedGroup 0 0x57800b8015e03960057825a8015e0392005785c38015e0002))))
def a16 : List (Nat × Nat) := [(41,0xc685f80e283c01800bb057027c13809804882000e206102080f806002f), (43,0x7141e00bb057028413009102080f806002f), (45,0x47007802b010007403200b), (52,0x2e8071418009c04c02000e406e02080f8074030017807802400e), (68,0x381174038a0c004e0260100061027810407c03a01800bc03c00e), (82,0xd5c1c508e04600780380100074032013), (90,0x2aa030010006e02080f806002f00e806401c004), (122,0xba01c507803801800bb04f827010204101f00c005e019), (128,0x38a0f0070033c17609f04081bc08202f), (131,0xdda0f0070033c18a0bb04f8270102041), (141,0x65d2e807141e00e00600270130080027810407c03a01800bc03c00e), (144,0x32e974038a0e0030013c05e00f), (151,0x6b032e87142e016008c02000e206102f013c070030017808003a019), (174,0x197438a0f0070030017609f04e026012204101f00c005e00e), (183,0x197438a0f006002ec10006102f014009e04101f00c005e019), (189,0x32e87141e00c005d82000e206102f014009e04101f00c005e01d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d0081c0b84020709810081c0554020700c90081c031c020704a10081c19440207049d0081c0f84020704990081c1fa4020707e30081c0054020709390081c04f4020708070081c1254020706e90081c166c020707d90081c1044020706e30081c1c9c0207074b0081c16dc020708ef0081c2fec0207087d0081c1a04020702ab0081c110c020706050081c2bcc0207064f0081c0b04020704b10081c156c020706550081c257c020704350500400be018e002f80178040e1062010381be8040e066e010381838040e09b20103800a8040e0cd60103837681f32005f017d0017c0334005f00c70017c0b84005f09810017c015c005f04a10017c1274005f04990017c040c005f002f03f74040e02e2010382868040e00ae010382508040e093a0103824c8040e0fc60103824a8040e0fd2010383288040e0ef6010383dc8040e14c2010381688040e0f76010382cd8040e0fb20103802f8040e0886010383028040e10fa010382908040e12a20654802bc05c400af06a5002bc1e7400af07a5002bc298400af05a3002bc168400af059b002bc16e400af0411002bc105412b1002f8460800be142a002f8282800be09b2002f8066800be018e002f8171800be05c2002f8250800be0ca2002f824e800be0932002f83f4800be176a002f800a800be0cd6002f8376800be117e002f806d819e2002f0001000bc228c002f04a3000bc3134002f0543000bc005c005f01cb0017c2e1c005f01b30017c0724005f00570017c25d4005f01b90017c0494005f04e10017c1934005f04990017c1284005f07ef0017c1f9c005f04a50017c0f74005f03e50017c129c005f00bd0017c0314005f00c30017c0424005f01550017c00bc0207010300dec20c4037b06cd00dec0da4037b078900dec1e34037b066903a74040e07ca010386268040e07ba0103805e8040e018a010381dc8040e094a010381588040e096a010384518040e0946010381718040e15060103859d8040e021a010384418040e182e0103840b8040e098a010380218040e052a06848017c1934005f04a10017c1294005f04a70017c1414005f03b90017c0f94005f03dd0017c150c005f08a30017c128c005f02e30017c3134005f06a50017c0db4005f088b0017c0dac005f09730017c1364005f03670017c1e94005f079d0017c1e24005f07a70017c1e64005f0a150017c2a0c005f0b3b0017c187c005f05110017c06dc005f04bd0017c00bc0207065d0081c0ebc020700e70081c19e402070b330081c23a4020501b984ba806e6056201b9825a806e605c601b9816f806e6179e01b98083806e60a0a01b98253806e60f4601b983db806e60cc201b985ab806e6094a01b98250806e6139a01b983de806e6085201b980db806e60a5601b98305806e610f601b980d7806e6180a01b9838a806e6087601b980ed82f9a035f0a0700d7c086416e90125803f8049610620125803d8049600fa012584518049609460125824f804960936012581718049605c20125862680496024a01af80d7806e60fde01b98380806e605d601b98176806e605fa01b9824c806e607ca01b98094806e6036e01b9806b806e6021601b9824e806e60db201b98250806e608ea01b98252806e602aa01b98253806e60cd2046880d7c01fc035f06cd00d7c20c4035f007d00d7c0ac4035f08a300d7c128c035f049f00d7c3134035f03dd00d7c06bc037304a500dcc1ebc0373078900dcc205c0373079900dcc1e34037304a700dcc13140373066900dcc26740373074f00dcc2d0c0373015500dcc12bc037300bd00dcc0f9403730b2100dcc0c640373042900dcc069c0373060b00dcc27dc0373087b00dcc098c037301db04b8406be07ba01af803f806be106201af8158806be096a01af8171806be05c201af8626806be094201af84e6806be093a01af83de806be093201af8214806be036e01af83f3806be0c1601af8327806be07ca01af81dc806be110601af823a806be018a01af8061806be02aa01af82e6806be020a01af80d1806be0f4601af83db806be0cc201af832c806be152601af8342806be052a056c8082c3134020b02bd0082c0414035f010b00d7c15b4035f076700d7c1ccc035f029500d7c048c102501a383988068e0cd201a3831e8068e024604688092c01fc024b08310092c01f4024b02b10092c12d4024b02e30092c0b84024b0c4d0092c0c1c024b09730092c1364024b03830092c0d4c024b03270092c230c024b08d10092c2f0c024b0abd0092c0f74024b082f0092c14dc024b04290092c06dc024b03e50092c0ee4024b07650092c11e4024b07710092c182c024b037b0092c11d4024b06470092c12f4024b00c50092c030c024b01090092c13fc024b05cb0092c039c024b012500d1c03ac034707cd00d1c2ccc034708e900814015e002e005780e58015e096a005780e48015e170e005780008015e1146005782518015e05c6005786268015e00ae01a382708068e0c9a01a3824c8068e094201a383f78068e0fce01a382528068e07ba01a381f28068e094e01a3805f8068e0a0a01a380aa8068e020e01a380b18068e02fe01a384188068e0d9a01a383c48068e0f1a01a383348068e0bce01a382ee8217a02ff08a300bfc128c02ff04e100bfc126402ff07e700bfc0f9402ff0c4d00bfc1fbc02ff03dd00bfc02fc02ff015500bfc12d402ff010d00bfc305c02ff017f00d1c03e4034705e700d1c177410bd017f8451805fe0946017f8270805fe0932017f83f3805fe07ca017f8626805fe0fde017f81ee805fe017e017f81dc805fe0c9a017f8250805fe05c2017f837b805fe16fe017f842f805fe0d36017f807882aca02c7064d00b1c128402c704a500b1c129c02c7050500b1c228c02c704a300b1c138402c7049900b1c1f9c02c703e500b1c313402c707ef00b1c0f7402c700bf00b1c0ee402c702e100b1c1a9402c7036d00b1c0dac02c704d900b1c1e9c02c707a500b1c285402c7051100b1c2dfc02c706f700b1c1a6c02c700ef00b1c03c41565) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x127824a8049e093a0127826d8049e07c2012780318049e01f6012782f38049e0bba012782db8049e17f601278093804ee058a013b80c9804ee022e013b8088804ee0ee2013b8298804ee166a013b85c8804ee0a96013b8339804ee095e013b826f804ee1192013b8430812c200c707e90031c0f7400c700cd0031c228c00c704a30031c127c00c7059b0031c016400c704df0031c110c00c706050031c137400c7013b0031406e602e201b980aa806e6018e01b98170806e6189a01b9800a806e6027a01b98376806e60f7e01b982ee806e60e9601b9805681a6a020703dd0081c12cc02070c4d0081c11dc0207017d0081c11ac020702cf0081c11bc020702d10081c0334020701710081c14340207) (ReplayFast.packedGroup 2 0x40e07ba010386268040e08ee010380be8040e0966010382378040e05a2010381708040e021a010384058040e019a010380b88040e0a1a010384c08040e02aa0103825a8040e1146010382518040e093e0103824d8040e0206012780dc8049e0fd2012783ef8049e0932))))
def a17 : List (Nat × Nat) := [(11,0x1c507802ec15c0a104c024408203e), (23,0x38a14107803801740ae04f027413009104602000c004f01f00c005e020), (43,0x65d0e285c025c0e004f02000e206002780f806002f), (49,0x38a14107803b01c00cf057027813a09104602000dc04f02080f8076030017807803200e), (129,0x1abc38a0f007003001740ae04f027412208c04001c40c204101f00c005e019), (130,0x2c011c0780330160091047022010007003081580a204f022810403a014), (146,0x1c507803801980c005d82b8138098048823810004f02080f806202f), (177,0x38a0f0070030015c09c04c02000c004f02080f806002e), (191,0x1c506002b813809804001c40c204f02080f806002e), (209,0x1c08d5e16004001840ac050027808003a019), (215,0x4001fe0e406a033c17609f), (220,0x197438a14107002000e206102a013c08203e01800bc03e019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df0008c083c002307e30008c045c002304950008c1c5c002307830008c21f4002301e30008c01c4002308fb010a4002e02fa000b80688002e0196000b80648002e018e000b80628002e039e000b80ad8002e1746000b81ee8002e05c2000b86268002e0942000b83288002e093a000b81f08002e0932000b83f48002e0fce000b84d98002e151a000b828f8002e0052000b84148002e1046000b82468002e00160011828480046081600118207800460ed2001183b58004615fe001182da8004602920011803981baa001700c50005c073c001707e70005c0824001700c70005c030c001703dd0005c0b8400170c4d0005c0fa4001701d50005c00440017000b00a0c050403b707cb0272407560f7601d5853880756003e06a080adc0f7402b708a300adc128c02b7049f00adc126c02b702e300adc0b8402b70c4d00adc0b9402b7017100adc043402b70b1500adc258402b700c500adc055402b7017d00adc1d8402b7046f00adc03cc02b701b900adc1fa402b7070300adc215402b7049900adc2dfc02b7049d00adc136c02b700f100adc1a6c02b70a7500adc1b5c0b6d00f1807881a1201e704a10079c194401e7049d0079c126401e707e90079c1f9c01e700290640403b6039e00ed8000803b6189a00ed8075803b601da00f38418803ce06fa00f3819b803ce064e00f38183803ce118600f3826c803ce005200f38580803ce0a0a00f38062803ce018e00f383bd803ce106a00f382a2803ce0d3200f380f482e8a01db00010076c073c01db00eb0076c1a9401db02270076c228c01db04a30076c127c01db049b0076c313401db00ed0079c1fbc01e707090079c1c0401e702f30079c0c2401e707070079c126401e70a150079c127401e704a10079c129401e707890079c1e9c01e7079d0079c205c01e707790079c129c01e705450079c141401e704d90079c22fc01e700cd0079c01e401e700c10079c2bd401e703df0105403b6000200ed80e7803b601d600ed8352803b6095200ed8113803b6189a00ed81ee803b6160200ed80ea803b6174600ed80ed803b6094a00ed83d3803b6102e00ed83bc803b60f3200ed834d803b6097600ed8253803b609aa00ed851f803b60a0a00ed8460803b60eae00ed858c803b609b200ed850a803b60a9600ed802e8300a01d703e50075c0f840639005d840b801761146005d825180176093e005d817080176189a005d80658017602fa005d828a801761292005d80ad801760a0e005d80798017601da005d8075801761566005d85828017600ba056880edc0f7403b701cf00edc0b8403b70c4d00edc128403b7065100edc127403b703e100edc126403b700c100edc1fa403b707e700edc26cc03b700c500edc031c03b70a8d00edc00a403b7082100edc1a6403b7048d00edc2ed403b7054500edc1bac03b709e500edc0fe403b7001f033c4075605c601d5817080756189a01d581728075602e201d5858a80756018201d580668075602fa01d5802b80756094201d5832880756093a01d5824c807560fd201d583f38075600520c8080e9c005c03a7000100e9c0b8403a70c4d00e9c12cc03a7057d00e9c06b403a7012700e9c06f403a7019f00e9c20c403a706cd00e9c071c03a704a100e9c194403a7049d00e9c0f8403a7049900e9c1fa403a707ef00e9c005403a7013d00e9c0f7403a7080500e9c219c03a7080700e9c1f8c03a700c300e9c031c03a7049500e9c19ac03a706ed00e9c21d403a708ef00e9c21f403a7001b00e9c2bcc03a7052100e9c1b5403a7063d03bd406f6024e01bd8259806f6189a01bd8352806f6038e01bd8250806f60ca201bd824e806f607c201bd824c806f60fd201bd83f7806f6002a01bd81ee806f6037a01d3805f8074e106201d380638074e09b201d383358074e0dda07cc80e3c0b7c038f04b500e3c0b8c038f04a500e3c205c038f077900e3c1e64038f04a700e3c2a4c038f087f00e3c1414038f09c500e3c2a9c038f0bef00e3c283c038f0a1100e3c111c038f046100e3c28ec038f08e100e3c1624038f020300e3c2814038f043900e3c1634038f0a9f00e3c1124038f024d00e3c095c038f024702c0406f607ba01bd8259806f602e201bd816f806f6189a01bd8250806f60ca201bd824e806f607c201bd824c806f60a3a01bd83f4806f6018e01bd8066806f6002a01bd8335806f6100e01bd8286806f60dda01bd82cd806f60b7201bd83ec806f60fc601bd83e6806f6055601bd802f806f6088601bd824a806f6138a01bd8553806f617de01bd8357806f610fa01bd8230806f60caa01bd83ad806f60f9e01bd84a8806f60ff601bd82f9806f60a4201bd811e82b42024f04b30093c228c024f04a30093c127c024f049b0093c3134024f04770093c031c024f01550093c00bc024f012700dec20c4037b06cd00dec064c037b07ef00dec1c24037b049900dec0054037b013d00dec21d4037b049d00dec1efc037b003702504064e189a0193823b8064e02aa019382598064e0276019382528064e0f12019383c68064e094e019383348064e0e9e019382ee81a6a027703dd009dc313402770477009dc0554027700c7009dc12cc027702e1009dc128402770651009dc1274027703e1009dc1264027707e9009dc00540277013d009dc19ac02770807009dc2014027706ed009dc21d402770767009dc23bc0277063d009dc1f8c0277001b009dc1dec02770495009dc21f40a41012786268049e09660127823b8049e005e012780be8049e02aa012780638049e1146012782518049e093e0127824d8049e05c2012780b88049e021a012782358049e1016012780818049e0fde012783848049e09320127800a8049e027a0127824e8049e0f7e0127843a8049e0bce012783a58049e0b6e012782508049e07fa012781fb8049e01ca0127833781a6a020704b30081c05c402070c4d0081c11dc020701550081c0b84020701030093c129c024f04a50093c1284024f049d0093c1264024f07e90093c04f4024f05dd0093c1d2c0d31) (ReplayFast.packedGroup 3 0x49824f8012605c2004983b4801260b36004982dc801260d8e0049802c8012600920b0480a0c208402830a7b03754032e114600cb82518032e093e00cb824d8032e109200cb83f08032e0dd200cb824c8032e094a00cb81ee8032e189a00cb815d8032e105e00cb829b8032e021e00cb80398032e09a600cb843e8032e0196014180b680506148e014183638050614c6014185f580506102e014183bc805060f320a3e8065c31340197059b0065c24cc0197005f0065c2c14019707c90290401ce077208528008c0334002300c70008c030c002300c50008c2e8c002303dd0008c073c00230c4d0008c1fa4002307e70008c07440023004d0008c0824002303e50008c0ee4002307bb0008c21240023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14985c180526102e014983bc805260f320149826a805260f5e014985c980526147e01498582805260eae0149858c80526134207628065c2e8c019702e30065c0b8401970c4d0065c1eec019706650065c032c0293069b00a4c14c4029306bd00a4c01240293051700a4c036402930a7b00a4c19bc0293001f043a401260dd200498451801260946) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14982538052602fa014980628052611460149825180526093e0149824d8052605c20149814c80526189a0149815d80526105e0149829b80526021e01498039805260a8a) (ReplayFast.packedGroup 0 0x526094a))))))
def a18 : List (Nat × Nat) := [(5,0xcb81c50a083801820ba050827813009104001c40c204101f00c005e019), (8,0x65d2e807142820e0060828413c098048818409c04101f00c005e019), (36,0x1ac4ba21c50b804b818208003881b808203e01d80c005e00e), (46,0xeac703358197438a141060827013008003c81c40dc04d02080f806002f), (57,0x47009a03b010007c03a019), (101,0x1974ba21c50b804b823c11c06082b813809104001c40c204e02080f8076030017807c03200e), (117,0x1c00ba04e018008203d), (118,0x38a0f006082e814209e04c024410006002080f806002f), (120,0x11c036818409a04501e008003a014), (121,0x65c0a082e813c09c037013c08a03e01e00c005e020), (129,0x38a0f007003001740ae04f027412208c04001c40c204101f00c005e019), (147,0xe283c01c00c005d02b813c09d04c024411808002080f806002f), (157,0x70232e07141800ba04f02000c204101f00c005e019), (160,0x1ac423c11c030811407c03b010007c03a00e), (164,0x65d2e88714282100078030413809104001c40c204e0268104076030017807c03200f), (173,0xe283801820ba04f0270130080038818409e04101f00c005e019), (201,0x70235807141800ba04f02000c204101f00c005e019), (222,0xe283c01c00c005d02b813c09d04c024411806002080f806002f), (227,0x6b032e87141e00e006002e815c09e04e8244102041), (233,0xe283c01800ae050827813009102080f806002f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9000fc02dc003f0aaf000fc007c008f019f0023c1b34008f00110023c1284008f06510023c1274008f04990023c1fa4008f07ef0023c1f9c008f013d0023c0054008f03b90023c00a4008f09170023c2614008f03f10023c04a4008f01230023c1f34008f07330023c2714008f0aa70023c229c17dd001f80048007e155e001f80e98007e0166001f81138007e0446001f810f8007e044a001f81108007e039e001f800b8007e0002001f86268007e0d4a001f80088007e0942001f83288007e093a001f824c8007e0136001f83f48007e0fde001f83f38007e003e0047803b8011e008e00798022801e605b6007980cc801e6032e0079844c80e1200ef0aaf003bc005400ef0c4d003bc021c00ef01e9003bc1bac00ef0077003cc193c00f309c5003cc2a9c00f302c7003cc0afc00f30b270517401160ca2004580148011607720045855780116002a0045804d8011609420045824e8011609320045805b8011601660045817080116189a004582a68011610420045824680116052a0045803b80116008a0079803c802660fb2009982cd80266055a009981558026600be0099857f8026612de009986038325200ef0aaf003bc005400ef0c4d003bc021c00ef01e9003bc2f6c00ef06eb003bc193c00ef09c5003bc2a9c00ef07a3003bc1edc00ef02c705174007e0942001f824e8007e0932001f83f48007e002a001f80e78007e0fce001f83288007e1146001f81718007e05c2001f86268007e105e001f806b8007e151a001f848e8007e13a2001f80238007e00ee001f804c8007e076a001f800f802760cd6009d8286802760b36009d84148027600be04f2804dc05c401370173004dc05d4187d0011862680046094a0011840b800460ef2001184aa80046094e00118256800460a0a0011857480046138a001185538004617320ae68004c074c001301cf0004c005c001300010004c228c001304a30004c127c0013049b0004c3134001300ed0004c0024002306cd0008c0044013707ef004dc1c2401370701004dc0bd40137088f004dc126401370029004dc1274013704a1004dc1e74013701e1004dc1514013706eb004dc031c0137009b004ec1e1c013b0535004ec0f6c013b005905824004601da001180e780046189a001181ee800460022009d83c3802760182009d81f080c7a002306cd0008c12a4002308310008c03b4002300010008c228c002301090008c0554002301950008c0274002304a50008c205c002307790008c1e64002309550008c1e24002307a70008c129c002304ad0008c1414002306750008c2854002304c30008c1a34002301350008c2e8c00230011009cc1354027304bb009cc126402730a3f009cc12740273070b009cc136c027306a3009cc1b4c0ed901358252804d6094e0135833b804d60f12013583ce804d6114601358251804d6093e0135824d804d605c601358170804d6189a01358172804d618fe013583c6804d60cd201358605804d60ee6013583a781a6a013b00c7004ec0314013b01cf004ec0b84013b0c4d004ec1284013b0651004ec1274013b0499004ec1fa4013b07e7004ec2a34013b0209004ec2084013b0029004ec002c013b0ba3004ec1a64013b0837004ec007c0c79000b800a81efa001300170004c074c001300ed0004c073c001300010004c228c001304a30004c127c0013049b0004c31340013000b0004c1fbc001307090004c1c04001304990004c0f940013049d0004c1284001304db0004c1294001300290004c129c001301350004c1e1c001307fd0004c122c001303c50004c0f34001303cf0004c2d8c00130b050004c26fc001300590004c30cc00130a4d0004c0024013b0099004ec026c013b009d009cc147c02730613009cc23fc027305c9009cc032c027302c5009cc0b4402730ba3009cc1ec40273069b009cc19cc0a61013583f7804d609320135824e804d6094201358252804d6094e01358451804d609b601358014804d607ca01358251804d6093e0135824d804d605c201358626804d6018a01358063804d601a20135828f804d6091a01358411804d60fc201358268804d60196013585d1804d6021e0135834d804d60d72013580a0804d610fa05448087c0314021f051f0087c0644021f01550087c0344021f00290087c0f94021f0c4d0087c214c021f05e10087c0ecc021f03c90087c0f5c021f05e50087c04fc021f01390087c04d4021f0a4d0087c23b4021f041d0087c13c4021f006102fe4032e002a0af48005c005c001701d30005c03b4001701cf0005c228c00170c4d0005c0f740017000b0065c1e1c019700c10065c1f9c019703e10065c1264019704db024e4002e0002000b800b8002e03a6000b80e78002e01da000b80ad8002e1746000b81ee8002e044e000b81118002e043e000b84518002e0946000b824f8002e0936000b81708002e189a000b80628002e0186000b80668002e02fa000b80058032e094a00cb82538032e002200cb824c8032e093a00cb826d8032e07c200cb80658043e0e06010f842a8043e021e01498623805260d3601498298805260d720149835d805260d7a0149853a805260ce6014983ef805260c02014983c180526092a014981cd8052610fa014985be805260a420149858280526005a014984868052611fe0149837480526117e0149825780526107e014981658052616ce014982068052611ea08448087c228c021f04a30087c127c021f02e10087c3134021f010f00a4c23cc029300f100a4c2c140293076300a4c16840293046500a4c1cdc0293085d00a4c05a414e500cb80be8032e019a00cb80638032e018600cb80628032e174600cb81ee8032e114600cb82518032e093e00cb824d8032e05c200cb86268032e0196014980a4807460d3601d18298807460ce601d180b680746170601d182a280746131601d181cd80746073e01d185c8807460b3201d1826f80746058201d1808b80746096e01d185f982aea02db03b900b6c234c02db082100b6c00a402db0a7b00b6c26140cdd) (ReplayFast.packedGroup 3 0x998521814aa00f30a93003cc0d3400f30359003cc07e400f30429003cc10ec00f30793003cc183400f301a7003cc290c0a550047804d8011e01d6004782508011e0ca20047824e8011e0932004783f78011e0fce00478023801e6106200798461801e609b20079800f801e60a0a077a8023c1fbc008f07e70023c0ee4008f03dd0023c3134008f04770023c05f4008f00c30023c0314008f02e30023c0b84008f09790023c023c008f08c10023c2ed4008f06930023c007c008f039b0023c036c008f048d0023c1cec008f077f0023c00c4008f08e50023c0fdc0d11001f83b8802d2001300170004c0004001302e10004c3134001301d30004c073c001302210004c087c001302230004c089c0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x998252802660f3a0099840b802660ef2009983cc802660f4e0099825380266140e00998549802660a0a009984608026609b20099850a802660a960099841880266127a009984a28026614be009983d2802661806009982d180266059e0099803c8026614da009983f8802661112009980fc8026608520099821d802660f260099830680266034e) (ReplayFast.packedGroup 1 0x4786268011e08ee004780be8011e019a0047825a8011e170e004781718011e0d4a0047804d8011e008e))))
def a19 : List (Nat × Nat) := [(4,0x7141e00ae050827813009102080f806002f), (5,0x8f018409e03e017808003e01a), (8,0x6b032e87142000f0070030417c0bc05c0204082030), (15,0x2aa030010006e027810407c0300178074032004), (34,0x32e07142380f007003041740b005702040f8060026010407c030017807c03a019), (35,0x1c507803801800ba057027c138098048823810006002080f806002f), (59,0x1ac0c681c508f03c01c00c1040810407c03b017807c03a019), (60,0xf907403901c00de06a033c18a0ba04c024411c08403000e8058028), (77,0x7141e00e0037818009e02f), (101,0x1abc23c0e002a013c07c03b017808003e01d), (135,0x38a14105d02000e2061026810407c03b01800bc03e01d), (182,0x1ac423806102280f8076038010007c03a019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82528003e094e000f82828003e09b2000f837d8003e0fc2000f84608003e142a000f83528003e0f4e000f83c48003e0f32000f83ce8003e01d6000f86268003e07ba000f805f8003e018a000f80668003e01a2000f806d8003e09b6000f85368003e176a000f838d8003e0932000f82718003e1946000f849b8003e001e00e5801880396191e00e5831a80396106a00e585c08039609d204f88018c00c401cb052300894036e094a00db82538036e118200db850a8036e0a0a00db826c8036e0d4a00db83d38036e0f3a00db824e8036e093200db80908036e176a0c408064c026c019300eb0064c3134019304a10064c19440193049d0064c1264019307ef0064c1f9c019303dd0064c02fc019300cd0064c1434019307e30064c1254019300c10064c1414019300b70064c0b5c138900c186268030607ba00c1805f80306019a00c1806180306018a00c183bd80306014a00c1843e803060ee200c182dc803060b3600c186468030600be0520805bc3134016f03dd005bc02fc016f00cd005bc2304016f0bb5005bc0244016f0771005bc16e4016f059b005bc3234016f005f029040246189a009181ee80246017e009180628024605c6009181708024607360091806a8024601b600918246802460e76009183bf8024607ee0ae08023c2e1c008f02a30023c228c008f04a30023c127c008f049b0023c3134008f04770023c0334008f01550023c011c01230091005bc1294016f0c7f005bc129c016f0505005bc0274016f0831005bc1b34016f0675005bc22b4016f079d005bc1e9c016f0a15005bc130c016f00b3005bc0bd4016f088f005bc1dc414b500b38252802ce094e00b383c4802ce0cd200b382ee802ce0e9e069a804ec228c013b04a3004ec127c013b049b004ec3134013b0477004ec0334013b0c7f004ec1434013b07e1004ec1294013b04a7004ec05f4013b0155004ec0b84013b010d004ec11bc013b0981004ec202c013b009d0059c1fbc016707010059c1344016704990059c1274016704db0059c0164016705310059c1f6c016706d70059c2294016706730059c30bc016704690059c21ac016704b10059c04ac016701230059c0b04016704af0059c19bc016706670059c0fdc016703f50059c22ac09c5005986268016608ee005980be8016608d6005980aa80166096a005981708016600b200b3807d802ce0e9600b38400802ce01ca069a802cc1e6400b3079d002cc0f9400b30c4d002cc11dc00b3017d002cc11bc00b302d1002cc0b8400b30981002cc11ac00b304a5002cc129c00b300cd002cc031400b308a3002cc128c00b3049f002cc1bcc00b3059b002cc1ba400b30411002cc0aac00b300590059c017c016706810059c137c016700b3005bc1a6c016f04c5005bc2724016f01ab005bc1374016f01f904b7402ce025200b380b0802ce167200b38257802ce10fa00b38222802ce0a4200b3825e802ce12a200b380d4802ce0d5e04dc804ec0b84013b0c4d004ec0434013b080b004ec11dc013b017d004ec2604013b046f004ec1294013b04a7004ec31fc013b0155004ec0344013b08a3004ec128c013b009d0059c0f84016700b3005bc1f9c016f0499005bc02dc018305310060c1f6c018306d70060c19cc01830c2f0060c11a4018305b70060c12c4018302c10060c045c018301110060c12dc0183066f0060c02b401830b350060c0fec018306310060c12bc018306670271402de07c200b78626802de08ee00b7825a802de05c200b7805b8030601f600c18498803060e96069a805bc0f84016f00b3005bc1f9c016f03dd005bc3134016f0477005bc05f4016f046f005bc0b44016f02e1005bc0434016f080b005bc2604016f046b005bc1294016f00cd005bc0324016f00c3005bc228c016f04a3005bc127c016f06f9005bc1bcc016f06e9005bc0aac016f0059005bc1044016f0895005bc02dc0183069b0060c131401830b6f0060c06ac018304dd0060c07e412dd00b78252802de094e00b780be802de05c200b784c0802de0d0200b7840b802de02aa00b7815d802de0e9600b78077802de02c200b783d7802de026e00b78099802de11c600b783e1802de095e00b7859b802de058200b7808b802de065e00b78473802de119a0a028059c0f7401670c4d0059c11dc0167017d0059c11bc0167010d0059c030c016700c50059c0b84016703b90059c305c016700f10059c25e40d35009d81ee80276021a009d86268027608ee009d80be8027602aa009d806180276096a009d84518027609b6009d824e802760932009d83f3802760236009d860b8027601f6012e8048c3134012304770048c0554012300c50048c12d4012304a10048c19440123049d0048c0f84012304990048c1fbc012307e70048c234c01230091004ec20c4013b0099004ec03e4013b097d004ec03dc013b0931004ec11a4013b0111004ec04a4013b01a3034c4026607ba009986268026608ee0099806680266018600998062802660a1a009983f180266092a0099804c802760ef6009d80528027610fa001e804cc0b8c013302e1004cc19dc0133087d004cc007c0133039b004cc036c0133077f004cc04440c790091825080246093a0091824c802460fde009183f3802460772009181ee802460ca2009186268024608ee009180be8024602aa0091806180246096a009181708024602e2009180868024608d600918237802461302009184bc80246059e0091816880246011e009180488026601f6009982348026610d6009985fd80266058a0099809580266022e00998088802660346009983398026609620099825780266096e009981448026610c2009982f9802660aaa0099816c8213201230c4d0048c11dc012300cd0048c05c40123050d0048c1f8c012304950048c04340123080b0048c05f4012309810048c11ac012303dd0048c0f84012300c50048c1be4012306f30048c1ba4012304110048c2d240123001f0048c0e840123039b0048c1234012305cf0048c29ac01230091004cc1cf40e8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x61832b80186119a00608064c0ee401930c4d0064c0e740193039b0064c204c0193014b03bf4018607c2006181ee8018610ce0061806680186018a006181dc8018605c60061817080186189a006182dc801860b36006186468018600c200c9802f8032600e200c98260803260a4200c9806e8032601aa00c9840881332001f04b50007c2e1c001f0c4d0007c1a94001f00eb0007c026c001f00c90007c1294001f079d0007c205c001f07790007c1e64001f07a70007c129c001f05050007c2304001f04d90007c2714001f0aa70007c2fbc001f0a150007c20c4001f0a3b0007c0874001f000f006dc0bcc01b70707006dc0bbc01b70a6d006dc03340f69000f84518003e0946000f824f8003e0936) (ReplayFast.packedGroup 2 0x18605c2006181f08018607ba0061843380186018a0061806480186019a006181dc801860932006180cf80186106200618626801860a1a006183f180186092a00618060801860a0a0061833b801860cea006184e280186154e006185f78018610fa0061850a8018616fa006183b8801860986))))
def a20 : List (Nat × Nat) := [(7,0xe283c01c00c005d02b813e09c04c02040c004101f00c005e010), (24,0x7142820b6039015008203e01d80dc04401d00d8064014004), (35,0xe283c01c00c005d02b813e09c04c024411c08002080f806002f), (44,0xd6065d2e895f838a0c004882000e206e030813c08203e01d80c005e01d), (48,0x2fc07141e00e006002040dc061027810407c03b01800bc03a019), (72,0x1c506001e00e406002080f807803b0180074032005), (76,0x381174038a0c004001b80c205a027810407c03c01800bc03a019), (78,0xcba1c507803801800ba04e0260122080038818409e04101f00c005e01e), (89,0x1c08d6065d0e28580100061028013c040019), (91,0x6af2e807141c00c003c01b80c004f02080f807803b01800bc03a019), (96,0xd5c57e0e283000dc04f02080f807803b01800bc03a019), (100,0x470180081030811408203e0180074032005)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af006cc21a401b3087f006cc1fa401b302ab006cc07bc01b30293006cc109c01b30015006cc04f401b30a03006cc036401df019b0077c03b401df05050077c1edc01df0a930077c15b401df052b0077c254c01df0bb70077c2f4c17a100ed816f803b6138a00ed8553803b617de00ed821d803b613fe00ed8133803b608c205748072c10e40e7d00d9825080366093a00d9824c803660fd200d9809e803660ca200d981f08036607ba00d984188036605c200d9862680366176600d9840480366018e00d980688036602aa00d98335803660dda00d9837180366104e00d983b3803660c7a00d9800d803660ef60a20805fc01fc017f0831005fc01f4017f0a8b005fc0ac4017f02e3005fc3134017f0973005fc0cdc017f04d9005fc0d4c017f0307005fc230c017f003d005fc110c017f0ab1005fc0054017f0505005fc0f74017f0291005fc069c017f01a1005fc220c017f06af005fc1814017f077b005fc1edc017f0b57005fc1244017f0425005fc218c017f024b005fc006c017f06c9005fc2b14017f029b03eb40026002e000980008002611460009825180026189a00098004802fe09c200bf8326802fe093200bf8250802fe09b600bf83f7802fe094a00bf81f0802fe07ba00bf8253802fe0a0a00bf806c802fe039600bf85c3802fe039200bf805f803960fce00e580628039602aa00e581dc8039601b600e583728039601ba00e5816f80396179e00e584dc80396138a00e585f780396033e00e58418803960d9a00e584d680396102e00e583bc803960f1200e5845680396026e00e580888039617ba0466806ec228c01bb04a3006ec138401bb0499006ec1fbc01bb064d006ec128401bb0c4d006ec05fc01bb0831006ec1b3401bb08ad00594036e114600db82518036e09c200db824c8036e0fde00db83f38036e077200db83268036e09b600db81f08036e07ba00db86268036e017e00db80688036e018a00db825a8036e170e00db82508036e094a00db82538036e0a0a00db83528036e111600db80b18036e0f3a00db840b8036e0ef200db85e78036e137200db84e28036e17de00db851d8036e043a00db84de8036e0cba00db86518036e0a4200db80168036e101a0592806cc228c01b304a3006cc002401b304e1006cc126401b307ef006cc0f7401b30017006cc193401b304db006cc0f8401b304a1006cc000401b302e1006cc313401b307e9006cc036401b701cf006dc1f9c01b700db006ec2f7c01bb0961006ec26cc01bb00c5006ec055401bb0129006ec05b401bb069b006ec2e8c01bb011502974036e114600db82518036e09c200db824c8036e039e00db83f38036e044e00db81118036e043e00db81108036e07c200db83268036e094200db86268036e0d4a00db80088036e160200db80628036e018e00db85468036e00c200db85d181a6a01b308a3006cc128c01b30009006cc138401b30499006cc1fa401b3064d006cc128401b304a5006cc129c01b307ef006cc0f7401b30017006cc136c01b303e1006cc000401b30c4d006cc12cc01b3057d006cc02fc01b30807006cc025c01b300c3006cc031c01b300cf006cc02a401b30061006cc00cc01b301c7006cc067c0d99003381f0800ce07ba00338626800ce017e003380aa800ce09660033801980366106200d9836680366115a00b28019c0f84006704b30019c24c4006703dd0019c3134006700bf0019c05f4006701550019c031c006708070019c12d4006702e10019c0434006709810019c16dc006701170019c0444006700d30019c059c0067016b0019c03f4006706c70019c1efc006705ab0019c19ac0067079d0019c00cc189d00d380aa8034e189a00d382598034e021a00d382348034e02fa00d381708034e130200d382528034e094e00d383a58034e0b4200d382d18034e0d3600d385fd8034e059e00d382988034e166a00d383398034e095e00d382588034e0be604b68030c1fa400c3064d0030c128400c304a50030c129c00c306a50030c222c00c303430030c1e7400c307890030c293c00c307e50030c19ac0cf10009800b800260002000984518002609460009824f8002609360009814c800260012006180e580186170e006180d98018603920061825a80186008e0061816f80186179e0061800780186033e006180cd80186106200618366801860032006182528018618fe006183ce80186102e006183bc801860f32006184aa801860f12006183d380186094e0061850380186095a00618282801860cea0061854e801860e160061837f80186142a006185078018611ea0061826180186043a0061836c8018601a60061840780186018a0061806180186019a0061806a80186111e006180308231201ab0771052d4018607c200618253801860a0a006180cf8018610620061833a80186142a00618261801860d1a006183668018605be0061845180186094600618626801860772006180308035617ba00d583728035609c600d582e5803560a4607488069c1b6401a708310069c12ac01a708a30069c0b8c01a70c4d0069c136c01a7031f0069c0bd401a703790069c0f9401a703b90069c1ed401a700c30069c275c01a705cd0069c24a409ad001980cd80066033e001985e78006605be0019825a80066170e0019817080066189a00198250800660ca20019824e8006607c20019824c800660fde001983f38006607ba001981dc8006610ce0019806280066018600198068800660dca001980648006600c20019816980066003200d380b98034e02ea00d384028034e12ba00d383f18034e153a00d383858034e0dfe00d3824a8034e04ba00d38069803560cbe00d5805280356131a00d582858035610fa00d5810e80356187a00d5832780356005a00d586518148201a7095d0069c2c4401a703b90069c20c401a702e30069c0b8401a705050069c19dc01a706750069c21f401a70a150069c2df401a704c30069c195c01a705330069c28e401a705370069c036401a700d3006ac09dc01ab063b006ac2e941409) (ReplayFast.packedGroup 3 0x1ef006cc109c01b304a5006cc31fc01b30779006cc255401b30789006cc071c01b30043006cc22b401b304c1006cc129c01b30a93006cc069c01b3052b006cc12ec01b30953006cc0c4401b3097b006cc062401b30151006cc054c01b30157006cc11fc01b30c0102d5402f6096a00bd803f802f60d9a00bd8418802f600fa00bd8545802f6056200bd8626802f607ba00bd806c802f6102e00bd80e3802f6008600bd8456802f6052200bd8059802f602aa00bd80a6802f6017a00ef81e8803be07c200ef82cc803be069e00ef80d38259a01b304b5006cc01fc01b30a8b006cc0ac401b302e3006cc128401b309cd006cc127401b307bd006cc110c01b30429006cc269401b30ab1006cc126401b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49f000ac126c002b02e3000ac0b84002b0c4d000ac12d4002b057d000ac06b4002b00bf000ac02f4002b07ef000ac1c24002b02f5000ac0c34002b088f000ac0bac002b02ed000ac1264002b0015006cc04f401b303e1006cc285401b30443006cc10a401b309a5006cc2ac401b3049d006cc130c01b306af006cc21a401b304a1006cc0aac01b3) (ReplayFast.packedGroup 1 0xac0024002b007f000ac1b34002b04a9000ac20c4002b007b000ac01f4002b0a8b000ac0ac4002b0017000ac0004002b08a3000ac128c002b))))
def a21 : List (Nat × Nat) := [(4,0x1c507802b8142098048810407c030), (10,0x7141e00c0057028413c098048810407c02f), (12,0x197038a0f0070030017409f04e026010206102080f806002f), (25,0x1974ba01c5078030016e080030817808203e01d80c003e019), (48,0x5d00e284781c00ae04f018009e03e01d80b8040019), (105,0x65d0e285041e00c005b82000f007103701840bc056024010407c030), (106,0x3a01bb4aa812e037019009e03e01d80c005e004), (109,0x38a0f007003001740ae04f827013006002080f806002e), (110,0x38a160078030015c09c04c02000c204f02080f806002e), (114,0x17e01f20e705b82c015a028), (118,0x37683c01d40e707002a4102041)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd0014c0dac005303b90014c00a4006b0097001ac1e34006b0969001ac26141359002d800a800b60c9a002d8250800b6094a002d8253800b60a0a002d8345800b61146002d8251800b609c2002d824c800b60fde002d81ee800b6002e002d826d800b607c2002d8004800b61516002d8000800b605c6002d8626800b6096a002d8016800d60392003584ba800d60fce003581dc800d6006a003b803d800ee1062003b8366800ee06d2003b8255800ee102e003b83bc800ee0f12003b8456800ee0f5e003b84fc800ee0252003b8503800ee0cd2003b81b8800ee0ea2003b8378800ee06e6003b816f800ee179e003b84dc800ee17c2003b8073800ee11ea003b8542800ee06ae003b810e800ee1252003b8479800ee0cba003b826b800ee007605cc803dc0ee400f704b5003dc0f7400f704a5003dc2a2c00f702b1003dc228c00f704a3003dc0b8c00f70c4d003dc2a0c00f70085003dc043400f7051d003dc305c00f700c5003dc205c00f70779003dc131400f70685003dc14ac00f702950021400d6096a003581ee800d607c200358326800d6094200358158800d6114600358251800d605c600358626800d60d4a00358445800d606d6003584b9800d606ce003583ce800d6102e003583bc800d60f3200358541800d60a3a00358295800d6018a00358021800d60e5a003580d4812f2005b04b50016c228c005b04a30016c0054005b04e10016c1264005b07ef0016c005c005b064d0016c136c005b04a10016c0024005b0a8b0016c0ac4005b00010016c1fa4005b057d0016c025c005b01ad0016c00b4006b007b001ac1b34006b088d001ac1e74006b0817001ac071c006b08ad001ac010c006b0bbf001a401ee0c9a007b8250801ee1516007b8451801ee0946007b8270801ee0932007b83f4801ee012e007b8252801ee094e007b83f7801ee07ba007b826d801ee07c2007b8158801ee05c6007b8626801ee139e007b8541801ee010a007b8086801ee0a3a007b8221801ee134a007b8214801ee1012007b8498801ee0de2007b8061801ee018e007b8067801ee02aa007b8434801ee0d5e007b8162801ee0152007b82db801ee084a007b80f7801ee0906007b850b801ee022e007b8501801ee1056007b835880d92005b03dd0016c0f84005b08a30016c128c005b04e10016c1264005b0c4d0016c0dac005b00610016c031c0a39001580048005615160015815880056002e001580008005611460015825180056093e0015824d8005605c60015817080056189a0015803e8005600f60015803f8005610620015836680056002a002d80e5800b60366002d80e4800b612ea002d825a800b60072002d83f7800b60e02002d817a800b6060e002d8447800b605d6002d8176800b605fa002d824c800b60252002d8231800b6105e002d806b800b60216002d824e800b605f2002d8250800b608f2002d82a8800b6034e002d8252800b60086002d8253800b6052a002d80d4800b60a0a002d8334800b6097a002d805f800b6005a08b4801cc12d400730975001cc01fc007306cd001cc20c40073007b001cc01f400730a8b001cc0ac4007308a3001cc128c007302e3001cc3134007303dd001cc00e4019b005f0066c1294019b08170066c1de4019b07990066c2554019b07890066c22b4019b07af0066c129c019b04c50066c281c019b0a930066c12b4019b06690066c1414019b099d0066c2d0c019b04af0066c033401df03e10077c27e401df08cb0077c118401df00d10077c0b7c01df0be10077c2a9c01df00e70077c2a1401df052b0077c183c01df09290077c010c01df02390077c281401df05570077c090c049900e785538039e05be00e785f88039e119a00e785028039e178a0a02806cc0ee401b300c5006cc055401b306e5006cc02f415e100d184568034607ba00d186268034608ea00d180aa802ca019b031f0066c0d3c019b035b0066c0f94019b01290066c02fc0de1005f825a8017e0072005f803f8017e1516005f81588017e05c6005f86268017e0942005f84e68017e0ca2005f824e8017e0f7a005f82148017e07c2005f824c8017e0fce005f81dc8017e00be00cd816f80336017e00cd8282803360cbe00cd83d1803360f5600cd83db803360cc200cd83d9803360cb200cd85ab803360ebe00cd8549803360a5600cd82b680336052a00cd80d4803360d0a00cd80a78033615e200cd816080336022200cd861080336115e00cd83e680336140600cd813280336058600cd8555803360ae200cd851281e42017f019d005fc066c017f04b5005fc0ac4017f068b005fc2714017f0aa7005fc2fbc017f0be1005fc2f8c017f08cd005fc03b41405005f81dc8017e07c2005f81ee8017e096a005f81588017e05c6005f86268017e08ea005f80628017e0186005f80668017e01a2005f80aa8017e030e005f802f802fe0f4600bf83db802fe0cc200bf832c802fe152600bf8295802fe0d0a00bf814a815b200bf0c4d002fc0ee400bf06e5002fc0f8400bf007f002fc20c400bf0a8b002fc0ac400bf02e1002fc141400bf0677002fc19d400bf068b002fc285400bf04c3002fc1a3400bf07e3002fc125400bf087d002fc017c017f08cb005fc10ec017f00bd005fc25f4017f0601005fc1c5c017f0291005fc0e6c017f0af3005fc158c017f005b005fc0a9c017f077102d3402f607de00bd8088818f200bf0c4d002fc0ee400bf06e5002fc0f8400bf03dd002fc0b8400bf0117002fc189c00bf0717002fc1f0c00bf0af3002fc0fc400bf002d002fc016c00bf063d002fc293400bf03cb02e9400e600fe0039803e800e6151600398158800e605c600398626800e612e600398193800e606a6003981be800e61186003985e1800e607060039855e800e60eca00398417800e6034e003983b8800e6007a0039814a800e603520039825e800e6005a00398396800e601ce0039802f81862002b0009000ac01fc002b06cd000ac20c4002b0001000ac0054007301cf001cc29f4007307ef001cc00e40fd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15800d800560b3200158327800560aa200158248800560522001580ee8170a001300010004c228c001304a30004c3134001300170004c0024002b0a8b000ac0054005304e10014c1934005304990014c1284005304db0014c1fbc005303e10014c0f740053002d0014c02e4005301cf0014c072c00530a890014c1f9c005307e90014c20c40053) (ReplayFast.packedGroup 0 0x15859580056053a))))
def a22 : List (Nat × Nat) := [(4,0xe283c015c0a104c024408203e), (10,0x31a155038a118070033c1980af04701800b005501c00d804001f00c805c028004), (28,0x7141e00e006002e815c09f04e024411c04101f00c405e019), (47,0x32e07141e00e006603001740ae04e024411c04101f00c405e019), (94,0x1c08d5e06102d016408a019), (95,0x6ed0e283c01c00c005702b41520810380184082031), (104,0x3811ac0cba1c506002000c204f02080f005e019), (108,0x3811abc28206102f014009a04501d808003a019), (115,0x6ed07e83e41e00e407003781a80cf06482b4102041)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1630 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1630 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1630 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1630 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1630 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1630 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1630 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1630 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1630 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1630 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1630 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1630 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1630 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1630 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1630 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1630 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1630 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1630 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1630 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1630 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1630 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1630 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1630 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1630 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1630 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1630 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1630 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1630 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1630 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1630 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1630 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1630 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1630 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1630 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1630 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1630 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1630 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1630 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1630 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1630 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1630 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1630 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1630 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1630 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1630 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1630 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1630 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1630 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1630 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1630 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1630 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1630 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1630 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1630 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1630 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1630 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1630 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1630 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1630 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1630 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1630 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1630 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1630 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1630 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1630 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1630 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1630 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1630 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1630 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1630 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1630 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1630 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1630 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1630 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1630 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1630 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1630 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1630 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1630 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1630 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1630 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1630 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1630 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1630 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1630 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1630 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1630 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1630 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1630 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1630 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1630 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1630 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1630 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1630 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1630 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1630 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1630 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1630 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1630 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1630 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1630 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1630 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1630 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1630 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1630 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1630 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1630 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1630 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1630 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1630 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1630 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1630 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1630 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1630 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1630 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1630 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1630 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1630 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1630 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1630 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1630 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1630 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1630 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1630 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1630 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1630 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1630 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1630 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1630 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1630 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1630 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1630 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1630 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1630 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1630 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1630 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1630 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1630 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1630 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1630 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1630 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1630 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1630 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1630 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1630 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1630 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1630 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1630 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1630 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1630 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1630 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1630 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1630 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1630 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1630 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1630 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1630 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1630 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1630 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1630 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1630 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1630 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1630 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1630 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1630 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1630 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1630 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1630 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1630 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1630 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1630 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1630 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1630 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1630 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1630 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1630 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 11, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1630 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11275) : outRef i%2≠0 → outRef i/2<1630 ∧ newAt (outRef i/2)=i := by
  by_cases he0_88 : i<5632
  · by_cases he0_44 : i<2816
    · by_cases he0_22 : i<1408
      · by_cases he0_11 : i<704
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
          · by_cases he5_8 : i<512
            · by_cases he5_6 : i<384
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
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · by_cases he9_10 : i<640
                · have h := routePg9 ⟨i-576,by omega⟩
                  rw [show 576+(i-576)=i by omega] at h
                  exact h
                · have h := routePg10 ⟨i-640,by omega⟩
                  rw [show 640+(i-640)=i by omega] at h
                  exact h
        · by_cases he11_16 : i<1024
          · by_cases he11_13 : i<832
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
            · by_cases he13_14 : i<896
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
          · by_cases he16_19 : i<1216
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
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · by_cases he20_21 : i<1344
                · have h := routePg20 ⟨i-1280,by omega⟩
                  rw [show 1280+(i-1280)=i by omega] at h
                  exact h
                · have h := routePg21 ⟨i-1344,by omega⟩
                  rw [show 1344+(i-1344)=i by omega] at h
                  exact h
      · by_cases he22_33 : i<2112
        · by_cases he22_27 : i<1728
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · by_cases he25_26 : i<1664
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
                · have h := routePg26 ⟨i-1664,by omega⟩
                  rw [show 1664+(i-1664)=i by omega] at h
                  exact h
          · by_cases he27_30 : i<1920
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
        · by_cases he33_38 : i<2432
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
              · by_cases he36_37 : i<2368
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
          · by_cases he38_41 : i<2624
            · by_cases he38_39 : i<2496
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
    · by_cases he44_66 : i<4224
      · by_cases he44_55 : i<3520
        · by_cases he44_49 : i<3136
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
          · by_cases he49_52 : i<3328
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
        · by_cases he55_60 : i<3840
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
          · by_cases he60_63 : i<4032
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
      · by_cases he66_77 : i<4928
        · by_cases he66_71 : i<4544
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
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
          · by_cases he71_74 : i<4736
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
            · by_cases he74_75 : i<4800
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
        · by_cases he77_82 : i<5248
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
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
          · by_cases he82_85 : i<5440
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
  · by_cases he88_132 : i<8448
    · by_cases he88_110 : i<7040
      · by_cases he88_99 : i<6336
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
          · by_cases he93_96 : i<6144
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
        · by_cases he99_104 : i<6656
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
              · by_cases he102_103 : i<6592
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
          · by_cases he104_107 : i<6848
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
            · by_cases he107_108 : i<6912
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
      · by_cases he110_121 : i<7744
        · by_cases he110_115 : i<7360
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
              · by_cases he113_114 : i<7296
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
          · by_cases he115_118 : i<7552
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
          · by_cases he126_129 : i<8256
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
    · by_cases he132_154 : i<9856
      · by_cases he132_143 : i<9152
        · by_cases he132_137 : i<8768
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
          · by_cases he137_140 : i<8960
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
        · by_cases he143_148 : i<9472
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
          · by_cases he148_151 : i<9664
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
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
      · by_cases he154_165 : i<10560
        · by_cases he154_159 : i<10176
          · by_cases he154_156 : i<9984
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
          · by_cases he159_162 : i<10368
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
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
        · by_cases he165_171 : i<10944
          · by_cases he165_168 : i<10752
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
          · by_cases he171_174 : i<11136
            · by_cases he171_172 : i<11008
              · have h := routePg171 ⟨i-10944,by omega⟩
                rw [show 10944+(i-10944)=i by omega] at h
                exact h
              · by_cases he172_173 : i<11072
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
            · by_cases he174_175 : i<11200
              · have h := routePg174 ⟨i-11136,by omega⟩
                rw [show 11136+(i-11136)=i by omega] at h
                exact h
              · by_cases he175_176 : i<11264
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11275 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11275 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11275 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11275 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11275 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11275 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11275 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11275 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11275 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11275 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11275 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11275 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11275 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11275 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11275 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11275 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11275 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11275 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11275 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11275 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11275 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11275 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11275 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11275 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11275 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 30, newAt (1600+i.val)<11275 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1630) : newAt i<11275 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
