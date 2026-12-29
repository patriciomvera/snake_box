import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3ec95d45dbd5be63395c35da17f63d216afabbaac6aae6a9632f531a3344cfc33eeaedab8eac528d95cc22c886c4fb888822493c1ab12ab7aa511bcab0ea93118133c0e983a44cd6a9208811c3087821c46deab4aa46a9033c839233bc20b17041eb0db05b0169c45a11184450d50303 else (if page < 2 then 0xab314d95355bc453594d8aa1d3094c09304749ab0bac06af2ab2eabdaa6cf683d94f666ecce44394ce433945ab76ad08d92359b9a23388d1abc6acaaa685a116745d96ed9ba26e66abb119da431195a3d6b201930649a486909a3c68eaaffabe6aefab96ad8ab1eabaaa5cfaf3ec0ff3 else 0x9e8a5b897467ab96ee838971567259d66ee9d766c89e6a6d99b6274e9c8215c9c8a68e80ca683924e5a691ae46a85124948efe3f78fe63f889720c57fb99a366919b066959b166dab3daceab33ac3eb05ab3eb32ac3aace60518136085828ac36acd5bcd6f55bd1c5974b6b30ac32af3)) else (if page < 4 then 0xa9d2a46a9daa7ca416906a9faa25a89ea68a11a84fa116852a97a7fa9fd27bb9eea7c1a77aa699e229c8a71e784a71a7119c3a5e2a74e5e1a7569bba8869ba935e4e1935a4dea61e9b6a732985a6b62476f921e2a55a1e1a66e99a834da55697da5e69725ef682da176839a1896f25c6 else (if page < 5 then 0x2c18afd1b906dd1b6c6d51b406c21ae46b519b46581911981a505a2f77bddeb7789dc7770dda57685d8d7575d4c74e9d2e7455ce97289c8c7201c6d70e9c076c9190b5de1626583d4f9505934c4c2d1d53e0ce57342ca94281c5dd11ac322066292fa4d2a3ea4d6a72a4ca936a902a44 else 0x764dd914d2d1d2474516a693d16d2a4ca922a45c5169b497b7160e3a5db92e85aa0a0627e977727fd16827f9621588115b0588920247c20d07681810526b7bade2b7075bdd6a759dcc16c01aa06a11a7d69d944f4e5537648b0ea33a84e873a0ce7339bce6e2da8b672d84b602d1cb23))) else (if page < 9 then (if page < 7 then 0x88ce9c5a650fd0286a98356810554141aaba7f2a789cc69a5a99ea649a5e974a976961a582a5ca942518a68a413a8323cfa57a95da572a09a7d9f2c9d9a8df9d964bd9be64a3a1f64bc92c23d299a23cc9992809a01df959969f6f8462035806e0007fc9f967d41f447d15f367675624 else (if page < 8 then 0x6179aeb42a540dadadbbf3db40064e4c0b19f9a004013cfec3c08904005801424440245a5947b4ed9271736dc146e45d247409c7370a1c276c19d8674f5d3c01b9aa576d1dc0a42db7977a9dddaddeb71adb6b69ada2b65ad92b63ad8ab61ad82b5fad7404105c64ad3e49fe0a1644fe else 0xa4460789c6a2828701c81a8c68d8a3768da816e522880622f99ce7eb81727e79f9686f89ae26c89de8fba3f68ff87fa0769a8e6a48a1a2878692646a8a28567ec1bb55b4d7ec618171d1a580b0a32183e96a677c33127cf9c20cc0adba8817cd0b719b7a7a188f9e1b00e8ff29f21db0)) else (if page < 11 then (if page < 10 then 0x33502279e61fb27dcc1fe6f7a76b0e6d7430ef09b362867cb81a69599dea87798759e95d7df80820a02492d833f2c9e0f983fa813a21e886a7c09f23804e3056347af05de75a38dc3a20e12200618505d0b0043c62d44ff569d5a915a42609f583de26ba05d9dca78b8fc69dfa43290f else 0x537025796ddba87609cef3dd2b6f25fe64047286e86a4dcd96eae69f6a29a8b6ef497c9259f87adce6e502a83d773ba7dd6f0a6d0442919025f9d96add98a59b71c0e118e4db1481ba7923284908d261ba1a9fb67461c1837f9429740db084ee127371d169851f5aa770552017035c17) else (if page < 12 then 0x1011c3d7ca05dc68265f04d3419da7f8f6437e567d5a8054002d97ea55b949140b11d7a175f9a6ef1f000f087ee21804af16a8df60fa87b32159ca4101d8010dcca5632b4f7285525c79f529d87769d791b7c6471850adf2d9a49e75cd10e23d85390ed0fa8052850b270058479b5566 else 0x3fd8119534c35d3f11c1648794d4155c94525105366f0105c3f046e93bb4ede2df1c0c2dd4ef223c90bb42f0e5897614a23e866f779b9d98a1cc590126e4b94b5c4d3251d0076f74f639f2985013348e1a800fac22d16b2a5d919d70fdd166e8c8e0a96019b7ed184e993cff1a319b9e)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x799de1579a2830a391fc32479e6a77d51da02de9137ca5009a3f173a55fe6b49c0c55991d680f26f85627cca4d8a7c5b9545c49b19a621af57ce1a3a35dfce38fe218989cfcf889df98a329d8473ae80c75364fd9444de506bccb6372284b1eda9288e86a560cc88b766593ef0f9c697 else (if page < 15 then 0x1dfc3f74a003fa122d0581248feb3bd43c344d477010b96cc9a764aea3bd7345cd57faa3da8f591883f81dc5570377d2f4327291c127d4ea52da786a6cd9b4992a2399e1dd6c6a91cbf027189e5f904fc20ec7b4579671257a884598429bc2935a1e689a9fd3f54eec2b80b6b51bd3a7 else 0x57e2986a8f6a1167959ef68486949b0a643886d9e851046cb28b66c0237dc463a655bc57415cf57924ba92ee5db760dd8105528cca3255e2412e3b970edf18a3cc781154400e40a1568a399db93e89021465215688142b4747eb6c72b2a4b0889d1a4cfe47e178c0827cbccd50e68576)) else (if page < 17 then 0x7b224da9df64c97c95f0a9aba8eb794e47991968e967c5e51983a7b27be58bf93800357942a5fa005f27a7ba61793067be9ef5f20a73e4109a16774a769d8fa9269d097969dba80a7b8977a9eaa92113da11eb7940e68dba3ba84d26027641fe0e495dcd20816cd9b37b8557221d0f96 else (if page < 18 then 0x5739103ad71f7ead6d10f0f51369002c37f046846f32c9a0a1db676d55707b17dfd4f7884954178f640092e009b02bdd1015c54f815c167478f24cb976a7fea46678958469b03e200b21b986cc09d87c17b9a47b9846853a6d11dc9b11f247c31f0b97fa9af97ae12323b66bda0f2756 else 0x66980b4a31def667859db32b99dc5ab9f192519d9917fc6e72724e079ccc19a3f39d14a038f6b28809b40f684d2a56dfa26d0555f987e7673bda769553291767899b566a59f467d59e367b59e767ade0f81819eca1729149f559f0a47e7ce4c718e49a015fa47b15e77c4276c577df33))) else (if page < 22 then (if page < 20 then 0x4ab64c62ddde5c799a51f5526978779cada2369fb3692e8326385dd2a32def424d9c419ecdd9712b06ed9eb9c3c9e2842d37a84179f6de5a7bc0ef4662a21197b46378f7a6d49ba67905a767e85f955d17c18f3e7571d85a15251d9da11ed237477353ad1ee3ddc5090bac22e053059e else (if page < 21 then 0x3c5a2503c0e55144c4911235d7e75e17d4027d9bb92d684355567ad8a145d09751ecd01d5ef267fa63e9bd48b67caddaf1b5a4d91e6ea559345cd77360de07ff5ef55a85f095ff1f15944c79d521248b3f78df86ab110d556df7d4f6a23a3f50b7805f1b73331d66576b5ee83f5a6a1 else 0x1809596560df1467193bd7af2485541011379316b1918d7e6923d4892b2d59592357fd89aa604297c436298153354b8fc6236d00f40455e17bb15408f6a48e66f961b9b581991715f9e5fec05821620741648fc740a977541090591b386b6980ce177d5da06660e4a520646ea6798de1)) else (if page < 24 then (if page < 23 then 0x3c745344b559c5373cf6938b15534f5159c532ddab54615633c913f23f8955903f9986566151754c502997d101555818a332959d0a0fd3d563c5e552cdcfdf63b98ef88adeed7c6955132559ce54965c004615523298dc515fc5081584f7e3da90db03b8fae15a8c94536d08273599c3 else 0x1f9a4ab22e64801e84ac31b7a495780ddbb08983b3680e48a9226590996290061927947795b9d67aa84277a1db876d945e625a95838adf171419f0767f152137b25c45758e0240d45be3824e2a389d0d915bd4d27c200eb37c4dc43db1d95391dd7f671cf8a679215f92894886815049) else (if page < 25 then 0x237a4717b2a472030c792128079396ce49a96b450f1e44093125009889e079c2d5627996ac79058f8ef01e2954a2ca4e2e4f7d5b6546e4b2154ce56a0da8f21e8c7a255184a537d5d8057ddf04479d8405f7d7de9e98dde1df87cb371e47c967ddca72e0c966b9478022887d51e815f0 else 0x2b7c67ca4616f6d9c2920449c920a5c9232a4d01c524b467107121e2e5c8000246038c9e3f5458def38144a31e264731f14b791c408dc5a048ec9b56746142961437ed7d291b97d31448cd338c569f5ab26e31e916ab)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x37f567a548d9bc92b5ecb22f58372b2c6a038c2b8e929d553ae3860e672a7596dad4161f75f2789fc62c778a5ea5fbdf111f19518382954497c00ba5f4dece2b224ac9b608b8778c11818ae21e626c7ca38d4001670988b2b2469060f17232b38cd82b319dd02f4aca22dcacd1c48789 else (if page < 2 then 0xae3ab8eae3ab8e8a1e6ffae3ab8e66d08b6ae3ab8eae3ab8eae3868d672eb8eae3ab8eae380bcae3ab8eae39046ae3952ba4aeb8e9f2c86b7af5f1f2e00e3402eeb8eae3ab8eae3a4a6ae3ab8eae3ab8e1a3d4b260f4fa9ae3ab8eae3ab8eae3a5c9141cdd75886b8e15eab8e6121ecc else 0x531ab8eae3ab8eae3a4d15f2e770ae3ab8eae399c1ae3ab8eae3ab8e02a99fb77907c4ae387c8ae3ab8eae3ab8eae3ab8e680eb8e8a22b8eae3ab8e1a96b8eae3ab8eae3ab8eae3ab8eae3ab8eae3a4ddae3ab8eae3ab8eae3a292ae3ab8eae3ab8e6702b8eae39f05189eb8eae3ab8e)) else (if page < 4 then 0xae3ab8eae3ab8eae3ab8eae3a27cae399eeae3ab8eae3ab8eae3ab8e1f1eb8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e91fab8eae3ab8eae38b87ae3ab8eae3ab8e1f72b8e679eb8eae3ab8eae3ab8e233eb8e1faa28aae3ab8e9246b8eae3ab8eae3ab8eae387b8ae3ab8eae3ab8e else (if page < 5 then 0xae39f0cae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae39551ae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e127ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e1f26b8e37eeb8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e926ab8eae387987c707842296b8eae3ab8eae3ab8eae3ab8e))) else (if page < 9 then (if page < 7 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3a5d3ae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e1efab8eae3ab8eae3ab8eae3a52fae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e1e72b8eae3ab8e1efeb8eae3ab8e else (if page < 8 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3a709ae3ab8e else 0xae3ab8eae3a7beae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e66f6b8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e)) else (if page < 11 then (if page < 10 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae397c8ae3ab8eae38792ae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e) else (if page < 12 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else (if page < 15 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e)) else (if page < 17 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else (if page < 18 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e))) else (if page < 22 then (if page < 20 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else (if page < 21 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e)) else (if page < 24 then (if page < 23 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e) else (if page < 25 then 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e else 0xae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8eae3ab8e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0xa0030010004101e00e0060020c104081040638208102080e604082039018e0820408203f8102080fc0630204101f80e7f810407e03b8203f01d807e080fc0760379d84be7611f9d8476761119d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401af603b015806ff01d80ac03737097cdc25b3708fcd816c03e01c00dc06402600b4081c4082031e20410188046080c4052011e204101880b6080c405a011820310178046080c405e02d97847e5e11d978447101780ac04f2d08fcb4223b405a02b006eb01d80bc057d80bc05600bec05a02b005f602f01680ae52111ce037013801f380dc05e027dc05e027003e7014809c00fb80bc0520278f84763e1118e8446d80ec03a01bec03a01b005f601f00e806f700f805c00f3c05e01f007cf00f803c00f3c03e00f005cf017804401f3c03e011007cd016807401b3403a011006da01d0088037a011006802e480a4022009,0xb080aa40a750a460a1709e809b9098a095c092e090008ea08d408be08a8084407e0077c074e0721070b06f506df067b064c061e05f005c20594056605380522050c04f604c904b3049d046f0441041403e703ba03a403760348031b02ed02c002aa0294027e0250022301f601c9019b016d013f011100e300b50087005a002e0000) else (if page < 2 then (0xb8847ff81bc09e02fde06702780bff81bc0ce04fde06b02780bf881bc09e02fb68437c81c40d2029f206903280a7881a40ce029f2071034819ec2141b084eec212fb0847ec211db08447f817c09e01fbe057027807ef816c09e01ffe06102f813fe817409a01dfa06102e80770817409a01dc205d02d8077c81840b2049c205902b81278814409e011c20510278047881840a204fa204f02480468813c09a011a784be9e11fa784469c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0be04f007e781bc0be04fcf037814409f9e05f028813e9a11dda04d02280376817409a045a204d0228036e8134096045b604f026812f140ca045002e2815408a005c5032815408b8a0550268117140ca049022e28154092045a084ee82137a084be8212da084a68211fa0847682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070020,0xab80aa20a740a460a1809ea09bc09a60978094a091c08ee08d808c208ac08960880086a083c080e07e007b207840756072806fa06cc069e06700642061405e605b805a2058c0576051204ae047f0450042103f203dc03ae03800352032402f602c702980269023a020b01dc01c601b0019a0184016e01580142012c00c800640000) else (0x7f82fc16e0afbf05b82bc13ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827ef81700b7059029812c036f605f02e016e0a604b00dbc41820b1054f883041620adf105882b4153e20c105882bfc41620af054e082c415e0a9f105882bc15b620af05682afac15e0ab045f582bc15a0abe705b82bc14f6e0af053821f9c15e0a9053f08304142099e1060828413fc20a104f82670414209f04ced827c13608be106c8284133b209904b82568413e09904beb827c132097b704f826412f9e0af04f823f24152099044d48264112087810388184083020790308106040f2071020c081f40c20418103e81c40830207d03c8106fe17dbf85c6fe161bf8506fe13bbf847efa161be8506fa11ffe07b02d80efe81ec0b603bfa07b03580eff81f40f603bbc8506f211fee06702b80dff81dc0ae037f207702b80dff81e40ee057fe07903b819ee2161b88506e212f,0xaa70a780a490a1a09eb09bc098d095e090808b208830854082507f607c707980769073a070b06dc06ad067e064f062005f105c2059305640535050604d704a80479044a041b03ec03bd038e035f0330030102d202bc02a60290027a0264024e02380222020c01de01b001820154013e012800fa00cc009e00700042002c00160000))) else (if page < 4 then (0x2020ff07c83c6020ff07e8386020ff07e83c6020ff07e83e7fc1f60df05fff83ec1de0bf8083fc1fa0fbfd07d83ac1b7fe0fd07d836ffc1fa0fb075ff83dc1ae0b7ff07b839c16ff20f706b82dffc1f20f705bff83e41ee0e78083c41da0b1f10778344163fe0ef06782bfc41de0cf057ff83c41de0afff07883bc19f0107e83c41dbfa0f107682b7f41e20ed066fe83b41d60cdf107683ac15be20ed0758337e41e20e9054f883a41ce0a9ff06f833c13ffe0df06d833f841be0cf04fff83841be0cffd06e836c19bfa0e106e836f841ba0db066fc8364192099f90708364133c20d90648267841b20d704cf883841a20c9f1070834419be20e1068833fc41a20cf064f8834419e0cdee06f034019e0ca063023b4419e0cb027ee833418a08ded06e833418ba20cd0628237ac19e0cd065ed833c19a0cbe90648314113ca0c50428117941aa0c5022ea833418a045d5064831408b0006082f81780b80580283041620a1020e082f4162041c105f8284083820bf0588107fc17e0af04fff82fc16e09f,0xc160be60bb60b860b560b270af80ac80a990a6a0a3b0a0c09dd09ae097f0950092008f108c2089308640835080507d607a707780749071a06eb06bc068d065e062f060005d105a205730544051504e604b704880459042a03fb03cc03760347031802e902ba028b025c022d01fe01cf01a00171011a00eb00bc008d005e002f0000) else (if page < 5 then (0x1980ac04c0130058018fe05402600fc02800c7f03e012007e03c0043f81e009003f01c0021f00f004801e00e0010fe07002400fc0600087803801200700300043e019809003c0130021e00c804801c0090010cc06402400980480087c02a01200780140043c01200700118043e013c09003c00780219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd2069e7033f28197840c3be05fdd02eed816f640b3aa055d1028e68136fc07f72039b3019d880c6bc05f5a02dab015d480a69c04f3e01f9d00ecd806e5c02f2a0158f007c68036240130a0058083c41c20c18083e41e20c18083e41e20e18083f41e20c18083f41f20f18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20e1,0x90108b8086f082607dd0794074b070206b90670062705de05a20559051004fa04e404ce04b904a4048f047a04650450043b0426041103fc03e703d203bd03a80393037e03690354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b001800150012000f000c00090006000300000) else (0x3d81cfb81cfd81ac057bc0ce027d2067013e50228097a819408bb40ca025ee05700bdf02b805ec815c02fdc0b2057b2057023f3009f302bc101e8077c8104073040720298203901bf500aca015ea039e402bc8097300af2033ec06e033b4052025e805400b7009d40273805c00f3802400f1404a0058a00d002f6a3abf40396eec36cff03f01e007e03e01c3f81f00f003f01e00e1fc0f003f01cc0e1fc0f807001f80f0060fe07c03300fc0780267f03e019007e03c0123f81980c803f0130091e00cc06401c0098048e006603200c004c02478033015c07002600bbc01980ac0380130059e00b605601c006c02cf005b02a00e00360147c02d813c07801b007bc016c09e03800d803dfc0ac04f01f805801ef005602780e002c00f7f02a013c07e014007bc015009e03800a003dc00a804f018005001efe07802600fc07000c7802600e607000c7002600e606000c7803801300700300063301900980260120031e00b604c01c006c018,0xb560b420b2e0b0d0aec0acb0aaa0a890a680a470a260a0509e409c309af099b097a095909380917090308f008dc08c908b608a30890087008500831081f080d07ed07cd07ac078b0773075b074306fa06b10675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153011700db009200490000)))) else (if page < 9 then (if page < 7 then (0x1dc0be05802bc14c08ee2839419bc50728326800c0040010407c03001047809e03e010007c034016e283341937003c81c40dc06803081400616004001840bc05c0280082c006102f01700b005001071409a049fd07a8357f41f20f5fb07582afec1d60cbfb07783afbc1da0ebf7073829fbc1ce0c7f7077839fb41ca0c5e90728317ac1cfd60e5fb06d826fec1b60cbf706b825fdc1be0d7d50628257d41aa0c5dd06a8317641aa0c5db06bed8357901a80cc0640314109fa0bd056fe830417b820bd056fc82e4133f20b9054dc82a4133f20c105ce082e4133720b704cfa8257d414b7a095bd052fa82cef41675a0a5042d682a414b32095042d582341178e0a7043d3825c10f2e08f043e3822410f8a0a5042e2823410b8a089042c582161c10bf40f2075e6033,0x93d08f408d108ae0857080007dd0779072206cb06a8068606640642062005fe05dc05ba0598057605540532051d050804e604c404a20480045e043c041a03f803e303ce038503630341031f02fd02db02b9029702750253023e0229021401ff01ea01d501b30191016f014d012b010900e700c500a30081005f004a003500140000) else (if page < 8 then (0xbe02000fa07403601700795c03e01800ba05a02a0133f01f00f606a03301900b4022eac70307201c40da066016eec357f5638183900fe06f032013f761b0c0be04f00fcc0160088024010006802800c004b601c00da06a032013005955010804f00f803c009f20f107703b01a00b0b805802a414808f043c3009802c0080034014004a0030010007f02080f006e020a0030010004101e00dc04001fe406a03301900b405602a0088025c80d4066032008802400a0030013901680ac05401100480140060024ac0e405a02b01500255d01100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801470237683800c1b68d5e0d606a01580a9ac0d0e0ce02772c38b83980cdcb0e060e403270236c83680b5b68d620d402a6d835783500a9ac0d0e0cc0267563a083c00e1d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338181c5060013bb583f80fddac1f807ce7c717e046dbdb06b1d60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa808604200180091c02280f004001d00d0016000e106082f81780b004cd000e206102080f80780290107303581900c70434001f20e506c03141710006102f01600a003e010007c03400e,0xee80e910e3a0dd80d7f0d670d0e0ccf0c600c090bbd0b740b2b0ad40a700a0c099d092e08bf0875082b07f907c707950763073106e506b30681064f061d05eb05b905870555052304f104b204800441041c03f903d603b1038c0374035c0344032c031402fc02e402cc02b4029c0284026c0254021501be0167010300c7007d0000) else (0x2020fe07e03e01e00c0e805c02a414c0a40447d03b81d80eb06502abc01800b105602a0121d80dc068033419408cbe02000fa07a0360172000ff07d03d81dc0defd07d03d01d80dc05e4001fa0fa07a03b01790007e83e81e80dc05e5c028013209604a0223f01c00dd06a0330139bc0be04f826812c08eee05802bc1540a60477702f81600af055029a000f107703b01d00b0d805c026412c0940444001e20ee07603401610007883b81d00d00584001f20f40740360171800a104f0270130090e0050827813809804870030014209e04e0242000ff07b03b81bc0be8003fc1f40ee06f02fa000ff07d03d81bc0bede050027c1340960475c02c01520a60520223c01d20e60720320151f00e907303901900a8e006883381980c804878034419c0cc0640243b01780b00568290119d80bc05802b41540a48003f41f40ec06e4001f20e806a8314171c506482175883540c205f027df810007f03d01840ae03e01bdf810007f03b01840b603e01ddf010007d0398170079c505b80ded8120036008554017807c01e0048003f41f40f40668314179c505d80efc419e0be05782a814c09f8003f41e80f106e02b6740ba03d00f807602a00d4001e20ee07283141610007883b81d80d0054ce817403e01d80e405401ae046b1ff07b03b81ce0de06d02f8175e20e406a034419e0c50427141f00cc06402600f0018f107682dc15e0a9ce05f82dc15fdc0be05802bc15408ecc04e024011a08a04255400500180094006001c408203e01e00e0041e20ec07403841a00c105876b08083040f8078,0x11f611ac1163111a10d11088103e0ff40fab0f610f170ece0e850e3c0df30daa0d600d170ccd0c830c390bf00ba70b5e0b140aca0a800a3709ee09a5095c091308ca0881083807fb07b1078e074f06eb0687063d061a05eb05ac0555053204dc0492043b03f103a70350033802d5027f022801ec01bd0174012b00f90095003f0000))) else (if page < 11 then (if page < 10 then (0x71427407a01f00f007603700d4d816c07601f00e006e032003c001e20ec068033c1600afe2833410b8a0b8050026412c0859401a00ce030014804400f0007083701b00cf050013e000f1077034019a0c1056d04076030016808003a00bbc02000f207603a01240711002480c004001100700323805c01d808003e01d00a5f80fe076038818409e03e8003c41ca0cf06282c3601820a004c8258111fe0f1070835419e0c58003c41dc0e806802b7f41f20f607883a0171f20e106f03701a00a0fe07e03e01c0081020de010007903981a0071b00c505c0280132085e705c02c01520a40445b82c01520a404c821e000ff07c835416e0999501a805c02c015802b5416c09801b0062e815c0ac055822ba81740ae055822be01ee0e606b02dbf81f60ea06d02ebf01f60ea06d02ebf01f00f50720352e810007a02080f8076030010006802b6004001c40c205e026808003b3a05d01fc0b603e01d80c803b7006782000e206c02f813c0612c02080b405402400e80463807d030811404001d002ff83f41e20ee06802c015b7c04001f40e805b01d80765c06e01f00c005e026005c700b803c010007402800bff06782f813e09a04b023af808003e81e80e805c01e58010006102f01700b00209400e006002901300900114c03601700a004d0250032fc08003f81e80dc05e01f4780bc03e010007c03400eb802000e206e03401400617004001c40dc06c02800c25c06e01f00c005e02a0074400a0030010004401c0088003f41e20ee06783341611c01e008003a01a00a00323805c01e008003a01a00a7082e013209604a0222000fd07a037019a0adfe06002fc1740b60577b03781b00d7063025a000e106f03701b00d08083f01f00f00700302020fe07e03e01c00c0,0x141713b3134f12f812d5128c123511de1187113010d91082102b0fd40f8a0f410ef80eae0e650e1c0dd30d890d400cf70cae0c640c1a0bde0ba20b660b2a0aee0ab20a7609f90995093108cd0876081f07c90772071b06c4066e061705c00569051204bb0464040d03b6035f030802b1025a020301ba0170012700de0094004a0000) else (0xe7c715037813c05fb80a003e01800bc04c02000880380110007083041780b805802bc13fac40c205f02a013f5883c00e1ac40d40660326b103f817c0a801feae6b1d62013f907382dc1600a90526362e882b8150037013d7e04800432e83c41c20d102701235883800c1abc1c007f02f815009f0007c83d01e00e406c03201700a8d6065d0e28130091ab838a04c02476a35781c40de064027d54009fc83241600a90520267d018a0bc05c02c8132085e7c6edf9078838419e0af054d54027804401e004aa8110028013c08a0300100044019da8d5e06a0330193e41e20ee074038419e0b0e806ed03f81bc0c804ff907883b81a00cd05682a7b51abc0472e02780f807603001780b404dc08d5e013e046af039f6a381df810007f039813c07df20f1077034016e0af054eb102d01580a97c04001f40e804d02280f001b0007c83841bc0dc06802663c05b02780f807602000f803b811abc0c205f02a013f841bc0dc0678324140099ff07e83e41b00b7f006002000e80680280110070030011fa0e106f03601a00a0fd07c83a01c20d805c6ae0e282175707140cbac41ae05a02a6b10b0035010006102a013c09a02000ee3605b02b806c02ee280e40326ae0660132fc02b00597e0150028db60da02d63405b00db1a02b805da18190048d620d606a01580a97e81580a801600a3811abc0b405602a702357835c0b4054,0xff00fb10f350ed10e920e6d0e3b0dfc0de40dcc0d830d370d120cc60ca10c550be40ba50b730b270b0f0ac60a700a580a0f09d0095d091e08c8087c08260801079d07780753073b06f1069b0669060505ae054a04fe04a8046c03f103a8035f033a031502e30263022401ff01da01b50190016b0146012100fc00bd007e003f0000)) else (if page < 12 then (0x8e017004001d00d003358197438a0558003f41d80e4066032018a0bc042714180051007c001f20e806c03041600ae0548280083fe0fd06082f81700b005065c05d02b815802bd5c1c5002eb032e87141abac40be054027807f58858010006102a013c0920450100077fc1f20be05c02dc16409601b73e38a84e826c0ba05b01bc07c03c01d80e006f600a7033810006e030817809e049022808001d55009e02f0078013a01c08d5e17e04001fc0dc06402f015007c03bb802000e206e0328114061abc2e00fe04001c40d805002280c005f6004001840aa05002280831a02d815c0a8013c001f20e706c031c1718a0b805b02c015c0a9042eaf07f01c40de064027c001f20f007203301900c505c02a0109780b803e01e008003e01d00d0038019100278124060029010007c0232e037013c07c03701780a4023100278124082029010004401d55022004f02280c0040011007df023808003e816c07602000efd03081780a004100e80500192c03600c005a02400e80465806c02680f005a029008ff03800fc06a03301900c11c02e00ec04001f00e8032fc07f03e81b80bc04101dc7007602000e805002200be284d80ec04101d80dc02d1e03f815c06e02000f806b5783800fe05f02a007fac19a0b00568290117f20d7067832416e09ff907883b81c20c90587f83c41d80e8070833f9f83f81f807e03e73f07f03c00fc070e820f004801c002174813c09000f0042e902601200180085d204f026003c018aaa0e004c0180031e20c905682a4133cfc1f80f003e01c381808ef008003c81d00d006002d015009003800c004b0010006e02080f806002f013008001d4007803001000740340140088038019e40e204f024810407c03c0178082800f006002000e806802200e002c780bc03e01d808003e01d0074001f40e805b01d808003a0149701c40d603e01d80c005e00ed806402e01500a004c8250120084b802000e206e036012408a030,0x164015f615c41553152314a5144f141013eb13b9137a12fa129711fd11651126108c10350fb50f5e0f1f0ed50e7f0e330db50d390cd50c710c0d0ba70b430ae10a8a0a3309dd0986092f08d80881082a07de0795074c070306ba067b063c05fd05be057f0540050104c50486046e03d6035902dd026e01ff019b013800d400640000) else (0x3000fa06102e016009e04101f00e0041da8d5e55409701c80c804f01f00ec06002f00276a35781bc0c804f017ce817403e01e00ec06400d005e002000c2055028011408203e01800835883e00c205a02c81531b17441dc0cf05f02a813e02e01475638181bc0c804f017f56381853819c06e03201780a004f015809c01d80080027810407c03c01c008003e013c0027810407c03c01c00c004001f009e0010407c03c01c00c005e023010003bab1abc1e007f037819009f97438a16007002000bc0550105000f206102080f80780300105d00480042aa83f813c07e00f55507002780c001eba009800c76a2d381680ac054aaa0fe04c01f803174013c01efe07e03e4180011ba05a70115d22d4808ae9169c13c02200f70835418209fbf40ac048010406202fd0e0ce03f81f40bc04502080ec0700300178082000f907a03c41b00b8054ec03201820a805002641280900426b1039c001fa0f907b036017197025c0ba05702b00dc03e018003a2004f02680c004001d008803a000f907a03c41920b804cdc010007903881b80a0030014de02e00f807602000f807402800e8f017807c02000f804e800c003c818408203e01e0082000e106a833c18a0a0027f02357817c0a804f00fc001e20ee076032418a0b0be02000fa06502e01140791e01f008003e0130076ae0e2814409e011d5c1c506ad0018004101f00f006e0300105f807602a811804101880478a13602f815c08203b01beb032e87141980c89b02d80ec03e01d80e006e026d5c1c502aeb032e87140cbac0cba1c5038814409fac0cba1c5028813c023ab838a0e5d6065d0e2801758197438a085be02000fa07a03c813408a03cd106683141780b005682930010007f03b01b80bc04101f00f00700208003f41e80f1068833418a0bcd6065d0e281840a204f,0x14c2144513ab135f12fb127e123211bf117310d9105c0fdf0f620f090ea30e3f0e1a0ddb0d9c0d770d380cf90cd40c980c730c4e0c0f0be00b940afa0aa30a330a1b09d1095e08fa08a3083f07d00786072206cb067f062805d105870548052304bf0466040f03d0036c0347031502c9027d0258022601f40190013a00b0004c0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x2bc13e08f0426f02f814009f04b02241099e09f0478212000ff072035019e0be05bff83e41dc0e406f03501820becd056823410d5f8aaa012cf057823c109140860426362e883b813208e04200d805c02c0146b12e8027810804f0078013f41f20d10648314183fa0f907883841a80cc06483141820848003e81e80e806102f017009204501e0083fc1f40f9077037817d7804001e40ca05802280e2e008003881ac09e04d0184001f80f1077039c1a20c505802b01530007c83d01c20c9054cb80dc03e01780a805200eff07e830416009f04cc001fe0fa07c03781ac0be05b4001840bc05b02800ec04001d00a4b80ce04f01f00c005e0290077c83c41d20d406603141090007c83d01e20c904cec20e283538a0ff07c813afd17441580a8012c7009a03b010007c03a014ee07302f816c0b005782a8151e20eb066830415e0ad0466362e882b8150041018f883ac1780b005682901190007e83e41d60dc05e7f83581820bf04b821ac007d03081780b004100eef02dc14009f04d023b8a0ce05882870010007f03b01b80bc04101f00c0041dc0c105802bc15409f0476282e01600a90530216000fd072837018a0bce060f003870303901a80cc0648003f81f20f407403981700b6d5c0ce05d02b815809c04801bb2c17409c04dff03f01f60ba04de5c09d02e80e603e01e007c03b55008a01d008803400d3a05d00f807803b011806a3805502280ec04001f00ec001fe0fa077037816f2c02080b405402900e8047fc1f20e80738360183ee0d70608280132094d6065d0e28396aa044407c03c01b80bc05a02a008802afd02b015004101880470017e06102a81071b17441f20f1068033c16e04101880b63805c020808003a01400676b31b03fc1e20cf05b0104072010,0x1432140313ad137e132712c4129512701241121f119f114610fd10800ff60fad0f560eff0e810e370de00d970d330cc30c5f0c090bbf0b9a0b6a0b2b0ad40a710a1b09cf0979092f08e6088f084608160799074306fa06b0068b064c05e805820553051704b10465040e03b7036d031602cd0284025201d20186014a00ca00730000) else (if page < 15 then (0x2f013c09a03e01d80c004001f00e8046e807c03b01780b405202000e8068019ac0cba1c503700f807603701780b40537403e01d80c005a02a010007403400cbc05c02680f807602000f807402200ee0465d0e2858010007d03081780a0020dc05001f00ec05e02d010007402200ec003f81e40dc05e02080f006e020ba010007f83e41dc0e406a02f803d780b803e01d808003e01d0070032000fe07d03a01c407602f01680925811c02080f005a02a00e80680233a09602e80f404101d80bc05a00cbf02000fe07102b813c07c037ee07683ac17c0b605802bc151fe0fd07c83901b60c005b0267fc1fa0fb07c83901c20cf05f6b10a081f40f206102a8104071ac428207d03c81700b004101c7f03e81d80e805e02681040770007f83f41dc0e406f035017d0007f83e41dc0e406f035017dfc0f9070833c18a0c104f0267901800b405402000e80680191102080b405401d00d0046e0080038819c09e04901871427406b01d80dc03e01db801e40e206e02801040531c030815407802000e806a000fd07c83bc1c80c9060c400a0041016807402200ee2a0fe07803380de064017df80fe07d030813c07602f8003fc1fa0f407582b7fc1fa0f1074033c19bfc0fc07c02040e2041fd07582c015e0ad05277030416e0af054823bfc1fa0f907582b79f83e01e007803855507f03200fc048d5e0e00398183ab1c0caa812e037019007c03b01800bc01c004e0617e07202000fe07d03301900bc04f01f75638185f810007f03e81900bc04f01f00ee3c05e01b808003e01a0074a00f204901800a4048011c6812c05702b007603001200740237e015809002080c7f41f20f607882a71a02b8120041018d5409604a007603801680a404c011ff07e83841bc0d00668282000fd075836c19bc506002000ec04101d80dc060016ff07e83e419a0c105f01072f8714083da8aaa1c506afe03e41e00c102080c00415541f809e03e007ae8030414201e00c5d22aa83c013007000c6362aa83c015c07001755507002b00c002c,0x172216a6162915a9152c14b0143013b4134412d1126211f21181111010ac10490fe60f830f1d0eb70e550df10d8d0d2a0cc90c720c1b0bc40b6d0b160abf0a680a0f09b8096e092508dc0893084a080e07cf0790075e06c4063705aa055304fc0489044a040e03cf035c030602c90258020201dd01ab0155011600d7008b003f0000) else (0x1fe0ef06781040630007f83f41f20e4070833c193c508003fc1fa0f90728386000f907b03a01b1bb41f00f00700204083cfc1f80f80780204083820ad05481072f02e816c0900198043c41dc0e706803341600ad054fb839c1700b00548293fc1a80c1050027c13408eed46ed0780380102041fe078038015c08103f010405dc50780380120070028813c021978bf20ba05b020008203e01c00c004c02000b7141ca0bc05c02c015a0a9cba1c5078014409e011e0465d0e281680ad8d815c09e048010406201ec6c0b60570240082036018e3605702400e2041018dfa05602400e2041018e3605702b0120041018c001fa0f907b03ac19a0b804cc001f20f606a82e01330007f83f41dc0e4070830413fda8dda0f003876a35783c00e11c01d808003e01d0088016000fd07d039418a0bc8003f41f40d506282f2fc02a0120041018eb032e87142c008003c81840bc05b02780839418a0bc05c02c812997438a0e502af2033c17c0b705802bc109ab838a10007f83f419e0be8e017009a03b010007c03a011b603b01b807c03801b80c806002f013003a740ba02d01580a803e01e00ec0340120050018009abc2c00fe04001840b005002781140417004001c40ca04f02280c2000ff07703901bc0d4067831c17ddac2000ee07203781a80be03f01e3000fe076030813c08203e01800bc041abc2c00fc0780350100070030815009e04902280825c0cf028813c07c030017809b9c1c80cf05802bc15a0a9045df02e81560a004f827012c08ecbc5d10e282e816c0ae05602a00f403e01e0068011cf838a06a03376a3a09abf2e87141c006a03301838b1ac0cba1c50724b80dc04f01f00c005e029003e5d0e283c00e006a03376a31a82e80cc02f015fe83841bc0d0064827c1336a0aaa0900090043a004780e405e02a00f806e02000f807401c004fd07c83c41dc0e806a034019e0c80628212740ee07603ac1940ba01f00f007603700d6e02780f807803b01800bc05a02000e802f8a07d03701ac07803b01b80c005e00e,0x173116f51691163a15fd15b11565153614ea1487143e13e8139c133912d5123b11e411981159110010a7105b100f0fc30f5f0f150eb10e7f0e4d0df60dac0d620d230c960c4d0c1b0bc50b6c0b080a7e09d9095909020891081e07a106fa0696063305d0052904f704d20486044703e30397034b02f502b6021c01920107007e0000))) else (if page < 17 then (0x1a80cf05f028013e0990427e83e41c20d40678334133dac2000ff07e83e81f20ee06f02b7e41c20d00668304133fa0f907883501a00cf06282c01090007883b81a80d006282c0152084f105f02dc15e0aa054ff83e81ec0e406a033c17ddc0e405f02dc1600af0470213e41c20be05b827c133800be05b828013e099ff07c83901c20d406782fb9f83f81f80f00408107b81c80c105f02bc15a08e0427f83e41c20d40680334141fe0f907203781a80c1057f2033c17c0af0550298109d5cd0e17e06702000fe03ef906d0364133abc0e406a033019004400a0030013c41c80be05782a411c084f907883a81d3740b6059c001e20e806a033c18a0b00427f83841be0d4e283c41c20dc06c03501a00a0ff07e83e41dc0e406f035019a0bf04cff83bc1c80aff1077839015fc80de068033c1940c60578213841be0d4067ef83741a8097ea07202dc1520a7ed073033415be20ef072033fab81cbfc1e20ef0727f837c1a80cfff06f835013ffe0ef072033ff41c20dd06b77839019e0afdf06a033c13fb40d606a7503981c974825809c04801b009a03c01800b4049fe0f907a03a01b00b7ed073fe046af0b001840b805802a013c09a020fd07d03d01d80e105e4001fe0fa077035019e0befd07c83c41da0e807202df76004ff41f40f406e03341780ad8f016c09e03e01d808003e011d5e0e003e81740ac05400ee362e882bc14e04101cdfa2e8830416202c0146ae067027802200ffc07c0380102071020ff835019e0b7050027c1097004001e40e206e02781240612e037013c07c03001780a8023978c6c5f905d02d810007a02080c0054020,0x12a5124f11f91186113d10cd105c10130fbd0f5a0f110ec80e720e260dc30d6d0d170cc10c680c390bc60b700b410b1f0abb0a8c0a2809ab097c094d08ea08bb088c0850082107f207da07ab077c074d071e06ef06c00691066f064d05cd0584056c04ec04a3044c03f603de0388032402cb027f023301f401ab015500f1008d0000) else (if page < 18 then (0x2fd02a012007102080c7b503c00e0023d625d02aadb82a414009f04c8217b51abcba0555e7c023880184092030014808002200cc6c5d106082c405c02c9003501980c8022008002800c0049600ec06002d0148044017d58e0655409702b810806402780f807603001780130813408203001000740280110075d005d027012003e01d80c005e02d010006b541820b205202840837403e01d80c005e02d0100074034011fd07a03c41b80c1056fc83541820a902080c25806b02080c005a02400e80475c18a0b8050026410b97438a0fe06701bc05fc507f83e01c00d4060828013e0990476b032e97442e00c103c81c40dc061028013c082030ff06a030414009f04c82381090007f83b81bc0d405f026c12ff20e507083141820b804cf40376955025c06e03200f807603001780380096a012004f017804801e004cba1c50428196d80f206e03380f807003701900c005e00eed465d0e283380de02fb6037019c0ae03e01c00dc064030017803b1b17e417c0b8059029812c036de06a02f814009f04c8238109ac0cba1c508003841a80cf0608267841be0c104ffa03901a80cc06403141780b80597e83e81e80f10730314183e20e5068033818a0b00576b109b02d80b405902280f80700370197e83e41e20e406d833c19b40060010407c0300128082aa013c03e00f0026b12e91554120010e283801aa090028813c021a00a003801800b405202000e80440111c030816c07602d00e8047b81a80d006782f814009f0427141fc0fd07c832418209f04cff83c41c20d80668282000fd07c837c1a80bc05c7e83e41e20ee075033c19b8d8ba20e406782f811c08401700b0051ac0cba0fd07c83d01c80b005682a6000f9078835019e0c906282c01090007883b81a80d006283041520848003c41c80d406783141820a90424001fa0e106a033c1920c50507e83e41c20de06d033c19bc508003c41c20d806682c015e0a0f907203781a00cf06682c015a0a9047022ff41f20f1072035019e0c506002c0108011fd07c839015e0ad054f141fe0f907203781a80c105bc001e20ec072034015e0ad,0x180a17be178c1767171e16ec16d41670162415b4155d14b6144713ba137112f412ab126211fe11b5116910eb10440fe10f7d0f270e8d0e340e020d780d2c0ca20c3c0bd90b660b370ac70a710a1b099b094508ee08af08700819079d074606e3067f063605df058905090496042503b4034302df02890218018e010400bb00570000) else (0x1dac1d80dc06082040c2041b500e0048018009e02f0078012000fd07c83c41a20cd06282f2000f907883901c20de06a0314140084e7e0fc0780304102041dda0ff07e83901c00de06a02f81780b804081075715f838a13b02f013c08203e01e00e004001f00d6ed07e83c01dc0e4070035017c0bc05c0204083c0c2fc08003f81c80dc06402f00f8076037e4067830416e0b005782138a14008f010407c03c01c008003e013dd8073ba40c1050824003c01800876a2aa824002174023809e04e013407602000a6870b003e019808003081780a002000ec001fe0fc07c03c41c80de06b033017c0b605802b35807141980c8002c001f40f206c02e010407c03001065d0e283301900658003fc1f00e607203781ac0be05b70236183800be04f00fdb013c07c03b01c00dc04c02000f807402d978bf20ba05701780b804f010007c03a0148e00f004001d0098032f017007602f010007c03a0140074001e20ee072834018b8a0bc05d02c015c0ad042f1410204e8003e41ce0d506403141820410187e83e41c20de0680282000f107703901a00c9062830415b7402000ff07e83b81c80d4060807a000fd07883b81920c506082b72e03c41d80e506082f01740ae04f027012007a02080c2000f9072835c18a0c1dda1c507f83f01f00ec074033c1980c804081078a83f81f80f807802040e4041fc07c03c01c80e00408190083cfc1fc0fc07c0204083dac1f80f804081077687141f80f80700330190081020eed07f03f01c0081020eed07f03c01c0081020eed07f03e01c0081020e402a012008f0448213e01c00d406402e014009904a02235883e01c0081020c001f20f406b831c1710007e83e41de0e406683141830007e83c41c80cf06682c39f83f81f00f004081078a10007e83c41c20ce0668306000ff07883b01a00c505865c09d02e813c09c01f00f006402acb80ba04f010407f8e0b6054029f8a04e018e6032018204c0240104058028c105702400820318003c41c80e106a03141820b005782b41090007883b81c20cd06082b6fd02b015009002080c7901c20d4068833c18a084,0x180517ac174616e216641618157e14d7143d13b0135a12dc12c4126b123911d3115310ae106f0fff0fc00f4f0f030e790dec0da20d330ce90c930c700bff0bb60b450ad20a6e09ba097008d60870080d07c10782070f06c30677062b05e20572053304e90485042e03e2037e032702b402750246022301c0018400f900a200560000)))) else (if page < 22 then (if page < 20 then (0xaa813609704a016c06e02280f807003701800bc053e20e106f0324182099ba01c506f030416e0ae054027c108018f1072030417c0b70578238109c507f83781820be05b82b81500a004f826411e084e283fc1fa0e5070035018209ced60ff07803941a80c506082700f00410186ae0e2833019155438a0fe06603200fd7401b00c806082a01280900420078031fc0cc06401f80a204f008f141aa085cba0cc06403140aa0458003fc1dc0e406f035017c0b7cbc0ba05b027808203fed60ff07703901bc0d406082f80fc07c8003f41e80e606e0314179fa0e4070835019e0c506082801091c02e00f004001d009eb032e87140e406a03301680adfe0f907203841a80c1057f5635781cf6014009a03c01800b4052020008803a3803c016808003a013008c001fa0f9078834018a0c1057eb00e283940ab0007f03c41ca0c505802ba5806c01d80c005e02d0066b107e03e01c004101f00ec06002a01000772e02e815c0ac04f027007c0300100032000ff07883b81d00cd0584001fe0fc07c039017c0b005782381090007f83f01f00e405f02c015e09f0425d007f83f41c80d406082bc03d0007f03e41e00cf064830409c041e2830416e0a004f826411de20e106082f81780b805782831b071413c04e0170078021fe0d4060828013e09a04b4001fe0fa07883901a80ce06082f81700b605802bc1530007f83e41e20ee07203801a80ce06082e01600a9e284001fe0fb07c03c41c80d405f02e016e0b0057e362fc84001fe0f907703901a80c105f00da000fd07c83c41dc0d00585f810007f035817809e03e01ddfa2e883040e2041018c001e20e4070835018a0c105782a4109c509d01fc0b603e01e00ec06e01fd6065d0e283f81e00ce037f6a39f83c00e1fa0f9075036018a0c105c7142000fd07283801a80bc04e4001fe0fd07883901920c506082b6fd174418204101600a32e87141c005102780477017808203e01b80bc04c02000f8068023ac438a0f9037819005f7e018204101600a3811abc1c005f02a007f5784781c005402780f807602000f807401d55008a0170050026e8155400f1002280c00400110070017b51abc29c0ce03701900bc054028013c09200e,0x1914186d182417a41741169c163815ab1579152d14ad1457143413e81384133812b8126111f111a7114110eb10c6104a0ff30f8f0f5d0f060eaf0e220da20d4b0ccd0c4f0be90b780b210abe0a650a0f095d08b808130786072f06cb067f060105900537050504af044b03da038e034202b9026d022e01e20155011600f1009a0000) else (if page < 21 then (0x38b9ac0d0e1c507e83c41c80d404202040c806102a014008203b00f8074009c508003fc1fa0fa07c03c41c80d40668107581a1c38a0fd07c83c41c80d404202040c806102a014008203b00f8074009c08db26b034387142000fd07c83c41c806102e80775784781c0054027810407601f00e803b58197438a110028013c082030014808003a0110075001e00c005a023010007402200eaaa1c507803540e155438a0fe07803900fc070ba055509d02e80f403e01e00ef9f155038a12e03700f807603001780380090207f020eec08003f41f20da06a02dc1330007e83e41b00d705bf141f20f0068833818209002080c2000f1076034018a0c1057c001e20ee07603401800ae05602438a0f804801e009e02f007c001fa0f1070832418a0c104fc001f20f407883a01c80cc0628264109740aa810007f03f01f20e1068031418205e02080f8078038010007c03a0110070012000f107203401820af04f82138a10007e03e41e20e407083501980c10420107c41d40e405c02dc1600a90524001f20f407382dc1538d815c0a804801040620118003f41f20f107203501a20c50608213b59ac0cba1c508003f41f20ef06081f00f1748aaa0e004801800210007e83841bc0d00678334133ab838a10007883841a80ce066030413204f01e00c004001d008f6a358155438a0e58003e41ca0e10628267579740aaa0e003076a2e815541c0060aa80ba04201e80bc04f026810407c03b00f8077e41dc0b005782b415208e043c001f20e4070835019e0c5050021381997438a14107c02000fa07103200f007603801bff83c41dc0e106a034018a0b00548213ab1c0cd5e17e07002000fe07d032015009e04101dc001fe0f1072035019e0c505802b4109ba0d6062826f2e974038a110066013c0920300100074023974c6c1c509703c01c80ae05402400e004f01f00dc06002f8003841a80cf064828013374022009e04e024009e04d0180083811abc2c007903081780a004101000778a04e024f6a376808fe41e20cf06283041520410187083141820b604f026410bda8d5e17004001c40dc050024811406002de2830416e0af054823a000f9078037c1a80c105c0104060020ed46af2e9155413001880022810407603801780b4040005e2827c09d978bf213a05d02b807c03c01b80b40358d8bf20de06a030415209f04c821006ddac1be0d406082e00f8078ee072030417c0af054827c1090107c83040820300107e83e41ec0f007783141820a8,0x1c3e1b491abe19c9192218a217fb178c174d16f4168e160115df1579152f14be146713f6139f133b12bd11ae114a10b2104f10050fac0f2e0ea10e550df10d230ce40c9a0c5b0c1c0b820b1f0aae0a07098a08e30865083607a906e80691061e059e057b055604f3049d041003c6034802fc028c026901e90169011000ad00630000) else (0x5e025008003c81c40c804c02401140700300148090030010d6265d0e285c010a08003c81c40dc04f0186b10b802000f2071037013c09a0308003fc1e20e406a033c18a0af05682137683fc1e00ee07203801bc0d40668264102041d6065d0e285c0100079038813c06002f016eb032e87141fc0fc077038419e0c805d028013e09a04c8213c41c20c905802a4140099e7e6da35787141fc0f806a030013e09904b82000a804101d80dc06155026c0b604f826412e08402080ec06e02900272033c1960ba05802bc1580a9047021358197438a0cf03f81f40f204f02080ec06fac0cba1c507f83e01e00e106782fc16c0b005702b41520a004f826758197438a17e04001fc0fa07903701a809e03e01deb032e87142000e106f033c140099bf21c507803001740b604001f40f207002080f806002fbf05e026c0b604001fc0f2056027811407c03b01c00dc03c018d6065d0e285c010007d03c81c40dc04f0184001c20de0678334140099bf02000fe07102d813c08203b8003f41f20f106d031414009904a0243c41c20de06a831414197038a13605d02d80ec04100b6362e884b015c0ac05400ec0198d8ba21c509b02e816c0ae054010402d97025c0ba05b02b81580a802780f8061c509703801aa0cc05d02b810806002780f8061abc1e00e006001fc0e407103681900a8050027810407c0300106b006603200a204f008eb10e284041fc0f1072830012004101f00835885f82c00d404001fc0f2064030813c08a03e0105fa2aa83c015009002080c7b81c80c105782b413e084f907b03c41b00d406603141820840270104061aa0c505c02801320968003841bc0d00668280133cfc1f80f007203841a80cf0628280108081020ce817406d03580f807803b01972831416e0b005782a72e87141980c8002f141980c8048013c03e00fe806282e01600a9042eaf0bf03f81f80f003801900a804f02080eeaa04a007003701800a40480110050012e883e016e0af04e01e008203e01680a4023c20d7050027c132088dd81c50a704e80ee06e03381780a004f01f00f00760370076af078030010007f03681900c205e028013c08203e01800835785801fc08003081700a004f02280831b02d815004101cf141f20f0066032012006403081380416007e83e418a0c105c02000c205e02800835883e41980900308144021c20d106783300980480084001fe0e106c034018a0a08003881b809e04d01e00c005a02400ee702b812008f042c001fa0f907803801b00c105c02b4138041e283f41f20f006c833c15a09c04c82040980418003e41e80c90548267761b0c38a10007f83b81bc0c005f82b813804f02080c0040011d5c1c50a0813c07c030017808003a012008eed07e03c01c0081020e5d0e283c010206102080ec03e01d,0x1faf1ef01e631df01d721cd81c4b1b8a1b341a5919bf194218b517da173316c0160c154014b3145c13f8137a133112cb126511e5116510cd0fff0fb30f260e7f0e260dd00d390cf00c990bff0b9b0b520b130abc0a7309e6096608d9089007cf070e068e064f05d1054604ed0497044003c3038702fc0264021a014c00bf00730000))) else (if page < 24 then (if page < 23 then (0xba01c507c03c01c80e006a0304102070037010407c03001780a403f74038a0f807803901c00d4067033018208103881b808203e00f803b2e87142e00e004001c40c004f01800a77683c01c80e006a03241800990408106c0080030813c09a02000f80776183f81c005f027807e800c003881b80c205e028013408a04101800778a0f0070035418208102080c32e87141c00c004001c40c004101c00c005bda8cba1c50b803f01f0080038813c061c5438a0f8078038010206f02080bfb583841bc0d005001f00f18d038a12e07803301900ae038013c07c03b0187c83c01aa0c102080c3ab1c0caa8141038811407c03c01d80c005e02d00feb032e8714100071037018409004101f00e005bac0cba1c50a082000e206e03081780a00300107c83c01c20d40680304140041018756381955025c07103200f8076030017807c009ac438a14107f83841a80d006082800f204e020eb032e87142e00fc07c02000e206e02780c358197438a0fe07e0390180080038817008203e01d80c3819ac0cba1c50bf05c01fc0f804001c409e03e0186b10b002000c2058028013c08a0208003f81c20d50628304141ac4cba1c50bf05801c00d404001fc0f206e032017807c020f907803941c20c5060810406197438a17e07f03f01e00e404001c00dc04f01f4780bc04f01f00bc04001f00d7141fc0f807803901c20d40678330140081020c001fe0f9072831416fac0cba1c50b803f018008003881b808203801800b72e02e816c04101fff839017c0b705802bc11c084cbc0ba04f026008203f00c6b032e87142820fe04001c40dc06102780c0041978bf20ba057010407f9701740ae02080fe000ff07703901bc0d405d02d81600af04f823b9019e0b705802bc13e084ff072033c16e0b005782137684001e00e0062830417c0bc05c02bc13808102080c2aa05040bc04f02280f807802000f8074035bb438a0f0070033c15e09f0408107811abc180080030817c09e04502080f80610007f83e41dc0e406f035015e09fe806ed2aa04b80dc06402780f8076030017801358197438a10007803801820be05e02e01020410184780c204f01f00bc04001f00d6af08f03800a804f01f00ec05e02000f807758974438a1700970304100071037010407c03b01800bc01dac423c11c030811407c03b010007c03a00eeac7032aa071425c07102680f806002f014803b2e87141e00e0038017c03f97438a0e002f813c03f7e8ba21c509604a01580a801e00e0060023cba5540e2847810a04f01f008003e01d0027f03d01b80bc04101f00f007003001065d2aa071425c06e01f00dc06002f016803a820ba037013c08a03e01e00ec06002f010007c03a01acba1c507801bc09e02f82021cba1c5078834419e060dda0f0070033c18a0b70578264102041,0x1fd01ef51e1a1d9a1d1a1cb61c6a1bd21b6e1ae11a6119ee199518fb18b2180b177116d7166715cd153314a613f2134b12d8128111c0115d10c3105f0fc70f7d0ed60e970e340ddb0d410cf50cb60c1e0bc80b720abe0a3109be093108c00826077f071b068e05cd054004a6044d0401037402e7026b01de012c00e000cc00800000) else (0x1ab8aa81c508803f413204f0208074023fa0f1070830417c0b805782678a0fd078838419e0410188047f41e20e1067827c133ac0aa81c508803f41e20e104f826406002000e80478804101d8074031748aaa0f004801c0021d40c905b82a414c0a404ce7832416e0af04c821c109740aaa0fe07c01f80f13603c815c07c03801b80c805e007ba0555005c88106000ff070834019a0c50500266000ff07083401920c50500266000e106a834018a0a004f6282b01500a58003fc1f40f6078839017ddac2f80fc07c02000f405c01e7f83c41ca0c506082c015f97438a10007c83d01aa0b703f65d06603200c2051027f0237683f01f00e00408106000fd07c83c41dc0e8072034016f97438a0f907883941a80d006781fbb583e41e20ee07203781a80be03f01e32e87141e20d505c02a40fc078d5e0fe07002b80be05402780bb5785f81c80e004001fc0fa064030015009e03eff07c83c41ca0d0067831781197438a16006002000c205e024810407c03000ef883b41a80c806282b4109978c6a10007f83b81c80d406782dc0bc03e01e00c804001f00e803a000f106a034019e0c505802a4109fe0f106a030415e0a004f8210083dacd6065d2fd174438a14107e03e01580a804000f006197038a14106782e815c09e02780f80780300100077fc1e20e406a030417c0b704fdfa2e883c41c80c1057827c11c08402080c72e87142c00e00660320100079027808003bac0cba1c50b002000f206102f013c098020d621c50b003e0180080030808003a00fd6216007c038010005e028008003bc08d5e0c004001e40c2050027811408203e01800772e87141c00c004001e40de04101f00c005e01d97013c07c030017808f2f1974bf25540e284b81fc0d4067030415c03e01800b401dabc1fc06f032013c05ffe0f1070834019e0c505802a410955028205e027811407c03c01c00c005a029010007c03a004cba1c50a083f01980b005702b415208504001e407603801000778a141067813c07c03c01d80c005e02000f80772e87141fc05f027807ee815540e76004001c40c205802b813c03babcba055507801c38a0f0072838015a09c04081072f071423c0e006603201740a804f027010804f01f00a0041fc0f80780380102041d106683141600af056822e000fd07c83901a80cd05c02dc152099ba01c507803901c00cd06082b815009e04c82040e204f02080f806002fff07e83e41dc0e406f035019a0c104c8107811ac0cba1c50b002000f206102f016409e020,0x1c911c111bae1b4a1b011a5a1a1d19d1197b192518d918681843182e17ca1766170f16e01689162315cd1567151b14c2145113de135e12f8129211f811a210fb10a50fca0f590ee90e350d8e0d2b0c9e0c110b840b040a9109ea09500906084507f9078906c805fa0562051604f1048d044e03ea032902e0028a020c0124009a0000)) else (if page < 25 then (0xba05550e283c00a204f008ff83f01f40f0067830016e0af04f8267fc1c20d406782bc13e09904270830016e0af04f826758155038a13a07883901800ad05482640a203e01e00ec06e01d0088012e8050416c04f02280f807803b01c00dc06002d01000740235502820b60280104076037018007402200ebf0141078833c18a0b805b82bc09e03c01d80c005a02000e80478a0f106782dc15e0ad04fe7831416e0af05682a4133e20cf06282dc15e0a904fe5d0e284781e20cf05802b40be04f01f008003e01d0075540a082d809e04501f00ec07003701900c005a02000e8046aa033c180080028813c08203e01e00ec06e0300178038009970bf05540a082e815c0ac01f00ec06002f010007402200eeac7032aa04b80c804f01f00ec06002f0070013f41e20c506082bc15a0a404e0242fd1744aa8110067831416e0af04f814009e045018008003a011e283f41e20ee06002dc15e09f04e026012007e02600638a0fd078833c1600af05682a4138090cf06282dc1600af054827eaa04400a004f02280c005202000e8046fc87141820ba04f826408203f01b76a3579748aaa09e00f7023579974aa81c5027810407c03b018007c03a011cba1c5078035418207802080c2e807141bc0d406082dc13e09901b00632e87142820fe06082000e206102a013c08203000ef6a357997438a17004001c40dc05002600c005b97438a17007083541800a003881b8061dace066362e8850417209904001c40c8061028010407c03c0184001fe0f9067831417c0b704ccb80e204f01f00c005e0260076ae08003f41f40f1030817403bc508003fc1fa0ee06f02f816fac0cba1c508003fc1fa0cf05f6b12e9155423c11c04f013c08a03e01d808003a011d5e55508f04701c009e030013c08a03e01d808003a011d5e65d2e8155438a11007e83c418009e04e02640c00410186b032e974438a11008003f41e20e4060014008203000e804401dc0ccba5d02aa871427411c078833c07c03c01d808003bda8aaa0f00386b032e87141fe0fd0788304082031ff07e83c41c80d406283041600af05482131a07141fa0f104c810406202c01476b3811ac0d5e65d0e283f41e00e106f0300140099040013c08203e01e6af32e87142fc0e407002000fe07903201800a804f01f00efa01c08d5e17e07802000fe06402f015009e03e01dc001fe0e406f035016e0af8e02e810005f02d810407c03b018007c03b5502820cf027811407c03c01d80c004001f00e80472e955038a14107e83c418009e04c818008203e01d80c003a011d625540a0813c08a03e01e00ec04001f00efe83841a00c104f8266000f106082f01700af050027fb583c41c80d4060827c0fc07cd620fd067827c1320700305540e2830010006102080f806001f00e806b2e871419c0c1027013358955028206102280f807602000f80740237e0aa811006082700a004f0228104060011d6065d2aa071422004f02080c003a011bf05540e284401fa0f105c02dc0a004f018008003a011d5c1c507e8264082031,0x2284222b21ae214b2102201a1f591ecc1dfe1da71d511cfb1c471b861ac51a04196a18fa182c177a16fc16a6162615b3156714c0145a13da133312991219114b10e71083101d0fb90f530eac0df80d370c690bb50b830b100a860a13092b086a07c3076c06e1063a056c04df0496043203cc037302e6029a020d01800100004c0000) else (0x32e871419e0c0057010407603000e8060023ac41f80f00408106000ff07e83e41e00ee07203841bc0c806002e815c09e04cc001f20e4070833c18a09f04c813f58197438a0f0060027c132081020eb032e87142000e1067827c133ac0cba1c5060013c08203e01800a403a0110077c83c41c20de068027c1330007f83b81c80de06a02dc13fcfc1fc0fc06002040820118003fc1fa0f9078836818a099d6065d2e807141fc0fd078830017c09f040810407c03000e80600230007f83f41f20f106782dc133ac438a0fd077033c17c0b704c8204083ac4cba5d007e83c41800b704f010407c03b0180074030011ed465d2e8071409e04101f00ec06001f00e80478a0ff07e83c419e0b704fc0010407601d00c0047fc1e20e1062830417c0b605802bc15209e04cf6b35818d8bf21c50be05e01fe0f106082f81700b705802bc10007d01c0077841820be04f826411c084cba1c50a083f01e00e406a030417c09f04c8238108080032015009e04101f00ec061ac428208003e81e40d004501d80e004001db002000fa06102c014004001dd6065d2e887142200c1027810406001d008803b2e955038a141027810407c03b018007c03a011e2830416e0af04f8266aa050416c050027811408203b01b80c003a011d625d22aa82600317482820b604c013c08a03e01e00ec07003701800b404001d00c00478a0f0070014409e011d6065d0e283fc1f80f006002f816e0b1054827c132036e7e0fe07e03000fc078008e7831417c0b805b82c015e0a9d6065d0e2833c17c0b005782b7811abc23c05402780f807602000f807401d7809b02d810007d03c815c07c03801b80cb5885801f80e0040014009e04501000775883f81f80f8060020009e04502080f807803bd6065d0e283f81c20cf05d02d81600af056827c133ac42820fe07e020009e04501f00f00777e4aa81c507703001700b005782a410005e02080f807601f00e803b2e87142740fe07e03e010006e02f815807c03c01d80dc03597438a0fe07e03e0180080037017809804101f00ec06e01dcba1c50be04e826c0fe07e03b81c20cf06402d813e09904202000de03e01e00ec0700379d04d81fe0ee06782e816c0b0057827c08203e01e00ec06f00078839019e0cd05782a757955423c0f004f01c00a804f01f00ec04001d008ce826c0ff070833c1740b6057827c13204101f00f0076037,0x1b221a951a561997192618b3184d17b3175d16f916a0163c156114fd147d13bc132212cb128211eb10f610a00f910f040ea00e060d6c0d220c880c490b6e0b240a700a1709b4094e08c1083607b6071c067505f5051a04590398027c01bd016600bf0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1649 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11132 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000008001000040000000000000000000000000020801000021020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11133 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11133 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11133 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11133 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11133 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11133 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11133 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11133 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11133 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11133 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11133 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11133 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11133 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11133 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11133 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11133 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11133 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11133 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11133 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11133 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11133 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11133 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11133 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11133 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11133 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 49, refAt (1600+i.val)<11133 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1649) : refAt i<11133 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11133, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1649) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11133, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1649
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f832f8153a02b30cc3032a403b619c200ed81ce803b6073e00ed81fb803b617ea00ed81d7803b6197e00ed8534803b604be00ed8187803b6165200ed80e0803b601da0159820b805660aee0159866f805660a760159809a805660756015981d88056603ba015980c180566089e015983fd81d7a01db0cbf0076c2fd401db039d0076c0e7c01db03f70076c0ebc01db0ce10076c0c3c01db0b290076c154c01db068d0076c17bc01db00ed00acc333c02b307f500acc060c10d100ed85fa803b6197e00ed8187803b619b200ed832d803b6072200ed8305803b60d1a00ed83ca803b60c1a00ed81d7803b6073a00ed81cf803b607ee00ed8670803b6165200ed80e0803b60aa600ed84a3803b614d200ed812f803b60e1e00ed81cd803b617ce00ed81b2803b6123200ed81d5803b60b4a00ed832b803b6069e00ed83cc803b6180a00ed811a803b600da00ed815b803b6005a00ed81eb803b6166200ed81c2803b608f200ed813e803b602be00ed842f803b602ae00ed80ac803b6071a00ed81e4803b601da04f481c2c0da4070b068d01c2c1b6c070b0a4f01c2c186c070b082701c2c1c541119036580c1830e2069f0bf501a7c32fc069f030f01a7c3364069f065b01a7c0e44069f0ce101a7c0ebc069f068d01a7c20b4069f060b01a7c1834069f022d01a7c0e74069f039f01a7c0fdc069f055301a7c251c069f0a6901a7c097c069f070f01a7c0e6c069f02e101a7c2c14069f091901a7c195c069f036901a7c3014069f054f01a7c0074069f008701a7c3354069f008301a7c1884069f027d01a7c0b4c069f03d701a7c16dc069f017d01a7c293c069f03b701a7c19cc069f015d041340c3e19c2030f85fa80c3e075e030f865f80c3e14d2030f813180c3e03b6030f845380c3e046a030f803680c3e061e034f820b80d3e0a76034f81d580d3e069e036581d480d96125e0365809980d960aca0365858180d9609c2036585e7821a2069f0a6901a7c105c069f053b01a7c0eac069f01c501a7c097c069f044f01a7c1c3c069f039b01a7c098c069f0c3b01a7c07bc069f03d701a7c332c069f0391032d40c3e114e030f811a80c3e19c2030f85fa80c3e075e030f80ed80c3e073a030f81cf80c3e07ee030f82a980c3e197e030f812f80c3e084a030f813180c3e0d1a030f82f780c3e0c16030f841580c3e0826030f818780d3e199e034f822780d3e0f56034f842280d3e069e036581b281302061f0bf50187c1a34061f08a70187c08d4061f0ce10187c0ebc061f013f0187c182c061f08570187c32fc061f09470187c1844061f060d0187c01b4061f01db0187c29a4061f025f0187c1c3c061f039b0187c0e5c061f04250187c098c061f02610187c0b84061f02210187c2f9c061f0b050187c30e4061f030f01c2c0e44070b03d101c2c221c070b03d701c2c195c070b0c6f01c2c316c070b0c5d01c2c153c070b03d301c2c001c070b09d301c2c0074070b003901c2c1a4c070b00a901c2c016c0bfd030f853480c3e04be030f861c80c3e0756030f829d80c3e0c16030f82f780c3e03b6030f813180c3e0d1a030f820980c3e1146030f81ce80c3e073e030f82fe80c3e0782030f841580c3e128e030f830880c3e027e030f81fb80c3e05c2030f811080c3e160a030f832d80c3e11ee030f866b80c3e028a030f860280c3e124e030f81e780c3e08ce030f800e80c3e01be030f81b480c3e066a030f829680c3e14f2030f810f80c3e0d42030f836680c3e06de030f824780c3e108a030f811e80c3e0436030f848f80c3e0bae030f81c280c3e061e045e8453c3384114f0bf50453c0ebc114f0cbf0453c29a4114f04250453c098c114f08a70653c105c194f053b0653c0eac194f01830653c329c19c703a90671c24bc19c701330671c159419c70b030671c138419c70bcf04344329e17ea0ca781d78329e197e0ca785348329e082e0ca7829d8329e07560ca780e28329e03060ca780ed8329e04be0ca782278329e128e0ca783878329e07360ca781cb8329e07260ca782128329e04c60ca781308329e05c20ca785828329e19820ca780f78329e19960ca7832d8329e07220ca781eb8329e05b60ca783108329e194e0ce380498338e012a0ce381e98338e02c20c868665c29a4199704170665c14ec199703ab0665c097c19970bf90665c3334124108a781d78229e03b608a781ce8229e073e08a781fb8229e0aa608a7812f8229e04c608a783468229e0bde08a783058229e105608a782098229e114e0ccb86678332e03060ccb82278332e0f560ccb84228332e069e0ccb81b281302114f03af0453c17bc114f082b0453c1a34114f01db0453c097c114f08a70665c060c0ead08a786658229e072208a783068229e075e08a784a38229e14d208a783878229e073608a781318229e05c208a785828229e110e08a7832b8229e180a08a782a78229e010e08a7866a8229e0c4208a7813e8229e07ae08a780b28315a110f02630443c182c110f03af0443c1a34110f05ef0443c104c110f09470443c1844110f03a10443c076c110f039d0443c0e7c110f03f70443c097c110f070f0443c0e6c110f03970443c2c14110f0cd70443c249c110f03690443c221c114f03350453c18e4114f01650453c0584114f07870453c0ed4114f03d10453c0f4c114f024b0453c0b74114f000104534332e0bde0ccb83468332e075e0ccb80ed8332e04460ccb81ce8332e073e0ccb81fb8332e0aa60ccb812f8332e0cb60ccb866b8332e19960ce386678338e03060ce383b78338e125e0ce3829d82f4a199703af0665c17bc1997082b0665c1a34199701db0665c097c19970ccb0671c060c0ead0ccb812f8332e075e0ccb832d8332e19ae0ccb83058332e0bde0ccb83468332e073a0ccb81cf8332e07ee0ccb84a38332e14d20ccb83878332e07360ccb81318332e05c20ccb85828332e07560ccb86658338e124e0ce3847b8338e02fa0ce384438338e180a0ce380b28338e010e0ce3854e8020a19c30bf50670c3384075d) (ReplayFast.packedGroup 3 0x29182fe80a460d1a029183ca80a460c2a029182f780a460c1a029181ce80a46073e0291811080a460cb60291832a80a4614fe0c328012c098c004b025f0012c0ebc004b05ef0012c182c004b068d0012c104c004b027d0012c1bc4004b082d0012c251c004b06110012c1854004b060d0012c0e74004b039f0012c29a4004b070f0012c0e6c004b03970012c1094004b03ab0012c057c004b02b70012c08d4004b006f0012c01cc004b09e30012c1954004b065f0012c0a44004b086f0012c30c4004b01610012c00b4004b00390012c0a54004b06c70012c23b4004b07190012c2374004b04070012c00940a9502b7838780ade073602b781cb80ade02b202b7866a80f4204fb016505de4057e0016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70f0148c0e6c052303970148c0e4c052302630148c0b8405230b050148c104c0523027d0148c009405230c390148c2be4052308350148c307c052302350148c2a74052300830148c0224052300870148c02340523008f0148c301405230291014ac30c4052b03d3014ac2c44052b000b014ac2744052b064d014ac0e3c0de5029185fa80a460c16) (ReplayFast.packedGroup 1 0x148c2fd40523060b0148c32fc052309470148c1844052305ef0148c1a34052300ed0148c3384052303af0148c097c0523))))
def a0 : List (Nat × Nat) := [(18,0x1ac0cba1c507f03f41e20c0057827810204101d80c003a011), (118,0x65d060027c08203b0180074030011), (172,0x3b51974ba01c504f013c08203e01d80c003a011), (175,0x3f813c07e027804401e004), (318,0x10007883501a00cf06282bc152084), (328,0x1ac0cba0fd078830008203b0180074030011), (347,0x1da8d6065d0e2830015009e027810407c03b018007402200e), (434,0x6b032e87142000ff07e833c15e09f), (450,0x1ac0cba1c508003f41f20e106f033c16e0a9), (1648,0x65d06002b808203b0180074030011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34f807680d3e128e034f812f80d3e0e1e034f81cd80d3e072e034f81c980d3e04c2034f817080d3e160a034f81a780f260fbe03c982bb80f2619be03c9809c80f260aca03c980df80f26079204c181c88130608f204c181eb813060c4204c1865581306011204c18045830da08f3017f061d40f2617ea03c981d780f26197e03c9814880f26069e03c9866f80f2614d203c9820b80f260a7603c981d580f2604be03c982bb80f26027203c982b280f26026a03c981d880f260ff603c983fe80f2606d203c984a380f260fbe03c9807680f2619c203c9838780f26073603c9817080f26160a03c9832d80f260caa03c9847d80f26066a03c980da80f26002e03c9800580f26195e03c982b080f260a5203c9804180f260c4203c9844280f2605a603c981eb80f260b1e03c980028144a069f0ce101a7c2fd4069f03af01a7c32fc069f0a6901a7c0a44069f041701a7c14ec069f03ab01a7c0774069f00ed01a7c251c069f025f01a7c1c3c069f039b01a7c0e5c069f039301a7c1094069f026301a7c0984069f02e101a7c0884069f0b0501a7c0d3c0793037d01e4c0dec079304e501e4c0d5c0793035901e4c06540793094b01e4c0594079305a901e4c08e40793092101e4c2d0c07930a9d01e4c020c0793008901e4c021c0793008b01e4c30dc07930c5505c640d3e19c2034f85fa80d3e075e034f865f80d3e14d2034f814880d3e082e034f829d80d3e0756034f80ee80d3e01da034f84a380d3e04be034f838780d3e0736034f81cb80d3e0726034f813180d3e04c2034f817080d3e160a034f81a780f26075203c9849780f26026603c982b280f26160603c9827080f26108603c982a880f26183e03c9854e80f26010603c9804480f26011603c9861b80f26195e03c9832a80f26072203c981eb80f26059603c9863380f2607a603c9844080f2609be03c980e682152069f0cbf01a7c29a4069f029101a7c105c069f053b01a7c0eac069f00ed01a7c3384069f0bf501a7c0ebc069f094701a7c097c069f070f01a7c0e6c069f039701a7c0e4c069f026101a7c0b84069f0b0501a7c0d3c0793039101e4c0f2408f30835023cc307c08f303d7023cc188408f30089023cc021c08f3008b023cc30dc08f30caf023cc171c08f30c73023cc167408f300c7060c40f26197e03c9853480f26052203c9820b80f260a7603c981d580f2601da03c985fa80f26075e03c9812f80f260e1e03c981cd80f26072e03c981c980f2604c603c9813080f2605c203c9811080f2617ce03c9858280f26067e03c981b580f26069203c9827080f2608a603c982b280f26124203c9856b80f2617ae03c982ce80f26195203c9826580f261812062081a7c32fc069f0a6901a7c0a44069f041701a7c14ec069f03ab01a7c03b4069f0bf501a7c251c069f025f01a7c098c069f02e101a7c2c14069f065b01a7c1954069f0cc501a7c23ec069f0caf01a7c020c069f02df01a7c0ec4069f0761066640a4601da0291867080a46073a029181cf80a4607ee029182a980a4617ea029181d780a46197e029184a380a4604be0291838780a460736029181cb80a4607260291821280a4604c20291817080a46160a0291834680a460bde029182fe80a460c220291814880d3e199e034f841a80d3e183e034f84f180d3e056e034f81a780f26072203c981eb80f260c4203c9865580f26011603c9864180f26061e03c9809880ea2069f039d01a7c0e7c069f094701a7c1954069f015901a7c0ea4069f013101a7c1aa4069f0b91062740ade0e1e02b7821280ade0bde02b781d780ade073a02b781cf80ade07ee02b782a980ade199e02b7841a80ade04be02b7834680ade183e02b784f180ade0c1602b782fe80ade128e02b781cd80ade072e02b781c980ade04c602b7813080ade05c202b7811080ade17ce02b7858280ade082602b7857c80ade04fa02b7854e80ade010602b7804480ade010e02b7804580ade011a02b7804780ade012a02b7860280ade061e02b781d480ade125e02b7809980ade186a02b784bc80ade08ae02b7829880ade048202b784ed80ade0de602b781c780ade052a02b781e980ade162202b7800280ade0b76064c814ac0e74052b039f014ac1954052b0c2f014ac002c1935029185fa80a460c16029182f780a460d1a0291807680a4619c2029181ce80a46073e029181fb80a460aa6029181d780a46197e0291812f80a46084a0291838780a4604c60291814880a56052a02b7811a80ade167602b784f180ade187202b7858080ade123202b7842180ade120202b7857180ade029202b7829880ade14ca082e814ac0a44052b025b014ac2fd4052b060b014ac32fc052b0947014ac1844052b05fd014ac17bc052b068d014ac03b4052b0ce1014ac0e74052b039f014ac0ebc052b025f014ac1c3c052b039b014ac0e5c052b0393014ac098c052b0261014ac0b84052b0221014ac2f9c052b0b05014ac0a54056f0835015bc307c056f02b701a7c0e44069f03d701a7c1884069f0cab01a7c0224069f008b01a7c320c069f013901a7c04d4069f0c3501a7c2404069f030f01a7c0ec4069f0b6901a7c1ff4069f045701a7c29140c35030f829d80c3e18a2030f80058326a056f0bf5015bc17bc056f03af015bc32fc056f00ed015bc0a44056f0295015bc20d4056f025f015bc30e4056f0ce1015bc1a34056f082d015bc182c056f039d015bc0e7c056f03f7015bc251c056f0263015bc196c056f0159015bc0adc061f084b0187c186c061f07fd05bc40ade073e02b781fb80ade04be02b7817080ade044202b785f380ade160a02b783fb80ade076202b7848080ade148a02b7816f80ade077e02b7804180ade010e0a22814ac182c052b05ef014ac1a34052b060d014ac0e74052b039f014ac0fdc052b0553014ac0ebc052b0947014ac29a4052b025f014ac098c052b0221014ac2f9c052b0929014ac2464052b03ab014ac057c052b0843014ac2404052b0369014ac28d4052b02b7014ac115c052b06db014ac29140c35) (ReplayFast.packedGroup 3 0x3c9847480f260a4203c9828a80f26082603c980e88106a069f055901a7c021c069f0a8501a7c300c069f03f701a7c031c079d029181cc80a460a160291800680a46072a0291821280a4604c60291813080a46160a029181b580a460322029180c780a46068a029184f580a4608420291860180a4618c6029182f980a460a260291801c80a46115e04b48076c2fd401db03af0076c32fc01db0a690076c097c01db04250076c1c3c01db02630076c338401db00ed0148c0a44069f041701a7c14ec069f03ab01a7c0774069f034f01e4c08d407930b3b01e4c278c07930c4101e4c331c125d034f867080d3e17ea034f81d780d3e197e034f853480d3e0522034f820b80d3e0a76034f81d580d3e03ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29100d1c0d3c0347008300d1c0b4c034702df00d1c0b740347051100d1c0ab40347036900d1c1914034701c900d1c2e1c03470a4f00d1c216c0347081900d1c2f4403470a5900d1c209c0347046100d1c068c03e3030700f8c07c40793047b01e4c05a4099102ad841d80ab614d202ad812f80ab604c602ad858280ab6124e02ad815680f2607ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3af00d1c20ec0347032b00d1c251c0347039900d1c142c0347000d00d1c29a4034703ab00d1c14ec0347039500d1c097c0347042500d1c098c034702e100d1c2c140347) (ReplayFast.packedGroup 0 0x347))))))
def a1 : List (Nat × Nat) := [(118,0x32e830008203b0180074030011), (209,0x1970aa81c507f03f41e20e4070030016e0ae04c820408203e01d80c003a011), (330,0xcba5d02aa871427411e08e03c419e09e02a013c07c03c01d808003a011), (347,0xd6065d0e283f01e20c0057827810204101d80c003a011), (391,0x76a3579748aaa11e04f015009e03e01d808003a011), (572,0xe284001fe0fd077037816e0af)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50b027ac20c409eb0b25027ac31ec126504cb812f8132e0aa604cb85418132e0fea04cb851f8336a013303af004cc097c01330263004cc06040133046d004cc21ac01330c41004cc20c40133014f004cc24bc01330809004cc1f240c1d00298148800a6055a002981cc800a6075e0029812f800a6084a00298170800a6160a0029821d800a60a1a00298310800a601260029804a800a60052009980c1802661902009983db80266165203f68014c2c14005302e10014c0e64005302ad0014c0a440053043b0014c1434005306210014c0244005300870014c0b6c005303af0014c0714005303950014c0e44005309470014c097c005302630014c09840053050b0014c0034005306690014c18ec005309830014c19440053038f0014c132c0053014f0014c18bc0053088f0014c2b6c005309f10014c2d9c005303bf0014c2b1c00530c3f0014c1614005305090014c32ac005300270014c00a401330099027ac2fa409eb0b95042c4132e073204cb81ca8132e160a04cb81708132e04c204cb84a38132e0a1a04cb816d8132e072204cb863a8132e0a2604cb804a8132e012604cb812f8132e044204cb86528132e171e04cb86558132e106204c8821dc0ebc0877025f021dc098c08770181021dc1edc0877086b021dc3104087703f7021dc053c0fed029181d780a46055a029180e280a460732029181ca80a460722029184a380a4604be0291821280a4604c20291817080a46160a029180eb80a4608760291823680a460a1a0291816d80a460c420291863a80a4601260291804a80a460a26029181488132e02c20c868148c2c14052302e10148c0e640523050d0148c1884052300950148c024c052302db0148c0ebc052301d70148c0e54052303910148c098c0523050b0148c0034052306690148c19440523038f0148c132405230c730148c0a440997023904a541326073204c981ca81326072204c982128132614da04c983798132604b204c981628132608e604c9812a82b4a08db03af0236c071408db025f0236c098c08db01810236c21ac08db0c410236c053c08db092f0236c14ec08db0bd30236c0fdc08db060f0236c188c19a1043b81d7810ee03ae043b81ca810ee0722043b8212810ee04c2043b8170810ee0442043b8582810ee17f2043b8660810ee0a1a043b816d810ee0c42043b863a810ee0126043b804a810ee0a26043b819d810ee0682043b821d811b602c20c86821dc0e5408770b05021dc0b8408770261021dc143408770621021dc0b6c08770391021dc31d408770513021dc074c08770095021dc022408770425021dc142c08770291021dc003408770669021dc0acc0877065101c740d0604c60341813080d06032609988159c29b4056706f30159c0964056709db0159c0904087502ad81cc80ab614d202ad815680ace068202b3832980ace0e7202b38159811b6025e02b081a0c0e540683039101a0c0ebc0683094701a0c29a40683025f01a0c098c0683026101a0c0b8406830b0501a0c13240683050b01a0c05c40683050d01a0c0b6c0683062101a0c31d40683051301a0c0d0408db01c10236c053c08db062f0236c223c08db0adb0236c2b1c08db09ef065540d0614d2034181d580d06128e0341813080d0604420341865280d06171e0341865580d0614de0341809c828ea02e303af00b8c04fc02e3025f00b8c098c02e3042d00b8c31e402e3017d00b8c050402e3032b00b8c24a402e30b8b00b8c0fdc02e3036900b8c188c02e3052100b8c20ac02e30a6700b8c119c02e3034100b8c0d4402e30a2b00b8c052c02e3046d00b8c1bbc02e3031f00b8c055c02e104c981ca81326075e04c984a38132604be04c981318132605c204c9858281326079204c981a7813260a1a04c9831081326098204c982a981326125204c9866d82462098303f70260c205c150903c984a380f2604be03c9813180f26160a03c9830780f2603e203c981fb80f26147e03c9848c8154a069f03af01a7c251c069f025f01a7c098c069f030701a7c0704069f0cdb01a7c053c069f062f01a7c2b6c16890307819580c1e128e0307812f80c1e05c20307858280c1e1252030785c580c1e07ee0307840b80c1e06d20307831180c1e150a0307804180c1e05ba0307828880c1e170e03078544827c2055b03af0156c097c055b02630156c0ab4060f0ccf0183c194c060f05530183c1364060f03f70183c06ac060f01c10183c053c060f060f0183c188c060f05210183c2894060f0ab9019e40ab6073202ad81ca80ab6072202ad81d780ab6128e02ad853480ab604be02ad813180ab604c202ad817080ab6160a02ad85fc80ab6034602ad80ed80ab6055a0307828680c1e05b60307831080c1e18ea0307828980c1e03a6030780b080c1e09f60307827280c1e12360307831580c1e0472030784f7832aa055b03af0156c098c055b02e10156c2c14055b0c6f0156c31ac055b032b0156c144c055b05110156c31c4055b02dd00414068e14d201a381d58068e073201a381ca8068e072201a384a38068e04be01a382128068e05c201a385828068e0a1601a380068068e03e201a380d180ab60a1a02ad816d80ab60c4202ad833480ab6011202ad804a80ab60ca202ad81c780ab6052202ad847b80ab6147602ad853680ab60de602ad812c80ab6187a09da8148c142c0523000d0148c2c14052302610148c0b840523050d0148c1884052300870148c260c052303950148c0b6c052303910148c31d4052305130148c0254052300910148c0ebc05230c730148c31dc052305d903d1407c6001a01f18131807c604c201f18110807c6048e01f181be807c606f601f18307807c6032601f184cc807c6174201f18563807c6067601f183b98144a0347032b00d1c29a4034703ab00d1c0e640347039500d1c0e44034703af00d1c097c0347026300d1c20ec034701a300f8c1c3403e308f700f8c28ec03e3052100f8c04dc03e3041300f8c2fb403e30bd100f8c215403e306cf00f8c1f4403e3071500f8c079c1051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25f00d1c098c034702df00d1c0b740347051100d1c05940347040f00d1c11840347062b00d1c0724034702a900d1c2acc03470c8500d1c0db40555009981cc80266072a009981c88026600520099832a80266002e009981d780266128e0099812f80266084a009981318026605c2009981108026617ce0099858280266176e00998285802660346009980418026611ce009980d58026605ba00998289802660a22009980e9802660836009980b48026609ca083a8014c0e64005303af0014c251c0053025f0014c098c005302e10014c2c14005302ad0014c0714005302910014c00a4013300990265c1434099706210265c132c09eb03f7027ac130409eb051f027ac183c09eb0623027ac148409eb) (ReplayFast.packedGroup 2 0xa4600160291800b80a460732029181ca80a460722029181d780a46084a0291813080a4605c20291858280a4601060291833580a4601120291804580a46012a0291860d80a460f8e0291834b80a461026029181bb80a46093a0291834e80a460d32029184c280a4617d20291817680f72034701db00d1c29a40347))))
def a2 : List (Nat × Nat) := [(20,0x6b032e071418009f04c820408203e01d80c003a011), (76,0x358197038a0fe07e83c41800ae04c820408203e01d80c003a011), (184,0x7141fc0fd078030016e0af04f8264102041), (209,0xbf01c507f03c419e0b70578204082039), (248,0x1ac0bf01c508003f81fa0e5070013c07c03b017808003a011), (328,0x32e071418004f02080f8076038018007c03a011), (345,0xba057e2aa84e823810007e83b017403e01e00ec04001d), (387,0x5f80e283f81fa0f007203801800b704c820408203e01800bc03a011), (416,0x7142000fd072838017809c), (423,0x5f80e283f81fa0f0072030016e09f04c820408203e01800bc03a011), (484,0x1ac0bf01c507f03f41e00e504c820408203e01d80bc03a011), (541,0x38a0ff07e83c01800b704f8264102041), (566,0x38a0ff07e03b81800b704f8264102041), (608,0xdd81c50a0813c07c030017808003a011), (612,0x1970afc5550e284e826c10007f83b81bc0b602080f807803b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7381c8801ce11f6007381d7801ce128e00738212801ce05c200738582801ce0a1600738006801ce00e600998286802660c420099863980266176e0099811c80266018e009980e2802660aca009986078026619a6092e8039c29a400e700310039c00a400e704170039c14ec00e703ab0039c0ebc00e701d70039c0e6400e703950039c0e4400e709470039c097c00e704250039c088400e70be70039c2c1400e7032b0039c016c00e706550039c005c00e702910039c239c00e702df0039c0b7400e705130039c0ec400e705110039c332402d1005b81d78016e03ae005b8660811b2006303990018c0e54006303af0018c097c006304250018c098c006302350018c244400630b3f0018c2cd400630c790018c00c400b70b01002dc0fdc00b7060f002dc188c00b706f9002dc2e2c00b701710329400c618f2003181c8800c6075e00318131800c603b600318637800c618d600318289800c60a22003180188016e08da005b8329813620063013f0018c0504006300730018c08d4006309470018c29a40063025f0018c098400630cc10018c00c400b7005b004cc0da4013306cd004cc026401eb03f7007ac188c01eb09f1007ac299c01eb060f04584026607560099829d80266000a0099817080266160a0099850e80266079e0099832880266018e009981c780266013200f58379803d60e5e00f584e8803d6003a08f2804cc2c1401330c55004cc00b401330039004cc1d3c01330719004cc08a40133022502114016e14d2005b81d58016e128e005b81308016e160a005b84938016e07ee005b83128016e00b6009985f68026618aa00998016802660072009983a7802660e320099811480266044a0422802dc251c00b70625002dc0b2400b70005002dc098400b70b05002dc04dc00b70a3b002dc315400b7001d002dc00b400b70039002dc17fc00b70723002dc170400b700a902ae400c6075600318164800c6046a00318131800c604c200318582800c6043e0031802d800c608ce0031825a800c610560031801c800c60322003180c7800c60e1a003184f583152005303990014c0e54005303910014c0ebc005309470014c097c005304250014c098c005302610014c0b84005302210014c2c14005300290018c1954006300170018c0a44006302cd0018c0b4c006302db0018c0b7c006302dd0018c1434006305110018c026400630031007ac144c01eb0c6d007ac142c01eb00f500f6c068c03db01ed0154c06fc055302a90155c017c055702590155c1a54055708310155c0df40557037b0155c183c055703570155c0d6405570b430155c24dc07ed02a9800580aa6002e02a9803380aa600d202a9803280aa600d602a982db80aa60c4e02a981bb80aa6093a02a985d280aa6015e02a9832880aa6092a02a981c780aa60de6098680f6c0ebc03db094700f6c097c03db0b0500f6c2a0c03db0b8f00f6c0fdc03db083100f6c188c03db06cb00f6c20d403db0a8704f24068e14d201a383298068e0e7202b0807ac0c6c01eb0263007ac0ebc01eb0c6d007ac251c01eb0391007ac195401eb000b007ac005c01eb025f007ac2c1401eb033b007ac03d4034702a900d1c068c03db060f00f6c273403db0b4300f6c1aac03db03b100f6c090403db053b00f6c18b40c6901a381d78068e037e01a381228068e04b601a3832a8068e001601a3800b8068e084a01a381308068e05c201a381108068e160a01a384188068e034601ed834a807b60aa601ed812c807b603da02ab802f80aae107e02ab85f880aae00ce02ab803480aae00ca02ab803580aae19ba02ab83e380aae0d2e02ab827480aae0b6e02ab84b180aae0c4e02ab840980aae093a02ab85d280aae0e6202ab81fe80aae015e02ab861f80aae07b202ab815f81252055303af0154c251c0553025f0154c0b84055302210154c2c1405530ca50154c2e3c0553058f0154c20c4055300070154c068c055307f70154c2a2c0a5101a381d78068e160a01a381fb8068e0c4601a383db8068e0d9601a3841a82a1a006302d30018c002c006300170018c0984006300050018c1d44006304910018c163c006305270018c00c40347002100d1c31fc0347098701bb403d6072200f5812f803d6084a00f58131803d6044200f585f3803d6160a00f581e4803d611ce00f58183803d60a2600f5819d803d601ea01a381b48068e036a01a385278068e13be01a38532820ba01eb0947007ac29a401eb02e1007ac2c1401eb0919007ac0ac401eb0bed007ac154c01eb00c9007ac03d4034703f700d1c162c03470a6b00d1c00fc17fd009981cc80266072a009984a380266072200998014802660caa009981488026605ba009982888026605b6009982868026604660099800b80266075e009982128026604420099858280266013201a380d180aa603ae02a980b480aa60a2602a9800280aa60ea202a984e280aa6045202a980bf821ca02d3025f00b4c098c02d301690154c16640553031b0154c139405530a510154c07340553041b0154c1184055301ab0154c069c055301c90154c27c40553092d01fb4068e072a01a3816e8068e0a2201a3816d8068e0a1a01a3816f8068e072201a381d78068e14d201a3812f8068e084a01a381318068e17ce01a385828068e034602a9865080aa60ca602a9828580aa60aa602a9826c80aa611ce02a981fb80aa6035602a9828980aa60c1e02a9831180aa60a4202a980b480aa610760874804cc0e6401330395004cc251c01330391004cc00a401330655004cc0a44013302dd004cc1444013302db004cc143401330233004cc005c013303af004cc097c01330263004cc0884013300990154c0aa4055701650155c05fc193d02a981ca80aa6072202a9821280aa604c602a985f380aa6160a02a9828580aa611ce02a9828980aa6067602a980e980aa602d202a982cc80aa609ca02a9848d80aa6129205fa804cc0e6401330947004cc0e5401330391004cc00a401330655004cc0a44013302db004cc1434013303af004cc068c0131) (ReplayFast.packedGroup 3 0x4170039c14ec00e703ab0039c01cc01eb0577007ac337c01eb0139007ac04d401eb0565007ac0ec401eb07fb007ac06d401eb0cdb007ac14a401eb0655007ac143401eb02db0148401ce14d200738018801ce00520073820b801ce0a76007381d5801ce0732007381ca801ce0722007381d7801ce128e00738212801ce04c200738170801ce160a007380eb801ce00e600f5804c803d60a1a00f5816d803d60c4200f5863a803d6052200f58049803d6012a00f58289803d60caa00f580b08321a01330a69004cc105c0133053b004cc0eac0133025f004cc098c0133017f004cc331c01330c410497401ce04a200738534801ce006200738014801ce082e0073829d801ce0756007381cc801ce072a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3182a9800c604be00318131800c6045e003181d7800c609ca00318534800c6075600318667800c60a76003185fd800c612360031820b800c6124e0031830d800c60bde003183058225200530bf50014c0ebc00530cbf0014c251c00530a690014c097c005302630014c03b4005303990014c0e54005303910014c196c005300310014c00a400e7) (ReplayFast.packedGroup 0 0xc6073a003181cf800c607ee))))
def a3 : List (Nat × Nat) := [(20,0x30008203b0180074030011), (24,0x65d0e283f81e20c00408104062011), (45,0x1c507f83c41800b704f8264102041), (76,0x6b10e283b819e0b70578264102041), (180,0xe283f01e20ee06782e016e0ad0548264102041), (209,0x7f03f01e00c004081e0082011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5583ff8015600ce0055802a802f606fa00bd81bd802f60c1e00bd81ab802f606b200bd85c7802f607ee00bd851f824da00ab0067002ac0e6400ab0263002ac31b400ab050d002ac0c6c00ab0395002ac0e4400ab06a9002ac15dc00ab0947002ac097c00ab0b05002ac043c00ab01bf002ac02f400ab0557002ac336c00ab0655002ac002c00ab012f002ac046400ab0623002ac29c400a9012f8198804be0632012f8184804be0d5a012f8246804be044a012f810e8254a023306f1008cc24040233033d008cc28dc023308890377401560636005582ab801560596005581318015618da0055819880156128e0055812f8015604c20055811d8015613d2005580c8801560f9e0055864d801560de2005584ae8015604aa0055802a80466146e0119827e80e32017b0399005ec1434017b02cb005ec0e54017b0391005ec251c017b0425005ec0b84017b0221005ec2c14017b092f005ec1fd4017b02b9005ec1f2c017b07c9005ec30b4017b08fd005ec0ef4017b0969005ec147c017b05f1005ec185c017b0623005ec1484017b0625005ec153c017b0651005ec145c017b06cb005ec1bc4017b0c7b005ec0e3c017b0655005ec005c017b03f3005ec1e24017b0973005ec0154017b00bd008cc244c0233074b008cc179c02330229008cc1e6c02330465008cc2a8c02330225030c4043e00ce010f818d8043e04c6010f85418043e07ee010f828f8043e0c46010f82908043e1266010f841a8043e0de2010f851b8043e0aae010f83778043e067a010f85c48222200cf031b0033c0cc400cf02630033c0cec00cf07370033c1f8400cf08270033c055400cf07a10033c134c00cf06ad0033c04ec0ddd000780768001e009e000785348001e0756000781578001e0f920007828f8001e0c1e000786008001e0a2e00078329824d20007004f0001c03b4000706a90001c15dc000700490001c01d40007004d0001c08bc000703af0001c251c00070a690001c097c000702630001c2c140007039d0001c33640007068d0001c17bc000707950001c17f40007060b0001c0e7c000703a70001c1f24000705a50001c1ffc000708350001c04bc00070c1f0001c05a400070ae30001c2404000701490001c1214000702410001c000c000f02970003c0a6c000f029d0003c002c000f062d0003c02b4000f07770003c24bc000f0a4501df4000e009e000382bb8000e0c16000382f78000e0d1a000381318000e1202000385348000e0f2a000381d38000e0b4a0003841a8000e04be000385718000e0292000382428000e0482000380978000e183e000383ff8000e0d52000381ce8000e073e0003829e8000e0a7e000382fe8000e0c1a000384a38000e0fbe0003803c8000e00920003803a8000e009a000380238000e045e000383878000e0736000381cb8000e084a000381308000e05c2000385f38000e160a000381658000e000e000382cb8000e0fea0003819a8000e00ce000380568000e1582000381478000e0a9e0003800b8000e0c5a0003864d8000e0eda0003802a8000e00d2000380018043e0d36010f83a58043e00be010f80318043e099a010f827e8043e0f22010f808c8043e021e03da8056c182c015b06f10056c1a34015b0a370056c0c6c015b06ef0056c155c015b0889030d4019e0482006783788019e009e006783548019e0092006781178019e0e1e006781cd8019e072e006782128019e04c6006781708019e160a006783448019e0526006785758019e002e006780058019e0c5a0067864d8019e108a006783bb8019e00d2006782eb8019e053e006784138019e033e07848003c0904000f039f0003c1aa4000f05770003c2914000f082f0003c0efc000f05010003c001c00cf001b0033c028c00cf05ff0033c008400cf00670056c02b402ff081300bfc018c02ff04a100bfc0a3c02ff029300bfc08a402ff024d00bfc0c6c02ff033b021e405a60bde016981d7805a6106a016981ce805a6073e016981fb805a60d1a0169857b805a616f2061a8097c013c025f05770097c17bc025f0a690097c1a34025f07950097c0e9c025f05a50097c20d4025f039d0097c0e7c025f03f70097c182c025f05fd0097c1834025f06a90097c01d4025f00470097c251c025f025f0097c1c3c025f039b0097c1094025f02630097c0b84025f0be70097c2c14025f07030097c0f54025f07db0097c153c025f00170097c2a04025f0c9b0097c0f3c025f00210097c01a4025f0ae30097c2404025f01490097c1214025f02410097c13a4025f05bb0097c1ed4025f02cf0097c085c025f02a10097c018c025f019f0097c08a40c3d00ed8024803b6009a00ed8117803b6075e00ed812f803b604c600ed85f3803b609ca00ed841d803b601da012f81cc804be072a012f838d804be184e012f83e0804be0e3e012f8198804be190a012f82cc804be13e2012f81fb804be01ea012f8496804be0356012f826f804be0836012f80e3804be039a0826807ac072401eb0439007ac2ab410a100ed812f803b604c600ed8117803b6075e00ed8272803b614d200ed8387803b6073600ed85f3803b6006200ed807a803b6149a00ed83e9803b6066200ed80b8803b6082e00ed829d803b602d200ed8076804be0baa012f81d4804be145a012f809782f2a02d3031b00b4c0cc402d3025f00b4c098c02d3022f00b4c139402d3083b00b4c294402d3016900bfc1ccc02ff0bfb0490405c604c601718272805c60bde01718305828b201eb0031007ac0ebc01eb025f007ac098c01eb022f007ac139401eb083b007ac1c3c01eb039b007ac0e5c01eb0be7007ac01cc01eb0417007ac026401eb053b007ac03b401eb03a9007ac24bc01eb0133007ac159401eb0b03007ac154401eb0549007ac13ec01eb0903007ac073410a900ed812f803b604c600ed8117803b6075e00ed8272803b617f600ed8490803b60ec20ccc8039c098c00e7022f0039c139400e7070f0039c0e6c00e703970039c17bc00e7060b0039c104c00e70af90039c09f40d11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x55818d801560732005581ce80156073e005581fb801560aa60055802a802f60aee00bd8354802f6051600bd8382802f6051200bd8306802f60d1a00bd82f7802f60f2a00bd82fe802f60c1600bd864e802f6107200bd82a7802f6165e00bd80c1802f6077a00bd8140802f60b3a00bd822b802f6150200bd864d802f6050a00bd8034802f6156e00bd83a5802f60e6e03b8802ac08bc00ab03af002ac097c00ab0263002ac2f9c00ab0c59002ac00c400ab0073002ac105c00ab053b002ac24bc00ab0333007a4000e00f20003803a8000e009e000381178000e075e0003812f8000e04c6000381108000e17ce000380768000e0006005581cc80156072a0055838d801560f820055838f80156000e) (ReplayFast.packedGroup 2 0xe17ea0003865f8000e128e000385348000e0e1e000381cd8000e072e000381c98000e04c6000381108000e17ce000385828000e075e000380148000e045e000380278000e008e000380268000e00ea000380248000e00060055832d801560722005581e88015607a6005581ca8015607aa))))
def a4 : List (Nat × Nat) := [(1,0x18004101d8074030011), (3,0xe283f81800990408104062011), (51,0xe283f419e0b005782b4152099), (57,0x1ac0cba1c508003fc1e20cf0578104062011), (86,0x6b032e87141f20ee06f034019e0b005782b4152099), (118,0xe283c41800990408104062011), (122,0x8003e41e20cf06282e01600a9), (135,0x38a0ff07803b81c80e006782c015e0ad0548264102041), (151,0x38418a0b605802a413208502780f807603801b808003e01d), (180,0x1ac0cba1c507f83c01dc0e00600264102041), (184,0x6b032e87142000ff078833c1600ad)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c784e58071e174201c784f58071e02d601c783b98144a02330947008cc013c02330399008cc142c0233000d008cc0e5402330391008cc29a4023303ab008cc01dc0233007d008cc01ec0233025f008cc109402330263008cc0984023302e1008cc088402330be7008cc2c140233011900e3c067c038f024300e3c22ec038f065500e3c005c038f077f00e3c1624038f08e700e3c0084038f001f00e3c2634038f07c700e3c1724038f055d00e3c0fdc038f08f700e3c154c038f0c0700e3c24c4038f0239052b4067e04c6019f812f8067e02a6019f85a78067e065a019f84a38067e04c2019f81328067e00fa019f81708067e160a019f80cb8067e1262019f82a98067e07ee019f85218067e035a0ab880cbc06d4032f04d504bc40466128e011980278046607320119828580466001a011981ca804660722011981308046604c6011981328046600ee0119803e8046604be0119821280466160a011984958046607ee0119828f804660c4601198312804660a2e01198365804660232019781158065e0fe6019780b58065e066e019784c68065e02fe019780008065e01be0197832a8065e16ea019783bf8065e0b12019782ae8065e003e05cc80bfc29a402ff00f700bfc03ec02ff057f00bfc16f402ff013302d34046614d2011981108046617ce011983518046600ea0119807b8046601f601198099816f200330bf5000cc32fc00330003000cc013c00330399000cc142c00330395000cc29a4003303ab000cc14ec00330417000cc01dc00330947000cc097c00330263000cc2c1400330119000cc272c003301f1000cc05ac003101198001804660672011985fa80466197e011984a38046604c2011981318046604ca0119812f80466084a0119808c805fe122e017f80a9805fe169e017f800c805fe02d6017f80e9805fe1292017f82fd805fe13fa017f80d7805fe0366017f8201805fe109a017f80cb805fe108204e2800cc2fd400330cbf000cc000c0033004f000cc0e6400330395000cc0e4400330a69000cc0eac00330947000cc098c0033025f000cc054c00330b4f000cc2c140033007d000cc0b8400330261000cc099400330917000cc290c003308f7000cc142c0033053b000cc105c00330077000cc109400330221000cc2f9c00330513000cc17cc00330005000cc239c003309c5000cc006402ff0bf700bfc22ec02ff068b00bfc312c0a190119819c80466009e011981cc80466072a011981c88046614d2011981d5804660a760119803b8046600fa011984a38046604be011982128046604c6011981308046604420119808c805fe07ee017f847b805fe124e017f81e7805fe06d2017f8063805fe0d9a017f8603805fe0072017f801f805fe02aa017f80b5805fe03a6017f8470805fe1292017f8237805fe0bf6017f81a2805fe037a017f805e805fe06c604c280aac0e6402ab050b00aac003402ab042500aac098402ab072100aac18f402ab02f5033d4046606720119812d804660a160119800680466072a011981c88046604c2011981318046604ca0119821280466160a0119828f804660c4601198290804660c4a011983658046600ea01198115804660fe6011980b580466131a0119805e80466049e011980008046601be0119832a8046616ea011983bf804660b12011982ae80466003e05cc806fc0cb401bf014d006fc05cc031900018312800060a1600018006800060a1a000182ec800060b96000182be80006007e000180008037e0c76055c805ec074c017b016b005ec0ce4017b093d005ec1174017b033d005ec180c017b03270303401d6001a007581c8801d605c200758110801d617ce00758582801d60a2600758351801d6000a00758473801d60e8600758539801d601ee0075807d801d600360075801c801d600ca007581fd81d9a009f0a690027c0eac009f053b0027c105c009f032d0027c097c009f039d0027c1a34009f05ef0027c1e54009f060b0027c0e7c009f03a70027c0fdc009f004f003ac059c00eb0075005ec24ac017b0931005ec054c017b0a53005ec06d4111500758534801d607560075829d801d6082e00758346801d6108e007580b3801d6073a007581cf801d607ee00758305801d60bde00758306801d6128e00758130801d604c600758132801d600ee0075803e801d604be00758387801d60736007581cb801d605c200758582801d606720075802a801d6124e0075848b801d61346007582bd801d6120e0075830d801d6077e007580ac801d602be00758315801d60c76007581e9801d607a200758126801d6007205be802ac292c139d004f81ce8013e073e004f81fb8013e14d2004f81d58013e0a76004f820b8013e0d1a004f83ca8013e074e004f83058013e0bde004f803b8013e00fa004f84a38013e04be004f81318013e008e004f81c88013e02b2004f80a68013e009e005584958015612620055845d825e2009f0a690027c0eac009f007d0027c0e74009f039f0027c251c009f00770027c011c009f03910027c23dc009f053b0027c105c009f060d0027c1854009f02b90027c2754009f0c050027c00fc009f067d0027c037c009f001d0027c0564009f03f70027c17bc009f05fd0027c0f04009f060b0027c1844009f068d0027c0e84009f02610027c098c009f02650027c097c009f0b050027c0134009f09270027c2f24009f03cf0027c2284009f0a4b0027c29e4009f061b0027c0ed4009f036f0027c2474009f00cb0027c13c4009f07dd0027c22940a25004d813180136122e004d852d8186a00930a4b0024c0da40093071d0024c0724009308930024c0d6c0d49004781ce8011e073e004783cc8011e0a760047820b8011e0c22004781308011e04c6004781328011e0e1e004781cd8011e072e004782128011e160a004781ca8011e07aa004780068011e118a004783b98011e00520047847b8011e1962004784ca8011e007e004783688011e0f1e08028014c0e740053039f0014c0fdc005306150014c183400530c050014c00fc1645) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b38483806ce067a01b38289806ce13fa01b380d7806ce036601f18002807c6048601f18426807c6048205ce80f6c211c03db039100f6c195403db094700f6c098403db026300f6c099403db007700f6c29a403db025f00f6c2f9c03db0b0500f6c046403db092700f6c0fdc03db05f100f6c188c03db052100f6c189403db06cb00f6c02f403db015f00f6c144c03db0b7500f6c162403db001f03a14071e065a01c780a68304a02330339008cc273c023306e9008cc25ec0885001985fa80066197e0019800180066009e001981cc80066072a0019803b80066128e001985348006604be0019813180066160a0019828580066001a0019800c80466023201c781238071e06fa01c781bd8071e0c1e) (ReplayFast.packedGroup 2 0x1b384a3806ce009e01b381cc806ce072a01b381c8806ce04be01b3819c806ce038e01b3832a806ce001601b3800b806ce02ce01b38196806ce04c201b38131806ce04ca01b3803b806ce05c201b38582806ce03da01b3848b806ce17fa01b380a9806ce169e01b38206806ce1432))))
def a5 : List (Nat × Nat) := [(0,0xd5c6340e282d815c0a8037013c07c030014808003a011), (12,0xfe07882b813204101d8074030011), (20,0xe806b032e955038a06e027810407c03b01800bc03a011), (35,0x76a32e97e438a0c1057013c08203e01d80c003a011), (36,0x10007f03f41f20f1072035018a0c105c02d8152084), (38,0xd6065d0e284001fa0f1070833818209f), (39,0x197438a0fe078830413208102080ec03a011), (42,0x2000fd07c83c41c80d4062830415e084), (58,0xd5c5f806702e815c0ac03f01f00c8050027810407c03b01800bc03a011), (94,0x2000fd07883b81c80d4062830415a084), (111,0x4001820bc05b82c013e099), (140,0x2000fd07c83c41c00ce062830415e090), (170,0xed46af32e071425c12c05702b009e03e01d80c003a011), (191,0xe2a0fe07e038010206f032013c08202f), (203,0x4001f20f107203841bc0d406282e0140099), (207,0x1c507f03f01e20e40708378182099040810403a011), (217,0x1c507f03f41e20e406082bc13208102080ec03a011), (227,0x4001e20c105e02bc13e099)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b28140c0cb4050309470140c0984050302630140c09940503007d0140c097c05030be70140c188c050301910140c063c050303f70140c110c0503092d0140c24540503045b0140c133c050308df0140c2154050308530140c07c4050301cd0140c2f7c11c90251841b80946065a025184a38094604c2025181318094604ca0251803b8094600fa02518212809460442025185f380946160a0251835980946030a025180b68094602d6025180f88094603be025181c8809460a26025180028094603ea0251832a80946138a02518005809461626025184c9809460b120251800f81d0a03eb0be700fac0cb403eb01f100fac20dc03eb007700fac01f403eb094700fac097c03eb022300fac2ed403eb076f00fac24bc03eb08d700fac14ec03eb021900fac2f4c03eb03f700fac0e7c03eb062500fac0e7403eb074300fac00fc159901df803b8077e00fa01df84a38077e0e1e01df81cd8077e072a01df81ea8077e073201df80d98077e008e01df84198077e0dee092e807dc006401f70cbf007dc000c01f70077007dc01f401f70bf5007dc251c01f7025f007dc098c01f70261007dc088401f70339007dc03ec03bf019300efc27d403bf07c500efc077c03eb038900fac07d4083901df81108077e04c201df81318077e032601df84fa8077e109e01df80a98077e067201df83558077e105e01df80d88077e0a4a01df811c8077e048201df83e28077e04b201df80ca8077e06b201df81bd8077e06fa01df82128077e0e1e01df81708077e17ce01df85828077e030a01df80b68077e02d601df80ef80946187602518228809460c86025181a68094604360251827180946042a0251837e80946127602518346809460f7602518558809460a3a0251800d80946091e025183ce80946003a025183758125201f70019007dc000c01f7032d007dc2fd401f70cbf007dc251c01f70261007dc098c01f70265007dc097c01f70be7007dc20dc01f700fb0128c245c04a301530128c05d404a305f50128c05b404a301f10128c213c0ead017580a9805d6106e017583e6805d60672017580ba809461432025180fb80946109e025184fe80cf203ef0ad500fbc07dc0f85021780a98085e106e021781968085e17ce021780c28085e02da021780f88085e109e09e080f8c098c03e3026100f8c27a403e3034900f8c063c03e3034302c1403ee003200fb841b803ee000600fb819c803ee17ea00fb865f803ee128e00fb8130803ee04c600fb8132803ee04be00fb8212803ee17ce00fb807d807c602d601f184cb807c6129201f18258807c6088601f180c8802f201f70019007dc32fc01f70003007dc01dc01f7007d007dc2fd401f70947007dc097c01f70425007dc088401f70be7007dc2c1401f700fb00f8c0e4403e3051300f8c001403e301f1010bc2714042f0655010bc264c042f000b010bc2c4c042f0589010bc007c0e8501f1841b807c604c601f18130807c6044601f1836b807c6127e01f180b6807c613d201f181a4807c6031e01f181a1827b201f7025b007dc0cb401f70077007dc01f401f70947007dc29a401f7070f007dc0e6c01f70425007dc0b8401f70be7007dc2c1401f70395007dc0f5401f70399007dc003401f70047007dc264c01f7004f007dc06cc01f701f1007dc001401f708e3007dc00bc01f70a73007dc1dcc01f70743007dc006c01f700f7007dc03ec042f0039010bc0194042f09c9010bc12d4042f0767010bc0bc407f501f180b6807c6044e01f1841b807c6128e01f18130807c604c601f18132807c600ee01f1803e807c604be01f18387807c6073601f181cb807c6160a01f181e9807c60caa01f18589807c60efe01f182c4807c6003e01f180f88085e135e021784908085e0762021786028085e026e070080f8c098c03e3026100f8c2c1403e3019100f8c063c03e30a290485406ce132601b38006806ce0e1e01b381cd806ce084a01b38582806ce00ae01b38002806ce11c601b383a1806ce002e01b3801c806ce15a20654802bc264c00af070f002bc0e6c00af0397002bc098400af0b05002bc141400af03d3002bc195400af0b13002bc162400af001f002bc29d400af08fb062a4013e04b6004f81968013e04c6004f81308013e029a004f836b8013e1822004f80b68013e13d2004f81a48013e031e004f81a18160a00330003000cc0cb400330cbf000cc2fd400330263000cc0064009f01b30027c015c009f004f00f8c183c03e308cf00f8c0fdc03e3093102a94013e04c6004f812f8013e00ae004f80a98013e169e004f80d98013e02ce004f8027807c6073201f181ca807c6072201f1803b807c600fa01f184a3807c614d201f18582807c6108e01f180cf807c6048601f1845d807c60caa01f1800b807c6001601f183bf807c60b1201f18010807c6003e01f1801d807c603da01f184c6807c60a2601f182e4807c6120e01f18482807c6086e02a680f6c0b8403db0b0500f6c001403db074300f6c124403db023900f6c0b5c03db0a6100f6c09340b81005780d98015e02ce005780278015e0732005781ca8015e0722005785348015e07560057829d8015e128e005781308015e04c6005781328015e00ee0057803e8015e00f6005785828015e1256005781fb8015e0c1e005783118015e0a42005784238015e0d96005780298015e131a005782898015e157e0057832a8015e1016005784aa8015e0efe005782c48015e0aba0057800f8173200a706230029c1b2c00a706250029c148400a7060f0029c0e5400a703910029c098400a702630029c099400a70b050029c014c00af0655002bc202c00af0955002bc1d0c00af001f02c44014e072a005382128014e0442005380bb8014e195a0053837f8014e029a005385028014e0816005381bf8014e0a1a005382888014e0452005383cf8014e044a005381658014e0d260053810e8014e00ae005280d9c097c0367042500d9c098c0367022100d9c0ce4036701b300f6c0d4c03db07c500f6c0d0403db06ab00f6c06ec0985) (ReplayFast.packedGroup 3 0x22386588088e147a0c0480fac0cb403eb014d00fac05ec031901df82128077e106e01df81288077e050201df81968077e00ee01df803e8077e128e01df81108077e160a01df80ef807d6072201f58289807d6000a01f580fa8088e0caa022384e28088e0016022385898088e1326022382c48088e003e074280fac20dc03eb028100fac0cb403eb025f00fac088c03eb014d00fac05ec03eb083300fac2ed403eb01f50142c1dbc050b018d0142c1144050b03230142c0c94050b07ed0142c1a3c098901df841b8077e128e01df81308077e04c601df81328077e00ee01df803e8077e04be01df83878077e073601df81ca8077e07aa01df81cc8077e008e01df84978077e135e01df80ef80a1602f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x770142c01f4050b09470142c1c3c050b039b0142c0984050b0b050142c0e54050b03d50142c0e64050b000d0142c0e74050b00470142c0e7c050b03a90142c0fdc050b01330142c1594050b03cf0142c1cb4050b060d0142c1854050b08390142c19c4050b02230142c0074050b001f0142c00fc050b0c3503954088e0aca022381ce8088e073e) (ReplayFast.packedGroup 0 0x50b))))
def a6 : List (Nat × Nat) := [(12,0x7f03c413204101d8074030011), (39,0x1dac38a0ff07e83c41c80c104f826412007e), (41,0xe046ae31a07141dc0e006082c015e099027810407c03b01c00b403a011), (43,0x197438a0e005602a013c04f02080f8076030016007402200e), (125,0xfd07882b813204101d8074030011), (186,0x4001fe0fd07883901c20cc062830417e099), (217,0x197438a0e005702b015009e027810407c03b01800bc03a011), (239,0x7141fe0fc07883901c00c105702b013208102080ec03a011), (246,0x4b023811008003c418a0c1057810406002d00e806802200e), (248,0x7141aa0b80540280132090), (250,0x4001fe0c105e02c013e099), (251,0x2000ff07e83c41c20d506282fc1780a0), (267,0x3b587141fe0f107203841820b104c81f80f8041), (273,0x32e87142200e0060818009e041018007402200e), (296,0x7141fe0fc07883901c00c105882b813208102080ec03a011), (320,0x1c507f83f01e20ee07003541820ba0580264102041), (322,0x2fc87141f80e006082b813c08102080ec03a011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d819b806760072019d827c80676086e019d8186806760616019d8221806760d7a019d842a8116a00730167001cc2f6400730179001cc076400730293001cc00e4033b033d00cec1b3c033b01b700cec18ac033b069100cec1d8c104d003980ec800e602ce003984e1800e6033a0039836082152005b070f0016c0e6c005b03970016c0f44005b039d0016c0e7c005b09470016c264c005b02610016c2c14005b03d30016c1b1c005b01df0016c0ea4005b01330016c1594005b01890016c1834005b001d0016c007c005b002d001cc00e403eb0c3500fac23b4155101df81ce8077e073e01df81fb8077e128e01df84c98077e0e1e01df81cd8077e072e01df81c98077e160a01df829d8077e082e01df81e78077e0c1a01df82fe8077e026601df80ef807d6003e01f58016807d6007201f58187807d611da0aa880efc2c1403bf0c0500efc29d403bf000b0384406be125e01af829d82f4a028f026300a3c059c028f0bd900a3c0cb4028f014d00a3c071c028f083300a3c2eec028f032500a3c2184028f043700a3c0c24124500bb85fa802ee04c600bb8001802ee003200bb807d802ee02ce00bb85ec802ee02f200bb80ec802ee065a00bb865f802ee128e00bb8130802ee04ca00bb803b802ee00fa00bb812f802ee044200bb85f3802ee160a00bb836b802ee0bea00bb808c802ee124200bb802b802ee073200bb81ca802ee072200bb8383802ee002e00bb8005802ee0176014783ab8051e04860147824e8051e00420147800f8051e0076014780f68051e0a260147862f8051e063a00bc805dc002c01770263005dc098401770b05005dc08ec01770623005dc0dac01770191005dc063c01770345005dc2624017708e1005dc2b1c0177001f005dc1d0c0a25005785f38015e04c60057812f8015e128e005781308015e04ca0057808c8015e1242005780b38015e17b2005780bc8015e03b20057803b8015e00fa0057803d8015e0e1e005781cd8015e072e005785828015e073a005784c98015e0bde005783058015e0c1a0057830a8015e073e005783ab8015e017a005786148015e07ee005781218015e028e005781d88015e026e005783968015e079e0057841c8015e00ae00bb80c4802ee003a00bb800f802ee005a00bb801c802ee017601af861a806be0a9e01af82c4806be0caa01af8146806be0d8e01af8349806be0e3201af846e806be0cde01af817c81e5a0313000500c4c2c140313074300c4c15340313000b032e4015e0e02005782a78015a028f039d00a3c0e7c028f03f700a3c2484028f05fd00a3c1e54028f061500a3c1834028f060b00a3c17bc028f094700a3c264c028f070f00a3c0e6c028f039700a3c0e4c028f022100a3c14ec028f015900a3c0f3c028f03d300a3c0f44028f06c700a3c04dc028f0a7f00a3c2a9c028f029900a3c3144028f0c0500a3c00b4028f003900a3c23b4155100fb800c803ee000600fb8196803ee197e00fb803b803ee00fa00fb85fa803ee128e00fb8131803ee04c200fb8110803ee01f6014780d78051e048e014781be8051e06f6014783078051e07ee014780a380626119e01898497806260a7601898023806260f320189820b806260d1a018984ae80626158e0189852080626073201898603806260a160189801f806260cf60b2280a3c06bc028f060f00a3c0fdc028f026300a3c0984028f019500a3c064c028f037b00a3c0df4028f032d00a3c251c028f026500a3c01dc028f007d00a3c097c028f042500a3c0b84028f022100a3c2f9c028f0b0500a3c11a4028f092d00a3c110c028f0b4300a3c0e0c028f08b500a3c214c028f06b300a3c05ac028f018900a3c1ef4028f021b00a3c051c03bf01df00fac0e4403eb051300fac001403eb01f50142c0a2c138901f58002807d6084a01f58469807d6136601f5810c807d6043e01f583bc807d60b1e01f584c9817ca03bf026300efc0d6403bf007700efc01f403bf094700efc0e5403bf004700efc0e6403bf097f00efc15940d1901af8196806be128e01af8130806be04c601af8132806be00ee01af803e806be04be01af8212806be17ce01af841b806be03be01af80a9806be03ea01af8128806be125e01af829d806be082e01af8023806be050a01af83f9806be066e01af84a4806be120a01af80f8806be052601af80d780cf2050b01530142c20dc050b032d0142c098c050b02210142c2f9c050b0b050142c144c050b00050142c0a14053b084f014ec27f4053b029b014ec0cf4053b061b014ec0c14053b0a8f014ec13dc053b08db014ec2714053b07eb014ec1ae411a1029b80d682ae2050b064b0142c17bc1389004781ca8011e008e03988128c054c04a3032d0128c098c04a30be70128c06d404a3089f0128c135404a30a530128c237c03e101f580a9807d6106e01f58196807d604c601f585f3807d6030a01f580b6807d6031201f580f8807d6109e01f584fe807d6032e01f584f2807d6097e01f58429807d6117201f580d682ae203bf083700efc01dc03bf007d00efc01ec03bf094700efc097c03bf042500efc098c03bf026100efc0b8403bf0b0500efc094403bf028100efc1b2c03bf01df00fac08ac03eb033700fac252403eb01f50142c0a1405370391014dc263405370655014dc005c0537000b014dc0a2c05370399014dc142c05370293014dc08e40537058b014dc0a5c0537001d014dc021c0537001f014dc00fc05370065014dc1a5c0537049d014dc25ac05370ba5014dc1a7405370b1d014dc255405370651014dc20e40537051f014dc0e3c053706f3047540a5e128e0297832a80a5e00160297813080a5e0442029785f380a5e160a0297851180a5e0b920297862a80a5e0aba0297847b80a5e147a0297809980ea2052708370149c24540527094105e040a3e07ee028f81c880a3e0a76028f847b80a3e079e028f80638301a051709470145c19540517000b0145c01dc0517007d0145c2c14051701590145c2c4c051703a90145c1624051701330145c007c0445) (ReplayFast.packedGroup 3 0xc7824e8031e004200c7800f8031e007600c7814b8031e0b9200c780f68031e047200c78063806760a26019d84a08067609e202a28029c251c00a703910029c195400a7000b0029c005c00a7028b0029c0e6400a700770029c01f400a7007b0029c2c1400a7092f0029c06bc00a7053b0029c0fdc00a703f30029c189400a7005300cec1274033b098d00cec007c052d002d812f800b6084a002d80ec800b602ce002d8140800b6028e002d8131800b617b2002d80bc800b6065a002d84a3800b604c2002d8132800b600ee002d803e800b600f6002d8387800b60736002d85f3800b6072a002d81cc800b6073a002d81cf800b607ee002d8145800b6035e002d84d7800b61356002d8216800b6005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8131800b60006002d800c800b601f6002d80b3800b617b2002d80ec800b6065a002d865f800b6128e002d8130800b604ca002d803b800b600fa002d812f800b6084a002d8582800b60176002d8140800b60d96002d80a3800b6005a005381c88014e0caa0053800b8014e0016005380298031e10c200c784d78031e048600c782888031e0efe) (ReplayFast.packedGroup 0 0xb617ea))))
def a7 : List (Nat × Nat) := [(22,0x78838013204101d8074030011), (28,0x10007f83e41e20d4062830416c0af05682a0132084), (35,0x3b517e438a0c1057013c08203e01d80c003a011), (43,0xcba1c507f83f41e20e006082bc13c08102080ec03a011), (125,0x7882b813204101d8074030011), (163,0x7142000ff07883801a80c1057827c132041), (196,0x88038013c060028013c08a04101800b403a011), (215,0xdda0fc07c0380102041), (296,0xe284001fe0fc07c83c41c80e10608264082030), (327,0x3b51abcbf0110070030413804f0228104060011), (329,0x4001fe0f107203501a00c506082c015a084), (333,0x4001e20e106f0334140099)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1858280306144600c182e481572003b0947000ec002c003b0391000ec2f9c003b025f000ec0984003b0263000ec0994003b0153000ec0674003b084f000ec01dc003b007d000ec0884003b0b05000ec07b4003b00c9000ec0ec4003b0135000ec1aa4003b00c1000ec301c003b001d0061c007c01870697064d40306047200c180608030e018601f5838b807d617c602a48064c002c019302210064c2c140193053b0064c1f24019300c900fac301c03eb001d00fac007c03eb0697064d407b611ee01ed85c8807b6026a03b080efc195403bf094700efc0e7403bf015900efc0e7c03bf03b100efc04d403bf06a900efc2e44189d01b3803b806ce00fa01b384a3806ce0e1e01b381cd806ce160a01b381ca806ce07aa01b38023806ce073201b38006806ce076201b381ce806ce160e01b3809a806ce073e01b382bb806ce0d5201b382fe806ce0a7a01b3841c806ce077a01b38014806ce172201b38641806ce003e0cb080a1c2f9c02870bf500a1c32fc0287025f00a1c000c0287094700a1c09840287026300a1c09940287001900a1c00b40287015300a1c0674028700c700a1c213c02870c1500a1c1f340287017b00a1c1b5c0287023900a1c093c028701b300a1c0e44028701bd00a1c077c0287082700a1c0d6c0287035d00a1c1134028701ef00a1c20a4028701b100a1c050c090d01df819c8077e02a601df81aa8077e06c201df81b18077e12ae01df82268077e103a01df819481a3a037b042d0625406ce02f601b385f3806ce04be01b384a3806ce04c201b38131806ce04ca01b380a9806ce033a01b38427806ce00ee01b3803e806ce0e1e01b381cd806ce072e01b38582806ce072a01b381ea806ce008e01b381cc806ce001a01b383b9806ce076201b381ce806ce026a01b381cf806ce0aee01b38354806ce0c1601b3829e806ce197201b3841c806ce077a01b38014806ce172201b38406806ce196201b38113806ce007e01b38513806ce13ee03d680cec098c033b026100cec192c033b019100cec063c033b044105f04031e02a600c784a38031e04c200c781318031e04ca00c7803b8031e00fa00c785348031e04be00c785f38031e075600c785a78031e008e00c781c88031e018e019d848c8067614c60b5c8063c154c018f08f50063c0fdc018f08170063c1944018f039f0063c147c018f05f10063c183c018f038f0063c0e74018f05170063c1bcc018f03990063c2ffc018f054f0063c142c018f003f0063c1d0414d5002d800c800b6197e002d8001800b600fa002d85fa800b6160a002d80168031e0e1600c785418031e07ee00c7828f8031e0c1e09328016c000c005b0bf50016c32fc005b007d0016c0064005b0b710016c251c005b0ca50016c0cb4005b02610016c098c005b02650016c01dc005b025f0016c0884005b0b050016c0ce4005b03410016c00b4018f00c700cec2124033b017900cec25c4033b075700cec0ad4033b03f700cec090c033b083300cec0e8c033b080b00cec2c84033b039900cec0e54033b039100cec26f4033b001700cec1dfc033b049d00cec1574033b001f00cec1d0c033b05c904c64031e00fa00c785b88031e0d9600c784a38031e194a00c781968031e04c200c781318031e04ca00c7803b8031e04be00c785828031e125200c785c58031e07ee00c785098031e073e00c782908031e073a00c781cc8031e072a00c781c88031e00ea00c784058031e0caa00c7800b8031e16ea00c783bf8031e093a00c782ae8031e003e00c783a18031e0b92098c803ac05dc00eb014d003ac1bfc117d002d8110800b617ea002d865f800b604be002d8001800b60672002d81a0800b600fa002d800c800b616e2002d8196800b600ee002d84a3800b60e1e002d81cd800b6084a002d8131800b6160a002d8016801d600ea00c785098031e06d200c784418031e10a600c782aa8031e01f600c780ae8031e02f600c780ce8031e072200c782898031e0caa00c780028031e002e00c780058031e138a00c784718031e018e051880cec251c033b0ca500cec01dc033b007d00cec1c3c033b039b00cec0e5c033b0b0500cec0e54033b03d500cec0f5c033b039900cec0034033b01b300cec2c1c033b00c700cec089c033b077300cec26540ca9015d8388805760dee015d83a280cf201f7032d007dc1fcc01f70733007dc2a3401f70827007dc06dc01f701e3007dc174401f70a0105c14031e00fa00c784a38031e160a00c7800b8031e150200c785898031e0e4a00c7800f8088a00eb0bf5003ac32fc00eb0003003ac006400eb002d003ac088400eb025f003ac0ce400eb0341003ac096c00eb007d003ac2dc400eb0947003ac329400eb0261003ac098c00eb0265003ac01dc00eb0a69003ac109400eb0b05003ac1fdc00eb03f7003ac0e7c00eb051f003ac148400eb039d003ac145c00eb0399003ac0e5400eb050b003ac0e4400eb000d003ac01d4018f0b6b0063c08ac018f07f30063c2634018f00010063c02ec018f06550063c2dfc018f0b8505be402ee106609fa8016c0884005b025f0016c0ce4005b03410016c096c005b09470016c3294005b032d0016c0984005b02630016c0994005b00770016c01f4005b0a690016c1094005b03ab0016c24a4005b0b8b0016c1f9c005b00470016c0fdc005b03690016c147c005b05210016c01d4005b07f30016c2a34005b01b70016c216c005b05d10016c06f409150019800180066065a0019865f8006600fa0019812f8006617ea001981318006617ce0019800c800b601f6002d80b3800b603b2002d80bc800b617b2002d8016802ee17fa00bb80a9802ee136e00bb8128802ee064a00bb819b802ee00a600bb8427802ee183e00bb814d802ee08a200bb83478257a00a701530029c0cb400a701790029c26dc00a703370029c2ff400a702630029c059c00a70bd90029c076400a709e90029c192c00a70be10029c2aec00a701f10029c270400a703110029c1b7400a70cbd0029c1bbc00a708270029c057410e5) (ReplayFast.packedGroup 3 0x87860a8021e11760087803a8021e09f20087821b8110200cb0be70032c298c16b9001d8016800760032001d85fa80076197e001d84a38007604c2001d8131800760006001d81328007617ce001d800e80196182a006580a18019606fa006581bd81102003b00c7000ec01dc003b007d000ec01ec003b0947000ec1094003b02e1000ec0884003b0b05000ec06cc003b0391000ec1954003b0017000ec002c003b01df000ec0e64003b050b000ec238c003b098d000ec007400cb051f0032c185c00cb00c10032c021c00cb001f0032c00fc00cb00650061c25ac0187049d0061c204c01870ba50061c1b440187069d0061c036c018703e10061c00d4018700f7036c403060caa00c180058030617ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7803e8031e00ca00c783658031e00ee00c785348031e160a00c780618031e075600c7848c8031e0a7600c781d38031e0aa600c7847a8031e082e00c781fb8031e102e00c783ca8031e101600c781cc8031e072a00c781c88031e0caa00c783288031e07e600c781c78031e0b1200c783798031e003e0bfe8061c213c018708490061c05e40ead) (ReplayFast.packedGroup 1 0x21e17ce008784a38021e04c2008781318021e04ca0087812f8021e02a6008780ce8021e010e))))
def a8 : List (Nat × Nat) := [(12,0x3c413204101d8074030011), (14,0xfd07c02b813204101d8074030011), (22,0x38013204101d8074030011), (41,0x7142000ff07c03c41c20d506082bc132090), (50,0x38a0f907803841a80ce0608280082030), (58,0x3781a80c1057827c132084), (67,0x1c507e83c01c80e106082bc13208102080ec03a011), (93,0x174038a0ff06a030416e0ae054027c108018), (96,0x1ab8ba01c5088027813804f02080c0052011), (97,0x8003fc1fa0e407083501820af), (125,0x8003fc1fa0f907803901c00de06a03141820ad04e0264108041), (174,0x8003fc1fa0f907203781a80c506082f8108041), (206,0x1c508003c01c20d50670304140090), (217,0x2fc87141f00f006082b813c08102080ec03a011), (222,0x5d00e283781a80c105b827c132018), (239,0x65d2e807141f00f004f020408203e01d80c003a011), (246,0x1abcba055507c03c0102041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f819b8007e003e016b83a180f4a0287026300a1c059c02870bd900a1c0764028700f700a1c20cc164900f78131803de04c200f784f4803de032200f780c7803de08860a548064c0014019300030064c0074019301670064c00640193065b0064c0e44019303950064c0e640193039d0064c0e7c019303f70064c154c01930cbf0064c01dc0193007d0064c2fd4019309470064c097c0193070f0064c0e6c019303970064c0e4c019302630064c24bc019309310064c14ec01930a110064c05e401930bd90064c105c01930c4f0064c182c019309bf02ce40016003a0005800c800160cb6000581c880016072a000581cc8001617ea0005865f80016128e000581308001604c6000580018001604ca0005812f8001617ce0005800280326023200c88002c000c000b001d0002c059c000b0bf50002c098c000b00f70002c2f64000b00f70002c2fd4000b0cbf0002c097c000b09470002c0984000b02630002c000c000b02650002c245c000b03390002c0074000b00190002c196c000b03910002c0e54000b03990002c01dc000b007d0002c1c3c000b039b0002c0e5c000b03930002c1094000b0b050002c211c000b00c30002c1f34000b023b0002c27a4000b036b0002c063c000b03450002c1f0c000b05ef0002c1674000b04210002c0964000b0ca90002c002c000b05ed0002c0f4c000b0a390002c1624000b000500a1c0a0c0287001f0275403de003200f7832d803de072200f781ca803de073200f781ce803de073e00f785fa803de197e00f784a3803de04c200f78131803de000600f78132803de00ee00f7803e803de14d200f7812f803de0e1e00f781cd803de072e00f781c9803de075600f7832b803de0a7600f7820b803de189e00f7802681672019303390064c0e740193039f0064c0fdc0193025f0064c0884019309270064c015c019303410064c2484019308490064c05e4019305ef0064c20cc0ead001d800c800760cb6001d81c880076072a001d81cc80076197e001d80018007600ee001d803e8007600f6001d85fa80076128e001d85348007604be001d8387800760736001d81318007604c2001d817080076008e001d81ea800760756001d800680076003a00c981d480326125e00c98064803de048e00f780c9803de0d1a00f783dd803de127200f785a1803de082e00f78320803de131e00f78283803de07ae00f783c0803de059600f7846181a9a01930cbf0064c2fd4019309470064c000c0193007d0064c01dc019300190064c196c019303910064c011c0193001d0064c0ea4019301330064c00b40193092f0064c29a4019303ab0064c1c3c0193039b0064c0f54019303950064c0e640193025f0064c0e5c019303930064c1094019302630064c098401930b050064c20dc0193003f0064c1674019300170064c238c019303d30064c1fcc0193016b0064c0cdc019309050064c2524019305ab0064c294c019309590064c186c019309e70064c0d1c01930bd70064c263c019305ed0064c0f5c0193056b04c8400fe1176003f8325800fe02f607548016c2fd4005b0cbf0016c251c005b070f0016c0e6c005b00190016c196c005b03910016c0f54005b000d0016c0e54005b03990016c0e74005b039f0016c0fdc005b00030016c01dc005b007d0016c0a1c005b059b0016c088c005b03cf0016c1594005b08390016c00fc005b060b0016c1834005b0615047540076197e001d85348007617ea001d84a3800760006001d803e8007600ee001d800c800760cb6001d81c880076008e001d81d5800760e1e001d81cd8007607aa001d81308007604c6001d81328007604be001d81cb8007605c2001d81108007617ce001d85828007604b6001d819c80076005a001d81a080076003a00c9841b80326065e00c9806380326113a00c984f080326030a00c984d48032612f600c983748110a018f032f0063c0ce4018f03430063c0d14018f06bb04cd400b60672002d8006800b60cb6002d81c8800b6072a002d81cc800b60726002d8212800b604c6002d848b800b6005a00c781238031e06f600c783e28031e0d5600c783468031e0f7600c785588031e04b200c781208031e105e00c7820b8031e0ae200c786548031e0a3a00c783388031e0e5600c7800d8031e008200c780358031e091e00c781678017a005b03390016c196c005b03930016c20dc005b07cd0016c1674005b00170016c238c005b03d30016c05ac005b09970016c074c005b094902fd40076197e001d85fa80076128e001d80018007600fa001d803b800760032001d832d800760722001d8023800760762001d809b800760e1e001d81cd8007607aa001d800680076072a001d81cc80076073a001d81cf8007607ee001d8143800760b36001d811180076079e001d8490800761072001d801f800760c16001d8306800760c2a08ea800cc2fd400330cbf000cc251c00330261000cc098c00330003000cc099400330077000cc01f40033025f000cc088400330be7000cc2c1400330019000ec00b4003b0153000ec0674003b06cb000ec0194003b001d0063c25dc018f05530063c23d4018f03f70063c205c018f09690063c0e7c018f051f0063c17c4018f060f0063c1484018f06250063c0e74018f05170063c0e64018f09350063c0e54018f084f0063c0e44018f06510063c0e3c018f06f30063c153c018f0c070063c007c018f003f0063c021c018f050b0063c01d4018f06550063c005c018f03f3024e4021e0aa60087840b8021e11ea008781fb8021e073e008781ce8021e0732008781ca8021e0722008783288021e071e008783798021e0c1e0087828f8021e0a2e008782f88021e0afe0a6a800ec2fd4003b0003000ec32fc003b007d000ec251c003b0261000ec098c003b0265000ec0064003b002d000ec054c003b0be7000ec097c003b019d000ec0194003b0425000ec0ce4003b001d0043c021c018f03530063c0df4018f037b0063c1f14018f06ab0063c1104018f082f0063c06ec018f01b10063c2a4c0985) (ReplayFast.packedGroup 4 0x5800c800160cb6000581c880016072a000581cc80016197e000580018001600ee0005803e8001617ea000584a38001614d20005812f800160e1e000581cd80016072e000581c98001604c6000581308001605c20005858280016003a000580b38001601920005800f80016000a000b80ec8002e02f2000b85ec8002e007e000b82d58002e13ae000b82ce8002e0476000b80c88002e068e000b84a28002e11be000b85eb8002e0bde000b800b8002e0016003b82f6800ee104e003b8361800ee0b12003b83bf800ee0452003b80ad800ee0042003b801d805ae0ed2027e8002c007c000b00c90002c001402d7001d00b5c006402d7065b00b5c0e4402d7039500b5c0e6402d7039d00b5c0e7c02d70cbf00b5c000c02d7007700b5c01f402d70bf500b5c251c02d70a6900b5c097c02d7070f00b5c0e6c02d7039700b5c0e4c02d703ab00b5c195c02d7053b00b5c105c02d70c4f00b5c17bc02d7068d00b5c182c02d7059d00b5c295402d701ad05294007e0006001f80648007e065e001f80028007e003a001f80b38007e0032001f832d8007e0722001f81ca8007e0732001f81ce8007e073e001f81fb8007e17ea001f865f8007e128e001f81308007e04c6001f81328007e00ee001f812f8007e0e1e001f81cd8007e072e001f81c98007e0442001f85f38007e160a001f84c98007e1256001f80bc8007e0286001f82ce8007e08aa001f80058007e1626001f80c68007e0b12))
def a9 : List (Nat × Nat) := [(2,0x1e204101d8074030011), (12,0x13204101d8074030011), (22,0x7002b80c004101d8074030011), (31,0x8003fc1f20ee072038418209f), (67,0x73e0e284b809e03e01d80c005e00e), (99,0x2000fd07c835418a0c1), (123,0x7142000f107203801aa0ce06082bc13e090), (161,0x7142000ff07c83c41c00ce06082bc13e090)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6610014c0e4400530b370014c0de4005300910014c03a4005300050014c20d40053039b0014c0e5c005303930014c0f54005302e10014c2e64005305a10014c075c005303950014c0e64005302630014c0984005301fb0014c1d5c00530cc10014c10ac005307f10014c0b6c00530029001dc105c007708ab001dc15940077053b001dc2eb400770687001dc15e4007703b1001dc2eac00770ba7001dc319400770497001dc231c007700a1001dc00d40ae9002985f3800a60006002985fa800a6075e0029800e800a60e1e002981cd800a6072e002981c9800a6160a002981d6800a60cc2002981c8800a607aa00298212800a6166e00298170800a606f2002985cc800a60b4200298660800a608560029816d800a60122002985d2800a60c9e00298074800a6000a00298049800a6011a00298044800a6072a002981cc800a6073a002982cf800a604c600298305800a60c1a0029830a800a6082600298005800a60762002985d3800a60052003b81df800ee0c36003b8016800ee148e003b83c5800ee01a209da8016c0e44005b03950016c0e64005b02610016c27fc005b05e30016c0f44005b0b0b0016c166407a50029816d800a603f600298387800a6084a002981c8800a6166e002981cd800a607aa002981d6800a6160a002981bc800a60122002985d2800a6022600298049800a6075e002980eb800a6072e002981ba800a603a20029839d800a614fa0029820d800a6049600298222800a604b2002981e8800a6159e002982b5800a609ae00298124800a61002002983c9800a6058a00298256800a6006a03de800ec2fd4003b03af000ec0eb4003b070f000ec1094003b0be7000ec000c003b0661000ec0e44003b0b37000ec0e54003b0399000ec0e6c003b0263000ec0984003b02e1000ec00740053022f0014c1afc005300290016c1204005b0c950016c1394005b05ef0016c182c005b041305de400a617ce002985fa800a60e1e002981cd800a6072e002981c9800a60006002982cf800a60cc2002981c8800a607aa0029800e800a60c920029835f800a60b3200298117800a6075e00298212800a604c600298014800b609ca002d848d800b60676002d80e9800b6129205fa800ec2fd4003b03ad000ec1c3c003b0425000ec2f9c003b0003000ec1984003b0391000ec2cdc003b0395000ec0e64003b0263000ec0984003b0b05000ec0de4003b001d0016c03a4005b037d0016c0dec005b01930016c1a34005b07bb0016c2ec4005b05650016c146c04e1002985fa800a60e1e00298212800a617ce00298001800a60cc2002981c8800a6166e002981ca800a6073200298582800a603aa00298014800b6158a068c8014c2fd4005303af0014c1c3c0053039b0014c2f9c005300030014c1984005303910014c0f54005303970014c0e4c0053059f0014c1094005302630014c0984005302210014c20ec0053001d0014c08bc005306490014c1afc0053033b0014c2524005303310014c0c6c0053043d0014c10fc005303170014c1bbc005304c70014c1024005303e90014c04ec0053019b0014c0d9c005301910014c069c005301a10014c1124005308150014c0c54005303130014c0ca4005301a50014c11ac0053082b02294007617ea001d81d6800760e1e001d82128007617ce001d8001800760cc2001d81c880076166e001d81cd8007607aa001d81318007604c2001d85828007606f2001d80488007601d2001d808980076024e001d8002800760032001d820b800760aca001d829d800760756001d81d88007601fa001d85618007601ae001d816f80076013a001d837080076093e001d808d819d200330b05000cc1c3c00330425000cc2f9c00330661000cc0e4400330b37000cc0de400330127000cc03a400330091000cc0eb40033039b000cc0f5400330395000cc0e640033039d000cc0e7c0033060d000cc1854003305fd000cc2e840033000b000cc0eac003303b1000cc14e400330563000cc308c003306b1000cc269c003307bf000cc041c0033010904ec4002e0cc2000b81c88002e072a000b81cc8002e073a000b81cf8002e0572000b84b28002e13aa067c8002c1c3c000b0be70002c1984000b03910002c2cdc000b03950002c0e64000b02630002c0984000b0b050002c27a4000b08a90002c0644000b0acb0002c17bc000b043505d54000e17ea000383878000e0736000381cb8000e0726000381318000e04c2000381108000e197e000385348000e128e000380018001600fa0005803b8001604ca0005800c800160cb6000581c880016072a000581cc80016073a000581cf8001607ee000580028002e0016001d800680076003a00298197800a6003e00298032800a61696002980a8800a613ae002982ce800a607560029832b800a60a760c4e800fc154c003f0977000fc0ce4003f007d000fc097c003f0929000fc05e41659001d832d800760722001d81ca800760732001d800680076073a001d81cf8007607ee001d82a98007612ee001d812f800760fee001d848c800760186001d81be8007606f6001d8346800760822001d809a815da001b007d0006c17bc001b0c4d0006c04d40aed000b80018002e0032000b832d8002e0722000b81ca8002e0732000b81ce8002e073e000b81fb8002e0aa6000b865f8002e000a000b84bb8002e0672000b85fa8002e128e000b83ef8002e04c2000b81318002e04ca000b803b8002e00fa000b85348002e04be000b83878002e0736000b81cb8002e084a000b81108002e160a000b80238002e07aa000b81d58002e001a000b85838002e0ee6000b81e98002e0016001d809c80076026a001d801680076189a001d81d88007613e6001d803280076109e001d80c580076030e001d84a48057200170bf50005c32fc001709470005c00640017065b0005c0e44001703950005c0e64001700050005c2c1c001700030005c01dc0017007d0005c1c3c0017039b0005c0e5c001703930005c15dc001707050005c0a24001700290005c20e40779) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d85d38017600ee005d82af801760a66005d83048017601aa005d84a7801760bfe005d84658017600ba0496803bc0c0c00ef02df003bc2f9c00ef0003003bc198400ef0391003bc0e5400ef0399003bc2fd400ef0615003bc183400ef060b003bc2c1400ef070f003bc109400ef0b37003bc0de400ef0113003bc03a400ef0091003bc0eb400ef039b003bc0f5400ef0397003bc0e4c00ef04ed003bc0bf400ef0839003bc00ec00ef08eb003bc291c00ef0601003bc03341965003b8582800ee06f2003b8074800ee075a003b81ce800ee073e003b81fb800ee04c2003b81e7800ee164e0bc28014c007400530bf50014c0ebc005304250014c000c005303ad0014c2c140053070f0014c2f9c0053) (ReplayFast.packedGroup 2 0x5d85fa801760e1e005d81cd80176072e005d81c980176084a005d85f3801760006005d8330801760722005d859b8017607aa005d81d680176160a005d81bc801760122005d85d2801760c9e005d808f801760112005d81ca801760732005d81308017605c2005d8306801760c2a005d8005801760752005d81d8801760606))))
def a10 : List (Nat × Nat) := [(1,0x4101d8074030011), (2,0x38a16009703e01c00d505d02b810004f02080c003a010), (5,0x1da825c090032013c07c03b01800bc020004), (6,0x197438a0f006a8304102041), (12,0x6b00e283f81f00e4070030015c08002080ec060010), (14,0x3f81f00f1070030015c08002080ec03a018), (15,0xdda0f007003141820b80578270102041), (20,0xfd07c03c41c80e006002b810004101d80c003a018), (22,0x17e8ba25540e284d825c128078832416c099037013c07c03801b80c005e004), (29,0x1c08cba1c5070030010004902080f806001d), (46,0x35803f01f00e006002b810004101d80c003a018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc608064c2c14019303790064c03a4019303ad0064c0e740193039f0064c0fdc019302610064c0f3c01930b270064c18040ee900a1839f82f1a005302630014c17bc0053068d0014c182c005304130014c20ec005303350014c0824005303690014c1b34005307870014c186c005308550014c22c40053019b0014c20a40053091f00d24007617ea001d81d7800760e1e001d81cd8007617ce001d8001800760cc2001d81c88007607aa001d81ca800760732001d81cb800760726001d82cf8007604c6001d800e800a604be0029801480286035600a1805080326045e00c98324803260d7e00c9827280326006a00c9841d80326082e00c9822e803260a7600c980e9824ba01430bf50050c0ebc014300290050c06ac0143001d0050c097c014303ad0050c1c3c014304250050c2f9c014300030050c1984014303910050c2cdc0143039b0050c0f54014303970050c0e4c0143059f0050c0b8401430b050050c01f4014304170050c14ec0143092f0050c0ec401430bf90050c0b7c014305a10050c2e640105007d85fa801f6075e007d81d6801f60e1e007d8212801f617ce007d8001801f60cc2007d81c8801f6166e007d81cd801f607aa007d81ca801f60732007d81ce801f6073e007d81cb801f60726007d82cf801f605c2007d8582801f60bde007d82fe801f619ae007d8421801f60b42007d8571801f61732007d8009801f60292007d8041801f6090a007d8169801f605be007d8120801f60762007d84a6801f60a76062c8014c00740053025f0014c2fd4005303af0014c2f9c005300030014c1984005303910014c0e54005303990014c1c3c0053039b0014c098c005309210014c17bc0053068d0014c182c005304130014c00a400fb022f003ec2ef40d7d002985f3800a6000600298330800a60722002981ca800a60732002985fa800a6003a00298490800a60c2a00298306800a60c16002981d6800a60e1e00298212800a6166e002981cd800a607aa002981ce800a6073e002981fb800a6072e002981c9800a605c200298582800a60052007d81d8801f605be007d809b801f60106007d81e7801f60e5a007d8523801f60122007d841c823aa00530be70014c000c005306610014c0e44005303950014c0e6400530bf50014c0074005309210014c17f4005306150014c18340053060b0014c1a34005307950014c17bc0053039d0014c0e7c005303f70014c249c005301af0014c0eb40053070f0014c109400530b370014c0e6c005303d50014c0e5c005303930014c167c005302e10014c2c140053053b0014c002c005303cf0014c0244005306010014c04dc00530a7f0014c1884005302670014c016c07ad001d85fa80076075e001d8387800760736001d85f3800760006001d8330800760722001d81ea80076072a001d81cc80076072e001d81c9800760b3e001d800e800a60052007d8117801f60c92007d835f801f600fa00a18346800d200fb0be7003ec000c00fb0661003ec2fd400fb070f003ec0e6c00fb0029003ec1afc00fb0391003ec0f5400fb0397003ec192400fb022f003ec0ebc00fb001d003ec06ac00fb03ad003ec109400fb0b37003ec0e5400fb0399003ec0e4c00fb059f003ec098c00fb0261003ec0b8400fb0b05003ec105c00fb08ab003ec14ec00fb03b1003ec0b7c00fb0081003ec305c00fb05a1003ec2fe400fb014f003ec325400fb0203003ec2f9400fb0b9b05cf400d610760035818d800d60b3200358198800d60356003582f7800d60c160035830d800d61086003583f7800d6104e003582d7800d6033600358377800d607d20035809d800d6034a0035818a8112200530bf50014c0ebc0053001d0014c06ac005303ad0014c1c3c005304250014c2f9c005300030014c1984005303910014c2cdc0053039b0014c0f54005303950014c0e64005303970014c0e4c0053059f0014c098c005302610014c0b8400530b050014c0de4005300910014c0254005301270014c2e6400530ba50014c16840053064f0014c2fe40053014f0014c00a4006b0417001ac15bc006b0571001ac22ac006b0c95001ac080c006b0be5001ac2f8c006b0959001ac2ac4006b08cb0630400a604c6002981d7800a60382002980a7800a615aa002985fc800a6075a00298330800a60722002981ca800a60732002981ce800a6073e00298212800a60c1600298306800a60c2a00298571800a60df60029843f800a6001600298101800a60912002981d5800a60762002981d4800a617420029835a800a6022a00298572800a6043e0029801a8107a003b0bf5000ec0eb4003b070f000ec1094003b0be7000ec000c003b0661000ec0e44003b0b37000ec0e54003b0399000ec0b84003b0b05000ec00740053037d0014c0dec0053068d0014c1eec005304170014c1594005305790014c14ec00530bd50014c0ec400530bab0014c03a40c61001d800e800a617ea002981d7800a60e1e00298212800a617ce00298001800a60cc2002981c8800a6166e002981cd800a607aa002981ca800a60732002981cb800a60726002982cf800a604c600298170800a6160a00298014801f6045e007d8324801f60d7e007d82cc801f600ba007d803b801f6082e007d82b2801f60a76007d81d4801f60762007d8069801f605be007d8318801f60606007d83ae801f60eb6007d808f801f6095e0674803bc0c6c00ef0599003bc0cc400ef01d7003bc098c00ef05ef003bc182c00ef061b003bc20d400ef0413003bc1fbc00ef0827003bc16bc00ef019b003bc1bbc00ef03e9003bc04ec00ef01a5003bc0c540891005d80eb8017603f6005d8249801760676005d80e980176129205fa8014c2fd4005303af0014c0eb40053070f0014c109400530be70014c000c005306610014c0e4400530b370014c0e54005303990014c098400530b050014c0de4005300890014c03a40053011f0014c00a400bb005d003bc105c00ef0565003bc325c00ef053b003bc02bc00ef03a9003bc199400ef05c5003bc19d40d6d) (ReplayFast.packedGroup 3 0x10782f58041e0f9e0107831f8041e09ba0107828d8041e10b60107842a8041e0e2a026c8066c2fd4019b070f0066c0e6c019b03970066c0e4c019b04250066c2f9c019b00030066c1984019b03910066c2cdc019b03d50066c0eb4019b0b050066c0de4019b00910066c2e94019b064f0066c0ebc019b02e10066c2e64019b05a10066c047c019b00890066c0074019b03950066c0e64019b039d0066c0e7c019b059f0066c17bc019b060b0066c1834019b06150066c17f4019b082b0066c1bec019b000b0066c00a4019b03a90066c0324019b00cd0083c2044020f00d30083c0b8c020f0a470083c20e411d500cd81708033617ce00cd858280336085e00cd84ed80336107200cd83c5803361196))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2090084c041c021303ab0084c330402130ccd0084c10ac021307f10084c1a04021307610084c2f140213023f0084c22cc0213023905a84041e0412010781b48041e0d9a010782b28041e160a010781bc8041e01d20107819a8041e075a010785f38041e0cc2010781c88041e072a010781cc8041e04c20107806b8041e0f4e010783328041e04aa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5650084c2c140213070f0084c2f9c021306610084c0e4402130b370084c0de4021300e90084c024c021303af0084c0eb40213039b0084c0f54021302630084c09840213) (ReplayFast.packedGroup 0 0x21304170084c14ec0213))))))
def a11 : List (Nat × Nat) := [(14,0x7c03c41800ae02080ec03a018), (20,0xd6065d0e283f41f20f106f033c13208e), (26,0x1ac0cba1c507883901c20cf05802b4152099), (46,0x3fc1fa0f1072033c1900c505d02c015c0ad), (59,0x1ac0cba1c507f83c41c80cf05802b4152099), (62,0x35804001f00e1068030015c04101d80c003a018), (80,0x6af0bf03901c008003f81f40c805402780f807602f), (100,0x1c08d6065d0e2838018008003e810407c030), (102,0x1ac01e20e006002b810004101d80c003a018), (131,0x35887141fa0f9078838018009904001fc08203e01800bc03a010), (132,0x35887141fa0f907883801800ba057027c13208002080c003a010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11f00adc049c02b70b1d00adc168402b7015100adc304402b703ab00adc096c02b7020500adc20cc02b7083700adc05ec02b70cd100adc113c02b7042b00adc1fc402b70c9900adc096402b7081105ed405460bfa0151830a805460d1a015181ce80546073e01518611805460ac60151830080546175e0151811b8258202770be7009dc198402770391009dc0e5402770399009dc17f402770615009dc18340277070f009dc109402770b37009dc0e6c027703d5009dc0e740277039f009dc0fdc02770261009dc2c140277053b009dc2594027708c5009dc002c027703cf009dc14b4027705e3009dc0394027700bf009dc1804027705e5009dc02e402770371009dc02940abd00d585f380356003a00d5848480356000600d5833080356072200d581ca80356073200d581ce8035617ea00d5838780356073600d581cb80356072600d58506803560b4200d5809b8035601aa03ca809bc005c026f0bf5009bc1c3c026f0425009bc2f9c026f0003009bc1984026f0391009bc2cdc026f039b009bc0f54026f0397009bc0e4c026f0261009bc0b84026f0b05009bc105c026f08ab009bc1594026f053b009bc0ec4026f0663009bc0224026f008b009bc0e2c026f0429058c4035617ea00d5838780356073600d581cb80356072600d580018035617ce00d58506803560b4200d5800b80356143e00d5800e80356121200d58212803560cc200d581c880356166e00d581ea80356072a00d581cc8035604c600d581308035605c200d5858280356074200d582f7803560d1a00d58305803560c1a00d582fe803560abe00d581da8035600b600d5806680356076200d581d48035605be00d5806a804de010a013784ad804de011201378055816ea019b0be70066c1984019b03910066c0e54019b03990066c0e74019b039f0066c0fdc019b02e10066c2c14019b053b0066c2594019b03cf0066c262c019b04290066c0344019b05890066c18d4019b008b0066c0b4c0109005b841d8016e0416005b849e8016e1122005b81e98016e07a2005b800481df2003b0bf5000ec1c3c003b0425000ec2f9c003b0003000ec1984003b0391000ec2cdc003b039b000ec0f54003b0395000ec0e64003b0397000ec0e4c003b059f000ec098c003b02e1000ec2c14003b03ad000ec0ebc003b001d002dc095c00b70335002dc033400b7025f002dc29a400b70137002dc016c027701ab009dc06d402770a3f009dc336c027705a1009dc004c02770b99009dc020c02770621009dc0b4c027702dd009dc0f5c027703d1009dc072402770bcb009dc1fe402770843009dc079402770531009dc2e5c02770241031a404de045e0137807a81afa00b700cd002dc29a400b7025f002dc007400b70bf5002dc0ebc00b703ad002dc1c3c00b70425002dc2f9c00b70003002dc198400b70391002dc2cdc00b7039b002dc0f5400b70395002dc0e6400b70397002dc0e4c00b7059f002dc098c00b70261002dc0b8400b70b05002dc016c026f0417009bc15c4026f08ab009bc1594026f053b009bc04cc026f03ab009bc0ea4026f0cc9009bc3334026f0369009bc10ac026f0761009bc1b34026f0621009bc091c026f037d009bc0654026f0091009bc2ac411d5005b80668016e17ea005b81d68016e0e1e005b82128016e17ce005b80018016e0cc2005b81c88016e166e005b81cd8016e07aa005b81ca8016e0732005b81ce8016e073e005b81fb8016e072e005b81c98016e0c1a005b830a8016e026e005b802d804ee174a013b8005804ee0c9e013b81d4804ee0266013b81e7804ee0e5a013b8523804ee12fa013b841c8318200b700cd002dc2f9c00b70003002dc198400b70391002dc0e5400b70399002dc0e7400b7039f002dc0fdc00b70137002dc24ac00b70bf5002dc17f400b703ad002dc1c3c00b70425002dc2cdc00b7039b002dc0f5400b70397002dc0e4c00b7059f002dc0b8400b70b05002dc024400b70043002dc188400b70b1d002dc0f5c00b7005b02d0404de17ea013781d7804de17ce01378001804de0cc2013781c8804de072a013781cc804de0d1a0137841d804de04c601378305804de0bde01378209804de0bfa0137830a804de0c1a01378066804de14d20137812f804de0e1e013781cd804de072e013781c9804de0b3e0137800e804de066a013781d6804de073a013781b4804de0d9a0137830d804de03a20137844d804de11620137852f804de0fa20137839e804de1052013781a5804de04ea01378014804de0c020137853d804de0df605a08066c2f9c019b0bf50066c1c3c019b039b0066c0e5c019b03930066c000c019b059f0066c0074019b03350066c0ebc019b03ad0066c1094019b06610066c0e44019b0b370066c0f54019b02630066c0334026f01b5009bc0834026f0383009bc336c026f05a1009bc04b4026f022f009bc03d40d7d012d81d7804b6075a012d8170804b6160a012d85cc80de2019b0be70066c2fd4019b070f0066c0e6c019b03970066c0e4c019b00030066c167c019b001d0066c0cd4019b03af0066c0eb4019b04250066c1984019b03910066c2cdc019b03d50066c0e54019b03990066c098c019b02610066c0b84019b0b050066c0334025b022f0096c1924025b06bf0096c1664025b01c90096c03d4025b0aad0096c0824025b01ff0096c0424025b04170096c1594025b0c910096c14ec025b00810096c0ea4025b03ab0096c0b54025b00d30096c1cfc025b01150096c04b4094d01098131804260bde01098346804260c360109841d80426082605448066c0074019b0bf50066c0ebc019b03ad0066c1c3c019b04250066c2f9c019b00030066c1984019b03910066c2cdc019b039b0066c0f54019b03970066c0e4c019b059f0066c0984019b02e10066c2c14019b03790066c0224019b00910066c03a4019b011f0066c2e64019b05a10066c0334021304170084c15c4021308ab0084c15940213053b0084c0424026f0c97009bc0ea4026f05f9009bc12cc026f00d3009bc18a418c1) (ReplayFast.packedGroup 3 0x58002803be013a00ef81d5803be11ae00ef810c803be02d600ef84e3803be075200ef8017803be196a00ef8259803be132a00ef80778318202d703ab00b5c27d4009d009d820b802760a76009d81d88027604c6009d81308027601fa009d85618027601ae009d824f80276013a016b8370805ae0236067480adc007402b70bf500adc098402b7026300adc035402b7026500adc2f9c02b7090900adc1c3c02b7042500adc000c02b7066100adc0e4402b70b3700adc0e6c02b703d500adc0e5402b7039900adc0e7402b7039f00adc0e5c02b7039300adc0b8402b70b0500adc17bc02b7068d00adc17f402b7013b00adc0ec402b702df00adc021402b7008b00adc024c02b700e900adc044c02b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58212800160006000583308001607220005859b800160736000581ea80016072e000581c9800160b3e000581308001605c20005811080016160a0005806a8001602b60005820b800160ae200058455800160aca0005809b800160a76000584b3800160b42000581d88001605be00058331800160112000580488001601d20005808980016024e) (ReplayFast.packedGroup 0 0x1617ce0005800e800161212000585fa800160e1e))))
def a12 : List (Nat × Nat) := [(2,0xf8078838015c08002080ec03a018), (14,0x3c41800ae02080ec03a018), (45,0x17e8ba20fd07883901a80cf06483141820ba042013407c03b017808003a01a), (78,0x35887142fc1780b003e01a808003f818409e03e01d80e005e020), (102,0xed40e0040015009a04101f00ec06002f00f8074020004), (132,0xd6065d0e283e41e20cf06402b4152084), (150,0x38a0c0040010407c03b01800bc03e01d), (155,0xd620f807002b808203b018007c03a018), (157,0x3b51ac038a0e006702b810004f02080ec060010), (168,0x1ac0cba1c50bf05801f00e004001fc0f204f01f00ec04001d), (181,0x3b587141fa0f1070035018209f04e026412007e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe70002c0074000b09090002c2fd4000b070f0002c1094000b00030002c1984000b03910002c2cdc000b039b0002c0e5c000b03930002c167c000b02610002c0b84000b0b050002c001401bf0211006fc054c01bf00df00b5c05ac030b041700c2c15c4030b08ab00c2c14ec030b017300c2c1684030b0c1700c2c0214030b02df00c2c0b74030b03b100c2c0f44030b01b500c2c05b4030b01c902fb405ce0a76017380a9805ce0422017385f3805ce121201738387805ce084a0173859b805ce0736017381ea805ce072a017381cc805ce160a0173845d805ce13fa0173814d805ce12b201738558805ce0bc601738630805ce012201738042805ce05b60173816f805ce07ae017381d8805ce02e6086c80b5c007402d70bf500b5c098402d7026300b5c037c02d7026500b5c001402d70be700b5c242402d7070f00b5c109402d7000300b5c198402d7039100b5c2cdc02d7039b00b5c0f5402d7039500b5c0e6402d7039700b5c0e4c02d7059f00b5c0b8402d70b0500b5c17bc02d7012500b5c090c02d708bb00b5c213c02d705a100b5c236402d7001700b5c004c02d70b4700b5c2c2402d7004300b5c021402d7049700b5c0b7402d7002f04ca4049602a6012581088049613fa0125814d8186a01bf001d006fc2f9c01bf0bf5006fc1c3c01bf039b006fc0e5c01bf0393006fc000c01bf059f006fc001401bf0153006fc084401bf0909006fc0cb401bf0425006fc198401bf0391006fc2cdc01bf03d5006fc0e5401bf0399006fc098c01bf0a0d006fc287c01bf0567006fc168401bf0be1006fc016c01bf0417006fc22ac01bf053b006fc037c024b03b10092c06d4024b08cf0092c21e4024b04d50092c294c024b06e7019e4037e082e00df829d8037e002e00df81308037e05c200df85828037e05be00df80428037e011200df80458037e16b200df834b8037e071600df81d58037e085200df82b98162200b7039d002dc22f40795000585f380016003a000584848001617ea0005838780016084a00058001800160cc2000581c880016166e000581cd8001607aa000581cb800160726000581308001605c2000585828001600b600058092800161156000582b280016000a00df800b8037e182e00df858f8037e010a00df80348037e05ba00df820c8037e005e09948002c0494000b04170002c14ec000b05650002c2fd4000b070f0002c0e6c000b03970002c0e4c000b00030002c2f9c000b08ab0002c15c4000b001d0002c0984000b02630002c016c000b02650002c001401bf020f006fc242401bf0425006fc198401bf0391006fc2cdc01bf03d5006fc0e5401bf0399006fc167c01bf02e1006fc2c1401bf0967006fc168401bf00df00b5c0ea402d700d300b5c03f402d7008500b5c0b6c02d702dd00b5c0f5c02d703d100b5c265402d708f900b5c26e402d7016d00b5c237c02d701c900b5c282402d7021900b5c17dc02d7024300b5c20cc02d70ba300b5c08f402d700e50252403f601a600fd8044803f6012200fd808f803f6096600fd8314803f60bc60c60806fc105c01bf053b006fc159401bf020f006fc0cb401bf0be7006fc198401bf0391006fc1c3c01bf039b006fc0e5c01bf0263006fc0b8401bf0221006fc2c1401bf0339006fc031c01bf016b006fc03f401bf00d7006fc04ec01bf0085006fc0b6c01bf02dd006fc0f5c01bf03d1006fc05b401bd013b81b4804ee0672013b85f3804ee160a013b8074804ee024e013b854c804ee093e013b854b804ee04b204268092c0074024b0bf50092c0984024b02630092c016c024b02650092c0014024b0be70092c2424024b070f0092c1094024b00030092c1984024b03910092c2cdc024b039b0092c0f54024b03950092c0e64024b039d0092c0e7c024b03970092c0e4c024b02e10092c2c14024b05fd0092c04ec024b00ef0092c1684024b00170092c004c024b09890092c022c024b00690092c0214024b04190092c0b74024b002f04ca403be17ce00ef8001803be0cc200ef81c8803be072a00ef81cc803be17ea00ef82fe803be0d1a00ef82f7803be003a00ef8130803be04c600ef8132803be121200ef8387803be084a00ef859b803be073600ef81ea803be073a00ef81cf803be072e00ef81c9803be0b3e00ef8170803be160a00ef8077804960752012580ad8049601fa012582b1804960c8e012582dc80496022a012581668049605ba012580928061600c2018580178265202b7020f00adc095c02b703ab00adc20cc02b7017b00adc20dc0f5100ef81c8803be072a00ef81cc803be0bfa00ef8305803be0d1a00ef82f7803be041e00ef812b803be073a00ef81cf803be0e1e00ef81cd803be072e00ef8131803be05c200ef8110803be17ce00ef8582803be04b600ef819c803be06d200ef8524803be02d600ef8525803be0d9a00ef807e803be0ac600ef8449803be0c3600ef81e8803be084e00ef816e803be04b20b0c802dc001400b70be7002dc007400b70909002dc2fd400b7070f002dc109400b70003002dc198400b70391002dc2cdc00b7039b002dc0f5400b70395002dc0e6400b70397002dc0e4c00b70263002dc098400b702e1002dc2c1400b70a0d002dc168400b70017002dc016c01df08ab0077c159401df00d50077c021401df02dd0077c0f4401df09950077c286c01df002f0077c302c01df000903a840356002e00d5804480356011600d581c58035608520b18802dc2fd400b7070f002dc0e6c00b70397002dc0e4c00b70003002dc2f9c00b70a0d002dc168400b70017002dc001400b706c9002dc287c00b7001d002dc083c00b70909002dc167c00b7032d002dc109400b70661002dc0e4400b70b37002dc0f5400b70395002dc0e6400b7039d002dc0e7c00b70263002dc2c1400b703a1002dc0f2c00b705ef002dc1a3400b7060b002dc183400b705fd002dc157c00b703b5002dc08dc00b700cd002dc18e400b701b7002dc016c01ab03ab006ac094c01ab0abd006ac0ea401ab05b1006ac09540eb1) (ReplayFast.packedGroup 4 0xa5800e8029617ea00a581308029604c600a5800280296128e00a581328029617ce00a58484802960e1e00a5821280296000600a5833080296072200a5859b80296073600a581ea80296072a00a581cc80296073a00a581cf80296072e00a581c980296160a00a582f7802960d1a00a583ca802960c1600a58306802960c2a00a582fe80296014600a58052802e60b4200b9858e802e6008600b9805b802e60c0200b98099802e614fe03a8805bc1984016f0391005bc0e54016f0399005bc0e74016f039f005bc0fdc016f03cf005bc1cb4016f0a47005bc20e411d500a585fa80296000600a585f380296003a00a5848480296000a00a584a38029604c200a581318029604ca00a58051802960cc200a581c880296072a00a581cc802960d1a00a582f7802960e1e00a581cd80296072e00a581c9802960b3e00a5819680296073a00a581cf8029607ee00a580778037a01470be70051c1984014703910051c0e54014703990051c17f4014706150051c18340147070f0051c109401470b370051c0e6c014703d50051c0e740147039f0051c0fdc014705690051c0e3c014702610051c2c140147053b0051c2594014708c50051c002c014703cf0051c14b4014705e30051c0394014700bf0051c1804014709810051c02e4014700b70051c157c014700a30052c029402d7081f00b5c0b9c0cb100df80d78037e124e00df819c8037e02f600df8419825d2000b))
def a13 : List (Nat × Nat) := [(2,0x3c415c08002080ec03a018), (45,0x6b032e87142000e106a030413204e), (81,0x1da8d601c5070033815c04f02080ec060010), (82,0x35803c41c00ae02080ec03a018), (91,0x174825c0e00570240108064030013c07c03b01800bc020004), (106,0x358955028206102280f807803b017808003e01d), (111,0xdda0f807203801a80c105c027c102041), (126,0x3ab1c0caa814104001f40c204f02280f807803b01800bc04001d), (146,0x358197438a0f10708378182099), (157,0x35885042000fd07c83141820b804001fc0dc06102f010407c010), (173,0x3b583e41e20e406a030413e07e), (185,0x3ab1c0cbf25540e283c41c20c1057027c132080027810407803b)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45858280116141a0045850f801160796004582d0801160abe004581da80116019a0045802280296010a00a5816f80296076200a58501802960d9209ba8022c2fd4008b070f0022c0e6c008b03970022c0e4c008b00030022c2f9c008b0a0d0022c1684008b00170022c1984008b03910022c0e54008b03990022c287c008b055f0022c009c008b09090022c17f4008b060d0022c0014008b04250022c2cdc008b03d50022c0e74008b039f0022c0b84008b0b050022c0224008b008b0022c0244008b00950022c1b14008b06990022c0b0c008b02cf0022c12f4008b064f0022c1e2c008b00630022c0bfc008b04290022c00bc008b08390022c1274008b09950022c262c008b0b17058a4009e17ce002780018009e0cc2002781c88009e072a002781cc8009e17ea002783468009e000a002781ce8009e073e002781fb8009e0e1e002781cd8009e072e002781c98009e0b3e002781d78009e004e0045849480116106201688013c0014004f0bf50013c2f9c004f00030013c1984004f03910013c0e54004f03990013c1c3c004f039b0013c0f54004f03ad0013c2c1c004f05fd0013c1854004f060d0013c1a34004f05ef0013c1094004f0b370013c0e74004f039f0013c0fdc004f05530013c0e5c004f03930013c167c004f02610013c0b84004f0b050013c0074004f00a50013c0ec4004f00270022c08bc008b06490022c011401c307d70070c1afc01c306a90070c09cc01c307e50070c0c6c01c3052d0070c155c01c3026f0070c0db401c300330070c165c01c307a50070c034c01c300e10079c03a401e701210079c020401e702d30079c0b5401e705c30079c12ac01e706e50079c0ffc01e703e70079c045c01e700f301f7402fe0df600bf80a0802fe030204a88019c0da4112d002780028009e17ea002785f38009e0006002783308009e0722002781ca8009e0732002783878009e0736002781ea8009e075a002785838009e075e0027830a8009e0c1a002783058009e084a0027859b8009e072e002781c98009e0b3e002781708009e160a002781bc8009e025a002780488009e012a002780818009e0b420027805b8009e174a0027837d8009e0c020027805c8009e0d52002785af8009e16720027824d8009e016a0027824b8009e0b22002782c28009e00660027817b8009e11de002783538009e004e00bf817f802fe060200bf81eb802fe00be00bf80a0802fe030200bf810f812a20173070f005cc0e6c01730397005cc0e4c01730091005cc2e940173064f005cc2f9c01730661005cc0e4401730395005cc0e6401730601005cc2c1c017305fd005cc18540173060d005cc0e740173039f005cc0fdc01730b05005cc14fc0173053d005cc14b40173078b005cc232c01730839005cc2d7c017303bd04664029617ea00a581d68029617ce00a58001802960cc200a581c880296072a00a581cc802960bfa00a58002802960e1e00a5821280296166e00a581ce80296073e00a581cd8029605c200a585828029605be00a580408029601d200a58052802e60fae00b98354802e604e600b983f2802e60a5a0a208052c0b84014b0bf50052c1c3c014b04250052c2f9c014b00030052c1984014b03910052c2cdc014b0b050052c0b7c014b00810052c040c014b00910052c0e54014b03990052c0014014b039b0052c0f54014b03ad0052c2c1c014b001d0052c0ebc014b06150052c1834014b060b0052c0e84014b039d0052c0e7c014b03970052c0e4c014b059f0052c0984014b00b70052c1804014b0ba90052c1aa4014b0c430052c2d7c014b058d0052c2bd4014b03730052c18dc014b00b50052c0ed4014b03d30052c092c014b03d10052c1644014b031b0052c04f4014b0225023e40076075a001d82fe80076073a001d81cf8007607ee001d82a9800760e1e001d81cd8007617ce001d8582800760a76001d84ce80076079e001d8296800760fae001d83098007616be03788002c2f9c000b0bf50002c1c3c000b039b0002c0e5c000b03930002c000c000b059f0002c098c000b001d0002c0cb4000b09090002c0014014b025f0052c29a4014b00a5005cc02e4017f0417005fc14ec017f03ab005fc02fc02d7092f00b5c233c04a100bf85fa802fe000a00bf84a3802fe0e1e00bf81cd802fe17ce00bf8001802fe0cc200bf81c8802fe07aa00bf81cb802fe072600bf82cf802fe003a00bf8052802fe017200bf820b802fe0a7600bf805f805ae0b42016b8009805ae14d2016b81d5805ae1156016b82b8805ae04c2016b8131805ae04ca016b812f805ae1212016b8212805ae166e016b81ca805ae0732016b8582805ae122e016b8077805ae109e016b84fe805ae12b2016b84f3805ae1562016b82f6805ae18c2016b80218162201df03390077c096c01df03ab0077c054c01df032d0077c098c01df02610077c064c01df01f70077c085c0be900bf80a9802fe14d200bf812f802fe065a00bf8131802fe17ce00bf845d802fe0c9600bf8027802fe125e00bf84678065a009f08bb0027c27f4009f064b0027c0eac009f01530027c098c009f02610027c0ce4009f004f005fc1b5c017f06ab005fc0654017f016d005fc20bc017f08d3005fc2494154900b98052802e617ea00b98002802e6128e00b98534802e617ce00b9800e802e6121200b98387802e6084a00b98001802e60cc200b981c8802e6166e00b981cd802e607aa00b981ca802e6073200b981cb802e6072600b982cf802e6160a00b982f7802e60c1a00b9830a802e6024a00b98121802e6117600b98427802e60b4200b981d5802e6002600b982c4802e60086000a8052c0014014b0a690052c097c014b0be70052c2fd4014b070f0052c0e6c014b03970052c0e4c014b00030052c167c014b001d0052c0cb4014b02630052c0884014b00a5005cc105c01730565005cc24840173053b005cc04cc017303ab005cc0ea401730ccd005cc0ce401730369005cc031c017301ef005cc0d040173089d005cc22dc01730837005cc078c08e5) (ReplayFast.packedGroup 3 0xb981ce802e6073e00b981fb802e6079e00b98296802e60c0200b9805c80336153200cd80428033601c600cd816d8033605ba00cd858e8033607a200cd850481682014b0be70052c1984014b03910052c0e54014b03990052c1c3c014b039b0052c0f54014b0b070052c2424014b06150052c1834014b060b0052c1094014b0b370052c0e5c014b03930052c2c14014b02df0052c0214014b00910052c040c014b00b70052c1804014b08d50052c1aa40171004585f380116004e0045848480116000600458330801160722004581ca801160732004585fa801160bfa0045830680116074200458002801160e1e0045821280116166e004581cd8011607aa004581ce80116072e004581c98011605c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb98484802e617ea00b98387802e6073600b981cb802e6072600b98001802e60b3e00b98196802e6000a00b98582802e60cc200b981c8802e6072a00b981cc802e60bde00b98022802e604c200b98131802e604ca00b98051802e605c200b98052802e6076200b98501802e6142600b98385802e60bfa00b98305802e6084a00b9859b802e607aa) (ReplayFast.packedGroup 0 0xb985f3802e6004e))))
def a14 : List (Nat × Nat) := [(2,0x1e20ae02080ec03a018), (14,0x3b51ac0cba1c507803801800ae04001b808203e), (19,0x35803801800ae02080ec03a018), (25,0x35819741fa0f907202c015a0a9), (34,0x6b007002b810004e02080ec03a018), (39,0x1dac38a10007e83c41c20c104f826412007e), (82,0x6b00e283c01c00c105702000f204f02080f0076010), (92,0x702358038015c08002080ec03a018), (95,0x3fc19e0b704f8268132084), (119,0x1dac38a10007e83c41c20d506082640fc041)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd583eb803560d7e00d5835480356133a00d5818d8035601aa00e182ab80386006600e1830d80386075200e1807080396010200e581698039605aa00e5816d803960b0e00e583ec80396078a00e582b68039609a200e580dc80396033200e5841e803960dea04768070c2f9c01c300030070c198401c303910070c0e5401c303990070c2fd401c3070f0070c0e6c01c300a50070c1afc01c303d50070c0e5c01c306490070c0c6c01c303930070c167c01c3022f0070c035401c305570070c186c01c3068d0070c00cc01c3060d0070c0eb401c300050070c1f5c01c30bf30070c178c01c306a90070c17bc01c300270070c182c01c302630070c0ebc01c309010070c2c1c01c305fd0070c109401c30b370070c0e7401c3039f0070c2c1401c3008b0070c049c01c30c9b0070c2d2401c305a10070c053c10c500d585fa803560e1e00d581cd8035617ce00d58001803560cc200d581c88035607aa00d581ca80356073200d5830680356075a00d5800280356072e00d581c980356014a00d583eb8035617e600d582f180356073a00d581cf8035607ee00d582a980356133a00d58354803560d7e00d5832480356045e00d582f780356004e00d581d780356108600d58583803560bfa00d58305803560d1a00d5821280356166e00d582cf8035605c200d5858280356076200d5816f80356010200d5804580356024e00d5864d803560b4200d580a78035610fe00d5861280356169200d5840382b9a014b0bf50052c2f9c014b00030052c1984014b03910052c0e54014b03990052c17bc014b00270052c0ebc014b08430052c182c014b068d0052c098c014b09010052c0014014b070f0052c0e6c014b03d50052c0eb4014b0b070052c1854014b060d0052c1094014b0b370052c0e5c014b03930052c167c014b02e10052c2c14014b03790052c04b4014b00910052c049c014b05a10052c002c014b014f0052c335c014b00a5006ac080401ab0943006ac136c01ab0b49006ac090416a900a581ca80296073200a581d78029619ae00a580a780296160a00a581bc80296024e00a5808180296075a00a58583802960c1600a58346802960bde00a581d880296008a00a581d48029616ae00a585a480296100e0ae08022c2c14008b03790022c049c008b01030022c17bc008b03af0022c210c008b03ad0022c0e74008b039f0022c07f4008b0c250022c2d4c0d51002780028009e17ea002783878009e084a002785f38009e0006002783308009e07220027859b8009e0736002781ea8009e072a002781cc8009e072e002781c98009e0b3e002781308009e05c2002781108009e160a0027801380116082e004582b8801160aee004582b2801160fae0045809c80116008a00a5819680296014a00d5858380356018a00d5805c80356140600d5838580356067200d581a080356019a00d5807480356020a00d5807280356070e00d5824d80356093200d584ca8035607f200d5817b81502019b02630066c0984019b05db0066c15e4153100b9820b802e60a7600b982b2802e605c200b98582802e6076200b98331802e601d200b982ed802e60af20baa8052c2f9c014b0bf50052c1c3c014b039b0052c0e5c014b03930052c000c014b059f0052c0114014b032d0052c0014014b00270052c15dc014b05650052c04e4014b07d70052c22ac014b04250052c1984014b03910052c2cdc014b03d50052c0e54014b03990052c0984014b02e10052c0884014b0b050052c2834014b05a10052c0354014b01370052c0214014b03870052c280c014b070b0052c2d94014b03690052c0b6c014b03d10052c0ce4014b03d70052c2a24014b03410052c2e1c014b0959054d40116000a00458013801160aee004582b2801160272004585fa801160e1e004581cd8011617ce004583eb80116082e0045829d80116072e004581c980116000600458455801160ae200458212801160cc2004581c880116166e004581ea80116072a004581cc80116073a004581cf801160b3e004581308011605c20045858280116075a004581bc80116160e0045807e80116018a00458074801160206004582ef8011607520045833b8011616a2004586218011609360045824c801160af20045811e80116049600458550801161756004581d58011606d2004580fc81162004f00050013c2fd4004f070f0013c1094004f0be70013c000c004f06610013c0e44004f0b370013c0e6c004f03d50013c0e54004f03990013c0e74004f039f0013c0fdc004f03970013c0e4c004f059f0013c098c004f02210013c2c14004f05ef0013c1a34004f060b0013c009c008b032d0022c2424008b00450052c097c014b09470052c24a4014b07e90052c1fdc014b0a830052c2c1c014b02570052c284c014b025b0052c0da4014b0a490052c03ec014b08830052c2e0c014b03d30052c10ac014b061b0052c1dec014b0a8901e84011617ce00458013801161212004585fa801160e1e004581cd80116072e004581c9801160006004582cf80116065a00458330801160722004581ca80116073200458346801160bde0045800280116084a0045859b8011607aa004581ce8011604c6004581308011605c20045858280116008a00a5813280296160e00a5805180296014a00b981d8802e6140600b98385802e6017200cd835480336019a00e180428038605a200e1816d8038605ba00e181eb8038607a200e184ca80386170e00e1854880efa019b00050066c02e4019b06a90066c2f9c019b00270066c2424019b0bf50066c1c3c019b039b0066c0e5c019b03930066c000c019b059f0066c0cb4019b0b050066c1984019b03910066c0e54019b03990066c17bc019b00450066c0984019b02630066c0994019b00a30066c0b84019b00a50066c0ec4019b0a030066c284c019b070b0066c17f4019b06150066c1834019b060b0066c1a34019b04250066c2cdc019b03d50066c0e74019b039f0066c022c019b00910066c2c74019b00b70066c1684019b0c490066c05ec02b9) (ReplayFast.packedGroup 3 0xa781da8029e108600a784ee8029e140600a781038029e0a5600a781208029e014e00d580428035605a200d5816a8035605be00d5816e8035604f600d5813b80356076600d583b582652014f03f70053c154c014f00890053c040c014f011f0053c1b14014f05bb0053c0b64014f00a7006ac02ac01ab0533006ac17740b2d00a585f380296000600a5833080296072200a581ca80296073200a581ce80296073e00a585fa802960bde00a582fe80296078200a58305802960d1a00a5801380296000a00a5838780296084a00a5859b80296073600a581ea8029607ee00a582a980296072e00a581c9802960b3e00a581318029605c200a5858280296075e00a5848080296014a00d58117803560c92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa780018029e0b3e00a780528029e02a600a784848029e0cc200a781c88029e072a00a781cc8029e0c1600a783468029e0bde00a781d08029e000a00a782128029e166e00a781ea8029e073a00a781cf8029e07ee00a782a98029e104200a781318029e04c200a781708029e160a00a785068029e143e00a781e58029e00b600a782d08029e0abe) (ReplayFast.packedGroup 0 0x29e004e00a785f38029e17ea00a783878029e073600a781cb8029e0726))))
def a15 : List (Nat × Nat) := [(19,0x1c00ae02080ec03a018), (34,0x76b358197438a10107e83e01e00e1060028013208002080f8078030), (82,0x358030015c08002080ec03a018), (83,0x35802b810004e02080ec03a018), (92,0x1ac41f00e0040014009e04502080f806001d), (102,0x35887142c00fd07c8304170080030814009e020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2384758008e0df60023843f8008e058e002381c58008e05760023810f8008e0d060023835a8008e0482002382448008e040204f2800dc2f9c00370bf5000dc1c3c0037039b000dc0e5c00370393000dc000c0037059f000dc009c00370661000dc0e44003703d5000dc109400370b37000dc001400370013000dc15dc003707d7000dc04b4003705a1000dc053c003703af000dc0704003703ad000dc098400370b05000dc0de400370103000dc1eb400370091000dc022400370395000dc0e6400370b07000dc22ac00370571000dc105c00370263000dc0b8400370afd000dc23ac003706fb000dc0e2c0037009f000dc087c0037001b0011c112c004706b50011c14d40047021d0011c10ac0047010b03894004e004e001380028004e17ea001383878004e084a001385f38004e0006001383308004e07220013859b8004e0736001381ea8004e072a001381cc8004e073a001381cf8004e07ee001382a98004e072e001381c98004e0b3e001385828004e0bde001383058004e0c1a0013830a8004e0bfa001380528004e04be001384a38004e160e001380098008e1212002380a98008e00f60023845e8008e00ca0023848c8008e109e0023801e8008e00860023802c8008e00820023809a8008e07620023852e8008e0a76002384b28008e074a0023864d8008e0b42002380bd8008e11a6002380178008e044e002384fb8008e159e002382158008e0fe2002385768008e00460061837e801860f66006185528018605de03cc8017c0014005f0be70017c000c005f06610017c0e44005f03950017c0e64005f039d0017c0e7c005f03f70017c154c005f00a50017c2fd4005f00130017c2424005f05ef0017c009c005f070f0017c0e6c005f03970017c0e4c005f059f0017c054c005f025f0017c22f4005f00650017c2464005f0b050017c251c005f04250017c2cdc005f05fd0017c0f54005f060d0017c1854005f0b070017c00f4005f00430017c0104005f01350017c2974005f03b10017c14ec005f0c9b0017c1684005f017b0017c01ac005f084f0017c182c005f02e10017c09ac005f09950017c2824005f002f0030c10b400c302cb0030c282c00c30061003cc006c00f30259003cc14040da9004185fa801060e1e004181cd80106072e004181c9801060006004185f3801060cc2004181c88010607aa0041821280106166e0041800280106072a004181cc801060c1a0041830a80106014a004184a380106160e00418009801061212004182f780106004e004182cf8010602a60041812f80106117a0041803280106007a0041802c801060086004181ce80106073e004181fb801060aa60041848c80106109e0041803d801060bfa0041830580106160a004185f9801060d52004182f180106074a0041864d801060b42004180bd8010611a600418020801e6044e007984fb801e6159e00798215801e60fe200798576801e600460079837e801e60f6600798552801e605de03cc8020c2fd40083070f0020c0e6c008303970020c0e4c008300030020c2f9c00830b050020c0294008309470020c1094008306610020c0e4400830b370020c0e54008303990020c17f4008303d50020c00140083060d0020c185400830b070020c004c008309090020c17bc008300270020c167c008301530020c097c008308bd0020c01940083003d0020c010c0083039d0020c0e7c00830bf30020c178c008306a90020c326c008305a10020c09dc0083006b0020c0164008303f70020c154c008309190020c213c0083007b0020c182c008302e10020c0f44008309950020c2824008307830020c0b2c00830a0b0020c101c0083001b0020c2fac0a05003d85f3800f60016003d806a800f6026a03b08009c2fd4002700a50009c251c00270a690009c097c00270be70009c000c002706610009c0e44002703950009c0e64002705fd0009c18340027060b0009c1a34002705ef0009c009c002700050009c1c3c002704250009c2cdc0027039b0009c0f540027039d0009c0e7c002703f70009c154c002703970009c0e4c0027059f0009c098c002702e10009c2c14002703af0009c3364002709010009c210c002705a10009c2b8c002700170009c004c007b0149001ec1214007b0241001ec0104007b07d7001ec01e4007b0bf3001ec1aa4007b05a5001ec18b4007b0c9b001ec1ffc007b0951001ec1db4007b0069001ec0b3c007b0679001ec018c007b0bbf001ec101c007b003d003ec10ac00fb001504a940106004e004180528010604be004185fa8010617ce00418001801060cc2004181c880106072a004181cc801060bde00418305801060d1a0041813180106075e0041848080106108600418387801060736004181cb801060726004182cf8010615c6004180a480106090a0041812080106000a0041866c801060b420041800b8010607aa004184a380106160e0041830a801060c1a0041821280106166e0041817080106160a0041803e80106173200418041801060c42004181698010605ba004181eb80106091e004181e880106008200a781c28029e001600a7806a8029e026203a88052c2f9c014b00030052c1984014b03910052c0e54014b03990052c2fd4014b06150052c1834014b05ef0052c009c014b00050052c1c3c014b04250052c2cdc014b039b0052c0f54014b039d0052c0e7c014b03970052c0e4c014b059f0052c098c014b02610052c0b84014b0b050052c0294014f09090053c054c014f00a70072c099401cb0b070072c019401cb00e10072c021401cb02d10072c0b7c01cb02dd0072c0ec401cb02770072c265401cb000b0072c184c01cb0a910072c0404188d00e185f3803860cc200e181c880386072a00e181cc80386160e00e1830a803860c1a00e1838780386073600e181cb80386072600e1804880386020600e1800580386076200e1806a803860c2600e1857a803860e920994806ac198401ab0391006ac0e5401ab0399006ac0e7401ab039f006ac0fdc01ab0bf3006ac168c1645) (ReplayFast.packedGroup 4 0x2385fa8008e0e1e002381cd8008e072e002381c98008e0006002385f38008e141a002382d08008e002e0023850f8008e128e0023800d8008e000a002380098008e0aee002383eb8008e1156002382b88008e0ade0023820b8008e004e002381228008e084a002383308008e07220023859b8008e07aa002381308008e05c2002385828008e05be002380428008e0112002380458008e0122002380898008e16c60023834b8008e0716002384ca8008e16b6002382148008e01e2002381798008e0b120023860e8164a00370013000dc105c0037053b000dc001400370577000dc009c00370be7000dc2fd40037070f000dc0e6c00370397000dc0e4c00370003000dc167c00370425000dc098c003703ad000dc0ebc0037001b0011c097c00470a690011c337c004701350011c0eac004703b10011c06fc00470a3f0011c336c004708310011c1ff419b9001b80028006e17ea001b85f38006e0006001b83308006e0722001b81ca8006e0732001b83878006e0736001b81ea8006e075a001b85838006e075e001b80098006e0aee001b83eb8006e082e001b829d8006e072e001b81c98006e1156001b82b88006e004e001b82128006e166e001b82cf8006e04c6001b81308006e05c2001b85828006e06f2001b80968006e0112001b80488006e0206001b82d08006e0f5a001b80e08006e029e001b86228006e0036002381d88008e066a002380da8008e09aa))
def a16 : List (Nat × Nat) := [(9,0xd600ae02080ec03a018), (13,0x1800ae02080ec03a018), (17,0x2b80f204e02080ec03a018), (30,0x174825c0f807802040dc064027810407c03b01800bc020004), (106,0xba412e07802400e006e032013c07c03b01800bc020004), (112,0xd601c50a083e01e00c1040013c08203e01d80c005e010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x798305801e60de2007981d6801e6045a00798130801e605c2007985a9801e607620079816f801e600d6007980c1801e60b420079800b801e6162600798335801e60f160b2a8035c0b7c00d703ad0035c0e4400d703950035c0e6400d706130035c2c1400d703790035c040c00d700e90035c182c00d7068d0035c0ebc00d7070f0035c0e6c00d700590035c010c00d700b30035c18dc00d708050035c2d841131005981d780166075a005981c880166072a005981cc801660e1e005981cd8016616f6005985b782262008704bb05d74004e160a001381bc8004e012a001380468004e0116001380448004e17ce001380018004e0cc2001381c88004e072a001381cc8004e17ea001383068004e0c16001383468004e0bde001381d78004e075a001380028004e0e1e001381cd8004e072e001381c98004e0b3e001382128004e04c6001381708004e0826001380098010e10860043802180166066a005982a880166036a005981068016619a6005981e880166090a005982d08016605ba0059812080166002e005981bb801660cd600598274801660b760059834c80166043a005981678016605ae0059810d801660cf2005983278016608be005983c580166042a0059820380166058204a28021c2fd4008703af0021c2f9c008700030021c1984008703910021c0e54008703990021c17bc008700130021c210c00870b050021c0de4008700950021c022c0087060d0021c182c0087068d0021c0eb4008700050021c1c3c0087039b0021c0e5c008703930021c1094008702630021c0984008702e10021c010c00b303b1002cc0b7c00b300590035c168400d700170035c0ddc00d706990035c193c00d7066b0035c1e2c00d70b2b0035c2e5c00d702030035c2be400d70c1f0035c0f4c00d7042b0035c13bc00d7001502034018617ce00618330801860722006181ca801860732006181ce80186073e0061817080186160a0061829f801860c5a006183c582caa00b303b1002cc2fd400b303af002cc0eb400b30005002cc2f9c00b30003002cc198400b30391002cc0e5400b30399002cc1c3c00b3039b002cc0e5c00b30393002cc167c00b30425002cc0b8400b30221002cc31e400b30bf9002cc006c00b3042b002cc0ea400b30ae901d54010e160a004381bc8010e0116004385f38010e0006004383308010e0722004381ca8010e0732004385fa8010e0bfa004383068010e075a004381ce8010e073e004383878010e0736004381cb8010e07260043829d8010e12ca00438021801660b42005984568326a0087053b0021c0e9400870be70021c000c008706610021c0e44008703950021c0e640087039d0021c0e7c008707990021c2fd4008703af0021c17bc008700130021c210c008702630021c1a340087060b0021c104c00870b050021c0de4008700950021c0014008706f10021c20b4008705fd0021c1e54008703f70021c154c0087070f0021c0e6c008703970021c0e4c0087059f0021c1094008702e10021c088400870c790021c2fe40087014f0021c335c00870c7b0021c10ac008707f10021c2bbc0087044b0021c087c008706a10021c1a7c008704ff0021c018c008708450021c08a4008702fb0021c0ee40087047b0021c0784008701cb0021c11940087061b0021c2bc4121d001385828004e06f2001380938004e0116001385fa8004e075a001380028004e17ce001380018004e0cc2001381c88004e072a001381cc8004e0e1e001381cd8004e072e001381c98004e0b3e001381308004e05c2001380098010e0046004382ca8010e0c9e0043801d8010e0b420043800b8010e1626004385958010e0c66078a801dc14ec007703af001dc182c007706f1001dc1a340077082d001dc17f400770615001dc17bc007703ad001dc0e740077039f001dc20ac00770029001dc0ea40077002f001dc28bc00770539041c400be04ae002f81d5800be03060bcc8013c03e40e51002385828008e06f2002380748008e0bfa002381d68008e073a002381cf8008e07ee002381e78008e0a5a0023801d8008e0c02002381b88008e01a2055e8009c2c14002703790009c049c002700e90009c2fd4002703af0009c0eb4002700050009c2f9c002700030009c1984002703910009c0e54002703990009c1c3c0027039b0009c0e5c002703930009c167c002704250009c0984002702e10009c0884002700130011c16540047053b0011c193c004703b10011c0b7c004701510011c0eac0047001b0011c1684004700170011c2c4c0047066b0011c1e2c1655001b81c88006e072a001b81cc8006e0bde001b841a8006e04c6001b83468006e0c16001b82098006e0de2001b84168006e0306001b843f8006e10ae001b80a28006e0952001b83508006e108a001b83d58006e03f6001b85dc8006e02c20c9c8009c2c14002703790009c03a4002705fd0009c0eb40027039d0009c0e7c002703f70009c0f3c0027052d0009c00ec002706010009c25840027023702af4001617ce00058001800160cc2000581c880016072a000581cc8001617ea00058387800160736000581cb800160726000582cf80016084a000581318001604c2000581708001607aa0005859b80016000a001380138004e0026001b820b8006e0aee001b829d8006e0fae001b800d8008e02a600238011800be160e002f8132800be0082002f809a800ba00830c4d0020c01940761002f8387800be0736002f81cb800be0726002f85f3800be1156002f8330800be04c2002f8582800be05be002f82c6800be010a002f8046800be0122002f8081800be0226002f858d800be0f5a002f857d800be0bc6002f815e800be141e002f857f82652004700270011c2f9c00470bf50011c1c3c0047039b0011c0e5c004703930011c000c0047059f0011c006c004701530011c0014004700130011c15dc004707d70011c105c0047053b0011c1984004703910011c0e54004703990011c098c00470a0d0011c008c005f0c4d0017c0ec4005f06c90017c1d4c00c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6a9003cc193c00f30613003cc01e400fb007b003ec017c00fb05a1003ec005c00fb0b13003ec18cc00fb078b05954017e066a005f81ca8017e0732005f83058017e0de2005f83468017e105a005f82f78017e084a005f84158017e0306005f843f8017e0dc6005f80a28017e04b2005f82338017e043e005f827f8017e00be007d81eb801f6046205e8803dc2c1400f70379003dc049c00f70103003dc0eac00f705d3003dc14e400f70ac9024c401e617ea00798387801e60736007981cb801e60726007985f3801e6000600798330801e60722007981ca801e6073200798011801e60b2a00798327801e6002600798354801e60a7600798582801e606f200798093801e60206007981d7801e6000a) (ReplayFast.packedGroup 2 0x3cc004c00f30b05003cc0de400f30095003cc022c00f30be7003cc000c00f30661003cc0e4400f30395003cc0e6400f30bf5003cc17f400f30615003cc0ebc00f303ad003cc001400f3039d003cc0e7c00f3070f003cc0e6c00f30397003cc0e4c00f3059f003cc098400f302e1003cc008c00f30595003cc14ec00f3))))
def a17 : List (Nat × Nat) := [(2,0xae02080ec03a018), (9,0xd600f1060020008203e01d80c003a018), (13,0xed66b02fd174438a14107f83e01e20cf05d02bc13e09c04c8200078030), (17,0x1c08d6065d0e2838018008002080f806001d), (19,0x1c0c2fc0e404001fc0fa06f032017809e03e), (23,0xed60f907883b81c80de06a02bc13e07e), (29,0x3819ac0cba1c50bf03e41e20e006002bc13e099040010407c03b), (32,0x1daccba1c5078038419c0c105001e0082030), (33,0x358197438a16004001e40e206102f013c04001d), (44,0x2e887142e00e4070030017c08e04202000e206002080e006002e), (47,0xd606362fc87142740ff07c833c15e09f04c80f807803b), (48,0x38116a0282054027811408203e00f8074034010), (53,0x1ac0ba21c5070030017c08e04001e40e204101f00c005c01d), (60,0xd600e0060020008203e01d80c003a018), (61,0x1dacd5e0fe078038018008003881900a8050027810407c030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f803c8017e0b42005f84158017e1662005f800d8017e0856005f80148017e05b6005f80408017e012a005f80748017e024e005f802f802460eea009182d3802460a8e05e0803cc004c00f3022f003cc2fd400f303af003cc001400f30be7003cc000c00f30661003cc0e4400f30395003cc0e6400f3068d003cc20b400f305fd003cc183400f303ad003cc1c3c00f3039b003cc0e5c00f30261003cc0b8400f30b05003cc005c00f30061003cc22b400f30081003cc08cc00f302dd003cc323c07a1001b85f38006e0006001b83308006e0722001b81ca8006e0732001b85fa8006e075a001b83008006e073a001b81cf8006e0bfa001b82968006e0026001b81178006e075e001b80028006e0d1a001b84168006e0c2a001b83058006e07ee001b82128006e05c2001b85828006e1662001b82158006e05b6001b80408006e0126001b804a8006e01d2001b80938006e190e001b85108006e04f6001b82a38178200270bf50009c0ebc002700050009c2f9c002700030009c1984002703910009c0e54002703990009c182c002706f10009c1a340027082d0009c17bc0027070f0009c0e6c002703970009c0e4c0027059f0009c109400270013000dc08d40037006f000dc01b400370071000dc1684003703d7000dc20ac0037032b000dc2cc400370c79000dc050400370467000dc006c00f300790048c0eac01230c1f0048c01f4012304830048c328c01230c7d0048c0794012305e90048c0d44012303210048c216c012308290048c1054012308230048c16b4088d007d81ca801f60732007d8346801f607ae007d82f7801f61056007d860f801f60c16007d8378801f60282007d8233801f60656007d8131801f603e6007d8438801f603d2007d80f5801f6104e007d8414801f61456007d80a5801f60dde007d85f7801f602ae007d830d801f61182007d80e7801f6063e007d8190811c200f3001b003cc2f9c00f30bf5003cc1c3c00f3039b003cc0e5c00f30393003cc000c00f3059f003cc001400f30013003cc01bc00f305a1003cc198400f30391003cc01b400f303d7003cc31e400f30235003cc0ebc00f30395003cc0e6400f3060b003cc1bc400f305fd003cc185400f3068d003cc0eb400f3022d003cc0e7400f3039f003cc0fdc00f30553003cc15a400f3038f003cc098400f302e1003cc2c1400f3053b003cc267400f303cf003cc14b400f30613003cc156c00f30b5f003cc01fc00f30b73003cc0b4c00f302dd003cc157c00f306d3003cc226400f30a17003cc196400f30105003cc032c1725001b85fa8006e075e001b85f38006e0006001b83308006e0722001b81ca8006e0732001b82f78006e0e1e001b81cd8006e072e001b81c98006e0026001b80378006e0b42001b84158006e046a001b80028006e0c16001b83788006e0b3e001b80368006e07ae001b80a08006e08ce001b863c8006e00e2001b83468006e105a001b81d68006e084a001b81708006e0442001b85828006e10ae001b86378006e07a2001b81e98006e05ba001b803f8006e01d2001b82778006e00f2001b81d58006e005e001a803cc2f9c00f30661003cc0e4400f30395003cc0e6400f3039d003cc0e7c00f305ef003cc17f400f303c1003cc183400f3060b003cc0fdc00f30b05003cc14ec00f30965003cc0f3c00f3052d003cc0edc00f30601003cc0dc400f3014b003cc033c0789001385f38004e0006001383308004e0722001381ca8004e0732001385fa8004e0bfa001383068004e0c16001383468004e0bde001381d78004e075a001380028004e0e1e001381cd8004e072e001381c98004e0b3e001382128004e04c6001381308004e05c2001385828004e06f2001380448004e01160013804a8004e020600138009801e600f2007d8421801f61202007d803e80246066a009180da802460122009f82d08027e002e009f81bb8027e0d32009f81628027e0c9e009f83c58027e00c2009f85958027e0d52009f85cb8027e015e009f80598027e096e009f81008027e0936009f82988027e183e009f81258027e0482009f82158027e0fe2009f82918027e0b76009f816d8027e002a009f833c8027e0156009f85a080fc2012303af0048c1a340123060b0048c17bc012302630048c2404012308430048c2c14012303790048c049c012305fd0048c1854012303ad0048c0e740123039f0048c053c01230c7b0048c250c01230aab0048c0ebc0123068d0048c182c012305ef0048c098c012309010048c210c0123014f0048c31ec012304db0048c090416a9007d803c801f60026007d8582801f606f2007d8081801f6012a007d8045801f60112007d85f3801f60006007d8330801f60722007d81ca801f60732007d85fa801f60bfa007d830a801f60c1a007d81d7801f6075a007d8002801f60e1e007d81cd801f6072e007d81c9801f60b3e007d8212801f604c2007d8170801f600fa009181d88024605be009180488027e0b42009f800b8027e0cd6009f834c8027e0c9e009f80308027e0f16009f83548027e115a009f85958027e0c26009f82978027e01ba009f80598027e15ba009f824d8027e100a009f80758027e0abe009f83628027e0dbe009f81fd812f20123060b0048c17bc012303af0048c053c01230cd70048c31ec01230045023f401f617ea007d81d7801f617ce007d8001801f60cc2007d81c8801f6072a007d81cc801f60d1a007d8305801f60bde007d8131801f600f2007d8480801f61086007d8009801f6160a007d81bc801f60206007d804a801f60116007d82fe801f60c2a007d8306801f60742007d81d6801f6000a007d81ce801f6073e007d81fb801f60aa6007d8387801f60736007d81cb801f60726007d82cf801f6084a007d8170801f60a76007d84b2801f6133a007d85b6801f60c26007d82ad801f60932007d803e802460b42009184568326a00fb0661003ec0e4400fb0395003ec0e6400fb039d003ec0e7c00fb0c79003ec1e3400fb07f1003ec0ed400fb0ab5003ec1d340a95) (ReplayFast.packedGroup 4 0x27e17ea009f81d78027e000a009f85f38027e0006009f83308027e0722009f81ca8027e0732009f83468027e105a009f80098027e045e009f81318027e0bde009f83058027e0826009f802f8027e0122009f81f58027e049a009f843b8027e0752009f82fe8027e0c2a009f81d68027e073a009f81cf8027e05c2009f85828027e1056009f85988027e005e009f82158027e07ca009f808a8027e023e009f80938027e08ea009f85e38027e086608108048c004c0123022f0048c2fd4012303af0048c001401230be70048c000c012306610048c0e44012303950048c0e640123068d0048c20b40123060b0048c0eb40123070f0048c0e6c012303970048c0e4c012304250048c0984012302e10048c2c14012303b10048c0b7c012300810048c024c012300950048c03a4012301270048c0544012303ab0048c2cbc0123042b0048c321c012305a10048c005c01230b130048c19b401230b2b0048c1a640123064f03c54017e0026005f81178017e17ea005f81d78017e000a005f85f38017e0006005f83308017e0722005f81ca8017e0732005f83058017e0de2005f82fe8017e0c2a005f83468017e0bde005f81d68017e073a005f81cf8017e07ee005f82a98017e0e1e005f81cd8017e072e005f81c98017e0b3e005f81708017e160a005f829d8017e12ca005f82a18017e0f32005f81e78017e0a5a005f83278017e0c02))
def a18 : List (Nat × Nat) := [(9,0x358030010004101d80c003a018), (13,0x7403811ac01f00c004f82000c204101f00ec03a018), (47,0x1da8d600f1070030010004101f00ec03a018), (60,0x70235816a0aa80c0040017808203e01d807c03a018), (62,0x35818d8bf21c507f83f419e0be057827c132036), (72,0x1dacd600f8070030010004101f00ec03a018), (79,0x1ac01e20e0060027c10004101f00ec03a018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9185828024608260091813e8024607a20091816e8024600f2009182d08024600360091804180246045e009184818024608ba0091857c8024603a6092a803cc097c00f3060b003cc1bc400f3068d003cc20b400f305ef003cc0e7400f3039f003cc0fdc00f3082b003cc017c00f30029003cc2c941255005f812f8017e073a005f81cf8017e07ee005f80d78017e06ca0926800dc2f9c00370003000dc198400370391000dc0e5400370399000dc2fd400370b1300524004e17ce001380018004e0cc2001381c88004e072a001381cc8004e17ea001382fe8004e0c16001383468004e0bde001381d78004e075a001380028004e073a001381cf8004e0e1e001381cd8004e072e001381c98004e0b3e001381318004e0026001b81178006e0096001b800d8017e1086005f84808017e00be007982d0801e6013e00798048801e6014e007985f9801e60d5200798134801e60c5a00798327801e2014f022f0053c1a34014f082d0053c1c3c014f039b0053c0e5c014f0be70053c1f54014f00ad047f40246013e009180488029e17ea00a783878029e073600a781cb8029e072600a780018029e17ce00a7802f8029e0b4200a783308029e072200a780028029e075e00a781ca8029e073200a783468029e0c1600a780098029e045e00a780258029e0bfa00a7830a8029e075a00a781ce8029e073e00a782cf8029e05c200a785828029e076200a7816f8029e010200a780528029e172e00a783168029e165e00a783548029e085600a783ea8029e11fe00a785198029e00ce03a8804fc0244013f0bf5004fc1c3c013f039b004fc2f9c013f0003004fc1984013f0391004fc0014013f03af004fc0e54013f0399004fc1a34013f060b004fc004c013f022f004fc012c013f001b004fc0e5c013f02e1004fc2c14013f009f0053c0204014f02df0053c0b74014f03b10053c154407a1009f85fa8027e0e1e009f81cd8027e072e009f81c98027e0006009f85f38027e00be009f82d08027e075e009f83308027e0722009f81ca8027e0732009f83468027e0c16009f82f78027e04c6009f80028027e0026009f81178027e0096009f800d8027e1202009f84168027e075a009f85828027e0116009f80528027e016a009f85cb8027e18d2009f85188240a01230bf50048c1c3c0123039b0048c0e5c012303930048c000c01230be70048c017c012305a10048c1984012303910048c0014012303af0048c0e54012303990048c1a340123060b0048c004c0123022f0048c012c012305fd0048c0eb40123039d0048c0e7c0123053b0048c2594012305430048c18b40123064f003c4017e17ea005f81d78017e17ce005f80018017e0cc2005f81c88017e072a005f81cc8017e0bde005f83878017e0736005f80028017e0d1a005f83058017e0026005f81178017e0096005f800d8017e1086005f82fe8017e0c2a005f81d68017e073a005f81cf8017e07ee005f82a98017e072e005f81c98017e0b3e005f82128017e05c2005f85828017e1662005f80a78017e18f6005f82158017e1926005f816d8017e0faa005f80408017e024e005f802f802460d52009184ce80246184a0aaa802fc0b8400bf0bf5002fc1c3c00bf039b002fc2f9c00bf0003002fc198400bf0391002fc001400bf03af002fc0e5400bf0399002fc1a3400bf060b002fc004c00bf022f002fc012c00bf0b05002fc2cc400bf042b002fc0b6c00bf0081002fc047c00bf0095002fc024c00bf0397002fc109400bf0393002fc167c00bf001b002fc17bc00bf0c7b002fc324c00bf0903002fc053c00bf0263002fc240400bf0843002fc20b400bf0bf9002fc334c00bf0af1002fc186c00bf0af3002fc322400bf0237002fc087c00bf0c8b002fc18741919004b811a8012e00da004b83dc80f5a00370013000dc08bc00370bf5000dc0ebc00370005000dc2f9c00370003000dc198400370391000dc0e5400370399000dc182c003706f1000dc1a340037082d000dc1834003703ad000dc08b40037070f000dc0e6c00370397000dc0e4c0037059f000dc0b8400370b05000dc017c0037001b0025c168400970b130025c0294009700810025c0f8c009702330025c0b74009703d10025c1bb40097004b0048c2fcc012308ad06474006e00be001b80098006e045e001b85fa8006e075e001b80028006e17ce001b80018006e0cc2001b81c88006e072a001b81cc8006e0d1a001b84168006e0bfa001b830a8006e0c16001b81d68006e073a001b81cf8006e084a001b83878006e05c2001b85828006e1662001b82158006e0fe2001b816d8006e0102001b80498006e012a001b80938006e190e001b800d802460756009182b18024609720091829c80246107200918333802460c0a009184b780246021a0502800dc0b8400370bf5000dc1094003703af000dc001400370013000dc08bc00370be7000dc000c00370661000dc0e4400370395000dc0e640037068d000dc20b40037060b000dc2cc40037042b000dc2c14003702db000dc020400370095000dc024c00370c87000dc049c003700e9000dc017c003705fd000dc1854003703ad000dc0e740037039f000dc0fdc00370553000dc1c3c0037039b000dc0e5c0037053b000dc267400370799000dc0f3c0037052d000dc184c003707d5000dc23fc0037001b0048c3084012307750048c22140b4d005f80098017e17ea005f81d78017e000a005f85f38017e0006005f83308017e0722005f81ca8017e0732005f83058017e0de2005f83468017e105a005f82f78017e075a005f81168017e0e1e005f81cd8017e072e005f81c98017e0b3e005f81318017e05c2005f85828017e0826005f802f802460122009f804f8029e0b4200a785898029e014a00a780408029e07c600a7816e8029e07ae00a7834281bb2014b00170052c000c014b0bf50052c1c3c014b039b0052c0e5c014b03930052c1094014b02610052c0b84014b0be70052c2c14014b008b0052c0254014b0b2b0052c18cc014b06990052c193c0f15) (ReplayFast.packedGroup 3 0x8b80458027e012a009f80528027e09d2009f82dd8027e13b6009f81bb8027e01b2009f85cb8027e01b6009f81678027e0cf2009f860f8027e0f62009f800a810aa012300130048c2fd4012303af0048c001401230be70048c000c012306610048c0e44012303950048c0e640123068d0048c20b40123039d0048c0e7c012303f70048c1c3c0123039b0048c0e5c012303930048c167c01230091004fc05a41251009180098024604be009185fa80246075e009180028024617ce00918001802460cc2009181c880246072a009181cc802460d1a00918416802460c16009182f780246075a009181ce80246073e009181fb802460e1e009181cd80246072e009181c9802460b3e009181318024605c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x399004fc0e74013f039f004fc0fdc013f0553004fc2f9c013f0b05004fc09f4013f03d1004fc0b74013f0083004fc08bc013f0903004fc2144013f045d004fc2be4013f01cd004fc074c013f085504984022e002e008b80028022e17ce008b80018022e0cc2008b81c88022e072a008b81cc8022e17ea008b82128022e05c2008b85828022e0112) (ReplayFast.packedGroup 0 0x13f025f004fc20b4013f0391004fc0e54013f))))
def a19 : List (Nat × Nat) := [(9,0x1ac018008002080ec03a018), (13,0x141070013c08203e01d807c03a018), (37,0xc6c5f9072033c1600af042010407e03b), (47,0xd6065d0e283e01c00cf057827c102041), (60,0x1ac0cba1c5078838019e0af04f8264102041), (69,0x5042000e406f03500b8054027810407c03b00f8074030004), (72,0x358038018004101f00ec03a018), (79,0x2fd17442800f107203501a00cf062830015e084040810407c03c), (82,0x14102f013c08203e01d807c03a018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x150040c022c010303790040c0204012302db0048c0b7c012302dd0048c0f5c012303b10048c0f4401230c6d0048c1544012307d502bb4022e002a008b81228022e0026008b820b8022e0a76008b85fa8022e0e1e008b81cd8022e072e008b81c98022e0006008b85f38022e1156008b81d78022e075a008b80028022e0b3e008b82128022e04c6008b81308022e05c2008b85828022e0126008b804a8022e0226008b80938022e182e008b82d08022e0382008b863c8022e029e008b82158022e1902008b816d8022e1922008b81d58022e04b6008b86078022e15b2008b83b28022e15be008b829a8022e0762008b85b48022e0476008b804b8022e0136008b843e82a52002b0013000ac2fd4002b03af000ac0014002b0be7000ac000c002b0661000ac0e44002b070f000ac0e6c002b0397000ac0e4c002b059f000ac098c002b02e1000ac2c14002b00150045c15dc0117008b0048c0de4012300810048c1f54012308ff0048c0b6c01230c6d01eb4022e17ea008b81d68022e0026008b82b28022e002a008b82bb8022e018a008b820b8022e0a76008b85f38022e0006008b83308022e0722008b83878022e0736008b81308022e160a008b80498022e01d2008b80938022e192e008b82ed8022e16a2008b82bc8022e047a008b85d58022e06e2008b80678022e0a6a008b81758022e05d2008b82738022e0b6a008b81d58022e0a5203d6800ac004c002b0565000ac105c002b053b000ac2fd4002b070f000ac0e6c002b0397000ac0e4c002b0003000ac2f9c002b08ab000ac0ebc002b03ad000ac0014002b0661000ac0e44002b0395000ac0e64002b0261000ac0b84002b0b05000ac076c002b00150045c1684011700170045c2c4c01170c170045c3034011700810045c0f8c011706310045c08bc011702330045c0b74011703d70045c0ec4011703d10045c14dc01170c8f0045c069c011701a905574005617ea001581d780056000a001580ed8005617ce00158001800560cc2001581c8800560e1e001581cd8005605c20015858280056027e0015800a8022e06f2008b80408022e045e008b816d8022e101e008b81eb8022e02fa037e800ac004c002b0565000ac2fd4002b03af000ac0eb4002b0261000ac2c14002b00e9000ac0054011705790045c02bc0bb50015800a8022e023e008b80748022e0112008b80098022e0aca008b85fa8022e075a008b85f38022e0006008b83308022e0722008b81ca8022e0732008b81308022e160a008b83328022e0bd6008b80288022e0056008b828d8022e0116009181be8024606f6026c8045c2fd4011703af0045c0714011700050045c060c0117025d0045c04fc011701db0045c004c011704170045c14ec011703ad0045c2f9c0117070f0045c0e6c011703970045c0e4c011700030045c167c011706610045c1094011702630045c088401170b050045c215c011703d10045c0b74011704130045c228c0117002f0045c0514011704670045c1a84011708450045c1eac011701fb0045c0ea4011705c50045c034c01170675033f400ae04c6002b8130800ae031e002a800ac03a4002b0013000ac1594002b0417000ac14ec002b0bf5000ac0eb4002b0be7000ac000c002b0661000ac0e44002b0395000ac0e64002b0263000ac0984002b0b05000ac0eac002b00d7000ac1994002b05eb000ac0144002b00150045c0df40117037b0045c064c0117051b013640146160a00518130801460bd6005185f38014609f20051821b8014613d20051828d809b2002b0bf5000ac0eb4002b0013000ac1594002b0417000ac14ec002b03ab000ac035c002b00e9000ac0ebc002b0005000ac2f9c002b0003000ac1984002b0391000ac1c3c002b039b000ac0b84002b0b05000ac0144002b03b1000ac2eac002b00150045c02c40117022f0045c1dc401170b3101eb40146160a00518009801460aca005180748014617ea005181d68014604c2005185f380146000600518330801460722005181ca8014607320051820b801460a76005181d58014601ae00518332801460bd6005181708014619220051809380146075e005180028014603b600518387801460736005181cb801460726005182cf8014604c60051819a801460412005181b4801460d9a005180158014607860051819e8014611620051844d801460a1e005183e88014604aa04308015c098c005702610015c2f9c00570b050015c22a4005701910015c0dc4005700d101364005617ce00158001800560cc2001581c880056072a001581cc8005617ea0015807480056160a001581d6800560026001582b28005601ae0015833280056024e0015808980056082e0015829d80056075e00158130800560172001581d8800561152001580588005605be001585a680056093e0015837080056023606748009c2fd4002703af0009c001400270be70009c000c002706610009c0e44002703950009c0e640027070f0009c0e6c002703970009c0e4c0027059f0009c004c002b025f000ac00540057006f0015c168400570cd90015c335c00f1001580098005604be001585f380056000600158330800560722001581ca800560732001585fa800560bfa00158306800560c1600158346800560bde001581d780056075a0015800280056073a001581cf800560e1e001581cd80056072e001581c9800560b3e001582128005604c60015817080056160a00158048800561086001584808005619ae00158571800560b42001580a480056090a001581208005601160015804f8005600a20015860f800560856001583f88005605b6001582028005617e60015835480056115a00158316800561936001583b68005600d20015833c800560e9600158203800560f220015800a800ae005609528028c29a400a3025f0028c2f9c00a306610028c0e4400a303950028c0e6400a3039d0028c0e7c00a303f70028c154c00a30b050028c246400a308670028c169400a303350028c18fc00a3082f0028c0144014f01e70053c18840855) (ReplayFast.packedGroup 3 0x81804c8020608560081816d8020604be00818387802060736008181cb8020607260081845580206075a00818330802060722008181ca802060732008181318020604c20081817080206160a00818490802060aca0081809c802060266008182bb802060752008181b480206199a0081836680206067e008180e1802060ec2008180f78020606fa008183dd8020609ca0081840d8020610f600818558802060af2008181178020602ca008180c18020607a6008180418020607a2008185ce81682002b0013000ac105c002b053b000ac2fd4002b03af000ac0014002b0be7000ac000c002b0661000ac0e44002b070f000ac0e6c002b0397000ac0e4c002b059f000ac098c002b02e1000ac2c14002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3970045c0e4c0117059f0045c0014011700130045c0054011700810045c0ebc011704170045c14ec01170a690045c0eac011701dd0045c02640117042b0045c22ac011703ad0045c1094011702610045c0b8401170b050045c024c011700950045c305c01170c8102d04020617ce008181d780206082e0081829d8020614d2008181d58020603ba) (ReplayFast.packedGroup 0 0x45c2fd4011700030045c2f9c0117070f0045c0e6c0117))))
def a20 : List (Nat × Nat) := [(9,0xd600c002080ec03a018), (10,0x30010004101f00ec03a018), (21,0xe285801c00d504001840bc04f024010403a010), (40,0x1ac438a16004282000c2054027810403a010), (64,0x1ac438a0e006002bc13208102080f803a010), (69,0x50418004101f00ec03a018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d0037c002400df06610037c0e4400df03950037c0e6400df05fd0037c185400df060b0037c1a3400df05ef0037c0cb400df00050037c0e7400df039f0037c0fdc00df05530037c109400df02630037c098400df02e10037c088400df0b050037c283400df0cad0037c053400df06ff0037c01d400df00810037c099400df042b0037c234c00df02430037c0b6c00df00850037c005400df09a50037c267c00df02730037c1aa400df05a30037c09e400df099d0037c1f9400df05e10037c04a400df07750037c2884140d006d85f3801b60cc2006d81c8801b60e1e006d81cd801b6072e006d81c9801b6084a006d8037801b600da007186298168200130be70004c000c001306610004c0e44001303950004c0e6400130bf50004c17f4001306150004c182c0013068d0004c17bc001300130004c00140013039d0004c0e7c001305690004c0e3c0013070f0004c0e6c001303970004c0e4c0013059f0004c0b84001300090038c0f2c00e300710044c0204011305a10044c0294011302430044c036401130b970044c0374011300db0044c18b4011308610044c0494011301790044c081c011308490044c1964011306a90044c0ec4011309e10044c307c011302df0044c28cc08550081845d801d200e30be70038c000c00e306610038c0e4400e303950038c0e6400e3039d0038c002400e303cb0038c049c00e30bf50038c17f400e306150038c182c00e3068d0038c17bc00e300130038c001400e3039f0038c1c3c00e3039b0038c0e5c00e303930038c167c00e304250038c088400e3001b0038c259c00e305a10038c32b400e306ff0038c01d400e3042b0038c234c00e302430038c0b6c00e300150038c01c4010309a50040c1aa4010305a30040c308404f100718110801c617ea00718387801c6084a007185f3801c6000600718330801c6000a00718009801c60722007181ca801c6073200718346801c60c16007181cd801c6072e007181c9801c6073a00718004801c607960071800d801c612ce007182d0801c60b3e00718656801c608560071816d801c6002a007182f7801c60dfe00718469801c600ea007180bb801c6024e00718074801c60bfa0071830a801c6065a00718582801c6196e0071812d801c600e2008181d580206140e007f812b8054200e3039d0038c0e7c00e303f70038c154c00e3053b0038c267400e30c4901e7400560dfe001580bb800560722001581cd80056072e001585828005602ce00158423800561766001583578005606fe001583cf80056044a0015810e81f8a001300950004c0234001300890004c2fd400130be70004c000c001306610004c0e44001303950004c0e640013060b0004c1a340013070f0004c0e6c001303970004c0e4c0013059f0004c004c0013032d0004c00140013022d0004c1094001302630004c0984001302e10004c2c14001302650004c20b4001306f10004c28340013090d0004c287c001309b50004c157c001300170004c1b14001302d30004c0b3c001302d70004c086c001300630004c08a400130009000ac23c4002b0995000ac25b4002b040b000ac1194002b0187000ac0894002b07e3000ac128c002b021d000ac085408d50009804480026160a000983628002605ae00098047800260e1e000981cd80026072e000981c98002604c200098170800260442000985f380026104a0009800480056015205ba8009c001400270be70009c000c002706610009c0e4400270bf50009c1c3c0027039b0009c0e5c002703930009c167c002702630009c0b8400270b050009c0ebc00270013000ac105c002b053b000ac005400e302350038c01bc00e3006d0038c01c400ff05a1003fc0f5c00ff03ab003fc0cac00ff0141003fc077400ff0099003fc020400ff0083003fc15dc00ff008b003fc01fc0127022f0049c315c11fd008b81c88022e07ae008b816f8022e101e008b81d88022e03ca016e8041c0ebc0107070f0041c0e6c010703970041c098c01070be70041c2c1401070c6f0041c31ac010703d10041c240c010702dd003f4020600260081820b802060a760081800a8020600e2008181d58020617ea008181d7802060e1e008181cd80206072e008181c9802060006008185f38020600de008182d080206038a0081811a80206000a0081809f802060b3e00818330802060722008180368020607ae008180a08020608ce0081810f8020603ba0081804c8020618f2008182b280206075a008181308020605c20081858280206011200818074802060e8e008182bc802060102008382bb8020e018a0083864b8020e16a2008385d58020e047a05288040c0b84010300130040c105c0103053b0040c0054010300710040c0eac01030bf50040c0ebc0103070f0040c0e6c010303970040c0e4c010300030040c2f9c0103006f0040c1684010301c50040c08d4010300050040c04fc0103059f0040c1984010303910040c01b4010303d70040c0504010304670040c087c01030c790040c159401030b050040c0224010307470040c0eb4010301dd0040c0264010300e90040c15e4010302610040c17ac0103002b0040c0f0c010300510040c0e2c0103011f0040c22ac010302630040c31bc01030c6b0040c3304010303d30040c240c010303a90040c13bc010305c50040c0edc0103014b02874005600260015820b800560a76001585fa800560e1e001581cd80056072e001581c9800560006001585f3800561156001582b880056075e001581d680056000a00158330800560722001581ca800560732001582cf80056084a001581318005605c20015858280056002a0081812f8020614d2008181d58020603ba0081804c8020608560081816d802060102008381228020e037e008380458020e080a008380418024e0aee009381178024e1606009382708024e08ba0093820e8024e013e009381098024e1192009381e38024e0122009382d08024e025e009385878024e1206009380348024e039a009383a580eea012301dd0048c04fc1665) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x39b0049c0e5c012703930049c167c0127006d0049c0024012700710049c09940127040d0049c10b40127006f0049c1684012700170049c0e44012703950049c0e64012705fd0049c182c0127068d0049c17bc0127032d0049c0e740127039f0049c15a40127038f0049c109401270b050049c059c012708470049c27e4012702190049c29dc012700690049c038c012701110049c0474012701230049c0224012700850049c023c012702050049c30ac012709ab0049c307c012709ad0049c2f740127034b0049c20a40127023f0049c024c012b0cbb01d44024e1626009382fe8024e073a009381cf8024e07ee0093829d8024e0cb2009381e78024e0c02009385bb8024e0702009380658157a011f0b130047c005c011f06150047c182c011f068d0047c17bc011f039d0047c098c011f008d0047c14ec011f03ab0047c2174011f07270047c01fc011f03a90047c0ec4011f0401002a402361626008d82fe80236073a008d81cf8023607ee008d813080236079e008d83008023616ee008d81c080236153e008d82af80236019e008d80658140a0113080f0044c1064011302290231401c60722007181ca801c6073200718305801c60d1a007181ce801c60e1e007181cd801c6072e00718582801c6121a007181e5801c6010a00718416801c60de20071816d801c605ba007181eb801c60e6a03d08037c2fd400df00030037c2f9c00df070f0037c0e6c00df03970037c0e4c00df059f0037c004c00df) (ReplayFast.packedGroup 1 0x12700130049c2fd4012702610049c098c012702e10049c2f9c012700030049c1984012700050049c1c3c0127))))
def a21 : List (Nat × Nat) := [(4,0x358050410004101f00ec03a018), (9,0xc002080ec03a018), (10,0x32f17441e20e406082e816c0af050027c138084040010407c038), (54,0x71418209902080fc076010), (55,0x1ac013e08002080ec03a018), (56,0x1ac0ba21c50a0030415e080027010407c03c), (63,0xd6065d0e285f82c00e004001fc0f204f01f00ec04001d), (64,0x3841a80c1057827c132084), (65,0x174438a140078830016e0af04f820008203c), (68,0x6362e884e81dc0be05d02c015e04101f00ec07201a), (69,0x1dacc6c5d107f82f81700af04b0104072036), (70,0x1c08d6065d0e285801fc0e0040013c07c02000f807403400e), (71,0x1ac0cba1c50bf05801fc0f107003381820af040013c07c03b010007c03a00e), (72,0x4001fe0e406f035019e0ba05b02c015e09f), (73,0x6b0078838016e08002080ec03a018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x95841c802560246009581fa825ba012700130049c2fd4012702610049c098c012702e10049c2f9c012700030049c1984012700050049c1c3c0127039b0049c0e5c012703930049c167c0127006d0049c0024012700710049c09940127006f0049c1684012703910049c0e54012703990049c17f40127039d0049c0e7c01270b050049c29dc012701230047402360bfa008d81ce80236073e008d81fb8023604c2008d81e7802360c02008d85bb802360f5e008d854f802360abe008d806780236019605028044c0b8401130bf50044c2f9c011300030044c1984011300050044c004c0113070f0044c0e6c011303970044c0e4c0113059f0044c01b4011300090044c01c40113006f0044c1684011300170044c0e44011303950044c0e64011305fd0044c18340113060b0044c0e740113039f0044c2c140113053b0044c2594011303ed0044c29dc011300e300464008617ea00218387800860736002181cb800860726002180018008617ce00218037800860b4200218330800860722002181ca8008607320021817080086000a00218009800860b3e0021803680086001200218038800861626002181308008604c60021813280086002e002182fe800860c1600218346800860bde0021819680086073a002181cf8008607ee002182a980086160a00218206800860126002180108022604ba0089842480226006e0089804280226045e008984d280226167a00898139802260d52008984ce802260fca0089810c8022614ee008981c08022601c6008985c0802260eea0089850382782006f0013001bc2fd4006f0261001bc098c006f0265001bc0014006f040d001bc005c006f0003001bc2f9c006f070f001bc0e6c006f0397001bc0e4c006f059f001bc01b4006f0661001bc0e44006f0395001bc0e64006f039d001bc0e7c006f0425001bc0b74006f03d1001bc058c006f0a15001bc0224006f0219001bc01a414ed002180498008617ea00218387800860736002181cb800860726002180018008617ce00218037800860b4200218330800860722002181ca8008607320021817080086000a00218009800860b3e00218036800860012002180388008616260021800b800860bfa0021830a800860c1a0021830580086073a002181cf80086160a00218010800de134a003785f9800de0d52003782d1800de04f2003781f6800de011a003780948308200430bf50010c024c004300130010c0984004302630010c0b8400430be70010c000c004306610010c00140043070f0010c0e6c004303970010c0e4c0043059f0010c01b4004300090010c01c4004302650010c0e44004303950010c0e640043099f0010c01bc004305a10010c005c004305fd0010c0e740043039f0010c109400430b050010c0214004302d30010c0b74004303d10010c265400430a150010c086400430a770010c0084006f0069001bc038c006f00ff001bc1b14006f0491001bc1064006f008d001bc157c006f0037004ac16040d51) (ReplayFast.packedGroup 4 0x90007c0084001f042b0007c0b6c001f00850007c08bc001f04250007c1fc4001f02610007c098c001f06610007c0014001f00710007c0994001f006f0007c1684001f00170007c0e44001f03950007c0e64001f05fd0007c182c001f068d0007c17bc001f032d0007c0e74001f039f0007c211c001f000f0031c05e400c700110031c01a400c709890031c086400c708570031c21941205001180bc80046040a0011842380046084a0011827f8004600c60011812c800460452001184d88004617ba001182318004606be06c28007c2f9c001f00030007c0084001f042b0007c0b6c001f02e10007c2fd4001f06610007c0014001f00130007c1c3c001f039b0007c0e5c001f03930007c167c001f006d0007c0024001f00710007c01bc001f05a10007c005c001f03910007c0e54001f03990007c17f4001f060d0007c0e74001f039f0007c1094001f0b050007c0224001f03ab0007c024c001f00e30007c039c001f096b0007c2624001f05b30007c2684001f000f0008c00440f61009380448024e0756009385f38024e0006009380108024e08560093816d8024e17ea009383878024e0736009381cb8024e0726009380378024e0b42009383308024e0722009381ca8024e0732009381708024e000a009380098024e0b3e009380368024e0012009380388024e16260093830a8024e0c1a009383468024e160a009380468024e0b2a009383278024e012600958456802560f16009581728025612d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf83878003e0736000f81cb8003e0726000f82cf8003e00da000f80048003e00e2000f80378003e0b42000f800b8003e0722000f81ca8003e0732000f82fe8003e0c2a000f83068003e0c16000f83468003e0bde000f81968003e073a000f81cf8003e07ee000f82a98003e160a000f85898003e0042000f82158003e05b6000f80428003e134a000f80078018e04e6006385f98018e0d52006382d18018e133a006383f28018e07da0063853b8018e0702006380718018e0246006385c08018e011a006383ba8018e1842006380bc8018e10920063850382782001f02e10007c2fd4001f00030007c2f9c001f070f0007c0e6c001f03970007c0e4c001f059f0007c004c001f006d0007c2c14001f) (ReplayFast.packedGroup 2 0x2180208008604ee002184ca800860a76002183cc800860c2600218548800860bc2002180958311a002f0be7000bc2c14002f0167000bc0844002f0907000bc268c002f03d1000bc240c002f02dd00424003e05c2000f85fa8003e17ce000f80018003e0cc2000f80028003e0026))))
def a22 : List (Nat × Nat) := [(7,0x1ac01c008002080ec03a018), (8,0x38a13a07f83c41c80d406703041700b605802bc07c03c01d80dc06401a), (11,0x17e8ba214007883901c20d4062830415e084040010407c03c), (16,0xd606af32e97e8ba21c507c03c01c20ce060828012008003f81e00dc06402f015009e04101f00f0076030014009003a010), (27,0x3b81c00b702a013c08203b01c807c03a018), (70,0x3811ac0cba1c50b003f81c0080027808003e01d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1650 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1650 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1650 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1650 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1650 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1650 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1650 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1650 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1650 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1650 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1650 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1650 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1650 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1650 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1650 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1650 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1650 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1650 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1650 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1650 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1650 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1650 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1650 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1650 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1650 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1650 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1650 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1650 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1650 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1650 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1650 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1650 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1650 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1650 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1650 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1650 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1650 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1650 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1650 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1650 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1650 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1650 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1650 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1650 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1650 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1650 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1650 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1650 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1650 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1650 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1650 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1650 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1650 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1650 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1650 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1650 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1650 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1650 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1650 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1650 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1650 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1650 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1650 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1650 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1650 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1650 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1650 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1650 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1650 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1650 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1650 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1650 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1650 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1650 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1650 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1650 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1650 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1650 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1650 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1650 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1650 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1650 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1650 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1650 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1650 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1650 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1650 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1650 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1650 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1650 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1650 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1650 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1650 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1650 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1650 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1650 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1650 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1650 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1650 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1650 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1650 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1650 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1650 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1650 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1650 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1650 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1650 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1650 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1650 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1650 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1650 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1650 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1650 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1650 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1650 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1650 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1650 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1650 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1650 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1650 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1650 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1650 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1650 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1650 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1650 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1650 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1650 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1650 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1650 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1650 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1650 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1650 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1650 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1650 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1650 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1650 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1650 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1650 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1650 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1650 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1650 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1650 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1650 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1650 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1650 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1650 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1650 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1650 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1650 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1650 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1650 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1650 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1650 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1650 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1650 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1650 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1650 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1650 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1650 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1650 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1650 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1650 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1650 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1650 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1650 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1650 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1650 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1650 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1650 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1650 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1650 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1650 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1650 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1650 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 14, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1650 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11150) : outRef i%2≠0 → outRef i/2<1650 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11150 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11150 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11150 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11150 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11150 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11150 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11150 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11150 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11150 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11150 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11150 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11150 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11150 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11150 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11150 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11150 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11150 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11150 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11150 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11150 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11150 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11150 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11150 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11150 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11150 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 50, newAt (1600+i.val)<11150 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1650) : newAt i<11150 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
