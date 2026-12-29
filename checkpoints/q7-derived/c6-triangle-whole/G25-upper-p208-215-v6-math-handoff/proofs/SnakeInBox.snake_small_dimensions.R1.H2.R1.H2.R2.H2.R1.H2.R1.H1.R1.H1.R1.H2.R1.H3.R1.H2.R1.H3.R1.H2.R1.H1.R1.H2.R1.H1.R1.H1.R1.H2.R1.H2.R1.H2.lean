import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x9b766cc9bde6eb9b2d1bc0d6d1c40d683599bda6ca416c1f941a01f841746ca1ca868b1df069f1bda6e99b6a6c9281a6c830a0c2030a43490d20c240d1c34630883459b1ca0e27f4a0f07a4a0227f81e5102053b14cc418102c406101430c0c2c30a0b142c00b182c20b041b806dc1b6 else (if page < 2 then 0x35d170835cd7032f04bc02f316af2f2c89622667219bc26e19b44526597d75f5d5c424108d63758d83620d816c29b3c2da58c020459782029cd017605d563f3990e6f4c3ce6139d9317398d47039b530b9c7a6fa9b395764690c089c766f92844a10285082120b8851445e7129c1e6ec else 0x7fa1ff67025c077fa5c0678d5dbe6f8a75a9d6674c9d067339cb67269c727109c0a6f59b9a6d69d4e7329c9671b9c3e7019bd26e59b5558660a1585564d59860a98f19c9270e9c026e49b5181752914b760218db4cb932b49e92785c3d18046356b99d2272f9c8a6fe9bc66e29b48d66)) else (if page < 4 then 0x97520e89922610787ddc99665d4a75265e09775cbc964e58970b25b096aa5a959296495951653594a2078842203885e3ec881620e8f8154954e611e50ed451511230e8c8a39b8ea9d438de5d41709a2d870922d07089c2180ea06c85220227fc2118844211974aa115844a1118261ff5 else (if page < 5 then 0x637189e60d582b60718095fb57115b456bd599962054213e34d511d546550793e18ea235dcc3b2f58a2010983640b7820605e667f9a026b19ace665941e664922e48d92666509a7243e8efa3cf8f2e6099a8e3538d8a5da8d7e28189fa22b88aa61887261b786da1c599825fd83ae0dc else 0x7ed1d0373f9c276f8dbde6e2db5e6cf5b306f91b2265391d163b166541cd6635910c37287580226581083585272355d557356d26c2ee91762e994682ec916e266c990265501b4fd13f34fc9012052498823e88f00d2c30e07a81bc047e586589d9a4665997965d595764ed8fa63c98e7))) else (if page < 9 then (if page < 7 then 0x9dde7759dca7719db67689d9e7669d8e7629d8275f9d7a75d9d703fc00c99a765d9c5478365e875dc4ad2fea5c53c826b58e0e5e78e065e59a922e2849e5e4998600496d20027f0a5a1967e64a98e5b1886a23b486324d2865e3ae830a34782ae46082de3407f15fbc7efdfbe912a2a3 else (if page < 8 then 0x75d818f51c547e3bbd5c639ea78a5df575673b264625ec97525c17af5eb965757555d44fa9504540d3c93f6d00f403983d51712eb48bd10b3d218fd63f0933261d953652d8885f3437d14b98b560857e05f7d6f763ac0595a8197166859919e3e7889e1e7869e127819e0277f9dfa77b else 0x874e1d08f4a1d589ae6240979e45759600d71a62c573ba36b84b9e6160b2670804e0120a5180d84d5e0a98943eb7239c4c899642f90b5e42794a53f9505de36f4dc6766a59d1678e6676e8827d5dcd2849e4cffa533861057755ae9669cc12ff118f8d5d8a59e31b20335caf7785802c)) else (if page < 11 then (if page < 10 then 0x51594e50dc0c1c27d81b346b104d0c001ac843659c8f0643107493f58b1a4e9562a08870560be916a45c6f29ad7933a4cc9325bbd69a66334f1a0ed0745de553d983a57484ed3c7828b53c94ff085021757f9601122048612484ae139850008bc2130dc825a24c43a19419de77581d5f else 0x854c1942c72791094c8538cc531b01ce1660230393628e4265e0007680dc43e0e01daa3f3832e24a679419d8839863c8125f220e45da44cc5d9608c08704cd2f3de4808357d14a796a15be1231443582251792ed5f3981d0d7c66f5f1d7d0572c9a00ea14de703e37040b0267254428e) else (if page < 12 then 0x1a9872e0cc08300c9c22e565495e19dc93c6dcdc1374e9b3435bd498292a0a42bb4cbe3f483f901a09e1093449d08402a251fcb7608f0fe81add7dd19a04be258c20a1240bb7687c6c05d9957d629170c0aba78d3f3c92a0a5906f06911ce42918860aad76802f471a0aa968357446c3 else 0x35ec7fa2525949114961608c979b1998e8312b0001359cbc856d847c94f14ef40c6319273423163188a808a017d6e9e6426e994f31a591310efd7f0631cbd00a6db269904e844fbd62b025107b38cd5f66e3d8a90dd84511a904291aa043125fc233082c3b91d5885d493c79f20bc536)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x55b1533898e42819aa42701459f66029a1991d48ee686d9ae05f9c5b577e540537d072088c4ef085822c13e1b1e88258cd409184d5220f7a77e17aa5fe07a919d148f5aea493201880901e1d6250fc4910bc17f104013290c4c8cd96e4c8c4ca8f282d886532be0e1733608ce3e68d79 else (if page < 15 then 0x1138d08533ceff1b5c475556e0b50c553190dd65380f8423d09059f02d762622e9d43494c8c051b8080c4c39aba55e083240bdd235c186ab39c21bb9261bcd1a5d4ab65b95584fc08cf86fc07c01888d803084ab13f88031cbd3de22413dc4695adc676915871a822a2040f6e3df5c02 else 0x85a5e00681e69d9125b138fc62647e6db0b984a312987d93d984e644994e22898ba6873ff0f7b0bed5bb1b19d5011a158d6af40fe21259d90908a1a5fdc36c0d4cbb53df09a80821aff15a9fe6911196a9e2c1fc019c8d612d436e03985131af494d51d104a5c153143c90b423038437)) else (if page < 17 then 0x91dc2195dfcb7850c42340df0e7e23f56432c6c94b2dc201555a466010e552f22940074d09cc304c614575c58c45da94810bd4e3430ea26c8e284578b2a3719de57cc9de04a26db49e201ed8c014159f16dc00913db1acb89348c16a3db0f8c3d9b394b9b026b658a297f1d7e593a0ea else (if page < 18 then 0x4ca00560bd00d73a35afa91ad9463011b03136a52f3bd1ac054c1aca6c0621c1290e8a012c34a14049c48f9daf6821da2455a808551ae2537000ffe01402358e5017b741d13019e426897402df974e5cf8729e6b82b22888bf1ad43b140753351ffe6a7829f0a08ff88e196156e95642 else 0x935009a1a094331c495f2552873610b9a9b115071d81ec0ab1c7cd606a596786b9404c5a0155d232a4880900687878012d0110e2a69d1e4e8831a982bd48bb36547241c944bd348a0718cbe1f42199e441c2d85f8208366714999c65a0b8603be1bc6661afd6a753fa38c61d2057d4ae))) else (if page < 22 then (if page < 20 then 0x1c14b66412635570661fc884a1ec6d8dc17981243004dc3333daa35c837df8c81d215f9414bbb5764b08921e49a53547a88c92332231dab05588cd98fb54046acdaa25555ae242588c90bb564f1e6e0ba211a16385a9aaa4f148c00ac60296b8c2b08d094631dc24db228cb1e81e24d3 else (if page < 21 then 0x87b9ae489b565165a599a578c3366f01b210115a7e117986b1b782461434c0c1bf467e5e656f56baa09f9225a7a8835797586c1ef39b06e194b08337e2d4850cb23e91b6639e884e08383520661995c8181e9b6480a246d83855321b6a16791bdb9b19f0e6e1c0a5c98afa0e2216db6a else 0x1c5de1c1fecc3505515e085f5d8d11744ce9249aa71ef424e1b12055110a142809c4a1209999902f9e598cb5bce6d1dab16c51a3479a046c94508bf6c440e36c400dc66c806469cc07f3528065512c44c03f15ba040544a67b54806c2220444cd45a44c8e651a2871351b45065789baa)) else (if page < 24 then (if page < 23 then 0x4b38db632350bf2a840ad90d00b44b9d2e54d3932413f53527998dbb4d4de6c796e0e33dfc74b8038db77918db93869a321eda21835711ed6698b336265a2b6b440b51e3447911c8af2030d46a6be1b1666887eb1fc1adf45c009721b16004f647ce3c96030021072111d047111587f6 else 0x3658c9f54314114ac4ddf61c598361d995f61b0a8648b1227441d10565159414b70e072bb8ae85a6d68c5bc0c80333cccd3328cac329492624952b837a152650b12e3384152350a52df549542b4b84e0e65acc6f440c5a0186460b16f462c189864c17b064d161c64759f05fd2a54da6) else (if page < 25 then 0x13487c41d7d16f828dac31f984781190f6129347e56bcc820955486d19392019538992193d9905a7d7d744292e94ba8cd33854af32bc154d4ba110961fd98f983e557955a5585d5554e553ca233edcd8336a10d03258aab4a6cdcc4800ab643d940f4a9cdd55464fc7619ca463140a67 else 0x9e687d61fe089311bc7755564f601df488f01787236bf852911eda8a68cc44322f1a266a3561e3d7da8b1bcc6ea68d9a351f4d4691f51ab26995ab4699da951fe4f7965d00981f41aa169dc47628f47f369e07f211e8133)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6cf67b312c46db9ecc8009ecce3f1ab843d6b08f586cbc73f1fe888f114d9d222f878f9ecc7a17a1478c0384f57094c0b513b199b3b500b823b84e21a680001fc5db53cac7921cf45d8263066101c0b742db04df672474023a0fb3827403c1eda23a6ea80d023ac8ef23b48ec6680486 else (if page < 2 then 0x9ece7b39ece7b39ece7b39ecc4699ece7b39ece7b31cf83ba9ece7b350827b39ece7b39ece7b332527b39ecc081263a7b39ece7b310f99ba9ecc25e88cc8af9ece7b39ece7b39ece7b39ecc6923ac08bd13167b31fe0e0479fc8e90f8a7b31184be41a727b352a88f51b700b9695c8bf else 0x9ece7b352bc0ba9ecc9969ece7b356a27b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ecd4079ece7b320a67b39ece7b39ece7b39ecd4099ece7b39ece7b32f8c38f9ece7b39ece2449ece7b39ece7b314767b39ecc24a9ecc861469478e9ece7b39ece7b39ece7b39ecc434)) else (if page < 4 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ecdadb09527b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b35b387919ece7b39ecd4659ece7b39ece7b39ece7b306267b308be0cd21246e39ecc4a49ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else (if page < 5 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b31e427b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b366a67b39ece7b39ecc7839ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ecc6b79ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3))) else (if page < 9 then (if page < 7 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ecceaf9ece7b39ece7b39ece7b39ece7b31ed67b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b31ec27b39ece7b3 else (if page < 8 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b366ee7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b36a8a7b39ece7b39ece7b39ecc70e9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece10f9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b30e4a7b39ece7b3)) else (if page < 11 then (if page < 10 then 0x9ece7b30aba7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ecdaa19ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39eccda19ece7b39ece7b39ecc4689ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3) else (if page < 12 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else (if page < 15 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3)) else (if page < 17 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else (if page < 18 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b31c3e7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3))) else (if page < 22 then (if page < 20 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else (if page < 21 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3)) else (if page < 24 then (if page < 23 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3) else (if page < 25 then 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3 else 0x9ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b39ece7b3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x25e1199784465a11f9684765a111c405e02d015eb01780ac017ac07602f015f602f015802f580b405600b94847e52111c405e029013e7017809c00f9c06e02f013ee02f013801f380bc052027c202100c80470808403a0118403a019008e1010807c0230807c0320118403e01d008c7c23b1f08cc7c223f807c0360178e8447f01d807c0370807c03a01bb603b00f806ed807c03600bec03e01b005db01d80740376c03a01b005f601d00d802ed807c03a01bf807403600b8c8447f01b807c02f0807c032017ae03700f805eb807c02e007ae03700c805f700f806402ff00c805c00f8808402200d9e02f008803e7807c02200f9a02d00e8036680b402200d9a01d0088036d00e804401b3402200d005da011006802fa011006802f101480440130806402200992029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xa420a2c0a160a0009ea09d409a70979094b091e08f008da08c408970869083b080e07e007b207840757072906fc06cf06b906a3068d0660064a061d05f005c2059405670539050b04de04b00484046e0441041403e603b8038a035d0331030402d602a8027a024c021e01f101c30196016a013d011000e200b400870059002c0000) else (if page < 2 then (0x1f40c205d00efd030817409bf40ba05b00ee102e816c09be40b204900ce102c8124033e40b205700cf902c815c093840b205700cd102781240234409e04d008d3c25f4f08ed3c2334f088d380dc05e028013c09404600767817c09e047cf037814409f9e05f028813f6813408a00dba04d0228036e814409a045da04d0258116d813c09600b9e04d025802ed813c09a04ba48446c812408a009d20510248116b813c08e007ce057027811e7812408e007a284ff140ca045002e2815408a005c5032815408bfc07e02f00fff01f80dc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff01d80bc03ffc07e03b01bfe03b01b807ff01d80dc05f3b097cec23f3b088ff03d80fc0773a05d01e807c03c01d80c80553a05d01e807c03c01d80c803537097cdc23ff80dc04e017dc06602700bfe037019805f101680a4023880bc052011c405e02d008e202f01680a65e12d9784a65e11d,0xacd0a9f0a710a430a1509e709b9098b095d092f090108d308bd08a70891087b081707e807b9078a075c072e070006d206a4067606480632060405d605a8057a054c0536050704d804a9047b044d041f03f203c403960369033b030e02e102cb02b5029f0271020d01a90193017d0150012300f600c9009c006f0042002c00160000) else (0x14209f04c825f5c16e09f04bdb827c12e087b704c825c10f6e09f04c825e7c132097043e782bc13e08fcd056827411b920a9044821efe17dbf85e6fe14fbf8526fe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fe111be8586fa13bbe84befa12dbe84a6fa11fbe8476fa119be8447f81ec0b603bfe07b035816fe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc84bef2129bc847ef2119bc8447c81dc0d2059fe07702b80dff81e40ee037fe07903b815ff81e40ee067fe06f02780bf7819c09e02ffa06d02680b7681ac09a02dfa06d0358137c81a4092029f206903380a7c81a40ce049b0853ec213bb084bec211fb08476c2119b08447e817409a01d,0x859082a07fb07cc079d076e073f071006e106b2069c06860670065a0644062e0618060205ec05d605c005aa0594057e05680552053c0526051004fa04e404ce04a004720444041603e803ba038c03760360034a0334031e02f002c2029402660238020a01dc01ae01800152012400f600c800b2009c00860070005a0044002e0000))) else (if page < 4 then (0x3e41c20d9064f083641ae099f907083641afe20e1068833fb81bc0d0067832818c08eed066831411bda0dd0668317ac19e0cb045ed833c19608beb06d833c197d60cf066832fa41920c5044f483641920c5d9064831c18bce0cf063821f9c1ae0cf063f3833c1920c7d7067832418faa0c504281173418a085022ea833418a045d5064831408b9a0c90628117fc17e0af04fff82fc16e09fbf05b82bc13ffe0bf05d827ffc17e0bb057df82ec15e09fbf05d82dc13f7e0bb05b82bfe817c0bc05d82c815403afa05e02ec1640aa04d00ebec1760ab04ddf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806de20b105682a7c41620af054f882c415e0aded05e82c415bd60bb055822fac1760af055dd82bc15608be705b829c10fce0b7057829edc15e0a7043f382dc1520a7b7054829c10f5e0a9053821f8414209d04cf0828413e099e1050827c13b4209f04e8266fc13e09b04bdf82ec13e09ba104f8274137b60bb04f826eec13e09b045ed82ec13a09bdb04f82741377609f04e826f841b20a104cdf82dc13e097,0xcaa0c7b0c4c0c1d0bee0b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106d2067c062605f705a1054b04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x73819f840c3ba05ddb02dec81675c0afaa055cd026e5812f240938e047bf01fdc80e6c40635e02fab015d480a69c04f420219f00fce80766c037320199700bc680362c0171200987003c28016020fd0788386020ff0788386020ff07c83c6020ff07e83c7fc1f60eb06dfe83ec1d60bbfd07d83ac1b7ee0e706b82dffc1ee0d705bff83e41ee0b7ff07c83dc1affe0f907b839fc41da0e9058f883b419a0adfd07883b415be20ed07582b7c41da0eb066fe83c41da0ebf10748324153f20f107482a7e41e20e9064f883a41ce0a98083841ba0a1e106e8364143fe0df067827f841be0cf04fff83841be0cffd070837413bc20dd0668277741b60cd04ef083741b609dfd07083741b7c20dd06d8337e41c20d904cf08364192099,0x8d308be08a90894087f086a08550840082b0816080107ec07d707c207ad07980783076e07590744072f071a070506f006db06c606b1069c068706720642061205e205b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x9d04c82572c11a08b9b046822f1c14e087c7044821e5c112087c505282171412a085c50468217141120858b043c38217e81e40ebb40d602bde06d035f7033811f4819c04fa40ce047d2065022dd02d806ec815c02fdc0b2057aa04500ad100c8054026012008a004fa03d00efd01e80b7d0168077e80f4077e80ec03be80ec05be4072019f2039014f202900cf901c80df901b8067901b80a7a8056500afa015cc04be80cf9019f6037019da029012e402a005e806402bb009dc0275806c017b006802e700b801e7004801e2802400bc5062714089fe07ffd03efd81efe40f3ee077f1038f681b7ac0d7d2069,0x7640742072006fe06dc06ba0698067606540632061005fb05e605c505a4058305620541052004ff04de04bd049c047b0424040303e203c203a1038103610340031f02ff02de02be029e028a027702640251023e022b020b01eb01cc01ad019b01890169014a012a010a00e900d300bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x275130e4b116e2d10ce2c10c7f21e5ef0351dd869fba0d374c192e94323c985ff920bf72217ddf82d5be85a769023001955010c08400300127584001013ac1f407ab804f82741320960447702ec1600af053023a000fc07083781b40d806a0340199b80b904e82681190006102f01600a003e010007c03400e9d01e807c03c01d80a8035c50668326c008003081780b80500107e83e41ebf60eb055fd83ac197da0eb055f683ac197f60ed075fb839c14fb60cb04dfd836c197f60dd06dfb835c12fee0d7063ec835c12faa0c504afa835418bb20d5062ed835f6c1abc80d4066032018a084fd05e8277f417a0adbd0568277f417a0bbbd05d8276f41760adf905c8267e41720a9b90548267e41720b7b905b8266e416e0a9f504ad28256e412b66095bb05b82ceb41520a5,0x95a0942092a091208fa08e308cc08b5089e0887087008590842082b081407fd07d9079a07750750070706be064d06110594053d051a04c304a1047f045d043b041903f703d503b30391036f034d032b030902e702c502a3028e02790230020e01ec01ca01a8018601640142012000fe00dc00ba00980083006e0059004400220000) else (if page < 8 then (0x3701780a004e826811955010a00a0037f03e81e409e04d01d80dff81f40f4079027813407c03c01bd8010006102f01700920450105f010007d03a01b00b803cbf02000fe07d037017807601fdd86afeac70307201fc0de064027c981e6834019e05e028013fa81b40cc065822bf81f00f7073035afa07401e00e006402400a4b40e803c01c00c80480148881d007803801900900290c87ea0d00284301f983400a1fa0f2c18c046f307460bc01e7943a105e00f3a01ba82e016403801974437905c00e3a01bb82e0071ba0d2c160030d4064a0a60520098049a80c9c148024d3864a0a401249622c83780bd8d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051920bec14002098449907701ba60125c1dc06ebf85a609604a00580297e0b4c1280149d44c107b01da7513041e8074e046ed07001836d1abc1ac0d402b0152d4047023001c00cb4811c00ee587030720193811b641b405adb46b106a01536c1abc1a8054d606870660133ab1cb41d406aaa808a0420028009a20cba0c802476b07c01e3b583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dc6c5fbc685f9bf45d3bf05d1b4c57f,0xd720d290cf70ca20c330bcf0b780b140afc0aa30a4a0a0e09d2097b092408cd089b08690838080707d6078b075a072906f806ad067c064b061905e705b505830551052004ee04bc04710440040e03dc03aa035e032002fc02ca029802660234020201d00191015f013a011500f000d800c000a80090007800600048003000180000) else (0xfe06002fc16c0ae04f6002fc1740b6057027bf81800bf05d02d815dfc0c005f82e816c09e8003841bc0dc0680282000e106f03701b00d08c016004001900b0023801800a104e0260121b80bc050027412808cf806002e416c0a804c7402e01520a60520223d81dc0e8073831814d940aa04d023811808bfa07703b01d60ca0557e030017a0ba0560273001620ae05602a01217c04001f40f406c02e4001fe0fa07b03b81bdf00d906b0350190098e006c83581a80c804c4a00d003001480980117804001e40ec06802c7e03741b40d40660273b81600af055029811d0007883b81d80e80684b00d803001680a8019d00d8068032418c088d805c026412c0940447083781b80d80680282000f107703b01a00b08003c41dc0e806802c30014209e04e0260121c00c005082781380908003fc1ec0ee06f02fa000ff07d03b81bc0bede050027c13409604763029812c08e044021ee01600a9053029011150098048022410c084ac04e024011a08a0426602b01380900468212000fd07d03b01b9c506482163007502c0080032008d620d5030817c09fd58e0607d036819805bd00e070007d03a01ac07603001680938a0b701bdb024006c0108003f81f40dc06c02f016c09a03ee282ec0770007f83841aa0d006783178a0dc06482f015809d04d024011a08a9d02e80f403e01d80a8035d58e060e403c81a80d20298003c41dc0ec06802a7a01bb40d4066032702358f883901a80d1067831410969813801cb4c09800c7702f81600af055023aaa002800c004,0x1194114b110210b9107010260fdc0f920f490f000eb70e6e0e250ddc0d930d4a0d010cb70c6d0c240bdb0b910b470afe0ab50a6b0a2109d8098f094608fc08b20869082007d6078c074306fa06b10668061f05d605990576052c04ed04a104890426040303d40364034102ea026c021501bc01720133011b00c500a0007b00320000))) else (if page < 11 then (if page < 10 then (0x1ec0e705f02dc1640a901b5e010007903b01d009203888012406002000880380197903d01780b805b025006afe07602f01600ae04600b5fc08c02600b00380100078881e80dc06c03581280551103b01b80d0067023009a2204a015006801c00c005c4408c02600b0038010007fa070836c19e0cd04d7f83c41c20d50678316000f107703a01a00adf107703b01d00e10584600b001f00c804400f7c04001f40f405c019fb03c41ce0cf064829a000fd07d035418a0bbbe01fc0fa07902e00ef841920bd05482801336e0b005482901320878003fc1f20d505b8267f81f00f706b02dbf81f00f707302db9816c0ae053821b901580a80528213f81f80fb07502ebf81f80fb06d02ebf01f60ea06d02eb5816c09e04b821b5013809804a8213f01f00f50720352000f107703a01a00c005702a0120030cd06583141780a004e826a300370100064028011003ff833c17c09f04d025811d7804001e40ec07402c00e2fc08003f81e80ec06e02f5f010007d03d01d00d803c9701b807c030017809801d6004001840bc05802800825006801c00c00520240045e010007903a01a00b0038bc02000f207603a01a007110028008002200e006002220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d2e03700f805e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148e017007802000e80500190007e83d01e20eb05df082f813e09a04b023b7017809d04d0250119b80a004e826812808c,0x13fd13a7135012f912a2124b11f4119d114610ef1098104f10060fbc0f730f290edf0e960e4c0e020db90d700d260cea0cae0c720c360bfa0bbe0b820b460b0a0ace0a5009fa09a3094d08f6089f084807f1079a074306ec0695063e05e70590053904e2048b043403dd0386032f02d80281022a01d3017c012500db009200490000) else (0x1c20cf05d82bc13e09daa804d008803400d1c03e816c07602000e80679f1bb6300380100064026008be04b010007d030813405e02d008fc83c41c20cf05782a6fc08003f81f40dc05e01d80bfab1c0caa812e037019007c03001780a401c0048003841b00d0067827c13b55009e0110078012aa04400a004f02280c004001100676a35781a80cc064f907883b81d00e106782c3a01bb40fe06f032013fab1c0caa812e037019007c03001780b401c004db06682ec14009d04cc4009e04901800800320110075802780c005202000c805002200cf1075837019e0cd04676a357808e2005002780c005a020008802f811abc027da8e071e02f013c07c02000f805802328033812406e0300148047b01c20d0066832815a09d9401a00920300148098023ac40b405602a4001f20e106f03701a0099e046af03f817c0a804f8f016c09e03e01d808003e00ee046af030817c0a804fe106f037019e0c905002662004f018008002200c0044780c205b01f00ec04001f00770235781e40b405900cc001c20de06c034018009e04c0243c018008003a01a00a004401c00c0046b106b81680a98d816c0ae01b00bb2f8320091a2419804cbf00ac0165f805400a36d83680b58d016c036c680ae0176b106b03500ac054db20e006d01800b53a035816c07c03c01d802e30058014807c032016008f0235781680ac054e046af06b81680a97c04001f40f407902e00f23005801b808003a01900b47007802000e806803200cbc02000f207602a8114071dc0de068033c194097043e582b81580ab9401a00ca03801800a404d1802c00dc04001f00c80223804d01e008003a01a00a4a006e03001680a404c008,0x133912f012b1125a124211f81187113e10da10400fe90faa0f370ef80ea20e560dbc0d730d0f0ca00c570c320bce0ba90b910b2d0ad60a800a2909f709a0095408f008a4084e07f70793074706d6065b062905ea05c505a0057b05560531050c04e704a80469041203bb037c033d02e6028f023801e1018b015c010500ae00570000)) else (if page < 12 then (0x22004f02480c003e019008cb00d8030016809003a0119600f005e02d012004401728034012406e02f01480463803b0100074028011005c400a002d010004401c008be02000fe07d03a01b00771c03e813405a02000e80523c06102780f803e016008c600b0037010007c032014f405e02c8152099042ec032416e0a004c821fac19a0b00568290117760a004f8274118085be02000fa07a02a8076f007f03e81e4092037ba409c04c0070031e20c905682a41337401f809803e0062e8038013806000e703011df419e08003f81d80dc06c02e014009e04d01f003358955023c0d402f015007c02000f807401c004b604001fc0ec06e02f00f8070037019005aaa044010805002781140600200088022d80bc05801f00dc04c02000f806401dc00c0052026012008002200e0060022f012804001e40ec06801800a4011fc0fa07a03c817009e03e01e00de000fa07a03081540a003c0100066f016009e03e00f806402c0110044001f40f206701b80c00520248c01600ae0370148080032011d620d403f81ec0f207703201523805b026808003a01a00a00463c05e01f00ec04001f00e803a000fa07402d80ec04001d00a4400a002000e804401c00b0044780bc03b010007c02c00ebc02000fa07902b80dc033b00c805c02a014009904a024010910027812406002f0100064023ac40c205f02a013fb51abc0f606603201580a803bd6206a03301935881f40da066026d540148064014009eae6b1d62023d62013bf45d109402b015003701800980118d015c0a801b809eaa047007602d015808003a01a00363405702b007602bbf00f107602ec15402c0146b10700182aa00a402200a004eaf07001fc0be054027d540a7044010806e02f013c09a0450180080022004aa8110027812406002000e8046aa006402200a004eb032e8714098048be02000fa07303600f2aa044009e04d0180080032011,0x15b2155b150414ad145613ff13a8135112fa12a3124c120311ba1171112810de1094105510190fda0f9b0f830ede0e440dba0d3a0cbd0c420bd10b620af20a830a2009bc095608f2088e082b07c70770071906a90645060605a0056e052f04f004d804c004a8043503f60383034402eb02c60287023b0194012e00ef00b000660000) else (0x174013c02200f5d004e02600420118003e81e40ae0370100064029ac40e710027813406002000e804401d8d016c0ae03f80fef00f807002000f806402c0140070022000e106a833c18a0a0027c001840bc04901c0064028011e046af02f815009e01f8f018409e03e010007c03400efa04f02680c005a02000e804401d7c04001f40e806c0268076c008003081780b805000cdf010007d032817008a03c8f00f804001f009803bfc1f20f107703781ae0bebc02000fa079034015c0717809402000f207603380c0052026f107703ac1d00d005682a66c0b603b00f806e02600b44009e04d01800b402200e0046b032e87140cbac0cba1c5028813c0231002800c003a011007002358197438a005cbe1c5042e5f0e2835758197438a085bc02000fa07903401600710006102f013407801d00c804658051026811407803001680a63805c010007403400cd6065d0e281572f87140cbac40f205a02c8067381600a004f02480c005e0290045b828013e099044021758197438a0d5d6205f02a013c03f3a05d01bc0d603e01e00ec06597c18a04c0240116aa013c05e00f00263405b02b8150027e046af0b002000c2058028011404001fe806af0bf02000fe07d03701900bc05401f6282e016c0b005702a410bd58e060e607201980c9780b803e01e008003e01d00d0038019550220084028012406002000e804401d6c07602f013c07c037014807c032011fa05002680c004001d00a004401d780b004f02480f806e01f00c8046f016007c037014807c0320110075d01f40dc03b01b80bc05a02900a5e02c00f804001f00c805801c008a003b01800b4048011007002c0112c08e00c005a02a010007403400c88013c092030014808003e0118882000fa06102680c005a011be04b010007d03580ec06002daa8110028013c05a02901000465c06e02780f806e02f0148046aa044009e045018008002200f,0x15bd158b154c14e914d1146d142e13b2135b12f812ac124811d91182112b10d4108a10340fdd0f6c0f160ebf0e5b0e290ddd0d860d540d2f0d0a0cd80c810c1e0bba0b700b3e0b190ada0a6b0a2209f009b1094d090e08cf089008100783072d06e1066505e5056804f9048a041b03ab033c02cd025c01f80194013000ca00660000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x65f0e285f810007f02780f8077d60db05f02ec11603acbe1c507e83c41c20cf05065f0e284001f20f106782c2000fa074036013404001d00a00472f87141fa0f1070833c161740130037011005c014004ee05b82bc15a0a904c8238109b6c1b4057cf04f823c1090007f83901a80cf05f02debf15540259e0af04782122810c084cbe1c5002ec02801320960446b10bf03901a808003f81e40c805402780fbfc1f40f9077037817d7804001e40ca05802280e2f008003c819c0b0027b005001c00c004001900a004401c0089701b807c02f01500a401db00a003001680a802200e00600222005001780a404001100700225c06702780f806002f014803be41e20e906a033018a084ee070834019e0ca06302bc13f97c38a06a0335fa2e882b0150025d5e0e003501980c8060bf02000fe07a03c813c07c037ba409e04e0260120021de05b828013e09a0476b10b003741ac09d04001780b0050cbe1c502d015b581974aa81c5088013c0600290100046d80ec05e02780f806e026010007c02c0118003f81e40e806e034017807c037d6207903501a40930007f83e81dc0de05bcb00d803c01680a80480119601ac09a03c01800b4048011eac7032aa04b80dc06401f00dc06002f0070012fc1760a004f827412808cf605f02dc14c09601b6af08f03801a805402780f804001f00b003aaa044407c03c01b80bc05a02a008802b2f87140abda8d5e55409701c80c804f01f00ec06002f00276a35781bc0c804f017ce817403e01e00ec06400d005ff03e41ea0c0008e5f0e283301918d01bc0cf05f027c12c02e00e75638181bc0c804f017e5d0e285801c008002f015404174012006e028013c07c03701780a4040019ba00900085d004c0062e8027803d74013801cfe07e03e4180011ba05a70115d22d3827804401e,0x14b71451140813af135612e6128d123411d111ac117d1126110110d210b0108b104f0fc20f790f220ed80e5c0e050d960d320cce0c780c150be30ba40b580af40aa80a5f09ec09ba093a08b00840080107b7076006fc0662060c05c3053604b6049103f703ab0347030b02d90273022701c10134010f00ea00c500a00064003f0000) else (if page < 15 then (0x6e02800f807602f016808003a0110074001f40f406102f014007601f00eff03e81e40ec06e03400f8076038d6216004001f40c205e02801240410006102f013c0920300178064023b009a03e01d80bc05a026008803bf81f40f206e02f013407c03bff07e83e41c80db06002d81334007603000e806402200e005ff03e81e40dc05e02e00ec05ff00f004001f00e804c01c00c8003fc1f20ee07203781a80befe06b027813407602d01200330813c07c03000f8058022008fa05002680c003a0190088023781b60cd04f827413208e0424001e40920300148090040019cbe1c507c83c41c20cf0505e010007d03c8124052019be05b82c815209904380da000ff07e83901a80cf05f4e80fe06b01e00ec05e01a8e01f40c202d00e80680232c03e813406002d01200478a13a03e81ac076037017ef033c1760b7050027c1097c04001fc0fa06502280ee5c07f02780dc05e029008c001e40ec06501800a404db60cd050027413208bbe02000fa06b02d813630057024807c032011fe06002b807e03700fc001fa0f4078833413bfe0fd07d83e41e20b7f106682ec1600ad0434700fa04d00e80640237803f81f40f205801bf3f07f03e00fc078c0056027007a03b9f82c8074036019c041f20f1008c001c20de06c034013bd58e0655409701b80c803e01d80c005e00e0024b80e406e03200f806e03001780b402400e0025f810007f03e81b80c805e02a00f806e022009756381955025c06e03200f805e02900880123c05e01b808003e01a0074b80fe04f01f00c005e02a0074a00f204901800a4048011c6812c05702b007603001200740238d015c0a804800c71a02b8150031008df805602a01200319d02e80fe07d01f00ec06402af106782f81600af0530213a01b00d0067832415208a0425e025008003c819c06e030014f882e01520a60520222800f806e02f01500a40400110070022aa04b025003b01c00b4052026008dd004f02400c2021ba009e04c0240043c20c9050026412c087,0x16db165f15ef1580150d149d142e13cc1369130712a5124411e0117e111c10ba10570ff40f9b0f440eee0e970e400de90d920d3b0ce50c8e0c370be10b980b4e0b040abb0a710a2809df0995094b090c08d0089308630819077f06e7064f05c2056b050704b0043d03fe03bf0380031c02c6026301ff01b6013a00c7008800490000) else (0x3841b80d806a034013e09de106a02f817609f04e823bc41c80be05782a411c084f907883a81d3740b6059c001e20e806a033c18a0b00424001fe0f907703781a80bb057f141e20e106e03601a80d00507203581a80c806282f014009f04e8253901bc0d0067832818c0af04270837c1a80cff1072033c19a0bb05682a7c41de0e4067f570397f837c1a80cffd07083741adf20e106d03677c1a80cf04fed03581a9d40e60725d2096027012006c02680f006002d01270030013c0980480086e815f8aa811804f026012005801b802af808003e81e80f204d01e6b108c01680920370100064023800bc04f027413409804a024011910027813406002d010004401dc0c0fa07b0330190077fe0d406782dc14009f0426b12aa04b80dc06402780f806e03001780125c06e02780f806002f01500477819e0be05b827c13408a0426102780f806e03000f8064022008ba009e04c00dc02fc08cba1c502d015a800f806002f015009804001100700323c05b02780dc04001f005de010007f03c815406e019cbc0c004f02601200218003081780aa05001c0080032016ba012c08c02600d803c01b80c005a02a0100044014008e406782f816e0b00578212e9027013009000a80435816c0a704c025f8a0e706382f81700b705976b08003b81c80de06a02f80fc078ed4741357cb80dc04f01f00c005e029003f4008f01c80bc05401f00dc04001f00e80380097e04001fc0fa06e03201780a8037011007c0258d01740ac03700f807603201800bc03400e8003e81d00d605001800b4040011007003358955023c08402a013c07c037010007c0098d016c0ac054012408a03e01d80c005e00eaa8110042014009e04501800b4040019008de023008003c81d00920450100064029ac0cba1c503f81f40f206e02780ec06f7809b02d810007903a015c07c03701375638185f01c808003e81980c805b026ff03e81e40dc06802f0160076038017f0232e87142c008003e81840bc0500104d82300b603b016007c037010007c0330007f03b01700b604f02680f807601adc05001f00dc05e029010006402200e,0x181217bc1766171016e116bf165b15f71593151614b31484142e13ff13e713b81389135a132b130912e71267121e119e114710e11071100d0fc10f6b0ede0e7a0e170da80d690d2a0cae0c570c000bb40b440a900a3a09ee09b2095b08e808c3085f07c5072d06a00616058904fc046f03f1037102f3027301f7017700f9007c0000))) else (if page < 17 then (0x4001fe0ee07203781a80be05bdd004e026009e038018008002c01100600235881fc0de064027de023008003c81d80920450100067901a80cf066832c17c0b704200daf01600ae03e010007c03200e0045d01fc0fa06e01d80c005e02d00700332f030016c07f01f807e3805c01e008003a013d6207d03081740ac045aa8111062815408a03c01c008003a0198c015c08e03801000640297e015008003c812406002000cfc03dc1b20d40640262fc08003f81ac0bc04f01f00ee8013c06e030014807c032014008eb032e871422004f01800a4040019008803af81780bb05902b413a08b01d65d0e283800a204f008d4026012008a02c00e004801a00a00300135887141f206f03200bf3018a0ac04802341151002280c0040011007001758197438a0cf05f028013e09ddc05d828013a09904665d0e28330190065d6207f02f815009fac42fc08003f81e40dc05402780f806f55025011801b80c00520260100064015c08d5e16004001840b8050022808003f74013c09c02d806ff41f20e106f03401410007f83f01f00ee07683901bc0db06602b2000c205e02680c003a0110076382d81500a7cb05d02b0157ac4ba0555d620e106c83240ac054ed46af2e81556000fe07903a015c09e03e010007c03200ed706282e0140099042f6b07f03e016c080037017807c03801b80c802dd00dda55409701b80c803e01d80c005e00e00265d0e282140cb6c06e033815c07c03801b80c806002f0076f035017c0a004f826411c084f906c0314140099042d54027807c01e004ba409e04e02400c2021e406782ec1600af04f8212000fd070835019e0c90628283f41f20f1072035019e0c506002c0108011d406782f814009f04c8213f41f20f106a034019e0c50580213c41c80bb05b82b4153ac0b8050027c13609904b0218109fe0f907203841a80cf05f72033c17c0bb05802bc109c80cf05f02bc1540a60427032e815540d40660327083741ac0cde106b02ec14009d0467083781ac0cf064831413a099022fc83681b2099,0x172f16cb163e15ff158e151e14af143213e6139c135012d01279121311ca116610f7106a10070fbb0f320ee60e9d0e460de00d970d580d190c990c190b990b5a0b110a860a2309f409c509a0095409220898084f07b5071b06e9065f05fc05b30574052804d2046e03e4038e031e02d50265020f01b90163011700e8009f002f0000) else (if page < 18 then (0xd5e0fe037819009e02faa811e02f013c07c037010007c014004cba57e0e2816806e01f00b802aaa071417c0bb05b82b410801f00e806c00997438a0fe02f813c03ffe0f1072038419e0c505802b4109c507f83c41c20cf05d82dee815540e73a035816c07c03c01d80bc035fe0e406782ec1600af0426b12e8047813c09802a013c07c03b010003bfc1fa0e4070835019e0bed6216004001840b00500278114041fe0d406782ec14009f0425f02ec1640af04e822c075c80cf05b82c015e09f0427f839019e0b705802bc1090007f83901a80cf05d827f2e974038a11e04e017807c02000f806401d97438a0e002f813c03f7e8ba255409404601580a801c00c004001900a00280092c01e00c005a02400d802f2e955038a12e03700f806e03001780b401d3605b00f8070037011805bfc1f20f1072035019e0b7057c001fe0f1072035019e0c505782b4109e20e106482c01520a004cf141f00e407083581a80cf05f82f016c0b0057828013e09d04c0240109ac0cba1c50bf02000fe07d03c81b80d404f01f00efab1c0cc6855409702d815c06e03200f806000e0024001fc0fa07902c013c07c03b01bf883841bc0d50628282a414009f04c825010f2c03d81ac0780300168092bf00dc03e0170050013701a007c03001780a404c00e0047141fe0ee05d82c015e0adcba1c5066032000bbc0b7050027c13a08e045c001f40e806b01d80c005a029d6065d2aa071422004f0180080036017008eb108c01840b4037010007c0320088003fc1f20e806b8326fc02a0130090004f083681b20c98003e41ce0d7064c001fa0f4075838413b0007883b81d80d006002b8158090e807083401920c60548267c41d40e405b82c01520a4f1077039c1a00cc05802b01530007c83901c20d40678314140084ba011004f027012004f02680c0041da8d5e55409701b80c803e01800bc05a00e0026b12e9155413801ce6064031c12fa80cf063827c13a09b0424a00ca04501c00c0052008bf011005602701200500180080011ac438a12c03301340760300168093c41dc0ea07403901a00cc05802b31a02d813c07f01ff141aa085cba0cc06403140aa045,0x18a8185c17dc177616e9169d162d15d615b1154d14f7146a141413a1134b12f5129f124911f2116511191065100e0f810f2a0ec70e490df30d0d0c660bbf0b4f0b060abd0a660a1a09ab0954091508bf085c07cf075c071206d306a40667061d05ac05560500049d042c03b9031f02e002b1025b02040191011e00ae006f004c0000) else (0x1fe0fd078839019e0c505f02eeaa047017609f04d821007802000e8050022004aa8110028013c08a0300100074032011c680be05d82bc13209604380dae8155425811c01e00c005a02000e804758997438a17e08003f41aa0bb04001fc09e03ef107702f81760af05680eafc04b02000f107703a01a00af01800a403a011e0465d0e284700f205001e00e006002901000740320110074001fa0f907883a01c80cf0628264109974aa8110066032009e030010007402200ecba5540e2844010a04f018008003a011d6065d0e283c41dc0e106782f813e099ba055404f02600a003c01c00c003a0110026b12fd155438a110078833c16e0af04f826006002000e80475885f01f80f804001e80ac04501e0077c41c80d406783141760ad054826410997438a0850260122000f107703501a00c505682a41097e8ba255408e82b0150038018008003201400500132e87141aa04c0247403811abc2fc08003f81b80c805402780f8077f20f1070833c15e0ad008fe83e41c20de06c034016fc08cba1c508e04600f203c01d80e004001d00c8044011ac0d0e11c07e83841ba03b0100074032011d6065d0e283c41dc0cf05f028013fe00c004001d00d006402200e002dd02aa039019e0b605802bc15a09c04200f807003701900800320110050013589974aa81c5072035410808003f81780a804f01f00dc04001fff06782dc13e09a04c82138a0d505c02a01400990486b032e87142000ff07e833c15e09f8003fc1fa0f907883901a80c506002d8132084d625d22aa8260031cfc1fc0fc06001f80f0011bf40f1070833c18a0c005f02e016e0af04c80a003dac4cba1c50b003f01c0080027808003a011e046b032e87142c00e0040013c04001d008f0235784780a804f01f00ec04001f00e803b5885801f80e0040014009e045010007758197438a0fe070833c1740b605802bc15a09f04cc001e20e4067833415e0a9f1067831416e0af054827f5884b80cc06402780f807603001780478a0fd07883341800b7057827c138098048554088014009e04501800a404001d008eb107e833c13e0990380183f41e20e1067827c133740aaa00bda06a032416e09904a02232e87142000f907a035416e07ecba1c507883541700a903f01e3811bb4cba1c50b0038010004f010006758974023c09e04c02100ae04f01f0080009fa0f9078833413b97438a0f907883501a00cf066032010807ef107683501900c505682138a0de06782ec16e0ad04f8268109dac2f817807f03f010808003c81a00b803c01c00dbb51abccba5d00e283e01c009e04c02000a004f01f008003f0007b03b81bc0c005f82d815c09ecba1c509604a01c807901e00e006002d014807400b97438a0fe03c81dc0b4037,0x1f211ebe1e241da41d3e1cbe1c241bce1b341a7319f5196818e8186817db171a169a161d15de156d14c6148713ed13971341128d1200118d111f102a0f5c0f060eaf0e3c0da40d650d0c0c650bd80b4b0abe0a3e0997094008ea086a07df075f070606bd0698064205dc057604f60469042d03a0034a02d902320171010000590000)))) else (if page < 22 then (if page < 20 then (0x11e03f813c07601f00e8046000f204901800a40400199b02d80fe07901d80dc04dfa0f1077038419a0a9f9078833c192099043f8833c16e0af056827ffc1fa0f106782dc13ffe0cf05782a814c09fe2836013e09d04c82173c1920b7057826410fc507e83e41e20e1066fe83e41e20ee06802c23003700f80640220059600ec05a029008802f0013809804801840430007c83d01e20d8054c001f20f40788324133f20d7050027c132094e105b82bc13e099f9070830013e09dfd07c83c41d20bbc005b02a0072019fc06002b013803dba02780ec06e01f00e8066000ff07d03b81a80cf05bfe83e41e20e105d82e35887142f817807883841a80d005001fc0fa07903401900a803c01c65d2aa071422008502780c0052020008f8833c18a0bb05b82bc153fa0f107203841a00af054eb032e87141e20e407083001740af0548274023c507203781a80d006782ec16e0af04e8213b51abc2fc08003f81900a804f01f00ef1a03841a80cf05b82bc13e09d00e7f83c41c80e106783141760afe283901bc0d4068033c17c0bb05b82bc13a08401d00dbc41c80e106783141800ba05b02bc15209e0427141e20e406f035019e0cb05d02bc15209f04e8213579740aaa13a07f03f017403e01e00efc41c80cf06582e815e0ac0548212fd03c41c80cf05f02bc10802c0147c83c419e0c505802a4023974aa81c5088022809e04c01800b404001100578833c18a0bb05782a413e045aa812c09404401e20be05780f007603801b80c005a0290100047d81bc0d7067832416e0999601f409a03001680a8023e20e106a833c18a09f04efe83c41c20de068027c13bfe0f107203841a80cf062828013a0848003c41dc0d006483141800ae04c8240112030f907883b81a80d0066031415a084008e5d2e8071423c0e004f013c07c022010003801a009c005f02dc13e09d04cf883b01c80d4067832418a0ad0548212aa04780bc04501f008003e00e0068027b81d00e406a033c19a0cb05b82a75785e01fc0f804001e40e806a03201600700378f015c09e03e01b808003e0118003fc1f20ee072037817c0bbcba1c506a814409e011d6065d0e285f02f011c08c02000fa07901e008003a019e106002f816e09f04cff83c41c80e1067831417c0bb,0x19bd1966191018b91870182717de1795174c170216b9166f162615dc1592154914ff14b5146c143013f413b8137c134012ea1293124a116f10ef109910430fa90f1e0e9e0e2b0dc80d160c7f0bda0b5a0aea0a770a21098709240856080007a9075306fd068005e8056b04c4047b03fe037e030e0274021001ac016000ac00630000) else (if page < 21 then (0x78835019e0c905e02c015a0a904fc001e20e406a033c18a0ad054821358197438a0f907883841bc0d40507f83f41f20f1077037818a0be022f6b07883b81c80de06a02f80fc078ed60f907883901bc0d4057827c0fdac42fc08003f81f40c805402780fa5811c01800b404802000e8050017ac0cba1c5070833c19009d04c821bfc1fa0f907883901b00d40628212aa04a006e030014809002200a0026b032e87141c20cf04f8274132084d805002680f005a029010004401dfc0fd07c83c41c20c904801e00c17403e01d80bc05a02000e8068023a00a003801680a404001d00880238a07d03701ac07603701800bc01dc504001fc0fa06e02f00ec06e01abc04f02680f807603000f80740233c09204501680a404001d00c8046000f9070833c18a09f04c813f5819741e20b705682a411604cff078838419e0c505802a4109ac0cba0f106782bc15a0a904cfe83e41e20ee07403901a00b7e1067831417609f04e82641090007f83e41dc0e406a02bc13f00078838419e0c504e826409f8d8bf20fe06002e815c09e01fcd816c03e01b80c8052019003f1427407f02d80f007603700fc001840bc05002680740340118003fc1c80de06a033c18e0be9701b80ce04f01f00bc052011ff07c83c41920a004f0264129fc0fa07a03c816009e03e01bee02800f805e02d0100044017fe0f107203841a80b7057d200f20670278124032011d6065d078833c17c0af056c001fe0ee072035016e09fd6065d080038419e09f04cff83f41f20f106d0314133a80cf05d82bc14009f04cc600f20490100064028011ea074039016e0b00548223841ae0cf06282ec13e099e283f01f009f04e826410bc507f833c15e09f04e8266000ff07703781a80bb05bc001fa0e106f033c19a099fa05f02f01760b204580eac00800308178092019008fc83c41c20de067827c13b0007f83b81c80de05d82df8a0fc07c02f01700b2042c7007802d00e80680320119b02d80f205701d80dc03f1c02e013407601f00e8046000ff07e83e41c20cf064f141ae0be05c02dc1640a68003f41f20f607583341332c03581340760300168047141700b60500278132085,0x189f182f17be174b16db166815f515821511149e142e13bb134812d9126911f9118a111910a810390fca0f660f000e9d0e370dd40d710d0d0ca90c430bdf0b7b0b180ab40a5009ed098b092908d3087c082307cc0773071d06c70670061a05c4056d051604bf0468041203bb0365030e02b70260020901b2015b010400ad00560000) else (0xd6065d2aa071429c11003701780a004f01800bc04001d008f7039017c0bb05b82c015e08eba00c005f02dc13e09c0108046f808003e81d00b603c00dc600b004501c0080032005e8070235785f81a808003f81e40c805402780fbf41aa0bc05c02c814809dec05e02bc15a0a40465002680f006002d015009004001100770232e955038a17f03701780a004f01f008003e00e8003fc1fa0f907703841bc0b7ee07083501a00cf05f027c13a084d6065d2aa071422004f01800b4040011aa8110028013c08a0300100044011c08d6065d2aa0714100061028013c06002000c8047841a80bb05b8274133ac0cba5540e2844009e030010006402200eff06783141760a004f82778a0fe070830015c09f04e82675884780a804f01f00ec04001f00c803b58197438a12c07e83c41c20d9057812007802d01480472e87142000ff07e03e41e20e1064030015c0a904f02400fdda8d5e5d008f027813005402780f8040011002756381997438a10007f83f41f20f1072038018009d0484001f20f1067831415e0a9eac72d08003fc1fa0f907883901c00d706a033c1900c5057021a000ff07c83c41c80e006a033c18a0c005b82c415c09d0480216000ff07e83e41e20e406a031413a084ff07c83c41d20e406a034018a0b00427142000fc07d83d81e20e4068033c1800ba05b82c415c0ac04802138a10007f83e41e20e407003501a00cf06002dc1620ae0560243581974ba01c508803801bc0d4054827c13a08e042013c06002d010004401d0007e83d01b60cb05e7f83e41e20ee07583501a00cf06282ec15a084008fc83c41dc0e106a033c18a0b004255408f017809e03b01b808003e004fd07883901c20d40678314160084aa812c09404780bc04f02280f807803801800b4052024010007c009e20ee070833c19a0c505802bc1520a004f826c13209604302138198d8ba212e05702b00e406402780f806e0300090038009ac0cba0fe07e03b81c20cf06402e814009f04d0264109da8d5e55404001fc0dc06402f0150076030017803800955025812808003c41dc0d005800e006002d0148077811abcaa811e02a013c07c02000f806401c004fb07c83d81e20e106f03501a00b7057026406d74013004f01f80dc06002d014808003a01100755409701c80dc06402780f806e03001780b4009c0c2f80e404001fc0fa07403901980c804d01e756381955025c06402780f80760300178012000f907b03781b40d405b82b815009901b6a033c18e0b6050027c13a09804702135885f81c808003f81900a804f01f00dff41f20f1072035019e0c505d82bc1090007f83901c20d4068033c1740af04fdf025808003e81e409a04501800b40530007f83f41e20e406a02e016e0af01b5f025808003e81d009a04501800b4053ac42fc0d404001fc0f206402a00bc03f7f066032018007d03c808003a019008dd00b0814009e04501800b404001d008f030bf02000fe06e032017807c03b01bdb01e40dc06701f00dc064030017803b5885f81a808003f81f40c805402780fa000ff07c83a01b00b604f0264110086,0x2314225321f0218a213320dc20421fec1fa31f271e801e1c1dac1d2c1cb91c121bc91b3c1ae61a821a02194e188d17f3173f16e8161a154e14d01453137a12ae11b9116f10cb105b0fe80f780e9d0dd20d110c5d0ba90b020a6809d10937089d0803077606eb066e05ee057104f3047503f7037902f9027b01fb017b00fe007e0000))) else (if page < 24 then (if page < 23 then (0x70030015c0600176002b813c02e00f6002b813802e00e6002b815002e0146002b813002e00c65f2aa044018a04f02280c005202000f8044009ac0cba1c508003f41e20ee0586af2aa04441c80e004202000fe064030015009e03e010007c022004d601c508003c41c80d406002a405dc507f83f41f00f107203501800a804f824005de20e406002000f8079017f141fe0fd078839018003f017e5f2fd1744aa81c509704b02500ac05401e40dc04d01780a401dc507f83f01e20e4070830017609003e00bf2f87141fe0fd07c03c41c80e106002b8150090cbc1c507f83f41e20ee070830015009001f00bc03dc507f83f41f00f107203841800a904800bffc1fa0f807883901c20cf06283001760ae0487f83f41f00f1072038419e0c506002b815209e0484001fa0e106f03641a0099d6065e0e284001c20de0600278120021e0465d2aa07140dc05e02780f806002f014808003e011fd07c03c41c80e106c835019e0c505d82dc152098cbc0fd078838419e0c506002e8158090036013c07c030017807b8a10007e83841bc0d0064830017c0bb0508278130090d600fe07e83c41c80e106002ec15209004000f805e01ee284001c20d5068030003dc507f83f41e20e406a03001740b70570274120084d6065d2aa071422004f01780b4040011ff07e83c41c80cf06282ec13fac0cba6342aa07142740f107202e815a0a904c80f807601dff07e83c41c80e006002e815209f048020007c02f0167101e20e406002035882000fe07d03c813c07c03c01d80dc03a019fe07883901c00c004802000c3c507c83341760a805002741320900427141fa0ee07203501a00bb05b827c109ac4cbc0e406002d810007f03201780a804f010007c022004bf05d0054026012006102780f806e03000f80472f97e8ba25540bf83c418a0b105782a00f204f02280ec02200ebf01c508803c41dc0bb05b82bc13009004201400400110076b00e283f41f20f1060027c11c018d5e5f809d04b02500fe07e03c41740b105780f80760370148044009abc2fc0fc07c02000fe06402a013c07c03b01bf142000fd078839015e0ad0427142000fd07c83c41c80d806a02dc1097e438a17e06002e816c08003fd540e284401aa0c005602a00a0020008f142200fe07883001620af03f0080023c507c03b41d20e406f034019a0af0540213f81e20c005882bc10007e03e81e40c803b01b80a65c0f1072030012006e03200f806002f00f80400097e8ba21c508003c41a80d004200c405e011bf021010007f03e81e40dc05e01f6340e284001e20d406802b8120084018eb032e97e0aa81c50a704401e209d04201b80bc04f0180080023c08d601c50b003f01f00c004001840bc0500106b032e87141fa0f1072035013e09d04cf5638197e8ba255409703c416206e03200f805e00e0025f82aa05841e20b1028013c08a02000e80474497e8ba211007e83e41e20ee06782c4152061010004401dac438a0fd07c83d01e20d506002b813808003081780a0020008803b81174038a0f10700300162080026008003a0110076b032e9740b4c1c507e83b81c80d004f8184042011,0x23932357231b22df22a3226721cd2167208c20191f811f2b1ec71df91d6e1cd41c2d1ba21b0b1a671a10199018dc1838176a16b8160415ad150814881425136412b3127611dc117910fb107d0fbc0f220e540d930d200c450bab0b470ac90a6309e3096508da08360791070406930613054504ab042b037702ea0229014e00a70000) else (0x1800a804f00a003d800ba04e00e8039900c005d0120075900c005b012006d900c0057012005d900c004f012003df80e006001f00c1fc0fc06001f80f9fc0e006001f80c1f80f806001f00f1f00e006001e00c1800a804c00a0031fc0c005601f8059f00c005601e0059fc0c005401f8051f80c005401f0051fc0c003f01cfe0180078039e002b80e602ec004f01cc03dfc0c004c01f8031f00c004c01e0031f80c806001f0091c00c80600180091f80cc06001f0099800ac04e00b0039fc0c004e01f8039f80c004e01f0039f00c004e01e0039980c004e0130039900c004e0120039fc0c003f004fe0180078009e6030015c04c01766030013c04c00f7f030017407e01d7f030016c07e01b7f030015c07e0177f030013c07e00f7c030017407801d7c030016c07801b7c030015c0780177e030017407c01d7e030016c07c01b7e030015c07c0177e030013c07c00f7f03e018007e03c6002a013802800e7c030015007801460027012001c0086002e812003a0086002b812002e00860027812001e00866030012004c0086403001200480087e030012007c0086002a01200280087f030012007e0086002601200180086002400e6010cc0640300098048c00560240058010c00560260058018c0056027805801e,0xea50e690e2d0df10db50d790d3d0d010cc50c890c4d0c110bd50b990b5d0b210ae50ab60a870a580a2909ed09b10975093908fd08c108850849080d07d107950766073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d30197015b011f00f000b40078003c0000)) else (if page < 25 then (0xd625f908f03001740b602a013c04001f00765d2e807142c20e004f00f806002f0100047ab1c0cd6065d2aa071407c02f016808003e011b604001f40f206701f00ec06e029d6065d078832016e0ad05482678a0f1072035017c0a004f82135897e02200ac054014009e020008dd006f035019e0be050827c13208403081340600110076b006002b00fa05002680a40400110077141fe0f1072038018009f04800fc04374038a0ff057827c038018bf055408802b01500500278080023e20e406782f815e0ad0426b032e871422208003e81e406002d0148047b51554181d04c680e406002ec16e09001880bc0235541800900087f030016c0ae05600fc05955438a0d50606002b813809801700572f0300120010aaa0fc06001f2aa8320180048aaa0e006001800a95541800a801455506002b805d69c1800ae017555060027003955418009e00f5550600260031c5060026010a018cc064030017403ae283301900c005700bb8a0cc0640300150028e283801980c806001838a0fc066032018007ce2833b1b83032f18d4181970181c502763506002e80759781800ba01d5082780c001e00e00630017403a011e0027804601e9f00fc074036017007b0016c0a801b00a30016c09c01b00730016c09801b00630016c0ae01b00bb0016c09e01b007b001740ac01d00b30017409801d0063801800a803000a3001740b601d00db001740ae01d00bb0017409e01d007b801800ba03000ebe0180078011f003000e6060c004e0260038018c004f027003c01cc004f026003c018,0x11c4113710aa10100fa00f3a0ed60e630daf0d2f0cb10c580be50b8f0b020add0a5d0a2b09d509a3095a092808f608c408850853082107ef07bd078b0759071c06e00696064c060205b805a2058a0565054d0537050504d3048a045b042c03e203a6036a032e02f202b6027a023e020201c6018a014e011200e300b40078003c0000) else (0x65f2aa03140fa079027811406002d014808003e01d0088038009fc0f107203001740b704f021010007e03e81e407e020008f883901800ba04f026412008003e81e4042011f1072030013c09004001f40f203e008f56381997cc6c5d12aa071429c12e08803c41c80bb05b82100dc05e01f008002200ecba5f80e283c41c80de06a03401760b7057826012008402f014007c02000f804781839010007f03e81e40c805e027813407c03bfe07883901800ba04f026012008003e81e407c021ba01c506a82ec16e099048021004201f008f4131a039019e0c005d82dc12008401880472f955029c11006282100dc05e02781140600200088038009c508803f81e20e406a03001760b704c824010807e024808003a011e406782ec16e0b005782135885f02f014e06a02000fe07d03c81b80bc05702a014009e049007756396997caa81c50be05381c20d406802ec16e0a004c821010007d03a01b80bc048008803b8a0f107203841a80b704e8264109c507f83f01f00f107203841800b704f02401097e038a10007883901a80d005682100b005001800800320110077883901800b604f024010007d03c80478a0ff07e03e01e20e4070830017c0b604f0260120084e283fc1f80f807883901c20c005f02d813c0990427141fc0d506002d813c03fe283f81c80e106a03401800b604f026012008003e81e407c021ee07203841a80d0067831417609d04c8213581974ba01c508f01fc0bc03e01b808003e01d008ff03b81c80e106a034019e0c506002ec14009904202000fc07d03a0070023c507f83f01f00f707883901c20d806002ec16c0900427141fe0fc07c03c41c80e106e830015c0ac04802131a071416c0ac054027813009002c00f8040011e0611f05b02000fa079032017007c03c01d80df2f07141800ba05602a013c09c048017007c020008f141fe0fc07c03c41c80e106002d814009e0427e03e01e80e406002e816c0ac05402701300940427142000ff07c03c41c80de06c83501a00c005d02d815a09e0427e03d01c80c005d02e01640ac0540270128084e284001c80e106f03501400990427141fe0f1072038418009e048008402374838a0ff07883901c209e0480210043e20e4070030012008003cf0331b174425c0ae05601c80c804f01f00dc0240110026b032e98d038a0f107203801bc0ae054827c13a08404001840b003e01d8080023c507883901bc0d405682a413e09d0427141fe0f1072035017e0a9050027c13a0990426b10e282d810007d03c819007c03b01b80bc0520110075d007f83b81c80d4068033c18a0bf056828013e08400e00635803fc1e20e406002fc13e09004001f40e806101f0084023ac0cba0ff07703501a00cf06282fc15a0a004f8274132084e283c41c80e006002b815209f03e818009a03e01d8084023c509704001e20e4070030015c090037018007c0110074400a0045010004401c005,0x210f20411f831eec1e6f1d601c5e1bc41b201a931a061945186c1816173b161215a11509143b13be130c12671210114410ba10130f210e6f0dca0d300c960bef0b570ab309e7095008df086107e1078b06d705d5055704bf040b034a028901c8010900570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1650 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10138 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000220000000000802000012201a0024010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10139 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10139 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10139 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10139 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10139 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10139 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10139 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10139 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10139 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10139 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10139 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10139 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10139 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10139 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10139 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10139 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10139 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10139 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10139 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10139 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10139 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10139 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10139 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10139 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10139 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 50, refAt (1600+i.val)<10139 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1650) : refAt i<10139 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10139, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1650) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10139, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1650
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ed8290813b6070604ed84e3813b618ce04ed841b813b60a4e04ed8294813b6058204ed8154813b6002e04ed80dc813b60dca04ed8126813b6035204ed82c7813b6101604ed812e8172a0373017904bc40446167e0111861b80446185e0111814a8044605260111861a80446071201118343804461892011185bd804460706011184e38044618ce011181c3804460782011181e1804460d8e01118619804460dc6011185ba8044600d20111803b8044602860111838e804461526062c8060c2cfc01830c370060c30bc018302950060c30c4018303910060c194401830ce30060c0e3401830c330060c0e1c018305210060c271c01830ccb0060c319c018305270060c0994018305290060c319401830017024740196197e0065864b80196167e0065861b8019619be0065847980196052a0065861880196072e006582a8801960816006581c8801960c66006581c6801961866006580328030604ca00c18665803060a4200c1838c80306011200c184af82f9a00cb0cbf0032c325c00cb0b3f0032c30dc00cb0cdf0032c23cc00cb03970032c154400cb040b0032c0e4400cb038d0032c30cc00cb0c310032c18cc00cb0cc50032c338c00cb0c2f0032c194400cb06530032c193400cb0c630032c007c00cb05e90032c0c0c00cb030f0032c337400cb02690032c107c00cb02e70032c0a5400cb038b0032c0e3c00cb06810032c012400cb00690032c04ac00cb08930032c161400cb01150032c2f8c00cb095f0032c271c00cb07590032c2f9c00cb05210032c0d7c00cb00170032c23fc00cb00050032c030400cb07990032c159c00cb01110032c0194037304f100dcc13b40373028900dcc0944036d0115816080456022a01b9827e806e60a9201b98144806e604ba01b88449c30c4112703970449c15441127040b0449c193411270c630449c30bc1127001f0449c0064112701010449c19a41127063f0449c23e417cd068181cb81a060aa20681820581a060722068181c681a061866068181c381a0607060681861881a060c660681861781a06199a0681844b816120bd30cbf02f4c325c0bd30b3f02f4c30dc0bd30cdf02f4c23cc0bd30cdd02f4c09a40bd302e702f4c0a3c0bd301f902f4c1f9c0bd3029502f4c30d40bd3038902f4c0e140bd3025b02f4c32c40bd3089302f4c2f640bd30c2502f4c19fc0bd3068102f4c311c0bd307e502f4c0e0c0bd3038702f4c30cc0bd3038d02f4c19240bd3063b02f4c0e440bd30cc502f4c102c0bd3040702f4c0ea40bd302cf02f4c24dc0bd303c502f4c331c0bd305e90669c022c19a700890669c2ffc19a7095f05c04331e059e0cc786178331e0dc60cc782b58331e071a0cc781c88331e0d420cc784258331e0c760cc7843d8331e0c920cc781738331e051e0cc781458331e05260cc780718331e02560cc780a18331e198e0cd380768334e19920cd3835d8334e026e096082f4c30940bd30c3502f4c0e240bd3038502f4c1a040bd3040702f4c311c0bd30c2f02f4c19fc0bd3038302f4c0e1c0bd30c3302f4c1b8c0bd3056b02f4c19240bd3030302f4c107c0bd305e90669c2ffc19a707590669c0d7c19a704d90669c14b419a700ed0669c00140c9d04d9826c8114a0bd30c4702f4c30bc0bd30c2502f4c19fc0bd3038302f4c0e1c0bd30c3302f4c1b8c0bd3056b02f4c0a540bd3029302f4c14f40bd30bf502f4c18b40bd3020102f4c17a419a700eb0669c0d7c19a700030327414f601da053d80058193a08a70c370229c1fac08a703030229c106408a7034d0229c080408a705e90229c14f408a706e50229c114c19a70337050c424de185e093781c1824de070e09378619824de0dc6093782b5824de071a093781c8824de0d420937831d824de0c9209378187824de186e0937814a824de05260937861a824de0712093784e3824de19960937849b8334e18ce0cd383638334e04ca0cd381e18334e02960cd383168334e19ca0cd3803b81d421127025b0449c09a411270c370449c30bc112702950449c0a4c11270c350449c0e24112703850449c007c112700530449c02dc11270ce30449c334c112703830449c0e1c112703c50449c30cc112709c70449c332c11270c670449c19241127063b0449c1a84112703c10449c1b1c112702650449c0f0c11270cc50449c0b34112708930673c052c19cf062d0673c339419cf007703a84052e0582014b861b8052e03f2014b808a8052e0e3a014b80988052e029609ca8672c1b8c19cb0c370672c30bc19cb02950672c0a4c19cb062d0672c14b419cb06550672c27b419cb000301af4334e00a60cd3866983396198a06868671c30c419c703910671c18cc19c7038d0671c331419c70c330671c1a1c19c7038701c1432c604b60cb1861b832c6052a0cb18618832c6072e0cb185d9832c60aa20cb18029832c608160cb18319832c219bf0cdd066fc32fc19bf0c97066fc2cfc19bf0295066fc0a4c19bf0c31066fc337c19c701d90671c10ac19c706470671c192c19c708830671c310419c7040b0671c30cc19c705510671c0e1c19c703830671c1a2419c700af0671c02ac19c703970671c28d4187d0cdf866f8338e19ba0ce381348338e197e0ce381738338e051e0ce3864b8338e05160ce3859f8338e186e0ce386178338e052a0ce381498338e186a0ce381c48338e19860ce386708338e19c60ce58612833960cfe0ce5862383396181a0ce581c183396013a0ce581c383396148e0ce58619833960dce0ce583d6833960ff60ce5863383396071a0ce5831d833960d420ce583718339604ca0ce583638339607860ce581c88339610f60ce58425833960ad60ce582108339616620ce5836483396024204b48671c09a419c70c370671c30bc19c702950671c0a4c19c7001f0671c02bc19c700b70671c30b419c70c2b0671c303c19c703870671c0e3419c706490671c1b8c19c706e70671c1eb419c707fb0671c319c19c703830671c0e4419c70cc50671c099419c705270671c14a419c708370671c338c17f9) (ReplayFast.packedGroup 3 0x5cb81818172e083205cb81878172e083e05cb81458172e022205cb82768172e186605cb831d8172e0d4205cb843d8172e075205cb81d28172e09e205cb80aa8172e028605cb82a48172e04ea05cb83778172e024605cb825a8172e026a05cb83648172e073e05cb813f8172e0dfa05cb81f48172e0dca05cb80bc806da0a9302cf02a4c0a3c0a93029302a4c1aec0a93013704b0413ee059e04fb82a8813ee05ce04fb8147813ee058204fb808a813ee0c5a04fb8080813ee154204fb80898242209e30c2f0278c007c09e30c370278c0a5409e302930278c30d409e303890278c19dc09e3062d0278c162409e304fb0278c182c09e30c4d0278c005c135d04ed820f813b6186e04ed814a813b6070e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcc50340c30dc0d0302650340c332c0d030b7b0340c10640d0301f90340c30bc0d0302950340c0a4c0d03062d0340c14b40d0300eb0340c00640d0302010340c129c0d03024b0340c003c0d030b790340c08840d03070f0340c28940d03089f0340c1bf40d0301dd03ed4172e0b4205cb82058172e167e05cb86178172e186205cb847b8172e003e) (ReplayFast.packedGroup 0 0xd03))))
def a0 : List (Nat × Nat) := [(50,0xf1072030013c099048021010007e03e81e403e011), (96,0x6b007883901c20c005f02ec16e09904202000fa079017008002200e), (136,0xf1072030017c0bb05b827010808003e81e406002e010007c038011), (138,0x2f012805f02e016e0b204001e40e804901b00c0052011), (165,0x6b10e283c41c20d405001fc0fa079032015009203c01800a4048011), (220,0x31a02f81760b7057826410e036), (553,0x1c507e03841a80c905f02f01760b70500270132084), (620,0x1c507e03841a80c905f02ec16e0a90500270132084), (630,0x6b131a07141e20e405f02ec16e09904201e406002e010007402200e), (632,0xcbe1c508803c41c80c005f021006002e010007c03a011), (637,0x70332f85f02f012807f039018a0be05c02dc16408404001fc0fa079039019008a03601800a403a011), (670,0x88013c092030014807402200e), (676,0xd6265f0e285f01f008003f81f40ac01d), (741,0x6b107f03c41c80d406002f81760b704e026410808003f81f40f2030017008003e011), (756,0x78839018009e04c824010808003e81e4042011), (832,0x197c38a11007883901c20d406002f81760b704c8210090031017008002200e), (1097,0xe284701fc0c005f02ec16e08403f01f409a030010007c03a011), (1647,0x3c41c80c005d027813209004001f40f2011), (1649,0xd601c507883901c20c005b826410801c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x519864b8146603f2051983f5814661382051985bb81466186a051981e28146606360519831d8146606060519820c8146610260519842e814660a4e05198433814661152051983728146617ee0519827d814660c420519836481466034e0519826f81466026a05198144812d209f7012b027dc01a409f70121027dc044c0b9102e1861780b86052a02e1814980b860bfe02e182c0818b2035705a100d5c102c0357030300d5c10640357026900d5c30dc03570c2f00d5c0a540357038700d5c14840357038300d5c271c03570c6700d5c20dc0357068b00d5c149c035708a900d5c14a4035702c300d5c0b34035702a900d5c012c035708e300d5c1b94035701a300d5c202c0357026100d5c06ac05c307d90170c09fc05c304250170c1abc05c300770170c160405c3053b0170c004c1355004b83458012e003e004b83438012e054a004b800b8012e0a66004b8025821f204bf0b3f012fc30dc04bf07e7012fc30bc04bf0295012fc30c404bf0391012fc194404bf038d012fc30cc04bf0387012fc148404bf09c7012fc319c04bf0b2f012fc149c04bf0c6502944017e167e005f861b8017e192e005f80fc8017e1862005f81cb8017e17ae005f82a88017e0816005f81c88017e0c66005f81c68017e0fd6005f86198017e00be025f81328097e1996025f82908097e0e32025f80448097e10260be6802fc0e5c00bf0551002fc102c00bf0391002fc0e3400bf0c33002fc0e1c00bf0383002fc318c00bf0b3f002fc30bc00bf001f002fc30c400bf0adf002fc012400bf0033002fc04ac00bf0143002fc017c04bf0687012fc0b3c1309005f81cb8017e18c6005f86188017e167e005f86178017e003e005f82a88017e0816005f856f8017e0286005f80958017e00ee005f80198017e0722005f81c68017e1866005f81c38017e0c9a005f83198017e0606005f820c8017e04d2005f81738017e186e005f81498017e0636005f84e08017e0a42005f802f8097e17c6025f84098097e0a52025f81668097e02f2025f82c28097e01ee025f83c88097e09c6025f815a8097e0bf6040080bcc0b3402f309a300bcc1f4402f3026100bcc0a340381005f86188017e072e005f82a88017e0816005f83298017e185e005f81c58017e071e005f847f8017e0636005f86318017e003e005f856f8017e0256005f80718017e00d2005f83288017e0c9a005f820c8017e11ee005f81348017e13fa005f86328017e0b0a005f85f38017e10ba005f81ce8017e019e005f80708017e02f2005f82b38017e00be025f81708196a02f3001500bcc050c02f3003300bcc01cc02f3074300bcc13bc02f3053700bcc012c0a3100c1813480306167e00c1861b80306185e00c1814a80306052600c1867080306015e00c1805b80306185a00c1861580306182a00c1860780306070e00c181c6803060dc600c18373803060f5a00c183fd8030618ce00c181c180306072200c18132803060a4e00c18433803060a5200c1841b8030616ea00c18154803060c5a00c1803b81d4200ab0269002ac107c00ab0c37002ac30d400ab0389002ac0e1400ab0703002ac1ecc00ab06c1002ac0154018303830060c192401830bd70060c1014018303870060c1fac018300af0060c02dc01830c4b0060c26e418590005866e80016197e0005814780016192e0005814580016167e0005861b80016185e0005814a8001605260005861880016061e0005866f8001611e60005818180016000a00c180ec80306085600c18323803060c9600c1844180306142200c1820580306186600c1857080306063200c182a880306070e00c1829480306072e00c181c1803060d1200c1841b803060d0e00c1800f80306016e00c1802980306187e00c184e3803060a4e00c1838a80306055200c184e4803060cd200c18034803060e3a095c8002c32fc000b0c970002c2cfc000b0c370002c337c000b08f30002c3374000b02690002c0a54000b0c350002c17a4000b00050060c30940183067f0060c0e0c018303870060c30cc018306490060c331401830c030060c030402f3026500bcc332c02f303c500bcc022c02f3008900bcc2ffc02f3095f05c040306184a00c1833f80306070600c181c380306186600c1831d80306071a00c181c880306081600c181d480306185e00c185d9803060d4200c18425803060c9200c181d28030610f600c185ec803060fca00c1862380306060600c1820c80306061e00c1820f80306051600c1814a80306052600c180328030602aa00c1803480306025600c180a18030609f600c182a48030617fe00c1837780306024600c183ac80306096a00c1837280306026a00c1837e80e7a00cb0c2f0032c1b8c00cb056b0032c0a5400cb02930032c19dc00cb05890316400160bd20005866f80016197e000581878001619ba0005813480016192e0005859f80016186e0005861780016052a0005814980016003e0005803280016016e000580608001608160005821180016000a017980ea805e603ae01798324805e6187e01798619805e6138e01798668805e609da017984a0805e6033601108002c325c000b0b3f0002c30bc000b001f0002c0304000b040b0002c108c000b05a10002c30c4000b0c370002c23cc000b08f70002c0c0c000b04190002c0c3c000b041f0002c0a2c000b0cc50002c172c000b02650002c3344000b0ccb0002c30cc000b0b7b0002c18ec000b06a10002c21ec000b03a90002c0e94000b000500bcc055402f3014300bcc152402f3027500bcc1bbc02f3012300bcc12d402f3013500bcc1b2402f3039f00bcc09fc02f306fd00bcc0fa402f306e500bcc05e4036d0005837180016198a0005861b8001604ca000586658001616f60005862680016186a000581e28001606060005820f80016185e0005814a800160d02000581368001601da0005819280016001e000585bc8001612be000583ac800160a52000581af80016000a05f48007c0994001f025f0007c003c0b6b071502dac16d40e1f07390387c0bac0739) (ReplayFast.packedGroup 3 0x1ed82a4807b604ea01ed8377807b6024601ed825a807b6026a01ed8364807b6073e01ed813f807b60dfa01ed80f68142e07d2050b83728142e0a16053780db814de0d4e05378186814de04ba053780d1814de0cb60b78828cc2cfc0a330c2f028cc007c0a33025f028cc18ec0a33087b028cc30dc0a330c97028cc19240a3307eb028cc16840a33040b028cc0c0c0a330419028cc107c0a3301f9028cc0a540a330293028cc30d40a33031b028cc27040a3303c5028cc31340a330b77028cc0b840a330033028cc01dc0a3300cb028cc04ac0a330143028cc14640a6f0529029bc05e40a6f062d029bc28cc0a6f0879029bc219c0a6f0621029bc0a2409fd051980aa81466167e0519832481466186e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x111859f804460832011186178044618620111847b80446003e0111813480446083e0111861b80446192e011180fc804460516011183f38044604be01118205804460b42011180d580446186601118324804460c7601118350804460fd60111843d804460752011181d2804460a3201118088807b609e201ed80aa807b600d201ed8095807b60286) (ReplayFast.packedGroup 0 0x44600be0111805b804460606))))
def a1 : List (Nat × Nat) := [(2,0x1e20e4060027813209004001f40f2011), (7,0x2fc15502200f106682ec12008402800c405202000e804401c004), (37,0x5d004e026009e03f01e00e006002d010007c022008), (42,0x7141fc0e407083401800b704f026012008401f808403e011), (47,0xfe07883901800bb05b826012008404001f80fa07901f808003e011), (50,0x32f955038a110018008003a011), (96,0x7f03c41c80c005d02dc13c09804202000fa07901f808003e011), (136,0xfe07883901800bb05b826012008404001f40f203f018008003e011), (188,0x2f812c05f02f01760b204001f40f204d01d00c005a011), (368,0x65f2aa0714220030010007c032011), (637,0x8882000fe07903380c0052008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6890039c01cc01830c2b0060c23cc018303970060c02dc01830c3f0060c271c018309730060c14a4018307150060c149c018302a90060c191c018303830060c20dc01830c2f0060c219c0183095d0060c27240183007703a8401ce015e00738055801ce072e0073851a830fa00bf0005002fc337400bf0269002fc32fc00bf028f002fc2cfc00bf0c37002fc325c00bf01f9002fc0a2c00bf0c35002fc330c00bf005f0039c309400e7067f0039c300400e70bb30039c0e0c00e703870039c30cc00e706490039c1fac00e700c10039c044400e7007300bcc099402f30ccb00bcc0f1402f3008b00bcc022402f30bff00bcc204c170100738181801ce167e00738612801ce0cfe007381c1801ce070e00738619801ce0c7600738324801ce188e0073820f801ce186e00738617801ce052a00738149801ce186a007380d0801ce009200738019801ce019600738095801ce02f200738316801ce0e6e00738601801ce13820073803980f1202f30c2500bcc19fc02f3038300bcc0e1c02f30c3300bcc0e3402f3039100bcc102c02f30bd900bcc1f9402f309fd00bcc28cc02f3087900bcc2ffc02f3062100bcc0a2409fd0073818d801ce02860073803b801ce06060073859f801ce0832007380bc801ce00e601c185c080706000e01c1840982ffa03430c2f00d0c1b8c0343056b00d0c0a540343029300d0c157403430581031640446197e0111866e80446167e0111814580446192e011181478044619860111802f8044601820111861b80446184a0111833f804460706011181c380446186601118324804460fd6011185d980446000a011186008044604d2011180fc80446186a011181c480446070a0111812d804460d8201118006804461382011181e280446022201a1804580686011201a185ff8068610260b808088c30d402230c250088c19fc022303830088c2cfc022303870088c30cc022306490088c30dc022301f90088c1fac022309c10088c0f14022303030088c0e34022303910088c102c0223063b0088c3004022302c30088c2f64022307e50088c107c022302e70088c0a2c02230c2f0088c0a54022302930088c0444034300cb00d0c04ac0343007300d0c18b403430a3300d0c1d6c034304fd00d0c188403430bff00d0c0a2409fd007380a1801ce00ee0073818d801ce06060073859f801ce083200738612801ce0cfe007381c1801ce070e00738619801ce071a007381c8801ce185e0073831d801ce10f600738371801ce188e007380bc801ce170200738409801ce10ba007385ff801ce073a0073827d801ce019e00738364801ce0b4a0073809a801ce00e604f28088c0c6c022303030088c106402230c470088c30bc02230c250088c19fc022303830088c0e1c02230c330088c1b8c0223056b0088c19240223041f0088c30dc022301f90088c0a54022302930088c00540223062d0088c2eec0223026d0088c03b40223020d0088c1294022307f10088c093c022308650088c116c022303310088c11bc0223030700db40056063600158623800560ad600158075800560caa001582528005617020015800a8044610ba039c8060c311c01830b3f0060c30bc01830c250060c19fc018303830060c0e1c01830c330060c1b8c0183056b0060c2ecc0183038d0060c0e44018306a10060c212c0183063b0060c21ec018302690060c0b9c01830c370060c0a54018302930060c30d4018303890060c303401830a470060c0274018306e70060c1eb4018307fb0060c319c018302650060c1b1c01830b310060c0f0c018304210060c12d40183012103644017e167e005f81458017e192e005f81478017e197e005f86618017e000a005f866e8017e04d2005f81738017e186e005f80fc8017e185e005f814a8017e0526005f86188017e003e005f847b8017e00aa005f80608017e00be0111805b80446022201a1813280686199601a182908068616ee01a1862580686186601a180d080706080e01c1862c80706001e01c1802480706006601c1839b80706144e062c8007c2cfc001f0c370007c0994001f0ccb0007c1484001f0c330007c2ddc001f0c350007c0f14001f0c2f0007c0a54001f02930007c003c0383081300e0c14a4038301c100f6c18b403db00ed00f6c00240be901c1808d81bda001f05210007c30cc001f06e30007c3134001f0c350007c0f14001f0c2f0007c0a54001f02930007c2de4001f08a90007c069c001f062d0007c2ef4001f00ed00074069e01d601a7800c8129a03430b3f00d0c30dc0343026500d0c332c0343052100d0c30cc0343038d00d0c0e440343040b00d0c1a840343063b00d0c192403430bdb00d0c1f9403430b7700d0c0c0c03430c2f00d0c007c03430c9700d0c0c6c034301ed00d0c00cc0343015500d0c032c0343012b00d0c069c0343030d00d0c204c034301c100d0c14b40343074100d0c28cc0343051f00d0c1884034301a105034069e063601a7859f8069e186e01a781328069e199601a782908069e186601a781c68069e072201a782058069e185e01a7831d8069e10f601a785ed8069e0fca01a781618069e186a01a781e28069e060601a7820c8069e05ce01a785bc8069e0e2a01a783ad8069e10ba01a785fb8069e0dca01a780898069e0c4201a783648069e034e0221826f80886026a02218144812d2022701210089c044c095101ed818d807b6186e01ed8132807b6199601ed8290807b6186601ed85bb807b6186a01ed81e2807b6060601ed8617807b603da02218409808860a52022180e0808860a5a0221807680886001205f480e0c106403830c3700e0c07e4038307e700e0c0d340383022100e0c221c038304e500e0c0cfc0383034300e0407b6063601ed861b807b604ca01ed8665807b60a4201ed8619807b60c9201ed8626807b6186a01ed81e2807b6060601ed820c807b6083e01ed80fc807b6185e01ed838a807b6115201ed842e807b60dca01ed8124807b6035601ed85de807b610ee01ed81158152a035700eb00d5c15f4094d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x40a8039c2cfc00e70c370039c30bc00e702950039c30c400e7038b0039c0e3c00e70c330039c30ac00e703870039c148c00e705210039c0e0c00e709b70039c319c00e706870039c149c00e705290039c292400e702a90039c091400e703950039c315400e705510039c102c00e7064d0039c194c00e7063d0039c2ca400e7015d0039c057c00e709e505354017e186e005f86178017e052a005f85f88017e1796005f812282922000b0c970002c2cfc000b0c370002c1f9c000b02950002c0a4c000b0c310002c32fc000b0cdd0002c09a4000b0005002fc017c00e701d90039c10ac00e706470039c192c00e708830039c310c00e7040b0039c30cc00e707b30039c154400e703870039c0e0c00e7) (ReplayFast.packedGroup 2 0x22300050088c2dac02230c970088c0a2c02230b3f0088c30dc022302950088c096c02230c9b0088c014c022304790088c017c022300c10088c30cc022308710088c01cc022303870088c1484022309b70088c319c0e2900c1861b80306071a00c1837d80306072200c181ca803060aa2))))
def a2 : List (Nat × Nat) := [(2,0xf1072030013c09004001f40f2011), (7,0x4401e20e406002ec16e098048021010007d03a00c405c02000e805002200e), (10,0x88030017c0bb059027813a084027813407403000f0044010004), (47,0x1c507f03c41c20c004c81f80f801c), (57,0x32f03e01e20e4070830017c0ba05b027813208404001fc0f803e01800b8038011), (96,0xcbe1c5078838414007c), (136,0x1e20e406002e816c09e04c824010808003c808403e011), (137,0xbc02000fe07903a019c070029), (208,0x32f955038a1100180080032011), (211,0x88013c09a02000e804401c008), (213,0x554088013c09a0200088038010006)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19001ac1494006b0049001ac00dc0c7d00318617800c618620031847b800c6003e003181c3800c6110a00318291800c60a4e00318294800c6072e0031802f800c6163e0031815e800c6006200358154800d6059600358631800d6009a00358034800d600ee0035824e800d612060035801a829aa08f30b3f023cc092408f30c2f023cc30c408f308f7023cc007c08f30c37023cc0a4c08f304790254c30cc0953038d0254c19240953063b0254c1a84095306e30254c0e44095307eb0254c102c095305510254c0e54095303970254c091409530a1b0254c21ec095306df0254c14ac095301550254c05a4095306770254c31240b150479859f811e6049204798617811e618620479847b811e6186e047980fc811e6070e04798291811e6070604798343811e6088a047983f5811e608de04798122811e6138a04798593811e6084204798293811e60a5204798165811e6002e04068237c30bc08df0c310237c23dc08df038b0237c0e3c08df03950237c2fc408df05510237c1e8c08df040b0237c194c08df063d0237c32cc08df015b057a41116185e0445800f81116052a04458149811161862044581398111603aa044580eb811160c660445862d81116116a044584b581116009a07968210c2d6408e9040786178101e003e040783b58101e04f6040783f08101e0c3e0407813a8101e006a0407801b8101e0f76040782eb8101e0d06040781c08101e0dd20407847d8101e0b1e040782a78101e009a04908201c30bc08070c310201c0e2c0807038f0201c0e5408070c550201c2fc4080705510201c1e8c0807040b0201c18cc080706530201c18f4080706b90201c055415e90249812d8092600a602498060809260d0e0249861980926070e038280f6c30dc03db01f900f6c1f9c03db0c2f00f6c0a5403db029300f6c292403db0cb500f6c091403db01d500f6c075c187101e7861b8079e052a01e784dd8079e16ba0ba68039c001400e70b6b0039c325c00e7028b0039c2cfc00e70c370039c01cc03cf040300f3c099403cf01e700f6c11e403db024900f6c148403db0ba700f6c1bd4186501e7861b8079e03f201e783f38079e052a01e781218079e042201e7820b8079e14a601e7829a8079e088a01e783fa8079e03da01e7855b8079e163a01e780f3830e208070b3f0201c325c080700050201c01cc080703310201c2dac08070c2f0201c30c4080703070201c23dc080704790201c0d54080704030203c1484080f0c0f0203c3134080f0b770203c2ed4080f0c330203c1bfc080f015501704100e186e0403814a8100e136e0403863380d0a06ab00a701aac0e3406ab039101aac102c06ab055101aac0e5c06ab088501aac02bc185900a786198029e185600a780538148a0687033101a1c30dc068701f901a1c097c0687034301aac0e3406ab064901aac0e4406ab07eb01aac102c06ab053501aac154406ab024501ca40d0e185e0343800f80d0e18660343861580d0e070e0343829180d0e1956034381c180d0e0a520343845480d0e0a4e0343815e80d0e0d16034383de80d0e05520343830d80d0e0b660343809480d0e00d604ac8198c096c066300c103d940c1e186e030780fc80c1e05160307814a80c1e04860307810880c1e082e0307864d80c1e0a6a030780f680c1e1942030784db80c1e04be0307813480c1e11d20cbc812fc09dc04bf0c2f012fc007c04bf0c35012fc32ac04bf0c33012fc30b404bf038d012fc1a8404bf0391012fc18c404bf0111012fc0f1c04bf0c7f012fc013404bf0095012fc283404bf0835012fc14b404bf0617012fc182c17d1011181c680446072201118371804460d420111861780446003e0111814a804460526011181c1804460a4e0111847580446106e0111802682dd200e700050039c2dac00e70c970039c0a2c00e70b3f0039c30dc00e700730088c099402230111012fc11e404bf0249012fc148404bf0ba7012fc1bd418650249813280926186e024980fc809260fce0249814a809260dce024984db8092618ce024983888092608060249838a8092610760249841c80926070e024983f68092618660249832481faa04570c310115c2fc4045703970115c091404570b730115c154408150111861b8044603f2011183f380446052a011181218044604220111820b8044614a60111847a80446088a011183fa80446193a011180f680446156e0111858e8044603060111841f80d5200e701110039c001400e70b6b0039c325c00e7028b0039c2cfc00e702210039c11e400e7022b0039c01cc049308850124c02bc1859007385b5801ce049200738619801ce00e605208124c2cfc04930c2f0124c007c04930b6b0124c0e34049306490124c18ec049306a10124c0304049303910124c066c049306df0124c056c049301550124c31fc049304f10124c0e0c0d0d0073859f801ce186e00738633801ce052a007384db801ce16d600738145801ce185e00738619801ce18560073803980926070e0249829180926058e024984ff80926070602498293809260a520249815e8092600a2024980268092600d60249803d8092612ee09a68115c30bc04570c310115c23dc0457001f0115c30dc045701f90115c2fc4045703970115c2edc04570bb90115c2ed40457005f0115c2714045705510115c029c04570a5b0115c16e404570be30115c102c045705850115c01340a790221861b8088603f20221814a8088604860221820b8088603da022180e08088604d202218474832ea03db047d00f6c23a4174d01c1861b8070603f201c1810880706048601c1814a80706082e01c1864e80706030601c1823a8070604f601c1861780706149201c1800f80706136e01c1846680706194e01c181c6807060d4201c1837180706072201c18205807060aa201c181ca80706143601c182958070601d601c180bc80706070e01c1863f80706185a01c1802880706009a01c18505807060f960bcc80bcc18c402f3001f00bcc0e0c02f30c7300bcc1a1c02f3083700bcc01340ba5) (ReplayFast.packedGroup 3 0x46f8122811be138a046f859381c5200bf0c2f002fc30c400bf08f7002fc315400bf046f002fc09cc00bf09450319400d6167e003580f6800d60492003585b5800d6185e0035801a8017e08fe005f860d8017e0a42005f85da8017e16f6005f839f8017e1866005f82788017e071a005f831d8017e0d42005f80aa8017e15320390801ac2cfc006b01ed001ac0924006b0b6b001ac30dc006b01f9001ac1b9c006b0479001ac09a4006b0cb9001ac2034006b07fb001ac319c006b07eb001ac00c4006b0c33001ac0e34006b06a1001ac0e44006b040b001ac0e94006b0551001ac0e54006b0397001ac0914006b0a1b001ac02d4006b0421001ac14ac006b0c1f001ac09ec006b0207001ac13c4006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358039800d603ce0035861b800d60fce003580f6800d6006a005f81328017e0456005f82378017e1866005f84388017e00be05208237c30dc08df038d0237c1bd408df03910237c0e5408df055102054017e167e005f861b8017e0fce005f864b8017e04ca005f81158017e0492005f80fc8017e070e005f82918017e0706005f83438017e00be) (ReplayFast.packedGroup 0 0xd6167e00358145800d6192e00358002800d616d6))))
def a3 : List (Nat × Nat) := [(24,0x6340e283f81e20e4070830016c0b105782b015009e04c81f00f203f018008003e011), (26,0x7883901800b604f026412008404001e403e011), (57,0x7883901800ba05b027812008404001e403e011), (83,0xcbc0c005d02d807e01f), (136,0x32f97e038a0a804f026007c03b018008003e011), (188,0xd625f806a02b015009c02a014009e03e010007c022004), (224,0x7141fe0f107203841800ba05b02bc13c09904802100f803e018008003e011), (243,0x7141fe0f807883901c20c005d82400f802e), (272,0x7141fe0f807883901c20c005d02d813c09904802100f8030017008003e011), (277,0x1c507f03c41dc0e106002c00fc07c), (292,0x1c5078838418009c03e008403e011), (303,0x1c507083641800ba05b02b015009e04c02400f203e018008003e011), (387,0x38a0ff07883901c20c005d02d813c09804802100f807901800b803e011), (408,0x1c5078838418009e04c02400f8021), (417,0x38a0f107083001740b605602a013c09804801f00f205e01f00c003e011), (426,0x3f81800ba05b027807e01f), (513,0xe283f81f80c004001f00f203e01800a4040011), (515,0x65d2e807141fa0e106e817807c03c01b80c005202000f807402200c), (528,0x4001fa0e106f03701a0099), (546,0x7141aa0c004200f806e030010007c03a011), (567,0xcbe1c5078838416007c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x395003dc091400f709c5003dc2c9c0e290047859f8011e185e004786188011e0716004781c78011e0aa2004782058011e0ca60047831e8011e19c6004784df8011e02b609308021c2cfc00870c370021c07e4008707e70021c30bc008702950021c30cc0087038d0021c1924008706a10021c0e44008707eb0021c102c008703a50021c1544008703950021c091400870a1b0021c1084008703250021c14ac0087027b0021c081c008707e10021c1494008709a50021c0a24008702350021c08dc008703970021c1f64008702230021c113c008701e90021c246c0087030b0021c121c00870c2d0021c02bc0087004303c14000e167e0003864b8000e000a0003801a8000e00d60003820f8000e16d60003861b8000e185e0003814a8000e070e000382908000e0706000383738000e00e60003803d8000e04d2000383d68000e0ff6000386338000e0a4e000382948000e0582000380018011e048a004785248011e0d0e0047800b8011e008e0119808c80696185601a5818180696063a01a580dc806960dca01a580d480696143201a5840580696047601a580d281f6202330245008cc30dc023301f9008cc0e3402330649008cc1a84023304f1008cc0e44023307eb008cc0124023303a5008cc10840233027b008cc081c0233063f008cc00dc0a490047800b8011e185e004786188011e11ee0047800f8011e015e0047802380466072e0119858f8046618c60119802480466009a011980348046600ee01198306804660b660119838380466053605968001c0e1c00070b3f0001c30dc00070b6b0001c1484000706e70001c09a4000707fb0001c149c00070c670001c14a4000702a90001c01cc0007006b0001c107c00070c2f0001c30c40007038b0001c0e3c000703950001c315400070bf10001c1544000700af0001c102c00070bab0001c1934000706530001c338c000706b90001c06e4000700690001c01dc0007035f0001c1c74000705fd0001c000c02330585008cc046403cf04fb02b3401ee167e007b8617801ee1862007b864b801ee006a007b8002801ee16d6007b8290801ee00e6007b847b801ee070e007b81c1801ee00d6007b800f801ee186e007b80fc801ee0fce007b814a801ee0526007b80f3801ee048a007b84e2801ee164e007b8524801ee0a4e007b8294801ee0d0e007b8160801ee0552007b8165801ee002e007b80f6801ee00f6035780e180d5e09da0357832680d5e0ca20357824780d5e00920357802680d5e00d20357803b80d5e12ee0ab480f6c30dc03db0c2f00f6c0e3403db064900f6c1a8403db06e300f6c0e4403db07eb00f6c05e403db0a1b00f6c03ac0a55007b8343801ee0596007b8617801ee003e007b861b801ee1862007b8615801ee194e007b852d801ee0b72007b813d801ee00a2007b8026801ee00f601ed8210807b612ee01ed82c4807b612ae07ea80f3c30dc03cf06e700f3c30bc03cf0c3100f3c0e2c03cf038f00f3c0e5403cf0c5500f3c2fc403cf040300f3c154403cf07a300f3c2f8403cf040b00f3c1bc403cf063300f3c194c03cf063d00f3c14a403cf0af500f3c055415cd0073861b801ce03f20073814a801ce04860073820b828d200d70c370035c30bc00d702950035c014c00d702490035c338c00d70a490035c102c00d702450035c0e540aa100358002800d616d60035859f800d6186e0035864b800d603f20035861a800d607120035801a801ae184a006b833f801ae188e006b860c801ae174a006b85be801ae0706006b8122801ae138a006b8593801ae070e006b85a5801ae17fe006b85c0801ae0d8e006b8619801ae0fd6006b8046801ae071a006b8350801ae0182006b81c8801ae04b6006b8035801ce18020073829a801ce0342007384fe801ce04ee00738019801ce17ea007382df820d200d7025b0035c30bc00d706e30035c15ac00d7038d0035c023400d7027d0035c30dc00d702530035c286c00d70c290035c14ac00d702cb0035c019400d700eb0035c2bbc00d70a670035c01a400d7012b0035c0b9400d7070d0364400d6000a003585b5800d6192e00358145800d6167e0035861b800d60fce00358617800d6186200358039800d603ce0035847b800d6006a006b8198801ae00d601ed8132807b6045601ed8237807b6186601ed8438807b6070e01ed8291807b60a4201ed81c1807b6024a01ed8373807b606ae01ed83de807b604ba06b68035c2cfc00d70c970035c001400d700350035c0cc400d7028b0035c2dac00d700730035c079c00d70c370035c07e400d707e70035c0a5400d70c350035c01ac03db026900f6c32e403db07eb00f6c07b408f30c33023cc0e3408f300c1023cc0e4408f3040b023cc154408f30395023cc0e5c08f30245023cc2d3c08f300b5023cc0c9408f30bf9023cc0f1c08f30c1d023cc27e410cd01ed861b807b6197201ed83f5807b6066201ed80fc807b6070e01ed8442807b60a4601ed8290807b617ae01ed85f8807b6045601ed858f807b6036601ed8122807b6006601ed8454807b60a6a01ed813b8141200d70b3f0035c325c00d700050035c00d400d703310035c30bc00d70c310035c0a2c00d70b6b0035c01cc00d701e70035c23dc00d7001f0035c0a5400d702930035c30d400d703890035c0e1400d7006b00f6c30cc03db038d00f6c192403db063b00f6c1a8403db06e300f6c0e4403db040b00f6c154403db039700f6c1b7c03db087b00f6c056c03db015500f6c05a403db054f00f6c333c03db083700f6c24ec03db038300f6c009c078d006b8198801ae185e006b800f801ae186e006b80fc801ae070e006b8291801ae0a42006b81c1801ae057a006b8345801ae0f7a006b82a7801ae009e006b8026801ae00d601ed804a807b613ce01ed8468807b60d0601ed81c0807b600be01ed8122807b6138a01ed8593807b6115201ed8293807b60a5201ed8248807b60aee01ed8154807b6002601ed8374829aa00bf0c2f002fc30c400bf0395002fc315400bf0551002fc102c15bd) (ReplayFast.packedGroup 3 0x25008cc09dc0b85007b8122801ee186e007b80fc801ee185e007b8618801ee0c66007b842f801ee0fd6007b803b801ee15ae05348035c2cfc00d70c2f0035c30c400d708f70035c007c00d70c370035c0a5400d703950035c100c00d7005f0035c154400d70be10035c013400d7040b0035c271c00d709c3046d4011e186e004780fc8011e052a004781218011e082e004786618011e146a004785ad8011e0a42004785b1830ca00070b3f0001c30bc0007001f0001c00d4000700050001c2dac00070c370001c325c000701f90001c1f9c0007006b0001c010c000703870001c1484000700030023c01cc008f02650023c332c008f07ad0023c08ac008f046f0023c09a4008f0c2b0023c011c00f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a586188069611ee01a5800f80696186e01a580fc80696052601a581628069600f601a5820580696106e01a582a880696072e01a5808c8069602aa01a580348069609f601a5843180696111a05a6808cc30bc0233001f008cc30dc02330293008cc30c402330853008cc16040233053b008cc255c02330013008cc1fac02330401008cc14d40233) (ReplayFast.packedGroup 0 0x1a58122806960d1601a5816180696185e))))
def a4 : List (Nat × Nat) := [(1,0x3c41c80c004f026412008404001e403e011), (26,0x1e20e406002d813c09004202000f2011), (33,0x18d41e20e4070830016e09904202000f801f), (35,0xe283fc1f00f107203841800b704f024010802e), (47,0x38a11007e03000f8030010006402200e), (53,0xba00fe07e03c41c80e106002dc15e08003e01e407c030010007c032011), (57,0x7141fe0f1072038416e0af), (61,0x1ac038a0fd07883841800af04f026012004801e00c005a029010006402200e), (140,0x2aa0714220100070834018009e04c02400bc04801f00c005a02000f8064022008), (210,0x174038a0fe07e83c41c20c0057827813009004001e409003e01d80c005a029010007c022008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd861880336071600cd81c78033600da00cd81c8803360ca600cd81c680336185600cd863c80336000a00cd81cb80336163600cd82b380336125a00cd8458814a200db02e70036c2cfc00db0c370036c07e400db0c2f0036c0a5400db02930036c102c00db05a10036c154400db03970036c001400db0c2b0036c18ec00db06a10036c21ec00db0a990036c212c00db016b0036c05b400db06b50036c1cd400db05e10036c104400db02770036c18b400db01350036c045c00db07f10036c09ec08bd0005861b8001603f200058617800160592000584618001602720005813b800160b8e0005813d81fc200070b3f0001c30dc00070c970001c07e40007028b0001c30bc000702950001c0a4c00070c310001c001400070b6b0001c000c00db02ef0036c076400db02f30036c10ac00db06470036c192c00db08830036c220400db0c390036c30fc00db040b0036c167c00db05a10036c30cc00db07eb0036c091400db09c50036c0e1c00db05270036c0e0c00db02c10036c1a2400db08370036c1a0c00db001f0036c00d400db07150036c14a400db02a90036c068c00db03310036c101400db05350036c22a400db08670036c272400db02770036c116c00db095d0036c01a400db00770036c00cc00db04e30036c14c400db001b0036c033400db04ad0036c123400db03fd0036c104400db02b30036c235400db006d02774068e186201a383238068e0c9601a386198068e070e01a381c18068e106e01a383448068e052a01a381498068e03b201a382158068e187201a381228068e110601a384408068e074a01a3861b8068e0fd601a380fc8068e185e01a385248068e084201a381248068e0d0e01a3813d8068e040e01a384e48068e002e01a382928068e009201a38421818fa006b0229001ac0c8415e1000380028000e16d60003859f8000e186e0003864b8000e03f2000381458000e052a000381498000e186a000381c48000e006a000380238000e000601a385d98068e184a01a3833f8068e188e01a385d28068e16fa01a381c18068e048a01a384e28068e164e01a381c38068e169601a385ff8068e170201a383638068e186601a380468068e071a01a380608068e072201a3812d8068e00d601a386008068e088201a380d08068e000e01a384fe8068e03d201a3803b8068e09f601a383168068e11120c0c8035c30dc00d707eb0035c0a5400d70a1b0035c108400d703250035c1f8400d709ed0035c269400d701dd0035c1b9400d702370035c1fb400d701f103ec4000e167e000381458000e192e000380028000e16d60003801a8000e008e0003861b8000e03f2000386178000e052a0003861a8000e186200038001801ae0662006b847b801ae00d601a386198068e071a01a383248068e018201a382378068e072201a383f58068e088201a381328068e081601a382a88068e072a01a381cb8068e048a01a3829a8068e034601a5813480696015e01a5861680696138201a585a980696169e01a581e28069616ee01a58433814b203470c3300d1c18ec0347038d00d1c0e4403470c2f00d1c21ec034706e300d1c1a840347064900d1c007c0347029500d1c0a4c03470c3500d1c0e240347038500d1c1b7c0347015b00d1c05540347016900d1c333c0347093b00d1c313403470ad900d1c07a41859006b859f801ae192e006b8002801ae0006006b8198801ae185e006b800f801ae0516006b85b5801ae006a006b8023801ae186e006b80fc801ae0fce006b81c3801ae0a42006b81c1801ae0d16006b80358068e04ca01a386658068e0f5a01a381158068e08de01a381348068e185601a3803d8068e048a01a384e28068e164e0714803dc30bc00f70c31003dc0e2c00f7038f003dc0e5400f70c55003dc154400f7040b003dc193400f70653003dc18f400f70aa9003dc056c137d006b8001801ae070e006b81c1801ae0d16006b8161801ae167e006b861b801ae000a006b85b5801ae0a42006b8373801ae192e006b8198801ae0516006b801a801ae008e006b80fc801ae185e006b814a801ae0526006b8035801ee04d2007b83fd801ee18ce007b8293801ee1152007b8433801ee099a007b8294801ee034a007b8122801ee00f601a3820c8068e060601a3818e8068e03ce01a381078068e11c601a383728068e034601bd8405806f603d201bd80eb806f609ba01bd8579806f610aa01bd80de80d4a03d30c3700f4c1fac138101e783438079e0596004a80e1c30dc0387029500e1c30c40387039100e1c18cc0387039b00e1c1fac03870b4f040d401ee048a007b8345801ee0586007b8617801ee003e007b861b801ee03f2007b803d8070e081601c3841b8070e0aa201c381cb8070e015e01c386158070e17f601c383248070e0d4201c381708070e0fd601c380198070e025601c3829a8070e04ee01c3841a8070e085201c38091812da00f70391003dc01ec0387038d00e1c0b14185501a5815480696058601a5861780696003e01a5861b80696052a01a5814980696186201a581c580696071e01a581f880696072a01a585f88069600be01a585e9806960f4601a580578069600d201a5803b8069609f601a581a68069603aa01a585d580696111a01a5820680696179e01a583f580696138201a584e981ab200d700030035c0e1c00d703830035c1a2c00d700050035c2dac00d705210035c2cfc00d70c2f0035c30c400d7028b0035c325c00d700350035c011c00d708f70035c0cc400d7001f0035c107c00d70c370035c07e400d7006b00d2c0914034b09c500d2c2c9c034b052700d2c22a4034b086700d2c14a4034b01a500e1c06a4038701c300f3c079c03d3040b00f4c20dc03d3055100f4c046403d3039700f4c013403d3015500f4c236c03d3097500f4c1fac137101e7861b8079e03f201e786178079e0c6601e783288079e0fd60cd880d4c30bc0353029500d4c0a4c03530c2b00d4c2ee40353038d00d4c19240353063b00d4c1a840353062d00d4c0e44035306df00d4c05540ca9) (ReplayFast.packedGroup 3 0xcd810980336033200cd846080336102e00cd80e680336038e00cd864e80336048600cd813480336051e00cd861780336186200cd81c3803360a4600cd8066806760a4e019d80d9806761196019d808b806760816019d82a880676072e019d8002806761856019d85fd806760c76019d8350806760bc2019d80b582a62022f0295008bc30dc022f0213008bc0664022f08c1008bc06cc022f08cb008bc0c94022f0313008bc205c022f01c7008bc3274022f0243008bc07e4022f07e7008bc2944022f0aaf008bc26c4022f0193008bc1b2c022f0ab3008bc0bdc022f08bf008bc0674022f03090385403360a4600cd81c380336167e00cd814a80336186e00cd810980336033200cd84608033605ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38d00cec18ec033b06a100cec1b8c033b02c900cec0e44033b040b00cec1544033b039700cec0014033b06ff00cec21ec033b084b00cec0f1c033b016500cec05a4033b016b00cec05b4033b077300cec0e0c033b09b300cec136c033b062d00cec15ac033b027b00cec03b4033b0cc900cec111c033b01fd028f40336167e00cd861b80336052a) (ReplayFast.packedGroup 1 0xcec0a54033b08c100cec0a3c033b0c3700cec07e4033b0c2f00cec0a4c033b0c3100cec0e2c033b038f00cec30d4033b0c3300cec30b4033b))))
def a5 : List (Nat × Nat) := [(1,0x78839018009e04802000f2011), (2,0xe283c41c20d405002000fe07d03c80f8076037), (26,0x1fa0f105782b414808c), (53,0x7142000fd07203841a80d005b82bc132084), (54,0x1ac41fc0f107203841a80c005d028010007d03c80f806e029), (61,0xe283f018008003f81f007c03b010007c03200e), (102,0x63407883901c20c0057827c13208404001f40f2030), (139,0x358197438a0fc07883901c20af054827c132084), (206,0x31a87141fc0f107083781800ba05b028013208003e81e407c011), (209,0xe283c41c20c004f026410a07c01800b4052011), (212,0x7141fc0e406002e810007902400f8074030016804401c008), (225,0x6b00e284001fa0e1068030017c0bb04f0260120048), (243,0x2e8027013004f01f80e006002d010007c022008), (244,0x38a0e407083501a00bb05b82bc13a084)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d30098c0374026306930098c123c0263012b036d401fe002e007f8345801fe0102007f803f804c6010a01318507804c60a220131857b804c6089a0131814f81bca02030c2f0080c1944020305850080c00240dad00cd829080336004200cd81c380336070600cd834580336058600cd80fc803360a4e00cd825f803360b3200cd845480336050200cd822b80336117200cd803480336026200cd806e80336095600cd83278033604ee00cd82b681a1a00c300030030c2cfc00c30c370030c1bb400c302e70030c325c00c302130030c07e400c30c2f0030c0a5400c302930030c066400c308c10030c205c00c30c9d0030c09a400c302430030c0184019b074d0066c1afc019b02550066c033402030c330080c30b40203038d0080c18ec020306a10080c0b24020303910080c102c020305510080c0e5c020306ff0080c04e4020301650080c05ac0203016d0080c0264020307d10080c0d3c020305f30080c0ab40203062d0080c0b94020306b304e54033600c200cd806680406192e0101859f80406052a0101861b804060006010181098040603320101846080406070e0101829080406020201758132805d60e3201758044805d6119601758294805d6064a01758180805d609ae0175844e805d60bce06e48080c2cfc020301990080c30dc020302130080c0a54020308c10080c3274020302430080c2b6c020303870080c0e0c020306870080c1484020306ed0080c1afc020302550080c1d34020301770080c205c020302690080c30bc020302930080c040402eb052700bac05d4035b040b00d6c20dc035b055100d6c0e5c035b011f00d6c06b4037b00b900dec18ec037b084b00dec30ac037b0b1500dec05b40e9501ad859f806b6185e01ad808f806b60b4201ad8205806b6004201ad812a806b602ee01ad8187806b6186e01ad840b806b604d201ad8145806b6052a01ad8149806b6017601ad8615806b60d4201ad8371806b60dbe01ad80b0806b602da01ad82b0806b60a9201ad860b806b604ea01ad8180806b6036a01ad826b820420177011f005dc16840177040b005dc0b3c01770021005dc0a3c0177028b005dc04e4017700bb00d6c1b7c035b016100d6c0594035b016b00d6c05b4035b092700d6c12c4035b009900d6c2584035b02df00d6c0ab40cb901758617805d60a4201758010805d6070e01758618805d60716017581c7805d6072201758329805d6071a0175847f805d61856017580ba806b6034a01ad8294806b6002e087280d2c177418ed017581c8805d6071a01758615805d60a4201758617805d61862017581c5805d6071e01758329805d611fe01758326805d60042017585ef805d6072e01758631805d60d3e01758042805d60146017585a1805d60f360175815881c6a020302cf0080c0a3c02030c2f0080c0a54020302930080c040402eb040b00bac168402eb083700bac154402eb039700bac047c02eb017500d2c30ac034b063b00d2c1a84034b06e300d2c1b7c034b01610391405d6023e0175809c805d602ea01a5805c806960e9601a584258069602da04a080bac04e402eb011f00bac168402eb040b00bac008402eb00bb00bac1b7c02eb016100bac1b3c124d00bb805d805d60bc6017580a781ca202030c2f0080c008402030c310080c0e2c0203038f0080c0e440203064d0080c194c020306510080c0e34020308ff0080c30ac020300f10080c01f40203009f0080c1f0c020307a10080c26cc0203006f0200403c60a7a00f18327803c6073600f18125803c6040206e08030c325c00c30b3f0030c000c00c301990030c30dc00c302130030c0a5400c308c10030c327400c302430030c033400c30adb0030c205c00c302690030c1bb400c301f90030c1f9c00c30c2f0030c11ec00c301910030c288c00c304390030c1f6c00c302510030c05d400c302790030c1b9400c301ef0030c07dc00c3026b0030c018401e30c330078c0e3401e3063b0078c1a8401e306bb0078c0e4401e3040b0078c154401e303970078c1b7c01e3084b0078c048c01e304f70078c09dc01e300f10080c1fc40203052d0080c0814020303370080c077c020307d90080c06b4020304650080c119c0203022702174018600060061864b8018603320061859f80186186e006183768018604260061814a8018611820061840b80186019a0061864e8018604860061823d8018603220061821c8018602ea00618128801861446006183ed8018615b60061813480186070e00618290801860706006183438018600c20101838c804060112010184af814a200c30b3f0030c09e400c30c310030c148c00c309010030c0af400c30c2f0030c148400c300210030c0e1c00c303830030c30dc00c302950030c0a4c00c3038b0030c0e3c00c3019d0030c257c00c305290030c01840203040b0080c20dc020305510080c0e5c0203011f0080c234c020301610080c04cc0203050d042440186002e0061813c8018618620061848080186185e006180108018605ce0061861b801860716006181c7801860c9a00618329801860ca20061847f8018600c20101804b804060742010182c28040609d6010182f080406051a010180b581b0a012f02cf004bc0404012f011b004bc175407e9006185e08018617be006181cb801860e4e0061863180186012e006181af8018600c2065680cec148c033b052100cec0e1c033b052700cec1664033b065700cec1d1c033b009700cec23fc096100cd864b80336167e00cd800180336033200cd861b80336042600cd814a80336118200cd864e80336048600cd840b8033604d200cd814780336185e00cd861880336038e00cd80e680336033a00cd81c3803360a4600cd80668069604ca01a580d2806f6022e01bd8465806f6081601bd82a8806f6072e01bd8002806f6185601bd85fd806f60c7601bd8350806f60bc201bd80b582a62034b026500d2c325c034b0b3f00d2c0a54034b0c3700d2c084c034b019900d2c2304034b0c3100d2c149c034b071500d2c01b41259) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f864b801fe0426007f80fc801fe0fce007f814a801fe0486007f820b801fe11ba007f803f8033604d200cd821d80336147e00cd80fb80336067200cd81a28131a00ff0b3f003fc30bc00ff0003003fc325c00ff0243003fc30dc00ff01f9003fc0a5400ff0417003fc237400ff0a95003fc148400ff0021003fc2c4c00ff0061003fc0e1c00ff0383003fc1a2c00ff02c3003fc0b9c00ff028f003fc084c00ff028b003fc1f9c00ff0293003fc30c400ff00cd003fc29f400ff040f003fc32b400ff0529003fc0a1400ff0477003fc11d400ff02cd003fc096c00ff0197003fc09dc00ff0687003fc0a9400ff0017003fc19a400ff0101003fc102c00ff059f003fc168400ff0837003fc01fc0263) (ReplayFast.packedGroup 2 0x19b0c370066c1bb4019b0a9b0066c0c7c019b00cd01ec4037e027600df81648037e0c5e00df81718037e02a204b28066c0ddc019b03df0066c0de4019b0c370066c30bc019b037d0066c0f24019b037b0066c037c019b03e101ee401fe0006007f859f801fe186e007f8376801fe051e))))
def a6 : List (Nat × Nat) := [(48,0x1e20e4060026412008404001f40f2011), (63,0x31a03fc1e20e4060024010808003e81e406e011), (75,0x19e08003f81f40ec074037014009e04d01f00b403a00c), (93,0x35895501c80d406282e810007f03e81e40c804f02280f80760300178074034011), (102,0x12587421c506f03501a00b6056828013e09d04c02100a003c), (111,0xba04001f40e806f03580f8076032), (120,0xd1065d088038414009904b014009e030014807402200e), (128,0x358197438a05802600e006002000c805002200e), (206,0xd5e63407f02d815c0a804001e40ec04f01f00c002c00e), (210,0x1ac0cba0f105b82b4152099)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b0094c04a402a3040b00a8c20dc02a3055100a8c0e5c02a3011f00a8c04cc02a3074900a8c1c7c02a308d300a8c149c02a3026100a8c14a402a3059300a8c0c6402a301b500a8c29fc1219013380b0804ce0266015183da8212202770521009dc0e1c02770c37009dc0a5402770265009dc1c6402770089009dc14a402770319009dc1fa402770a7f0192404a6167e01298617804a6070e01298291804a600fe01298011804a60a4201298010804a600c2012981c1804a60d1601298618804a60252013b833e804ee00da06868094c30c402530b3f0094c194c02530c970094c000c025300610094c0e1c025303830094c148c0253007f0094c008c025305210094c0334025304190094c1a2c02530c370094c1bb4025302130094c07e4025307e70094c30bc025302950094c0e2c025301970094c1ff402530a9b0094c06140253031b0094c07dc025304390094c12f4025302510094c0e8402530129009dc324402770529009dc1424027702cd009dc006c02770131009dc0fe40277028d009dc06fc02770305009dc1aa4027702fd042a404c6185e01318618804c60716013181c7804c60ca60131847f804c60ca201318326804c60042013185e0804c617be013181cb804c60e4e01318631804c600fa013185a3804c6001a04a48094c148402530c2f0094c0e2c0253038f0094c23fc025300210094c148c025303870094c0e0c0253068b0094c0b0c025302e70094c0a2c025305270094c1664025308a90094c0674025306030094c22e4025309010094c04cc0253014f0094c04a40263074304c6403360d1600cd817380336167e00cd861b8033603f200cd83f380336185e00cd861880336071600cd81c78033608f600cd85748033618ea00cd833e803360d0e00cd8152803360cf600cd8066804c6072201318329804c6071a0131847f804c61856013183c7804c60b6e013181cb804c60aa207ba8066c102c019b00910066c0e5c0aa1006d8152801b60586006d8617801b60ca2006d830c801b60202006d807b81612004700610011c0e0c0047068b0011c0b9c004700030011c325c00470b3f0011c30dc004707e70011c30bc004702950011c0a4c0047006d0011c09940047081d0011c008c019b040b0066c1544019b03970066c0244019b00050066c30ac019b063b0066c1a84019b087b0066c2a64019b084b0066c05ac019b06b50066c16c4019b05e10066c0a04019b06bb0066c18b4019b04e50066c0a1408350091814580246185e0091812d80246032e0091834380246059e0091815280246167a0091833d8024618560091831d802460d42009182a48024602da0a988011c000c00470b3f0011c30dc0047006d0011c09940047081d0011c0184004703830011c1a2c004702c30011c0b9c00470c970011c0a2c00470c2f0011c30c4004703910011c1934004706530011c18f4004706510011c04c40047038d0011c149c004707150011c11b400470c2b0011c0b2400470c790011c008c0123067d0048c1a1c012302a50048c19ec012305b70048c1eec012305510048c1f24012303970048c0fe401230a390048c03dc0b09002381558008e05920023859f8008e186e002386338008e0006002381328008e103a002383fb8008e0516002381478008e0982002380308008e0dda002381738008e192e002381098008e03f2002383f38008e185e002386188008e0716002381c78008e032e0023854d8008e063e002384648008e000a002383f68008e06520023813a8008e072e002382648008e18c6002382b38008e0b52002381ad8008e0ad6002381418008e01be002381d98008e0756002381dd8008e06c6002380668008e07ae002381b88008e06de002381b48008e077e002381b28008e0046009181d68024602e20091817e80faa00db00610036c0e0c00db068b0036c0b0c00db02e70036c0a3c00db00030036c325c00db0b3f0036c30dc00db0c2f0036c0a5400db02930036c01b4012301c70048c15fc012309a90048c319c0123067d0048c1a1c012305270048c22a4012305290048c274c012302a50048c0aa4012300170048c14ec0123087d0048c01a4012303e30048c02440a01006d8030801b60706006d8345801b6192e006d859f801b6186e006d8001801b60426006d8617801b600da013b8098804ee0816013b82a8804ee072e013b809d8054605920151800280546167a015180cb81a1a0277040b009dc154402770397009dc0e0c02770837009dc1a2c02770b3f009dc30bc02770c2b009dc18ec027706a1009dc1b8c02770a99009dc15ac02770155009dc05ac027701a1009dc17840277067d009dc0034027701a9009dc32440a5101318345804c605ce0131859f804c6185e01318618804c60722013184e1804c6071a0131833e804c60d0e01318615804c6054a0131833d804c60b6e013183dd804c60aa2013181cb804c607f601318461804c601ee05848036c018400db03830036c1a2c00db00030036c325c00db028b0036c2cfc00db0c2f0036c149c00db08a90036c04c400db040b0036c01b402770837009dc15440277025b009dc065c02770397009dc1a1c027702cf009dc0a9402770b3d009dc19ec02770c2b009dc01940277014302a4404c6070601318345804c6167e01318617804c6186201318328804c60262013b812d804ee032e013b8433804ee0d0e013b83b181612026305270098c0e440263038d0098c30ac02630c790098c0aac026302c90098c2cfc02630c2f0098c30c4026306510098c194c0263064d0098c0a2c0263046d0098c1fdc0263028f0098c1304026303830098c1a2c026302c30098c30dc026306ed0098c0b9c026302130098c07e4026307e70098c0e2c0263038f0098c0014026303970098c2c6c02630c630098c159c0263056b0098c0a0c0263013b0098c22c4026303ab0098c132c0263035b0098c14a4026303630098c0ecc026303670098c0db4026303d10098c0f5c026300df0098c0eec026300cd0098c19f4026306870098c1dbc128d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x40b0047c20dc011f05510047c0e5c011f06750047c319c011f07fb0047c14a4011f05270047c22a4011f02a90047c2a94011f00170047c1804011f087d0047c023c07c501758134805d60a46017581c3805d6186e01758376805d602a20175833a805d60a420175809d805d6014a0bb880a8c319c02a307fb038a404a6185e01298328804a6070e012981c1804a60d0e0129833e804a60d160129861b804a600da01298010804a60a4201298633804a60ff601298294804a60a4e01298454804a618ca088a8066c148c019b007f0066c0184019b03870066c0e0c019b068b0066c000c019b0c970066c2cfc019b0c370066c30bc019b02950066c30c4019b00230066c1484019b00210066c03340253) (ReplayFast.packedGroup 2 0x47c148c011f007f0047c0184011f03870047c0e0c011f068b0047c0b0c011f00030047c2cfc011f0c370047c1bb4011f02e70047c325c011f01f90047c1f9c011f0c2f0047c0a4c011f0c310047c0334011f02690047c2ba4011f067d0047c1a1c011f02cf0047c0a94011f01750047c04a4011f))))
def a7 : List (Nat × Nat) := [(17,0x2fc03f81e20e406a030016c0af048021010007d03c80f806e011), (54,0x1ac0cba1c503e81e406002000e806402200e), (71,0x31a03c41c80d406002d812008404001f40f2011), (72,0x358974038a0e407083001740a104f82000fe07d03c80f806e019), (148,0x6b032e98d038a0f107202f8138098048023810808003e81e4060011), (152,0x6b00e283f818007e01f00dc06002f016806402200c), (153,0xd6212f04001fc0f206e02780f806e019), (157,0x31a07141e20e406a02ec15c09f0480210062011), (168,0xbf00f1072033c17c0af0480238108031)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63b0011c1f9c004701f90011c2ba4004702690011c1b7c0047016b0011c212c004706ed0011c084c004700610011c2a6c004701f70011c0e0c0047068b0011c0a4c00470023003fc071c00ff09b5003fc304400ff0527003fc335c00ff075b0316401c600c200718001801c6167e0071861b801c60dda0071864b801c6185e0071814a801c6052600718618801c6070e007181c1801c60d160071803f801c600e200b98139802e603aa00b980eb802e609d200b98319802e618b600b984d0802e6109a00b98205802e60cfa00b98343802e6084600b982a8802e6151600b981cb802e614e600b98134802e6011e00b98668802e602a200b98620802e6015a05208047c0a94011f0c2f0047c0a4c011f02950047c0754011f01d70047c22d4011f056b0047c261c011f096b0047c1864011f00330047c289c12ad0071803f801c6070e00718001801c6167e0071861b801c60dda0071864b801c60426007180fc801c60fce0071814a801c600e2008f81328023e11c2008f82908023e0e32008f80448023e061a008f82948023e0602008f844e8023e044e008f84c98023e064a008f80f58023e0bce008f80fb8023e0dca008f817c8023e05ee04348038c023c00e3040b0038c154400e30b3f0038c30dc00e307e70038c325c00e300030038c084c00e3007f0038c004400e303970038c0e1c00e303830038c20dc00e300610038c1a2c00e302c30038c07e400e30c2f0038c0a5400e302930038c01c401730269005cc2ba401730afb005cc1a1c017302cf005cc0a94017300b9005dc148401770021005dc02b401770001005dc30ac01770065005dc012401770033005dc1cdc01770a270316402e6070600b98345802e6054a00b98167802e605ce00b984fa802e6125200b98294802e60a4e00b98454802e6002e00b9829d802e60ab600b98024802e6028600b9831c802e615f20a0e8038c023c00e3040b0038c154400e30b3f0038c30dc00e307e70038c325c00e300030038c084c00e3007f0038c004400e303970038c0e1c00e303830038c20dc00e300610038c1a2c00e302c30038c30bc00e302950038c0a4c00e301290038c148400e300210038c01c40173067d005cc1a1c017302cf005cc02ec01730001005c400460486001180e7821fa0003041f0000c0e0c0003068b0000c0a4c000301c50000c0c0c000300110000c0a5c000308a90000c0004023f030d008fc0d7c023f017b008fc067c0375001181c1800460d160011834380046054a0011833e80046017a0011812a800460316001184a4800460a660011800880e72017b01c5005ec0e0c017b0687005ec19f4017b0c37005ec1bb4017b0213005ec30bc017b090b005ec1214017b0529005ec0944017b0017043e402e6023e00b98152802e6004200b98161802e605ce00b98615802e60b6e00b9805c802f60c7200bd801c802f60b0e00bd836b802f6091a00bd806d802f602ae0570805dc30bc0177063b005dc1a8401770065005dc055414e500b9808f802e6054a00b98161802e605ce00b982db802e6017600b9831c802e605b600b9805c802f6109607888038c102c00e305510038c0e0c00e308370038c2cfc00e30c370038c1bb400e302130038c07e400e307e70038c0a5400e301970038c2ba400e308b30038c267400e3074d0038c1afc00e301810038c1b9400e303970038c095400e3088f0038c07dc00e30071005ec149c017b019f005ec10dc017b016f005ec0c94017b098f005ec07ac017b021b03ec401c6185e0071808f801c60b4200718205801c600e200bd8615802f60c7600bd8350802f60dc600bd82b7802f602c20a728038c30bc00e3011f0038c168400e3040b0038c0a5400e302930038c04e400e300a30038c01c4017b006f005ec1044017b039d005ec1dec017b00bd009ec04840b4d01298205804a60aa2012981c1804a6106e01298345804a6051e0129859f804a6186e012980fc804a60fce01298617804a6052a01298149804a6039a012984fa804a6125201298039804a615d20129857d804a60a52012984e9804a60a4e01298454804a6072e01298343804a6002e0129829d804a602aa01298034804a610d601298446829ca011f007f0047c0184011f02e70047c325c011f0b3f0047c30dc011f00030047c084c011f01f90047c30c4011f03910047c04f4011f008f0094c09a40251013d81c3804f60706013d8345804f60586013d861b804f60fce013d814a804f604ca013d8470804f60a42013d838c804f60112013d8294804f61922013d8180804f60cfa013d8343804f6113a013d8152804f6044e013d832c804f61326013d8140804f60736013d807b804f6144e013d8096812aa0253007f0094c0184025303870094c0e0c0253068b0094c000c02530c970094c2cfc02530c2f0094c30c40253008f0094c073c025301c50094c0734025305210094c008402530129009ec19f4027b006d0343404a6186201298329804a6185e012981c5804a6071e0129847f804a60722012981c6804a6185601298326804a6186e01298376804a60426012980cb804a611660129835f804a604aa012980c3804a60fb60129813a804a60252013d81cb804f60aa2013d8631804f60f76013d81ce804f6027a017580378028a025306530094c30bc0253038b0094c0e3c025308ff0094c0b240253064d0094c0a3c025301390094c028c025300710094c01bc025308c70094c0e740253016504d94028e092a00a380518104a019b0c310066c0e2c019b038f0066c1544019b0c630066c150c1559008f861b8023e0dda008f80fc8023e0fce008f8574804a200ff0061003fc0e1c00ff0383003fc1a2c00ff0003003fc325c00ff0b3f003fc30dc00ff0c2f003fc0a5400ff0293003fc30c400ff0523003fc01fc011f008f0066c09cc019b01d50066c075c019b06330066c2684019b084d0066c102c019b067d0066c1a1c019b05510066c0a94019b0a8b0066c0e5c019b067b0066c0494019b084b0066c21ec019b05470066c04dc0969) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd81c6800360722000d81c180036106e000d82b58003600c2000d8345800360816000d82a8800360d42000d831d800360c92000d800180036186e000d837680036192e000d81098003603f2000d83f380036052a000d814980036032e000d8574800361536000d84ce8003604d2000d80fb80036072e000d836f800361096000d843d8003602aa000d80d080036001a007f8011801fe08f6007f80c8801fe0636007f825e801fe0a56007f8075801fe094a007f8127801fe01b2007f8402801fe083605308011c2cfc004700710011c30cc004706a10011c0e34004703910011c102c004705510011c30dc00470c970011c1924004702950011c000c004701970011c2674004703970011c30bc0047) (ReplayFast.packedGroup 2 0x6c01c4001b0c330006c0e34001b03910006c0184001b02e70006c2cfc001b02950006c0a4c001b03830006c1a2c001b08370006c003400ff067d003fc1a1c00ff01a1003fc0a9400ff0049003fc00cc00ff012b003fc1e4400ff0737031640036167e000d8038800361866000d837180036185e))))
def a8 : List (Nat × Nat) := [(0,0x2fc155038a0e105d82dc13e09c04c024010803c01c00c002200e), (6,0x2fc03c41c80c005b024010808003e81e4060011), (8,0xff07883b81c80e106f035016e09f), (17,0x5f807883901800b6057827412008404001f40f2011), (56,0xc680f1072030012008404001f40f2011), (71,0x1974aa81c506a81f40f20300100074032011), (81,0x17407a03700f807603001780a803400e), (94,0xbf01c507082ec16e09f04e026813008401c00c0022008), (102,0x76a06002000fe06e032015009e03b01800bc01c004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3f0011c30bc00470c330011c1a840047038d0011c0e440047040b0011c154400470c370011c1f9c004702130011c1924004700110011c0e5c0047084b0011c0e94004706e30011c18ec004706ed0011c07e4004702950011c0a4c004701970011c2ba4004708b30011c1d34004706bf0011c09a40047039d0011c30b4004701870011c1b7c004702c90011c335c004705250011c05940047016b0011c05b4004709cb0011c18b40047051b03594003600e2000d861980036071a000d81c8800360816000d82a8800360516000d814780036167e000d8324800360982000d8030800360006000d864b80036186e000d814a80036186a000d80068008e04ca00238011805d60986017580ba80646078e019180c080646072e019180948064614a60191847a8328a03030b3f00c0c30cc030306a100c0c18ec0303064900c0c30dc030307e700c0c30bc0303029500c0c0a4c03030c3500c0c0e240303038500c0c05ec030300b300c0c02a4030303c500c0c20741859017b81c6805ee0722017b843d805ee1096017b8173805ee0dbe017b835a805ee02d6017b80b6805ee0502017b839a805ee0bc2017b8272805ee0c5a017b8142805ee0836017b8333805ee0c7205de80bac008c02eb000d00bac099402eb007100bac30cc02eb038d00bac0e4402eb040b00bac154402eb0b3f00bac1a8402eb063b00bac192402eb006100bac000c02eb0c3700bac1bb402eb0c9700bac30bc02eb029500bac30d402eb038300bac1a2c02eb067d00bac1a1c02eb02a500bac01fc02eb013d00bac0e5c02eb0a7300bac09a402eb015100bac05bc02eb0c2d00bac05d402f7052f00bdc022c02f7008900bdc308402f70c5d00bdc0c6402f707e900bdc29fc06490175831d805d6071a017581c8805d6185e0175843d805d60d4201758425805d6024a0175833d805d6096a0175809b81aea02df00a900b7c02b40a5d013d8132804f6186e013d814a804f614a6013d847a81c5200ff02a5003fc0a5400ff0293003fc056400ff0157003fc1cdc00ff0a2703164008e001a002381328008e00e2002386198008e071a002381c88008e0816002382a88008e167e002383248008e0d42002381d28008e0c76002381738008e00060023861b8008e192e002380fc8008e0fce002386178008e052a002381498008e186a002380cb8008e15d2002384ce8008e04d2002381cb8008e10960023843d8008e14e6002380b58008e0046007f81e3801fe0d6a007f839a801fe0bc2007f8140801fe04ee007f8316801fe09ca007f83ff801fe050a007f8104801fe083605248011c2cfc00470c370011c1f9c00470c970011c01c400470c330011c1924004700030011c07e400470ae90011c09a400470c2f0011c1a840047038d0011c0e440047063b0011c102c004705510011c0a54004701970011c2674004703970011c29cc0047016d0011c05a40047087b0011c212c004706ed0011c084c004700610011c2a6c004701f70011c09bc0047000d0011c19e4004706e30011c30d4004703830011c008c00ff068b003fc20dc00ff047b003fc0b0c00ff056b003fc061400ff031b003fc10e400ff04bd003fc094400ff052b003fc03ac00ff00e1003fc01fc027b052f009ec022c027b0089009ec3084027b0c910294401fe0aa2007f81cb801fe05ce007f8145801fe0d6a007f8416801fe05ba007f815782a82001b00710006c30cc001b038d0006c0e44001b040b0006c1544001b0b3f0006c1924001b00610006c000c001b0c970006c30dc001b0c350006c003400ff03c7003fc01fc027b00b9009ec0364027b03c5009ec04f402df00b300b7c029402df039700b7c30b402df0243046e404f61866013d81c6804f60722013d82d0804f60816013d859f804f6185e013d831d804f60d26013d8010804f60aa2013d833c804f60b3a013d8371804f60d42013d8324804f6186e013d861a804f60712013d808f804f6185a013d8094804f6072e013d854c804f602c2013d80b5804f60e92013d83e2804f6192a013d82f0804f60782013d8629804f60632013d80da829fa02530243046e4047e071a011f81c88047e0b42011f82058047e185e011f831d8047e0d26011f81558047e14be011f85428169a01b30c33006cc0e3401b30391006cc102c01b30551006cc168401b30b3f006cc1a8401b3063b006cc192401b30c37006cc1bb401b302e7006cc0a3c01b30c2f006cc30d401b30389006cc02ec01b30397006cc212c01b3087b006cc049401b300d9008fc09a4023f0c67008fc1fec023f03c3008fc1b1c023f09d3008fc0f04023f05c1008fc1094023f05a7008fc04d4023f04b5008fc05b4096500d9809280366167e00d98619803660c7600d981c680366072200d986178036610f600d9835080366109600d9815e8036605ce00d9861b80366052a00d9814980366186a00d981c480366153200d980af8036602d600d980b68036609fa00d98316803660ee600d9861680366038e00d984d48036618ce00d981e080366152603c2805dc30dc017701f9005dc0a5401770243005dc26ec152900b981c6802e6072200b98173802e6052a00b98149802e60d1600b9841b802e60cfa00b98343802e6034200b98152802e6009200b98019802e6025600b983c8802e60e6e062c803fc30d400ff000d003fc0f1c00ff02bd003fc01c400ff0c33003fc0e3400ff0391003fc102c00ff0551003fc19e400ff059d003fc2cfc00ff06e3003fc1a8400ff063b003fc192400ff0061003fc000c00ff0c37003fc1bb400ff02e7003fc325c00ff0213003fc07e400ff07e7003fc30bc00ff0295003fc0e2400ff0197003fc2ba400ff0a9b003fc267400ff0269003fc0e5c00ff0a99003fc212c00ff087b003fc001400ff0125003fc058400ff016b003fc1ad400ff0c2d003fc13f400ff04b7003fc0a0400ff01c7003fc064400ff052d003fc09dc00ff044b003fc0f1400ff0439003fc0bd400ff0021003fc1f1400ff0727003fc10cc00ff0837003fc32440785) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbf8045802fe011200bf8293802fe102605288007c01c4001f0b3f0007c30cc001f038d0007c0e44001f040b0007c1544001f0c370007c1f9c001f0c970007c000c001f02130007c1924001f000d0007c0044001f03970007c0184001f08370007c1a2c001f02c30007c008c001f067d0007c1a1c001f02a50007c01fc001f01750007c30b4001f0c2f0007c1a84001f063b0007c29cc001f00b90007c1b8c001f056b0007c107c001f02e70007c0964001f02930007c003c017f0c23005fc0124017f0033005fc02fc0323073700c8c289c05a101758617805d60d42017581c6805d607220175831d805d614e60175843d805d6109601758173805d6013a017582db805d6096a0175809181aea0047) (ReplayFast.packedGroup 2 0xf80388003e1866000f81c68003e0722000f82058003e0aa2000f859f8003e186e000f83f38003e192e000f80018003e0426000f83248003e001a000f80088003e072e000f80308003e0706000f83458003e106e000f81618003e0046000f805c8003e0cfa000f83438003e054a000f803f8003e02ea000f86168003e001e))))
def a9 : List (Nat × Nat) := [(6,0x1e20e406002d812008404001f40f2011), (7,0xbf00f1072030012008404001f40f2011), (17,0xc6a55407883901c20c005b827c13a08404001f40f2038), (63,0x65f0e285fc0fa0790100074032011), (92,0xcbe5d00e2827013008003e81e4060011), (93,0xe283fc1e20e4070835015e09f), (108,0x18d4ba20f107203841800af04f827010808003e81e406e030), (143,0x197c38a0b603e81e407c03b01b80c005e00e), (148,0x7f83c41c80e106a033c17609f), (158,0x5f80e283fc1e20e40708240108031), (183,0xc6c0b605701fc07e03b), (186,0x197c38a17e04001fc0fa07901d808003a014), (189,0x65f2e903c41dc0e4070835018a0b004e026010007f03e81e40c8054027811407c037), (192,0x31a97e41e20e4070830016009f04e026010808003f81f40f2037)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61814a8018604860061805d80186025200618290801860fee0061861580186014a00618646801860a4e0061820780186001e00618030801c60626007182f5801c60c46007180d78118a00c3064b0030c30cc00c303870030c0e0c00c306870030c30c400c302950030c0a4c00c301d90030c10ac00c308810030c191c00c302e70030c310c00c3067d0030c0a9400c3067b0030c16dc0a8d000f84418003e0856000f861b8003e0426000f80cb8003e1442000f82b68003e08ee000f84328003e0412000f822e8003e067e04c68006c325c001b0b3f0006c30dc001b00030006c084c001b01f90006c1f9c001b0c2f0006c30d4001b00610006c01c4001b0c330006c0e34001b06490006c18ec001b06a10006c0e44001b040b0006c1544001b000d0007c0044001f03970007c003c00ff00bf003fc099400ff08e1003fc0f1400ff0021003fc022c00ff0089003fc032c00ff007f0072c09a401cb00ad0072c31d401cb0c2d0072c096c01cb00d30072c030c01cb0be90072c204c170500d385d08034e10260bcc8061c18ec0187038d0061c0e4401870c2f0061c21ec018706a10061c212c018702e70061c0a2c018702950061c0a4c018702a50061c03940187062d0061c03ac018707370061c1bdc018700e70061c051c018700d30061c1694018705490061c030c01c100e58152803960c7600e581c680396072200e586178039610f600e5835080396109600e5832480396051600e5807680396144e00e58072804b6025a013580a2804d619920548803fc2cfc00ff0c33003fc18ec00ff038d003fc0e4400ff0c2f003fc102c00ff0551003fc30dc00ff07e7003fc084c00ff0649003fc004400ff0397003fc21ec00ff06a1003fc212c00ff028b003fc0a5400ff0293003fc1b7c00ff0169003fc05ac00ff016d003fc01fc026b0c05009ac2fa4026b0b83009ac1524026b0813009ac30b4026b0cd7009ac18b4026b00ed0664401fe167e007f8619801fe0d42007f81c6801fe0722007f8205801fe0aa2007f861b801fe0fce007f8109801fe0c92007f8008801fe072e007f8617801fe0c76007f836f801fe02da007f80b5801fe02d2007f80b0801fe02aa007f843d801fe1096007f82d0801fe052a007f8149801fe186a007f809a801fe185a007f83a6801fe04b6007f803f8059e0d0e016786248336a026b02c3009ac0e34026b0391009ac102c026b02e7009ac335c026b05f3009ac18b4026b0285009ac03dc026b04e5009ac0a040c8900cb86198032e071a00cb81c88032e109600cb82058032e075200cb82d08032e074a00cb83768032e042600cb80cb8032e15d200cb83a68032e0d7e00cb81348032e185a00cb812a8032e030e00cb84478032e0dbe00cb81648032e19ae00cb82928032e03ee00cb80b28032e0a5600cb84778032e03d6039e805fc2cfc017f0c33005fc18ec017f038d005fc0e44017f0c2f005fc102c017f0551005fc30dc017f07e7005fc084c017f0649005fc0044017f0397005fc21ec017f06a1005fc212c017f03a9005fc1684017f03a5005fc1b8c017f01f9005fc0a2c017f0295005fc0a4c017f0c35005fc02fc019700b90065c059c019702690065c31d40197025b0065c064401970c2d0065c032c026b0c45009ac3014026b0065009ac0554026b0143009ac1524026b06ef009ac048c026b018d009ac12d4026b07c1009ac04d4033f06fd01cf4032e167e00cb83248032e18ea00cb812d8032e083e00cb83508032e0c7600cb861b8032e0dda00cb83f38032e185e00cb814a8032e052600cb861a8032e071200cb80cf8032e078a00cb80108032e035200cb86248032e054a00cb8065806b601d606188065c18b4019700cb02ae406a6167e01a98617806a6004201a98161806a60c9201a9863a806a604b601a9820f806a6071a01a981c8806a60d4201a9831d806a6186e01a98376806a605ce01a98147806a60fce01a9814a806a6052601a9861a806a6071201a980d0806a600d201a9803b806a600fa01a98095806a6028601a98065806a6035201ad8409806b613a601ad83e8806b60b7a01ad809b806b60c7204b680d4c18ec0353038d00d4c0e4403530c2f00d4c21ec035305a100d4c102c0353064900d4c1a84035303a500d4c0b9c03530c3700d4c0f040353011300d4c2d9c0353078b00d4c242c0353018d02924032e028600cb80958032e01c600cb8065806a6071a01a981c8806a610f601a98425806a60b4201a98205806a60a5601a98316806a610ee01a98076806a6146601a98664806a603ee01a98310806a603c2051e80cfc27d4033f092900cfc0f0c033f06c700cfc0f04033f075f00cfc001c033f062d00cfc006c033f075100cfc01dc0a75019181738064607120191805680646013a019181e28064613ea01918494806460786019181e080646116201918160806460b4e01918090806460226019180b5812d202cf0b3f00b3c30cc02cf00b900b3c18ec02cf038d00b3c0e4402cf0c2f00b3c21ec02cf06a100b3c212c02cf05a100b3c102c02cf06e300b3c192402cf0c3700b3c30d402cf06df00b3c055402cf016100b3c05a402cf016700c8c30b40323074d00c8c096c0323019100cfc3114033f056b066d4064602aa019180d08064600fe0c4880b3c2cfc02cf06a100b3c30bc02cf038d00b3c0e4402cf064900b3c18ec02cf06df00b3c05b402cf016b00b3c05a402cf016700c8c0584032300b900c8c21ec0323084b00c8c102c032306e300c8c0a2c03230c3700c8c0a540323029300c8c30d403230cd700c8c18b4032300ed00c8c0644033f0c4500cfc3014033f056b00cfc33240a91019181c4806460eb6019185198064607820191849380646125203c4805fc30cc017f038d005fc0e44017f084b005fc1684017f040b005fc084c017f0c35005fc0e24017f0385005fc065c017f0ae9005fc1d34017f0269005fc0734017f0c2d005fc1b7c017f03c5005fc335c017f0161005fc059c017f0a9f005fc18b4017f0927005fc28cc1275) (ReplayFast.packedGroup 3 0xbf8615802fe145200bf833a802fe0dbe00bf80b0802fe118a00bf8132802fe0e3200bf81898188a011700a90002401fe0c96007f8619801fe070e007f81c1801fe0d0e007f8092801fe1862007f8414801fe0c8e007f8617801fe10f6007f814a801fe0526007f80ec801fe0856007f8440801fe1096007f8621801fe0cfa007f8152801fe1516007f833d801fe096a007f809b8151a00e308830038c192c00e302950038c0bbc00e301970038c179400e30c2b0038c02a400090061859f801860c9600618619801860a460061812380186185e00618618801860c8e006181c38018607060061841b801860ad60061814580186051e006184418018609820061841480186186e006180fc801860fce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61812380186167e0061861780186186200618323801860c960061861980186070e006181c180186106e006182b5801860816006182a8801860b420061814a801860526006180ec80186085600618440801861106006184148018600060061864b80186186e006182918018600c2007181cb801c610f600718038801fe00fe00bf80cc802fe0116) (ReplayFast.packedGroup 0 0x186001a))))
def a10 : List (Nat × Nat) := [(6,0xf1072030012008404001f40f2011), (7,0x1c508003fc1f80f807703b41c20d005d027c13a085), (48,0xf1072030016c09004001f40f2011), (69,0x7141e20e106a028010007f03e81e4076037), (97,0x197c38a08003f81f40f202000e806402200e), (105,0xf107203001760b704e00b005001c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8152800ee057a003b8371800ee185e003b814a800ee0526003b82b5800ee00ca003b8024800ee0066003b8071800ee144e003b825d800ee0c5a003b8200800ee01d6003b8067800ee01c2003b8434800ee0d76003b801d816ea01cf01250073c30bc01cf06a10073c0e3401cf03910073c212c01cf063b0073c21ec01cf0c350073c0e2401cf03850073c177c01cf06870073c312401cf0ba10073c068401cf00070073c00cc01cf01550073c01a401cf059b0073c13ec01cf06df0073c12d401cf00930073c1b2401cf04730073c04fc0c7100e58617803960d4200e581c680396072200e584258039604ca00e5831d8039610f600e5837180396052a00e5814980396070600e58343803960d1600e5841b80396058600e58152803960ad600e5803280396009200e580198039601c600e58513803960c5a00e5807580396019600e5829780396097600e5820080396019e00e580708039610d200e5835d80396007605ba8065c01dc019702650065c06c4019701b30065c14a4019705270065c22a4019702a90065c0b2c019706ad0065c13ec0b4d00bf864b802fe000600bf8006802fe005200bf859f802fe04b200bf8038802fe16d600bf861b802fe03f200bf8617802fe052a00bf8618802fe186600bf81c3802fe0a4200bf8291802fe070600bf815e802fe0d0e00bf8345802fe0cfa00bf8152802fe017e00cb82eb8032e0aa200cb83418032e072a00cb81c08032e048a00cb855b8032e138a00cb85938032e04ca00cb82938032e115200cb82948032e055200cb800b8032e059600cb843e8032e0a7600cb81508032e009200cb80348032e00ee00cb83748032e120600cb8538829aa017f0c97005fc000c017f000d005fc00a4017f0c33005fc0e1c017f0383005fc19f4017f0687005fc148c017f02bd005fc2dac017f0521005fc2cfc017f0259005fc01c4017f0c37005fc07e4017f07e7005fc30bc017f0295005fc30c4017f040b005fc1944017f00bf0065c0e54019702450065c2adc019709c50065c2c9c019702650065c149c019708a90065c14a40197088b0065c2984019700770065c0a0412e100bf859f802fe185e00bf8618802fe081600bf8328802fe0c7a00bf8329802fe0c9a00bf864b802fe000600bf8006802fe005200bf8619802fe070e00bf81c1802fe0cfa00bf8345802fe0d0e00bf85b5802fe04b200bf8038802fe00c200bf8291802fe024a00bf815e802fe0a4200bf861b802fe0dda00bf814a802fe052600bf81c5802fe071e00bf8631802fe0ad600bf803f802fe185600bf80e3802fe135200bf80a8802fe18ce00bf8293802fe10be00bf8294802fe009200bf8165825ba00ff03f1003fc1e8c00ff0563003fc155c00ff0543003fc1a2c00ff02a5003fc02a400ff02ab003fc255400ff05d1003fc056400ff05f70379401c6186e007180fc801c6052a00718149801c603aa007180eb801c6169600718122830e200c30c370030c1bb400c302130030c018400e3091f0038c066400e308250038c2e9c00e301d105f840186186e006180fc801860516006183f380186052a0061861a8018600c200718619801c6071a0071831d801c6018200718237801c607220071812d801c604ca00718205801c60b42007182a8801c60752007181ca801c6072e00718122801c6168a007185b6801c6017600718616801c613f200718207801c612b6007181e2801c616ee00718626801c6177a00718111801c60a52007180d0801c6073e0071803b8280a00c30c370030c07e400c307e70030c30bc00c30c310030c0e1c00c305210030c148c00c303830030c02ec00c302bd0030c1a1c00c3067d0030c2fc400c303970030c08ac00c302450030c271400c305510030c099400c301b10030c2c7c00c305270030c22a400c3040b0030c14a400c300770030c25c400c306510030c0a0414c10029859f800a6186e00298376800a616d600298109800a603f200298145800a60fce00298617800a6052a00298618800a60716002981c7800a607e2002980cb800a6134200298574800a6133e00298060800a6133a00298134800a6072a002985d3800a6175200298619800a617e2002982a8800a60f46002982bf800a6057a002981c3800a6024a00298205800a61756002981c1800a60c9a00298329800a60c7a00298534800a6138600298155800a61652002982ed800a60ac6002982a1800a60a4e002982e8800a602ba002980af800a602c6002980b2800a6165600298128800a60052006184fd8018608720061828b8018604ba0061812a801860282006182288018604c204128006c325c001b0b3f0006c30dc001b00030006c084c001b07e70006c0a54001b0c310006c003400c302ed0030c191c00c308830030c102c00c305510030c018400e300110038c0e5c00e30071003fc01fc017f0199031a401fe0c96007f8619801fe070e007f81c1801fe0d0e007f8618801fe1052007f8323801fe185e007f843d801fe052a007f8149801fe03b2007f8215801fe1102007f8425801fe106e007f8205801fe0846007f861b801fe1886007f833e801fe054a007f8545801fe14e6007f8134801fe00fe00bf8615802fe017e00cb84b48032e04ca00cb86308032e0a4200cb80b982bf2017f02a5005fc0b9c017f0293005fc0124017f0033005fc04ac017f0737005fc1e4412b9007f8173801fe013a007f82db801fe096a007f80918151a00e30b3f0038c30c400e308290038c191c00e30c2f0038c102c00e305510038c30dc00e307e70038c084c00e308830038c004400e303970038c21ec00e302950038c0a4c00e301d90038c10ac00e308810038c212c00e3064b0038c30cc00e302f10038c0bbc00e3028f0038c07e400e3028b0038c095c00e301970038c288400e305e50038c26f400e30c430038c30ac00e305210038c0b0c00e302c90038c02b400e305710038c1db400e30cd70038c059400e3016b0038c05b400e3027b0038c257400e309cb0038c120400e306b30038c09540ea9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc370014c1bb400530c970014c09640053000d0014c01c400530b6b0014c084c00530c2f0014c30c40053038b0014c0e3c005303f10014c00a4017f0061005fc0a44017f00bf0067c247c019f01990067c2094019f03950067c3154019f0ba70067c2ea4019f0bc90067c0304019f0a290067c09a4019f05510067c1e8c019f02bd0067c0494019f0c330067c30ac019f040b0067c0e1c019f02ab0067c0e44019f064d0067c194c019f063d0067c1944019f01170067c15ac019f05630067c26fc019f05430067c149c019f05d10067c0554019f015d0067c057c019f01650067c0944019f0b2b0067c03c4019f092d038a402fe167e00bf864b802fe000600bf8006802fe16d600bf812c802fe00e200bf8014802fe00c200bf8617802fe186a00bf81c4802fe017e00cf81c68033e0c7600cf83508033e018200cf82378033e072200cf843d8033e04b600cf81328033e109600cf80728033e078e00cf81e28033e024a00cf80d88033e036600cf80738033e019e00e1834580386188a00e185c18038617d200e183638038600ca00e181658038602aa00e180348038600ee00e1809580386096a00e1838680386117a06c88067c30bc019f06a10067c0e34019f03910067c212c019f063b0067c21ec019f02950067c0a4c019f0c350067c0e24019f003b0067c20dc019f0c4f0067c0f0c019f06c70067c001c019f09fd0067c005c019f02cb0067c18b4019f053b0067c01dc019f04fb0067c1ab40d91) (ReplayFast.packedGroup 0 0x5300030014c2cfc0053))))
def a11 : List (Nat × Nat) := [(6,0x78839018009004001f40f2011), (20,0xf1072030016c09004202000f2011), (29,0x32f955038a079037017806e0300100074032011), (48,0xe283c41c80e106a030016c09f04e024010807e03e01e405c011), (56,0x7141e20e106a83000f801e), (63,0x1da8e046af2e802d813008003f81d80c805402780ec0700370100074022004), (101,0x1ac4bf011107882c415e09804802000fe079032013403a011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30027c0014009f0b9d0027c0b3c009f000d0027c2e5c009f041d0027c0a3c009f0b3f0027c315c009f064b0027c325c009f028b0027c30bc009f0c350027c0e24009f03850027c2e2c009f07ab0027c1104009f06c10027c19ec009f0ca50027c1aec009f0b8d0027c04dc009f00fb0027c02d40b8d0005800180016001a000585cb80016083a0005814780016167e0005862b800160c960005832480016186e0005864b8001603f200058145800160fce0005814a80016009e000580cd80016196a00058652800161736000581aa80016000a0b8c8027c000c009f000d0027c2e5c009f041d0027c315c009f038d0027c0e44009f0b3f0027c1b8c009f06a10027c192c009f063b0027c1924009f0c5f0027c30dc009f0c970027c07e4009f0c2f0027c013c01670b8d0059c02d401670a830059c32dc0167015b03cb4013e0006004f820e8013e001a004f85cb8013e1716004f80138013e167e004f862b8013e0d42004f81c68013e0722004f86178013e0c62004f862f8013e0dc6004f84108013e057a004f81478013e0816004f861b8013e192e004f83248013e0fd6004f83258013e0c76004f85c48013e0fca004f80fc8013e0516004f83f38013e186a004f81c48013e070a004f81218013e1932004f865e8013e0e56004f81348013e04ee004f83cb8013e0b9a004f83088013e009e00b3804a802ce025e00b3812e802ce0db200b3814c802ce0f0a00b38322802ce0c4200b381af802ce051200b38140802ce03c604688006c000c001b041d0006c0b9c001b0c570006c0e34001b03910006c102c001b0b3f0006c30dc001b0c970006c1924001b07eb0006c1a84001b064b0006c18ec001b0b890006c0a2c001b0c2f0006c0a54001b02930006c1bb4001b000d0059c2e74016702cf0059c02cc019701990065c209401970c9d0065c09a4019702430065c2e340197008b0065c2a0c01970b9b0065c058c0197016b0065c05b4019701c70065c1784019705490065c2e640197062d0065c1e34019700630550402ce001a00b38001802ce083a00b3862b802ce071a00b381c8802ce081600b38346802ce070600b381c3802ce167e00b38371802ce0c9600b3831d802ce171200b383f2802ce18be00b3864b802ce185e00b3861a802ce071200b385c5802ce005200b385c6802ce10f600b380c0802ce04ca00b3806c802ce173200b38315802ce016600cb809982c2a00530c570014c19240053064b0014c130c0053041d0014c0a2c0053028f0014c1304005306e30014c317c00530c370014c30bc005302950014c02ec005301290014c2e6400530b9b0014c18ac005300a50014c047c005302650014c294c005308f5065140036167e000d80018003618ae000d832580036186e000d837680036083a000d815e80036071a000d81c8800360816000d82a880036192e000d8324800360fd6000d8350800360c76000d80fc800360516000d83f380036185e000d814a80036032e000d857480036133a000d813480036171a000d854180036000a000d84258003610f6000d80b58003602da000d85cd800360e6a000d852680036030a000d813b800361716000d821c800360ffe000d831c8003604a2000d813d80036026e000d8270820b200070b3f0001c30dc00070c970001c07e40007027d0001c1f9c00070c2f0001c0a54000702930001c0a1c00070c310001c000c001b02590006c084c001b000d0014c2dac005300710014c00a4019702ef0065c0764019702f30065c10ac019706470065c192c019708290065c30fc01970c390065c102c01970c330065c02ec019709c50065c0914019709210065c267c019700350065c1544019703870065c149c01970c430065c1c54019705290065c0e5c019703830065c0b04019702a90065c1a1c0197067d0065c20dc0197075f0065c27240197095d0065c01a4019700770065c032c155500298006800a616d600298001800a6192e0029859f800a6186e002980148033e019e00e1848f8038613b60ba68067c2cfc019f0c370067c1f9c019f0c970067c000c019f000d0067c2dac019f02590067c01c4019f00290067c02fc019f06ed0067c07e4019f0c2f0067c0a54019f02930067c033c01c300e10071c30cc01c7038d0071c030401c7046f0071c0e4401c7025b0071c099401c7040b0071c154401c703950071c2cdc01c70c2d0071c038c01d70b770075c313401d70b7b0075c316401d700650075c0b1c01d700330075c055401d70a270075c1bfc01d7062d0075c09a401d7001900724038e185e00e383508038e071a00e381c88038e109600e3831d8038e10f600e3861b8038e052a00e3861a8038e071200e380e68038e13ea00e384948038e124a00e383988038e0a5600e38071803ae003200eb8073803ae02aa00eb803b803ae01ca00eb837f803ae0d1600eb85c1803ae013a00eb8363803ae111200eb8090812d201cf038d0073c0e4401cf0c370073c258c00c900e5815280396058600e5802480396006600e582878039604aa00e5801e80396090a00e5831c8039604a2048a8071c0e3401c703910071c30d401c703890071c0e1401c705df0071c1a1c01c70c490071c2e8401c70bcd0071c068401c706c70071c001c01c700770071c13ec111100cb80758032e070600cb86398032e019606868070c30dc01c306ed0070c30bc01c302950070c0e1c01c305210070c0e0c01c301cd0070c27d401c309290070c1a1c01c3068b0070c19f401c301510070c14a401c308a90070c0b0c01c300170070c0b2c01c3087d0070c14ec01c302510070c012401c304850070c0954141d00cf861b8033e0fce00cf812c8033e00e200cf805f8033e042600cf80088033e03f200cf814a8033e186200cf85f88033e072e00cf85da8033e179600cf81158033e17ae00cf859b8033e0aa200cf84948033e058600cf802c8033e177200cf85f18033e163e00cf81638033e000e00cf80248033e0066094e805fc084c017f01f9005fc2ba4017f099f005fc0734174d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc2f0002c1074000b000d0002c2e5c000b08210002c18c4000b00050016c2e74005b004f0016c2e34005b00b50016c2a0c005b015b0016c05b4005b07970016c1524005b00450016c00b4093d004f8027802ce000600b38002802ce173a00b38167802ce001a00b385cb802ce083a00b38147802ce18ae00b381c6802ce072200b38205802ce167e00b3861b802ce192e00b38324802ce0fd600b38371802ce0d4200b38325802ce0c7600b3862f802ce03f200b38145802ce0fce00b38617802ce186a00b381c4802ce070a00b38121802ce193200b38652802ce197600b380c1802ce04d200b3823a802ce0f2e00b3813d802ce029200b38654802ce0a2600b385cd802ce051a00b3865781172009f) (ReplayFast.packedGroup 2 0x36000a000d8001800360d1a000d81c180036070e000d859f8003618ae000d8325800360c92000d862f80036192e000d8662800360046000d816182e2a000b00030002c315c000b038d0002c0e44000b0b3f0002c1b8c000b06a10002c192c000b063b0002c1924000b0c5f0002c0a2c000b))))
def a12 : List (Nat × Nat) := [(1,0x3c41c80c004802000f2011), (2,0x7883901800b604802000fa079), (6,0xf1072030013e09d04802000fa079), (20,0x38a0ff07883901c20c005b027c13809804801f40f2010), (95,0x7883b81c20d4067830016e09f04e82100f802e), (114,0x6b1088838417c09f04701e407803b010007403200c), (115,0x65f2fd07142200f105b82bc13e098018008003a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7581c4801d6070a00758134801d6015e0075805b801d61736007585cc801d6060600758373801d60ff600758665801d618ce00758132801d6170a00758363801d600ce007585ca801d6023600758333801d6029a07d68033c107c00cf0c370033c0a5400cf02930033c074c00cf08770033c1fb400cf07a70033c224400cf01b70033c0ccc07d1004f83188013e1042004f85418013e02b605d28017c2cfc005f00030017c315c005f063b0017c0e34005f03910017c30bc005f028b0017c325c005f00050017c0a3c005f064b0017c0034005f0cc30017c2e34005f087b0017c1a84005f0b970017c18c4005f02e70017c1924005f0c5f0017c30dc005f02950017c0a4c005f0c350017c0e24005f03850017c2e2c005f002f0027c2e74009f07ab0027c1b04009f00230027c0094009f0a8d0027c0fcc009f02690027c2e64009f0b9b0027c1b9c009f07fb0027c332c009f0c670027c2e3c009f02650027c2e14009f09fd0027c032c0c59002f8001800be1716002f8161800be167e002f862b800be0c76002f81c6800be0722002f8617800be0516002f864b800be000a002f8147800be0c96002f8006800be1986002f85c6800be10f6002f8350800be172e002f8318800be18be002f8371800be1042002f8205800be186e002f8324800be0fd6002f85c4800be0fca002f8346800be03f2002f83f3800be052a002f8149800be186a002f81c4800be005a002f8541800be004a002f80ad800be02c2002f80b5800be02da002f812d800be19aa002f80178013e1382004f818d8013e093e004f85cc8013e04aa004f858c8013e1616004f80278019e04e200678033801d6171e00758409801d6170a0075844d801d6059a0075803a8021e0c42008784e58021e05be04968033c0e3400cf03910033c30bc00cf063b0033c192400cf06a10033c2a0c00cf016d0033c05ac00cf01610033c0b0c00cf087b0033c0b9c00cf040b0033c1b8c00cf06d50033c044c00cf00670043c0a7c010f078b0043c1004010f05a30043c1aec010f00c5027a4013e0586004f862b8013e172a004f83168013e041a004f807b8013e07fe004f83228013e03ea004f814081392005b0c570016c192c005b06490016c30dc005b00af0016c02dc005b0b9b0016c270417310025835080096071a002581c880096185e00258318800960dc6002584108009605ce0025831d800960c92002584188009615060025835d8009602b60025824d80096093200258012800b6008204008006c0014001b0b3f0006c30dc001b0c970006c000c001b0c570006c1924001b07eb0006c0e34001b03910006c1a84001b064b0006c18ec001b028b0006c1f9c001b0c2f0006c0a54001b02930006c1bb4001b00110006c2e34001b084b0006c21ec001b000d0016c2e74005b02cf0016c00b4009f01990027c2094009f09db0027c1d34009f06bf0027c09a4009f0b990027c2e6c009f02550027c2a0c009f01390027c1dcc009f01650027c05ac009f016d0027c0264009f062d0027c1d54009f05490027c0ab4009f06b3032e400b60006002d8006800b6173a002d859f800b6186e002d83f3800b6192e002d8002800b618ae002d8324800b60fd6002d8008800b6171a002d81c6800b60722002d8350800b60c96002d831d800b6185e002d85c5800b60046002d8539800b604d2002d863a800b604b6002d859f800b60006002d862b800b6186e002d83f3800b6192e002d8002800b60c92002d83f5800b60022002d85c6800b6001a002d85ce800b61716002d8011800b6186a002d81c4800b6070a002d83d5800b6185e002d81c6800b60722002d8350800b61096002d81d2800b60dc6002d8325800b618be002d8145800b6052a002d8149800b602ea002d85cd800b6005a004f805a8013e171e004f80598013e010e004f85c28013e1216004f812a8013e0316004f80c68013e009e00cf81ce8033e0a4a00cf83168033e01a200cf809b8033e01f600cf827c81d6a016b002d005ac098c016b0005005ac000c016b0b3f005ac315c016b0c37005ac1f9c016b0c97005ac1924016b07eb005ac0044016b0b8d005ac0034016b0b9d005ac30d4016b0389005ac0e14016b07ab005ac2e2c016b0023005ac05d4016b0b9b005ac0c0c016b064b005ac30bc016b06a1005ac0e34016b0391005ac18ec016b0a73005ac09a4016b0c75005ac0b9c016b01f9005ac0a54016b030d005ac204c016b0b85005ac032c016b0b95005ac02d4019f02190067c07cc114100cb82f88032e023600cb80a38199a016b0c37005ac1bb4016b041f005ac1fac016b01f9005ac1f9c016b0295005ac0a4c016b01d3005ac21dc016b01f7005ac1e9c016b07d9005ac2244016b0559005ac1214016b02fb0218402ce18ae00b38011802ce02ea00b385cd802ce185e00b38350802ce071a00b381c8802ce0c7600b38539802ce04d200b38161802ce0dc600b38325802ce18be00b38346802ce051600b3861b802ce052a00b38149802ce186a00b381c4802ce171e00b384fe802ce0c5a00b38027802ce121600b383e0802ce170a00b38126802ce12b205f08027c0b3c009f06490027c1a84009f038d0027c0e44009f03a50027c0954009f018d0027c140c009f06ef0027c051c0a91002d8002800b60006002d859f800b618ae002d861b800b60fce002d864b800b60c92002d83f5800b60022002d85c6800b6001a002d85ce800b6186a002d81c4800b6070a002d83d5800b61716002d8011800b602ea002d85cd800b60606002d8617800b60d42002d81c6800b60722002d831d800b614e6002d8134800b60586002d8167800b60c96002d8376800b604b2002d820f800b605ce002d8346800b6052a002d8149800b61732002d8611800b60ff6002d8470800b613ea002d8397800b6171e002d8132800b6170a002d8363800b613fa002d81f2800b607ce002d8547818b2004702c30011c0b9c0047038d0011c0e440047028b0011c05ac0047016d0011c1524004700f30011c048c096d) (ReplayFast.packedGroup 4 0x2f83d5800be0986002f85c6800be0ebe002f8165800be1096002f843d800be024a002f85c9800be0c5a002f81de800be069a002f800e800be085e002f81b0800be076e002f81b4800be0796002f81b9800be07a6002f8006800be1646002f836f800be063a002f81ec800be06ee002f8015800be07da002f81ef800be07b6002f81bc800be07aa002f81e4800be06ea002f81dd800be079a002f81da800be06d6002f8268800be09a6002f819e800be066a002f81dc800be012603ce8015c0074005702cb0015c0354005706410015c01e40911000d83638003602b2000d80ab8003602ba000d80af8003614e208d68002c000c000b0c570002c0e34000b03910002c2cfc000b06e30002c1a84000b064b0002c18ec000b06490002c317c000b0c970002c0a2c000b0c2f0002c0a4c000b028f0002c0014001b000d0015c2e5c00570cc30015c2084005706310015c2e340057087b0015c00bc00570cc50015c2e74005700750015c2a0c0057004f0015c056c005701690015c05ac0057016d0015c096c005700450015c15240057049f0015c048c0057002b0043c0944010f02d70043c0d7c010f04550043c1c04010f0b930043c031c199100758001801d6167e0075864b801d6000a0075862b801d60c9200758325801d6005e00758662801d6173a00758167801d6061e00758145801d6051e00758006801d61986007585c6801d6172e00758173801d6186e007583f5801d60d1a007580fc801d6186a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f8237800be0362002f8363800be0c96002f8266800be170a002f8132800be0182002f812d800be0c92002f83f5800be071a002f81c8800be0706002f8371800be0d42002f831d800be18be002f813e800be0516002f83f3800be185e002f814a800be0526002f8143800be070a002f8490800be133e002f805d800be1716002f8236800be173a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f864b800be03f2002f8002800be1722002f85b5800be1732002f84e2800be171e002f8160800be048a002f81ae800be06fe002f861a800be0712002f8346800be18ae) (ReplayFast.packedGroup 0 0x2f8001800be083a002f859f800be186e))))))
def a13 : List (Nat × Nat) := [(2,0x3c41c80c004802000fa079), (6,0xbf45d12aa05fc1580a801c00c005a02000e8064028004), (17,0x65f0e285fc10007f03e81e403a019), (18,0x197caa81c504001fc0fa07901f008003e019), (21,0x51026811406002d014808003a014), (22,0xe283901bc0d006002dc13a09003f80fc03e010), (23,0x7883901800b604f8240100079), (39,0xd6255406a02000fe07d032015009e03e010007c03a004), (51,0x38a0fe07c03901bc0d4068033417c0b805b82c815e084), (101,0x4001f40e804d016808003a014)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d0022c2b74008b0a9b0022c2fac008b0c070022c0ec4008b0c0b0022c07dc008b02410022c1f94008b03a90022c1a4c008b0b130022c297c008b039f0022c07ac008b03410022c26641141002f81c8800be071a002f8619800be070e002f81c1800be0d16002f859f800be185e002f8290800be0042002f814a800be186e002f8618800be0c66002f8204800be0c7a002f8376800be0716002f81c7800be07e2002f82bc800be0006002f8147800be1272002f810a800be000a002f83f3800be005e00458628801161066004581cc8011614ee004581208011604d2004580e58011616260045861580116006e00458648801161926004582948011601ea00458560801160c120584801bc0e44006f038d001bc30cc006f0387001bc0e0c006f068b001bc30bc006f0521001bc0084006f0c31001bc1664006f0527001bc22a4006f04bf001bc217c006f0281001bc01a408ad002f81c8800be071a002f8619800be070e002f81c1800be0d16002f8290800be167e002f861b800be1862002f81c5800be071e002f81f8800be0af2002f8001800be051e002f849c800be042a002f8002800be006e002f8615800be014a002e801bc2cfc006f0c2f001bc0e44006f038d001bc30cc006f0521001bc0084006f0c31001bc18f4006f0633001bc30dc006f038b001bc0e3c006f03f1001bc15e4006f0003001bc0a3c006f0939001bc0854006f085b001bc1f9c006f01cb001bc2374006f013b001bc29dc006f072d001bc2b7c006f0551001bc2fac006f0103001bc14fc0f0d002f81c8800be071a002f8619800be070e002f81c1800be0d16002f8290800be1862002f859f800be0ca6002f8319800be185e002f8002800be10b6002f81c5800be071e002f81f8800be1856002f8164800be0556002f8017800de192200378294800de0b2a003785a3800de0d460037804f800de02060037851b800de01360037848a800de023a07c88017c0e1c005f03830017c1a2c005f0c2f0017c1484005f00210017c1c5c005f05990017c149c005f08a90017c2b7c005f07090017c00cc005f00690017c01bc108d001d859f80076186e001d8376800761862001d81c580076071e001d81f8800760af2001d8147800761272001d810a8007604ae001d83f38007604c6001d80e8800760ff6001d863380076003a002f8205800be0aa2002f81cc800be14ee002f8120800be0dba002f832f800be1312002f8193800be0c92002f8263800be068e002f8619800be13e2002f83d481a52003b0b3f000ec30dc003b0c31000ec0e2c003b038f000ec0fc4003b0579000ec0a3c003b0939000ec0854003b0c2f000ec216c003b07e7000ec0e44003b0633000ec18f4003b0851000ec0e34003b0a77000ec096c003b0c33000ec1544003b0c63000ec0e1c003b03b1000ec14fc003b0787000ec040c18d10005800180016167e0005861b80016185e0005814a800161862000581c580016071e000581f8800160af20005810980016032e000584ec800161342000585ea800160732000582a8800160f460005863180016081600058323800160c9a00058329800160c7a00058428800160dda000584ce8001604d200058399800160ac6000582a1800160c4a000580b280016000a001d80e6800760e9a001d835f800761166001d85d6800761762001d812a80076073a001d8164800760272001d803780d3a000b0c310002c0e2c000b038f0002c000c000b09d90002c0e64000b07a30002c2cfc000b05510002c102c000b06530002c30bc000b03f10002c15e4000b0c370002c065c000b02950002c2684000b06470002c2674000b07330002c158c000b08510002c09a4000b063d0002c150c000b06250002c0584000b03910002c0e34000b0c330002c1934000b0c630002c2f74000b02130002c2ebc000b0005000ec2eb4003b047b000ec1d24003b013b000ec2e7c003b0aa3000ec324417c9000584ec80016175e00058618800160716000581c7800160732000583d180016167e000582a88001608160005832980016185e000581f8800160af20005861b80016032e0005814a8001613420005832380016133a00058399800160ac6000584288001604d20005831e800160a86000583128001602ca000580b1800160722000581c6800161866000581c3800160c9a00058631800160afe000585d8800161386000581558001614ba0005829380016148a0005838980016053e04008001c2cfc00070c370001c1f9c00070c2f0001c0a54000702930001c30d4000703890001c0e1400070c970001c07e4000700030002c315c000b068d0002c317c000b038d0002c1924000b063b0002c192c000b06a10002c1b8c000b03910002c0014003b0b6b000ec2e44003b00c1000ec11bc003b0b99000ec0914003b025b000ec0994003b01b1000ec2714003b0b85000ec1b1c003b0b8f000ec0b04003b002f000ec01cc003b006b000ec2e34003b0b8b000ec0114003b084b000ec21ec003b075f000ec02fc003b0b37000ec18b4003b0b9d000ec1eac003b0b9b000ec0074006f000d001bc1d9c006f06ff001bc169c006f009d001bc04840969002f8001800be167e002f861b800be192e002f80fc800be000a002f85c8800be16d6002f85cc800be138a002f85c7800be186a002f81c4800be0d1a002f862b800be08de002f80d8800be0d8e002f85c2800be04ca002f8060800be04b6002f8122800be0c92002f8350800be071a002f81c8800be074a002f83f5800be0dc6002f862f800be185e002f814a800be083a002f8017800de172e00378410800de0c6200378022800de149200378210800de1436003785ce800de04f600378103800de172a00378292800de003a0037801b801460e4200518028818fa008b025b0022c30dc008b0c570022c1924008b07eb0022c192c008b02950022c2e2c008b04410022c14d4008b075f0022c083c008b03230022c2e4c008b08a70022c0794008b07ed0022c2afc008b01ef0022c0cec008b030b0022c10540f99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc2b0028c0e1c00a305230028c148400a30b130028c0b2400a302ab0028c011400a30c910028c103c00a305290028c165400a302850028c1e4c00a306a30028c01dc00a3009f0028c1a6c089900458617801160a4200458010801160576004581c3801160b32004582938011611520045825f801160f02004583688011605020045842b8011600d205068017c000c005f00050017c0074005f0b3f0017c30dc005f06ed0017c30c4005f038b0017c0e3c005f03f10017c15e4005f028f0017c24e4005f02150017c1f9c005f0c2f0017c0a54005f03910017c18cc005f06530017c0e34005f04090017c30cc005f03870017c148c005f05210017c0e0c005f00210017c1a2c005f002f0022c096c008b) (ReplayFast.packedGroup 2 0x518001801460816005182a880146073200518002801460b220051859f801461862005186178014610b60051861b80146052600518028801be0d42006f837c801be0b56006f8132801be0342006f8081801be095e006f8332801be01de086c8028c0a5400a30c370028c102400a307e70028c30bc00a302930028c30cc00a3))))
def a14 : List (Nat × Nat) := [(1,0x1e20e40600240100079), (2,0x3c41c80e1060027c13a09804802000fa011), (14,0x3c41c80e006002d815e09f04e826010808003f01f40f0011), (23,0xd600f1072030016c09f04e826012008404001f80fa011), (27,0x1ac038a10007883b81a00c005702a013009001b80c0040011), (34,0x35898d038a10007c83c41dc0d006002b8150098048014007c0370180080032011), (40,0xd6255408003c41c80de06a03001740b6057027c13a098048021010007d01f0080032011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758345801d6188a00758602801d616ee007581c1801d60042007581c3801d618660075831d801d60dc600758032801d610ae0075803e82c2a008b0c2f0022c30d4008b0045003ac18ec00eb00750049c30b4012700790049c0084012708570049c021c012708370049c3124012703830049c0f1c012702bb0049c0aac01270a5f0049c169c012700630049c209c012704b10049c1aec0127008102bd4021e0dc60087831d8021e0b42008782058021e185e008780d08021e00fa0a9e803cc0a5400f30293003cc30d400f3052f003cc313400f30b7b003cc068400f30049003cc00cc00f30737003cc15ec00f307cf0316401d60dc60075831d801d60b4200758205801d6185e007581c3801d60a42007581c1801d600420075842b801d6106e00758462801d600fa01a08022c30bc008b02950022c30cc008b0c2b0022c0e1c008b05230022c1484008b02c90022c0e0c008b06870022c20dc008b0045003ac256c00eb0595003ac14a400eb0a63003ac005c00eb0039003ac1a8c00eb0587029d40116185e004582908011600420045829180116070e0045861b801160c5200458022801d6097e00758293801d611520075806e801d6050208b88004c0014001300030004c2cfc00130c370004c1f9c00130c2f0004c0a5400130c310004c0e44001306330004c191c001306510004c0e34001304090004c30cc001303870004c148c001303830004c1a1c0013068b0004c19f4001302cf0004c0a94001302bb0004c0074001304710004c23940013094b0004c30ac001301d10004c1484001300210004c01bc001302410004c2c4c001300370004c1dbc001306190004c256c0013040f0004c1614001305950004c14a4001302850004c16b400130009003ac00cc00eb007703d7401be054a006f8618801be0c7a006f8617801be0716006f81c7801be17d6006f81cc801be0aa2006f829f801be0cde006f832181612003b0391000ec0e34003b0c33000ec0e1c003b0383000ec1a2c003b02a5000ec0a54003b0c37000ec30c4003b0647000ec18cc003b0409000ec30bc003b0651000ec1f9c003b0243000ec02ec003b0129000ec04f4003b0521000ec30ac003b0037000ec0084003b095b000ec103c003b0619000ec1654003b0529000ec0a14003b0585000ec005c003b0009036940016051e0005800180016167e0005861b800160fce00058617800161862000581c580016071e000581f880016000a001d842d80076005e001d814880076042a001d800e801be039e006f8028801be0aa2006f8631801be0726006f8205801be0762006f8319801be0c7a006f8428801be145e006f829f801be04b6006f80c7801be0e5a006f8587801be17aa006f8082801be0c8e006f80e7801be042a006f8376801be0f82006f825c801be049a006f8128801be02fa006f82c3801be08e6006f807780eba00a302910028c30dc00a307e70028c0a5400a303990028c29dc00a302410028c0cb41231002f8001800be1676002f834282faa003b0b3f000ec30c4003b0c2f000ec0014003b085b000ec0a3c003b0003000ec30dc003b07e7000ec0a54003b0293000ec0e2c003b038f000ec0fc4003b0579000ec24e4003b0215000ec0074005f02e90017c091c005f02ed0017c0764005f02f30017c10ac005f06470017c192c005f08290017c220c005f0c430017c30ec005f040b0017c1684005f0c330017c0174005f05510017c0e1c005f05230017c0e64005f0a770017c0e0c005f0a750017c09a4005f01cb0017c20dc005f0c3f0017c3104005f056b0017c1a4c005f068f0017c149c005f021f0017c0c54005f09ad0017c11ac005f02650017c133c005f0a5f0017c09fc0b4d001d859f80076186e001d8618800760716001d81c78007607e2001d82bc800760006001d8147800761272001d810a80076000a001d83f380076185e001d814a800760dda001d800e800be005e00518205801460b42005182c8801460aa2005181cc80146048200518028801be04b6006f802e801be15ba006f8345801be183a006f85bb801be182a006f81c1801be0042006f81c3801be1866006f8324801be0c76006f837c801be0812006f854d801be0752006f8349801be04ca006f80fb801be14be006f81cf801be0682006f80f5801be0d9a044e8028c30c400a3038b0028c0e3c00a303f10028c15e400a300030028c0a3c00a309390028c00bc00a3040b0028c154400a303990028c090400a300050028c164400a305a10028c007400a30b3f0028c30dc00a302150028c1f9c00a30c2f0028c0a5400a302930028c014400df068b0037c311400df0c1d0037c2ddc00df03830037c008400df03870037c30cc00df06490037c18ec00df06a10037c1b8c00df06f90037c29dc00df06930037c16ac00df02650037c09a400df06ab0037c01f400df00e90667401461862005181c580146071e005181f8801460af20051800180146051e0051849c80146005e00518205801460aa2005181cc80146048200518002801460b220051800e80146167e005186178014610b60051814a80146052600518028801be065a006f80ea801be0656006f80eb801be0c92006f862d801be084e006f84f0801be116a006f861f801be1866006f838b801be187a006f82b5801be0eee006f8003801be0da2006f84ab801be0206006f807e8199200a30c310028c0e2c00a3038f0028c0fc400a305790028c000c00a3028f0028c24e400a3002f0028c102c00a305510028c0e6400a302410028c001400a305910028c168400a3001d0028c2cfc00a30c370028c085400a30c2f0028c216c00a307e70028c0a5400a302930028c30d400a303890028c102400a30a770028c237400a302690028c014400df08370037c313400df03830037c008400df0b170037c0e1c00df03c70037c30cc00df0c2d0037c18ec00df06a10037c1a4c00df05ab0037c1e0400df0a5f0037c1ddc00df03c10037c169c00df062d0037c324400df040f0037c018c00df03c30037c0a140ee9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa9f004ec042c125d009b81c38026e1626009b81c18026e008a068a804cc090401330c37004cc1f9c01330295004cc13a4013300bb004cc04a40133080f004cc09a401330075004cc096c0133067d004cc1d7401330383004cc30cc070d0075861b801d6185e0075814a801d6052600758618801d600ea009980ec802660856009983258026610520099861f8026618660099842b802660042009981c3802660706009983438026601260099813280266135a07188049c0e1c012703830049c20dc012708290049c091c012705a10049c102c01270c2f0049c25a40127007d0462401d6186e007580fc801d60b4200758205801d6185e0075814a801d6186a007581c4801d6157600758132801d6008a) (ReplayFast.packedGroup 2 0x8b05910022c278c008b0b3f0022c30c4008b0c2f0022c216c008b00030022c102c008b05510022c0e64008b05a10022c0a3c008b0c370022c1f9c008b02950022c0a4c008b04090022c026c008b0c330022c30b4008b063b0022c1b8c008b06f90022c0994008b0045004ec3114013b0c05004ec2ddc013b))))
def a15 : List (Nat × Nat) := [(2,0x1e20e4060027c13a09804802000fa011), (4,0x35803fc1e20e406002d813e09804802000fa011), (14,0x1ac038a0ff07883901c20c004f826012007d01b808003a011), (23,0xfe07e03c41c80e00600240100011), (34,0xd6210007883901c00d406002e816c0ae04e026012008404001f407c011), (40,0xed665d0e283fc1e20e406f02f816e078), (55,0x35807141f00e006002000f003c01c0074032011), (58,0x1ac438a10007c83c41dc0e106a03001740b6057027013009003e80f8040011), (60,0xd6265f0e2830016c0ae04e01f40760300170080032011), (67,0x1ac4cbe5540e280f80760300178080032011), (73,0xd6265d31a071416c0ae04281b807c030010007402200e), (76,0x1ac438a0ff07c83c41c80e106002d813e09c04c02400fa011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x651002cc1f9c00b30059002ec1cb400bb0a15002ec2b2400bb0a4b002ec0e5400bb0bf3002ec315400bb0b13002ec154400bb005d0571401660722005981c6801661866005981c38016607060059859f80166052a0059861b80166186200598319801660c8e00598204801660fba00598617801660ca200598001801660fce005981c580166071e005981f8801661812005981cc8016617da00598341801660aa20059863180166133e0059811f8016607620059849f8016616020059858982b8a007b0391001ec0e34007b0c33001ec0e1c007b0383001ec1a2c007b0523001ec2cfc007b0c2f001ec30c4007b0651001ec18f4007b0653001ec1934007b0647001ec18cc007b0005001ec0964007b0003001ec30dc007b07e7001ec0a54007b0293001ec0e2c007b038f001ec0fc4007b0009001ec1a1c007b067d001ec00f400b30685002cc1cb400b30819002cc099400b30045002cc11c400b30b3b002cc252c00b30c07002cc0ec400b30bef002cc314400b30269002cc1f9400b303ef002cc163400b3056b002cc25ec00b30155002cc01f400b30a87002cc320c00b30a97060540116052a0045813e8011614ca004584f580c92007b0003001ec2fb4007b003d0022c2cec17d5003d8001800f60732003d8631800f61746003d81c8800f6071a003d8619800f6070e003d81c1800f60d16003d8152800f60a46003d859f800f6052a003d861b800f61862003d8319800f60c8e003d8204800f6185e003d8328800f60c9a003d83f3800f60526003d8122800f6156e003d8132800f612f6003d8024800f60066003d803b800f60976003d8200800f60bee003d8615800f6007a004585d6801160cea004585a6800da007b0c37001ec30c4007b0647001ec0a54007b0633001ec2adc007b0265001ec0914007b0391001ec0e34007b0c33001ec0e1c007b0409001ec2714007b0b27001ec2e7c007b0529001ec0aa414e10009859f80026052a0009861b80026186200098319800260c8e00098204800260dda000983ee800260fce00098004800f60d0a003d8396800f60d32003d8488800f60646003d8192800f60d9a003d8227800f60446003d83ec800f603be003d8452800f603ee003d855f81f6a00130b3f0004c0a5400130c370004c30c4001306330004c191c001304090004c1f74001300030004c0e2c0013038f0004c0fc4001303990004c2fb4001305510004c267c00130b3b01d84001600060005859f80016186e000583f380016051e0005800480016000a003d8205800f60aa2003d81cc800f60d0a003d8396800f6042a003d80e7800f60466043c8002c0024000b0005001ec2cfc007b0c37001ec1f9c007b0c31001ec18cc007b0647001ec1f74007b003d0022c0044008b047103e3400f60722003d81c6800f61866003d81c3800f60706003d8345800f6000a003d8343800f6054a003d8167800f60cfa003d859f800f6052a003d861b800f61862003d8319800f60c8e003d8204800f60dda003d83ee800f6185e003d8328800f60c7a003d8329800f60c9a003d8004800f6083e003d8147800f60006003d83f3800f60526003d81c5800f6071e003d81f8800f60af2003d8342800f61272003d8017800f60732003d82a8800f60f46003d8631800f60a86003d82b1800f60ad6003d801e80116175a00458022801661856005980e28016606060059809d8016612f60059830c80166000200598024801660b0a005981d08016604ce005984be8016604da0059843b80166090a005980fb801660f4e08908022c0a94008b03870022c0e2c008b038f0022c02b4008b05710022c2ab4008b077f0022c0564008b07190022c14a4008b07370022c17dc008b0a5501ce400f61862003d8326800f6185e003d81cc800f618c6003d82b5800f6054a003d81c8800f6071a003d8619800f6070e003d8328800f60c8e003d861b800f6052a003d8149800f611c2003d84fa800f61252003d8132800f60a52003d85cf800f60c32003d852c81612001300050004c0a3c001300030004c2cfc00130c2f0004c0a4c00130c310004c0e2c0013038f0004c0fc400130009001ec0a44007b0685001ec2efc007b0bd5001ec3024007b0399001ec2ebc007b0bc7001ec1544007b07a3001ec318c007b02bb001ec0164007b040b001ec0e44007b0633001ec191c007b064d001ec194c007b063d001ec1944007b038d001ec158c007b0543001ec30cc007b0387001ec0e0c007b003d0022c30ac008b0045003fc04ec00ff0675003fc25ec00ff01550392401160732004582a8801160816004581c880116071a0045861980116070e0045863180116185e00458618801160c9a004582b5801160ca2004583238011600b20045861b80116052a0045814980116038e004584d48011618ce004585cf8011618de004582948011614b20584801ec1544007b0c2f001ec150c007b07a3001ec0fc4007b0563001ec01fc007b0a5d001ec049c007b003d028b40026000a000981478002600060009859f80026185e0009814a80026052600098618800260716000981c78002607e2000982bc80026127200098004801160816004582a880116073200458120801160132004582c880116008a009b81968026e03aa009b81958026e03ae009b83248026e084e009b84f08026e1866009b861e8026e070e009b82918026e0572009b81c18026e0d0e009b83458026e059e009b81528026e0c86009b83378255a008b00050022c30c4008b038b0022c0e3c008b03f10022c15e4008b00030022c0a3c008b09390022c0024008b0b3f0022c102c008b05510022c0e64008b00990022c1644008b09e30022c30bc008b085b0022c0904008b0c370022c0854008b07e70022c0a54008b02930022c29dc008b0a750022c2374008b02690022c0114013701d9004dc10ac0137064b004dc20a401370c43004dc30fc01370c33004dc008401370857004dc0e1c01370523004dc1e0401370383004dc149c01370687004dc20dc013709ad004dc2c24125d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc2b003fc008400ff095b003fc103c00ff0529003fc165400ff0285003fc005c00ff044d003fc01dc091d005d81c880176071a005d861980176070e005d81c180176000a005d83458017600b2005d833e801760d0e005d859f80176052a005d861b801761862005d8319801760c8e005d820480176185e005d8328801760ca6005d8326801760006005d83f3801760716005d81c7801760732005d85f68017618c6005d811f801760eae005d85a2801760ad6005d849f8017604d2005d85d880176175a005d858980176006e005d834e801760efe005d85af82d0200b30391002cc0e3400b30c33002cc2cfc00b30295002cc30dc00b30c31002cc18cc00b30647002cc102400b307dd002cc30bc00b3) (ReplayFast.packedGroup 2 0x1ec0014007b0b3f001ec30dc007b07e7001ec30bc007b0295001ec30c4007b0391001ec18cc007b0647001ec1944007b038d001ec1024007b0c33001ec0e1c007b0523001ec0e0c007b068b001ec00f400bb0059002ec1a1c00bb067d002ec017400ff072d003fc292c00ff08dd003fc148400ff0b13003fc00dc00ff))))
def a16 : List (Nat × Nat) := [(2,0xf1072030013e09804802000fa011), (4,0x1ac01fc0f1072030013e09d04802000f8011), (30,0xd600f1072030016c09f04c0240100011), (34,0x7141fc0fd07c83c41c80e106a0240108078), (44,0x35803fc1e20e4060027c13a09004001f0032011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x633001ec1f74007b0c2f001ec1944007b0253001ec0a4c007b01d1001ec319c007b0151001ec31ac007b0825001ec31c4007b0529001ec03fc007b005b001ec1614007b0a8901fb400e604860a2c8004c0e440013038d0004c30cc00130b3f0004c30dc00130c310004c191c001306ed0004c18cc001307dd0004c18f4001306530004c1934001300050004c094c001300030004c30bc0013038b0004c0e3c001303f10004c00f4001303990004c2e8c001300390004c1544001307a30004c318c0013028f0004c002400b30543002cc158c00b3056b002cc00bc00b309db002cc260c00b30177002cc338c00b30199002cc2eb400b30269002cc071400b30439002cc0b3c00b30625002cc2ec400b30255002cc058400b30165002cc04e400b3082b002cc0d3c00b30719002cc06940b29003d861b800f61862003d8323800f60dda003d859681a1200730003001cc2cfc00730c37001cc30c40073038b001cc0e3c007303f1001cc0e6400730bed001cc15440073091f001cc2cec0761000981c880026071a00098619800260a46000981c38002618620009859f800260c7a00098329800260c9a00098323800260c66000980028002600060009861b800260fce0009861780026052a000981c580026071e000981f8800260af200098147800260d0a0009849c80026005e000985df800261812000981cc8002612ce000982a8800260f46000986318002604d2000982a1800260ac6000982b5800260e4a000980b0800260012003985d6800e608f6003983a4800e60276003985cf800e6112a003984af814a200130c310004c0e2c0013038f0004c0fc4001305790004c000c0013028f0004c24e400130b3f0004c194c00130c2f0004c1a14001303990004c1e8c001305630004c18f4001305510004c150c001303910004c0e3400130c330004c148c00130bbf0004c3024001300050004c30dc001307e70004c00bc001309670004c09a4001307250004c05940013015f0004c0574001301550004c193400130c630004c15ac001303870004c0e0c001306470004c29a4001306870004c1944001301c70004c045c00130bb10004c2e7c00130b2b0004c29740013092d0004c00e4001307150004c163c0c9d0005800180016167e0005861b800160fce0005800280026007a00098004801660816005982a8801660732005981ca801660e5a005984f98016600ba005980fc801660426005984a8801661082005985278016613d2005983ef80166042e005983fc80166045a0059811c810b20013003d0004c001400130b3f0004c30dc001307e70004c30c4001303910004c18cc001306470004c0e34001307dd0004c30cc001303870004c0e0c0013068b0004c002400b30011002cc1f1c00b300590238400260722000981c6800261866000981c380026167e0009814a80026186e00098618800260c8e0009831980026081200098617800260ca20009832980026007a00098002800260006000983f3800260716000981c7800260012007f803f802a60d0a00a98396802a6164a00a98527802a6102a00a98022802a604ee00a9810e802a6043e00a983fc802a60d9a00a98132802a6167600a985e8802a6182600a98454802a6050600a98492802a616fe00a9831b81b1200ff0391003fc0e3400ff0c33003fc0e1c00ff0383003fc001400ff0009003fc19f400ff0687003fc1a2c00ff003d003fc000c00ff0ba3003fc2fb400ff007f0054c2cec17d5007f859f801fe186e007f83f3801fe052a007f8618801fe0c8e007f8319801fe0812007f859b801fe1762007f8163801fe0c9a007f8617801fe0732007f8631801fe0ad6007f8329801fe0716007f81c7801fe07e2007f83d1801fe0ac6007f831e801fe0aa2007f82a1801fe0722007f81c6801fe1866007f81c3801fe0fba007f8149801fe048a007f855b801fe04ca007f856f801fe155a007f8024801fe00ee007f85d6801fe16de007f84a6801fe13ea007f85cf801fe08ea007f8294801fe14b20ad6801ec0014007b0259001ec000c007b0b3f001ec30dc007b07e7001ec30bc007b0295001ec0a4c007b0c31001ec00f400ff040b003fc168400ff0551003fc0e6400ff0395003fc1cb400ff0349003fc01fc015302150054c29e401530b450054c09a4015301d10054c026c0153009d0054c216c015305910054c278c015300ad0054c02a4016702e90059c07640167042b0059c192c016708290059c310c01670c3f0059c30cc016703a90059c215c016700210059c0e1c016705230059c2b34016707810059c1164016709e10293402a6167e00a98056802a6186e00a9814a802a6081200a9840a802a604ca00a88056c0d24015b0c2f0056c0a54015b02930056c30c4015b01d50056c075c015b0c5b0056c109c015b08b50056c15ac160900a982d0802a6081600a9859f802a6186e00a983f3802a6185e00a9814a802a6052600a9861a802a6071200a98204802a6102a00a98536802a604ee00a98473802a6020600a98085802a6013e00a981c1802a6070e00a981e2802a6186600a98616802a6004200a981c6802a60c7600a98371802a6153e00a98493802a6160e00a9842b802a6147a0c4e804fc30bc013f0293004fc1a2c013f0837004fc25ec0d0d009d861b80276185e009d814a8027603f2009d84f5802761412009d84f4802760d2e009d861f8027604ca009d85b080276036a009d820780276050a0b50804dc30c4013709d90568401fe0006007f8205801fe0aa2007f81cc801fe0e5a007f859f801fe186e007f83f3801fe185e007f814a801fe0526007f8618801fe072e007f802e801fe04fa007f80fc801fe0426007f84ec801fe14ca007f84f5801fe1082007f84f4801fe1102007f834b801fe109a007f845a801fe04b6007f8132801fe1866007f81c3801fe0a46007f81c1801fe106e007f8343801fe0ad6007f84b5801fe02aa007f803b801fe1532007f833a801fe0152007f84e2801fe1856007f861e801fe13ae0970802ec2cec0b21) (ReplayFast.packedGroup 3 0xb3f003fc30bc00ff0003003fc0e6400ff0c31003fc0e2c00ff038f003fc194c00ff0005003fc0e4400ff038d003fc30cc00ff0387003fc002400ff0c37003fc00e400ff0beb003fc154400ff063d003fc14fc00ff064d003fc318c00ff056b003fc00f400ff0bad003fc1a7400ff0383003fc0a5400ff0647003fc18cc00ff0409003fc094c00ff07e7003fc096c00ff0c6d003fc016c00ff0817003fc239400ff0687003fc322c00ff0c89003fc2ec400ff0c8f003fc14a400ff02b7003fc184c173d00598617801660716005981c7801660c7a0059829f80166070600598328801660c8e005983c3801660206005980878016616220059857f81a1a007b0383001ec30dc007b0647001ec1bb4007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5983ee80166185e00598328801660c7a00598329801660c9a00598323801660006005981c580166071e005981cc8016617d6005982a88016618c60059829f801660ad60059801e80166175a0059834e8016600fe005983c38016600b200a5808680296027600a5838c80296011200a585d8802960a5200a58052802a6192200a985a181a1a00ff) (ReplayFast.packedGroup 1 0x59861880166167e0059861b80166000a00598004801660072005981c880166071a0059861980166070e005981c1801660c66))))
def a17 : List (Nat × Nat) := [(2,0x78839018009f04c0240100011), (4,0x6b007f03c41c80c004f8240100011), (28,0x35819741fe0f1070833c13e099), (30,0x6b032e97e038a0ff078839015e09f04c824010007d030817802200e), (44,0x1ac01f00f1072030013e09004001f406e011), (46,0x35883f81e20e40700300120080), (77,0x75638187142000ff07e83e41e20e4060027c13a090), (78,0x38a10007f83f41f20f107703841800ba057024007c01e), (79,0xd625d00e2844013809802800c0040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5183688014602060934801ec2cfc007b0003001ec0014007b0009001ec102c007b0551001ec30dc007b0399001ec0a54007b0c2f001ec1cb4007b0a57001ec0174007b028f001ec005c007b001b001ec0854007b0291001ec1644007b05a1001ec1f9c007b0c35001ec0e24007b0409001ec1e94007b08dd001ec01fc007b0269001ec0994007b003d0028c016c00a30c1f0028c1a1c00a30c490028c2dec00a30bfd0028c0e0c00a300210028c0e1c00a30c330028c18ec00a306e30028c0ea400a306930028c2a7c00a30a5f0028c020c00a300850028c053c00a3039f0028c014400b3095b002cc103c00b303c3002cc089400b3057505e24014616f60051839680146097e005185d08014605020051810e801460bf20bc2801ec0994007b028f001ec1644007b05a1001ec102c007b0c2f001ec0a4c007b0c35001ec30c4007b0039001ec20dc007b0c49001ec3134007b0383001ec0b3c007b00ff001ec24d4007b0021001ec0e1c007b03c7001ec042c007b010d001ec054c007b0c2d001ec1d3c007b0663001ec169c007b0693001ec018c096100398132800e60b2200398618800e6185e0039842d800e605260039801c800f6126a003d8081800f61612003d8032800f618660386801cc0994007305a1001cc102c00730c2f001cc0a5400730293001cc30d400730389001cc1a1c00730b7b001cc0e0c00730021001cc0e1c00730c33001cc18ec007306a1001cc1b8c00730693001cc2c2c007305ab001cc01f4007300e906674006e0522001b81cc8006e062e001b86188006e032a001b800d800e6122e0940800dc065400370399000dc0bfc003709dd000dc30dc003706ed000dc085400370291000dc1cb4003707e7000dc0a5400370409000dc1e940037007f000dc323c003707db000dc11840037076104cc4005e186e0017810a8005e05220017818b8005e0fce0017814a8005e0526001780e88005e143e0017853a8005e159e001784c48005e065a001781978005e03b6001783fb8005e18ce0c9e8004c0014001300030004c2cfc00130c370004c1f9c00130c2f0004c30c40013038b0004c0e3c001303910004c18cc001306470004c19340013063d0004c19440013038d0004c1f7400130c330004c0e1c001303830004c0024002f0039000bc005c003709f3000dc073c00370a2f000dc250c00370995000dc2bec00370051000dc1cb400370255000dc1a1c00370551000dc318c00370beb000dc2fb400370933000dc14fc0037056b000dc041c00370103000dc29040037003d000dc1d4c00370585000dc14a400370589000dc06940e31001786188005e167e0017861b8005e000a001780048005e0072001781c88005e071a001786198005e070e001781c18005e0c8e001783768005e0c66001783ee8005e04a6001783f38005e00b2001780408005e0e5a001785968005e11ba001785258005e0ed20017803f8005e17e60017862a8005e17560017800b8006e04b6001b802d8006e01520686800bc30c4002f0633000bc30dc002f07e7000bc1cb4002f0a4b000bc0a54002f0647000bc1024002f0391000bc0e34002f0c33000bc2c4c002f07dd000bc1da4002f0523000bc0e1c002f0383000bc006c002f001703434020618620081859f80206186e008180028020600120081801c802060722008181c6802061866008181c38020607060081814a802060c8e008183198020608120081831e802060c9a00818001802060fce00818617802061812008181cc8020617d6008185f6802060d06008182a88020618c60081858080206161a0081811f80206127e008182b5802060d0e008185b980206162600a4802cc0e4400b3038d002cc30cc00b30523002cc30c400b30b3f002cc30dc00b30005002cc002400b30039002cc0e1c00b30383002cc0a5400b30647002cc18cc00b30409002cc1f7400b3063d002cc194c00b3064d002cc1f9c00b30c2f002cc0e2c00b3038f002cc0fc400b300590040c1cb4010308dd0040c292c010307690040c2c4c01030c2b0040c1484010302690040c00840103007f0040c0204015b025b0056c02a4015b06870056c016c015b0c070056c0ec4015b0c510056c1f94015b03a90056c2a7c015b06930056c01f4015b0a5f0056c0e7c015b00ad0059c32140167040f0059c0894074100ad81c6802b6186600ad8290802b6004200ad8396802b6070e00ad8618802b60a4e00ad825f802b60a7a00ad810e80e6a015302950054c30dc01530c310054c191c015306330054c1024015307e70054c321c01530c8f023040206167e00818618802060c6600818323802060012008181c880206071a00818619802060a460081802c802060e5a0081803f80206185e0081861b802060fce00818525802060a42008180108020611ba00818615802060592008183ee802060ed20081813480206052a0081820480206162600818002802060072008181c38020607060081831e802060ca60081800d802060d0e0081800b8020618a2008184788020601fe008183f280206014a008182eb802060d26008183418020614be008181c0802061012008183748020600c60081843780206010204b08052c30bc014b0c310052c0e2c014b038f0052c2c0c014b053f041e4005e0722001781c68005e1866001782908005e1862001783238005e0c66001783968005e1626001781c38005e185e001783288005e052a001781498005e014a001784ad8005e081e001782948005e0b2a001781428005e002e00a985a3802a600ee044c8052c0e34014b0c330052c1484014b072d0052c0e1c014b0c310052c149c014b04bf0052c248c014b02810052c0874014b00690052c17e40735007f814a801fe186e007f8204801fe0fce007f85638110a00370c2f000dc148400370021000dc09a400370387000dc0a5400370c37000dc191c00370633000dc102400370651000dc1f9c00370293000dc065400370c87000dc323c00370795000dc14a400370595000dc18a400370585000dc006c0f71) (ReplayFast.packedGroup 3 0x5a10028c1a4c00a308830028c10ac00a302950028c0bc400a302ed0028c0bbc00a302470028c19e400a3059d0028c065400a309ef0028c0d6400a3082f0028c09dc00a301930028c1fbc00a304810028c0c7c00a306bd0028c14a400a3010b0028c02240e4d003d859f800f6000a003d8004800f60816003d82a8800f60006003d81cc800f60e5a003d861b800f6052a003d8617800f614ae003d802e800f6051e003d800b800f60522003d8618800f610b6003d818b800f60526003d800d800f6007a005180ea80146065e005181958014603ae0051832480146122e0051861f801460b5e0051861980146187a005180108014604b6005180bf80146070e0051822480146070600518125801460d0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21814980086002e0021801e8008603b200218215800860c96002184148008611060021844080086187e00218619800860d26002183d2800860b560021801080146070e005182918014604d2005181c180146106e00518028801660d0e0059802d80166126a00598049801661612005984d681c6200a302690028c30bc00a300210028c102c00a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2182a88008607320021800280086052a00218617800860e5a0021852b8008600ba0021810a800860522002182c88008618620021842d80086062e002182d0800860fce) (ReplayFast.packedGroup 0 0x21814780086167e0021861b80086001200218001800860816))))))
def a18 : List (Nat × Nat) := [(4,0x35803c41c80c004f8240100011), (11,0x76b0e284001fe0fc07c83c41c80c005b02bc13e099), (13,0xed61c507f83c41c80c0057027c13a09904802100f0011), (16,0xf1072030016c09f04802000fa011), (28,0x1ac4aa81c507e03c41c00c005882b813808404000f8040011), (63,0x1c508003fc1f20f10720350160084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8055800fe0a52003f8409830aa005f00190017c000c005f03990017c318c005f03910017c0e34005f00050017c1ecc005f00090017c30cc005f03870017c0e0c005f0b3f0017c30c4005f06470017c330c005f00470017c2da4005d00198618800660716001981c780066000a001981c880066071a0019861980066070e001981c1800660d120019859f800660c7a00198617800660006001981cc800660aa2001983368006618120019834180066070200198631800660d16001983d980066001200198328800660c8e0019861b80066175e0019800c800fe17d6003f8483800fe15c6003f8058800fe014e003f8132800fe11da0bac800cc0e440033038d000cc30cc00330387000cc0e0c0033068b000cc1ecc00330c31000cc18cc00330c37000cc1f8c00330c2f000cc1a240033001f000cc0a5400330647000cc102400330651000cc090c0033013d000cc14d400330adf000cc09dc00330033000cc013400330077000cc1f4c003305ed000cc330400330721000cc0acc003302b5000cc23540a510009859f80026185e00098002800260722000981c6800261866000981c38002607060009834480026003e00098618800260ca200098329800260c8e000983198002600060009861b800260fce0009814a800260716000981c78002607e20009847b80026007e00098004800660e5a00198342800660d32001980228006612da001985b98006613be0019859d80066043e001983fc8006613ae001983668006604ca001985e880066180e001981d88006617de001986098006618560019839e80066140a00198005800660fca001981f780066015e00198343800660512001983278006602aa04a28004c00fc00130009000cc2cfc00330c2f000cc30c400330005000cc0e440033038d000cc30cc00330387000cc0e0c00330689000cc23dc0033038b000cc0e3c00330633000cc18f4003303a3000cc0a5400330c37000cc191c00330409000cc000c00330399000cc2e8c00330bed000cc154400330059000cc1fac00330245000cc2adc00330421000cc014400330a49000cc286c00330b57000cc09940033027b000cc081c00330ce3000cc0e84003303a7000cc225c003300190024c210c00930049031f4016600060059859d82faa00a303910028c0e3400a30c330028c221400a30baf0028c0e1c00a303830028c1a2400a30c310028c191c00a306330028c30dc00a30c2f0028c0a5400a3038b0028c1fac00a302450028c2adc00a30a490028c286c00a30b570028c099400a30bc70028c0e8400a30cb30028c0134112d003f859f800fe185e003f8002800fe0722003f81c6800fe1866003f81c3800fe0706003f8344800fe003e003f814a800fe186e003f8618800fe0c8e003f8319800fe0812003f831e800fe0ca6003f8326800fe0006003f83f3800fe0716003f81c7800fe0f66003f8345800fe007e00518396801460d0a005180228014616e60051859d8014604ca005185f78014618a20051856f8014616e20051844280146015e005185278014613ae0c2a801fc0e44007f038d001fc30cc007f0387001fc0e0c007f068b001fc0014007f07b3001fc0024007f0b3f001fc30bc007f0689001fc007c007f0295001fc30dc007f0c31001fc191c007f0633001fc1024007f0651001fc000c007f07e7001fc0e2c007f038f001fc0fc4007f0399001fc2e8c007f0bed001fc1544007f0c63001fc00bc007f0269001fc2214007f00af001fc02dc007f0c2b001fc2eb4007f06e7001fc1fec007f0b2f001fc28c4007f0151001fc2e7c007f08a9001fc040c007f0529001fc0afc007f0915001fc07a403cd002f8345800be185e002f8344800be003e002f8328800be0c7a002f8326800be0c8e002f8319800be186e002f814a800be0716002f81c7800be15a6002f8483800be009a002f855b800be04ca0ade8004c2cfc00130c2f0004c30c4001300050004c0e440013038d0004c30cc001303870004c0e0c001306890004c23dc0013001f0004c0a5400130c370004c191c001306330004c1024001306510004c18f4001306530004c000c001307e70004c0e2c0013038f0004c0fc4001305790004c0a3c001306850004c24e40013002f0004c0e64001307eb0004c1544001307a30004c318c001305630004c0024007f003f0028c0c3c00a30ce30028c014c00a300210028c00f400a30c2b0028c09a400a300b70028c0c0c00a30bad0028c1b9c00a307fb0028c28c400a300670028c2e7c00a30c6f01d0400fe167e003f861b800fe0fce003f8001800fe000a003f814a800fe1862003f8323800fe0c66003f8204800fe0012003f8329800fe185e003f81c5800fe071e003f81f8800fe0732003f83d1800fe0ac6003f8631800fe0aa2003f8147800fe0722003f81c6800fe1866003f81c3800fe0706003f8344800fe003e003f8328800fe0c7a003f8326800fe0f66003f8345800fe0042003f8615800fe007a003f8134800fe016e003f85d6800fe03d2003f8373800fe0ff6003f8518800fe02a2003f85e3800fe173e003f84e9800fe057e0964801ec30bc007b038b001ec0e3c007b03f1001ec158c007b0aed031240086185e002180578008615da03f28004c30c4001306530004c30bc0013038b0004c0e3c001303f10004c0e64001307a30004c158c00130c630004c154400130c370004c18cc001307eb0004c302400130bbf0004c0e440013038d0004c30cc001303870004c0e0c001306890004c007c001306510004c18f40013064d0004c191c001302950004c0a4c00130baf0004c22140013079d0004c059400130aed0004c1c0c001300530004c1a1c00130cb50004c2ec4001302c90004c290c00130a5d0004c14540013003f0004c200c0013039d0004c0bac14dd0005800180016167e0005861b800160fce0005861780016052a0005800280026001200218205800860aa2002181cc800860e5a0021852b8008600ba0021801e800860042005181ca801460ee20a2a801ec1354145d) (ReplayFast.packedGroup 3 0x72d0017c1da4005f02690017c191c005f007f0017c0994005f03910017c0e34005f0c330017c0e1c005f03830017c1a2c005f07b30017c0a44005f0c2f0017c1a24005f001f0017c0a54005f04090017c1944005f0a7b0017c14d4005f04410017c09dc005f01ff0017c2b24005f0cc10017c32ac005f0573056a400660722001981c6800661866001981c38006607060019834580066000a001983d9800660d120019859f80066185e00198618800660ca2001983238006600060019861b800660716001981c78006607e2001981cc800660aa200198631800660032002f8017800fe17d6003f8483800fe122a003f8571800fe04d2003f8081800fe04ca003f83d6800fe175a003f838c800fe168e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f81c3800be0706002f8345800be000a002f83d9800be185e002f8344800be003e002f8328800be0c7a002f8149800be0716002f81c7800be0a46002f83de800be005e003f846c800fe0d4a003f8026800fe0212003f856f800fe0aba003f8247800fe18a2003f82c2800fe01ae034a8017c30c4005f06330017c30dc005f07e30017c1f9c005f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f8618800be0c66002f861b800be0012002f83f1800be0fce002f800c800be0e5a002f83b4800be04d2002f8323800be00fe002f8132800be0722002f81c6800be1866) (ReplayFast.packedGroup 0 0xbe167e))))))
def a19 : List (Nat × Nat) := [(2,0x3c41c80c004f8240100011), (4,0x35803f81e20e40600240100011), (12,0x6b007c03c41c80c004c0240100011), (16,0xe0465d2aa071410007f03e81b80bc05001d808003e00e), (23,0x6b007883901800b604c0240100011), (30,0x3a01c08cba5540e282000fe07d03201780a805001f008003e00e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8381c38020e0706008383448020e01020083846c8020e186e008383f18020e0fce008383b48020e04d20083803f8020e04ca0083800f8020e0ca20083831e8020e0c9a008381498020e01060089862880226123a0089862a80226011200a582eb802960d0600a581c0802960dd200a5845d80296054600a58330802960eca00a581a880296021200a5806480296069600a5807e8161201130c2f0044c30c4011303870044c0e0c011306890044c236401130c370044c1f8c0113001f0044c0e2c0113038f0044c154c011307870044c1ba4011301090044c31f4011303810044c262c011305210044c1a0c011307bb0044c1fcc0113053906134020e167e0083814a8020e0012008386188020e0c8e008383198020e007e0083800c8020e0e5a0083849e8020e0722008381c68020e1866008382918020e185e008380028020e070e008381c18020e0d12008380408020e11b20083861b8020e0fc6008383f38020e0ed2008381348020e00fe008381328020e0812008383288020e0c9a00838041802260aa2008981ca80226010a008982908022608fa0089848280226045e008983ec80226157a00898294802261142008985a38022618f60089816680226050a008980a1802260b0607e48042c1cb4010b0c370042c1f8c010b0c330042c0e1c010b07e70042c30bc010b02950042c1fcc010b0acf0042c2334010b0c2b0042c31a4010b004d055c4020e0716008381c78020e07e20083802880ec201030c310040c18cc01030c370040c1f8c010307e70040c1cb4010307690040c09a4010303910040c0e3401030c330040c0e1c010303830040c0a54010306470040c102401030c2f0040c080c01030a490040c151401030a6d0040c1a1c0103027b0040c016c010300810041c107c010702330041c2a9c0d61008181c880206071a00818619802060a420081864d80206186200818323802060e5a008183198020600fe0081813280206186e008183f1802060fce008183b480206185e008181c38020607060081834480206003e0081814a802060812008181c58020608fa008184828020616ca00818117802060462008183ec80206100e0081855e80206074200818334814a200b70c9b002dc30dc00b70295002dc26ec00b70573002dc254c194d004783448011e0cda0047828b8011e10860720801fc0064007f0009001fc0014007f0391001fc0e34007f0c33001fc0e1c007f0383001fc1a24007f0c31001fc2cfc007f063d001fc194c007f0647001fc000c007f0c37001fc30bc007f038b001fc0e3c007f0399001fc1544007f066d001fc00fc008f0047002dc2fac00b70705002dc016c010301030040c018c010302650040c237c01030bad0040c1c64010300890040c06940a51006381cc8018e18c6006381c88018e071a006386198018e070e006386178018e18620063835c8018e15ce006385cf8018e034a0528802dc0e4400b7038d002dc30cc00b70387002dc0e0c00b70005002dc000c00b70b3f002dc30c400b70647002dc194c00b70009002dc0e2c00b7038f002dc1a2400b7063d002dc30bc00b70399002dc154400b7066d002dc00fc00b70047002dc2fac00b70705002dc006400b7030f002dc107c00b70633002dc30dc00b707e3002dc194400b707e7002dc2c3c00b70933002dc08fc00b70a91002dc1a1c00b70a1305a440166185e0059800f801660c7a00598319801660716005981c780166021200598081801660cd60059845781a92008f03990023c318c008f05510023c0e0c008f06890023c30dc008f0c2f0023c0a54008f0c310023c0e2c008f038f0023c326c008f00730023c04f4008f0cc30023c011c00b30b5b002cc2da400b3069d002cc2d54173d003f8618800fe0716003f81c7800fe000a003f81c8800fe071a003f8619800fe070e003f81c1800fe0d12003f859f800fe0c7a003f8617800fe0006003f81cc800fe0aa2003f8336800fe18c6003f800c800fe0012003f8328800fe0c9a003f861b800fe0fce003f85d7800fe007e005985f5801660e0a0059802c8016e0082005b80288016e0212005b81328016e161e005b811f82dca00b30baf002cc30c400b3038b002cc0e3c00b30b3f002cc18f400b30c2f002cc0e6400b30551002cc19b400b30c63002cc0e4400b3038d002cc30cc00b30387002cc194400b30647002cc30dc00b30295002cc09a400b300b1002cc029c00b30bad002cc25fc00b306e7002cc1fec00b30a31002cc2c3c00b301030634401460716005181c7801460c7a00518617801460cda00518328801460c9a005181498014600920051831380146108a0051802080146009a00518572801460ad2005180648014601ae05848020c19b40083001f0020c19ac008308fd0020c262c00830041028b40126185e0049800f80126052600498084801260206004983358012611fa0049814e815a2007f0c31001fc0e2c007f038f001fc0e44007f038d001fc30cc007f0387001fc0e0c007f0689001fc18f4007f0c2f001fc0e64007f0551001fc19b4007f0c63001fc1e8c007f0bdd001fc007c007f064d001fc191c007f0c37001fc0a54007f0243001fc326c007f013d001fc2924007f0bc7001fc00bc007f004d001fc2ae4007f079f001fc30ac007f026904c0400be185e002f8344800be003e002f8328800be0c8e002f830e800be112e0584800cc2cfc00330c31000cc18cc00330c37000cc0024003307e3000cc30bc00330005000cc0e440033038d000cc30cc00330387000cc0e0c00330689000cc007c0033038b000cc0e3c0033063d000cc0e8c00330295000cc191c00330409000cc1944003307e7000cc1ecc0033068b000cc0064005f072d0017c01fc005f07690017c0994005f02690017c00bc007f08cf001fc08cc007f0a13001fc1ac4007f0c2b001fc1cec007f0ac5001fc2664007f01b5001fc139c007f0cc1001fc09c4007f08a9001fc1fe4007f0277001fc1614007f0493001fc08f4007f0535001fc03d4007f004d001fc15040a39) (ReplayFast.packedGroup 3 0x5386198014e070e005381c18014e0d120053800f8014e0ca20053831e8014e0c9a005383238014e01060053812d8014e00ae005380298022618a2008982ec8022605fe0089851d802261876008985e880226011200a5823e80296120a00a582af80296046207da8044c0bfc0113072d0044c01fc011302650044c0c5c01130c370044c1f8c01130c330044c0e1c011307e70044c0a54011307f30044c2b3c011308cd0044c30ac011305270044c16bc011305290044c0aa40113000b0044c20040113060f0044c1d1407390083859f8020e052a008380048020e1862008383238020e0c660083801f8020e0032008383968020e127a008381c88020e071a008386198020e0a46008386178020e000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e3000cc0064007f003f0029c1cb400a7007f0029c020400a700530041c107c010708cf0041c08cc010706b10041c2b0c010701b50041c139c01070a9d0041c08f40ff10053859f8014e000a005380048014e00320053801f8014e0102005386188014e0c660053861b8014e0fc6005383f38014e0e5a005383b48014e185e005381c88014e071a) (ReplayFast.packedGroup 1 0x1300050004c2cfc00130c370004c1f9c001302950004c30c4001306330004c191c001304090004c00240033))))
def a20 : List (Nat × Nat) := [(4,0x1ac01e20e40600240100011), (23,0x6b032e9740aa81c50880278138090018008003a011), (32,0x702357955023c06102a013c07c037010007c022004), (35,0x3811abcba011e04f02700ac05402780dc04000e), (36,0x5540e285840c205e02800f806e030010007c022004), (40,0x7023581974aa81c5040018407c037018008003e011), (44,0x3581974aa81c50b083800c203e018008003e011), (45,0x197838a0ff07c83c41c80e106002bc13c09c048017007c011), (49,0x35807142200f8078830016e09903c00c0040011), (66,0xcbc5540e283fc1f20f107203501800af04201780a0037010007c022004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x786188001e185e0007842d8001e0006000782058001e0aa2000781cc8001e0e5a000782ce8001e186e000783f38001e052a000781498001e0d12000783458001e003e0007846c8001e000e00338132800ce0df2003384d6800ce1866003384ea800ce070e00338291800ce0e2e00338293800ce11520033838a800ce0f7a00338046800ce116e003383d8800ce014e00338615800ce0c360033830a800ce0bde00338339800ce0556003384e8800ce05aa0033807a800ce009a0033804a800ce014200338084800ce056600338153800ce0a8e00338253800ce148a003381a5800ce01f20033834d82162000f068b0003c0024000f08370003c0014000f06890003c00fc000f07d50003c1644000f0b3f0003c30c4000f0c2f0003c216c000f00030003c102c000f05510003c0e64000f072d0003c0a54000f02930003c01cc000f032d0003c0754000f032b0003c075c000f01db0003c1924000f09e10003c22d4000f0c330003c30f4000f05230003c001c006708610019c173c006702b50019c00cc0157004d0055c01a401570a6b0055c1edc115900738002801ce0d1200738004801ce007e0073802e801ce0b2200738001801ce0816007382a8801ce073200738396801ce167e0073861b801ce0fce00738617801ce052a007383f1801ce0ed200738134801ce00e600ab8174802ae05da00ab8179802ae0c9600ab8619802ae070e00ab8291802ae166600ab8567802ae043e00ab818a802ae08d600ab8482802ae067a04ce8039c000c00e700090039c102c00e705510039c0e6400e70b3f0039c30dc00e707e70039c00fc00e7005d0039c1cb400e707e30039c1da400e702690039c30bc00e70c310039c001400e706890039c236400e7001f0039c1a2c00e708370039c1f5400e705910039c216c00e702950039c0e2c00e7038f0039c102400e700730055c30cc015706e30055c06840157004d0055c040c0157066b0055c244c0157034b0055c0b640d7500738344801ce003e00738345801ce070e00738291801ce1666007383df801ce0f7a0073815d801ce12b6007382c3801ce0f6200738352801ce0a520073802681552007f0003001fc0024007f040b001fc1544007f0399001fc1cb4007f0005001fc2cfc007f0c37001fc1f9c007f0295001fc07e4007f003f0039c0a4400e702110039c13a400e70a770039c022400e7041f0039c08cc00e706b10039c01cc01570aeb0055c2a9c015705350055c1f7c015701ff0055c08f4015700530055c1fe4015705650055c0994097d008981348022619360089813e802260e5a0089861b802260fce0089861780226052a0089814980226186a008981c480226011200ab81c1802ae070e00ab81e3802ae186600ab8325802ae0d4200ab83ae802ae0df200ab8132802ae014a00ab8129802ae010600ab84dd802ae0ae600ab84a9802ae185a00ab81e0802ae078600ab8363802ae015200ab800f802ae18fe00ab8026802ae0c1600ab83e5818b2015306e30054c311c01530c290054c0194015300690054c01dc015309e5053540296186e00a5839680296070600a581c380296186600a5837c8029604ca00a583ae802960d4200a5832580296193600a5814a8029609d200a581088029603f200a5813e80296185e00a5861a80296071200a5829a80296088200a583ef8029603fe00a580fd8029604ae00a585648029604f200a58296802960a3e00a5802980296078200a58052802a6131600a980268182a014b0c470052c30a4014b01a10052c00cc0f9d0089813480226186e008981088022603f200898396802260fce0089861780226052a0089804080226062e00898101802261492008982a28022604f6008980448029605d200a581768029605e200a5832580296089200a5802d80296098a00a5819a824120113072d0044c30dc011302110044c07e4011302690044c0204011305450044c09ec011302950044c30bc01130a490044c1a1c011306890044c007c011308370044c326c011304e90044c1f9c01130abb0044c0994011300830044c016c011306a10044c1b8c011300650044c18c40113004d02e94020e186e0083814a8020e09d20083855d8020e04ca008381088020e03f2008382a28020e0406008381488020e1862008384828020e0462008384038020e121e008383668020e13ee008384cd82a0201030c2f0040c1a240103001f0040c326c01030c370040c0844010301f90040c1cb4010302950040c0a4c01030c310040c1a2c010305350040c09dc010301ff0040c0204010702ed0041c0764010702f30041c192c010708810041c30cc010706310041c0e1c010705230041c1854010705cd0041c149c0107025d0041c087c01070315023540206186e008180fc80206042200818396802060a6a008183ef8020604f2008180ff8020604ee0081834580206106e008183448020619360081814a8020609d2008183f380206185e0081861a802061576008181928020604ca008184f58020600a6008180408020e070e008381e38020e1866008383508020e0dc6008381708020e009a07968040c275401030c2f0040c007c010305270040c22a4010300810041c1854010708750041c148c010706bb061940206185e0081800f80206186e008181498020601b6008183188020605a606d68029c0a4400a70c370029c30c400a70573056a400fe167e003f861b800fe03f2003f813e800fe0006003f8004800fe0816003f82a8800fe0732003f8396800fe000a003f83f3800fe185e003f814a800fe0526003f8618800fe072e003f8342800fe0d32003f8532800fe13d2003f84f5800fe1102003f8132800fe0d2e003f8426800fe116a003f8425800fe1866003f81c3800fe0706003f8344800fe106e003f800f800fe0032003f859a800fe0622003f8527800fe139a003f83fc800fe1856003f8451800fe015e003f8343800fe0b72003f8026825aa00330c37000cc30bc00330295000cc096c00330703000cc19c400330899000cc080c1045) (ReplayFast.packedGroup 3 0x2930003c30d4000f07d50003c001c006703830019c0e1c006703c70019c30cc006706490019c192c006706a10019c1b8c006706f90019c1f8c006705ab0019c0994006707690019c09a4006700330039c007c00e700270039c013400e701090039c124c00e7048f0039c0d2c00e704af0039c035c00e700c903164009e186a002781c48009e070a002786188009e0716002781c78009e0f2e002783528009e004e093a8019c30dc0067072d0019c1be4006702650019c30bc006706a10019c16ac006706490019c311c00670c010019c0684006701030019c12bc00670a170019c03bc00670bf50019c147c0067021d04554001e000a0007801f8001e0faa000780048001e00ba000782c88001e167e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3890039c00cc00e701030039c043c00e70ccf0039c215c00e70b7d0039c2b3c00e701b10039c0f0400e7060501e1400ce0696003383bc800ce01fa062c8003c0024000f003f0003c0174000f05910003c2cfc000f0c310003c30bc000f085b0003c000c000f040b0003c1544000f03990003c1cb4000f00050003c30dc000f07e70003c0a54000f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3830039c0e1c00e70c330039c1be400e702650039c311c00e70c2f0039c1b8c00e7056b0039c1a8400e705ab0039c192c00e7063b0039c0a5400e702930039c30d400e7) (ReplayFast.packedGroup 0 0xe70c370039c1cb400e7059f0039c19fc00e7))))))
def a21 : List (Nat × Nat) := [(3,0x7883901800b604c0240100011), (12,0x5d00e284001f20e40708278120021), (19,0x1ac423c0e006a030013008402a013c07c037010007c01c004), (25,0x1ac4cbe16006282000fa06102f014008a020), (31,0x3c41c80e10600240100011), (41,0xe284001fe0fc07c83c41c20c806002a413c090), (57,0x6b10e283e41e20c004f02000fa061028008003c011), (64,0x1ac4ba01c507f83e41e20e4070830016c09e04c024007c011), (65,0x7142000ff07c83c41dc0e106002fc16c0ae04f0264120084), (68,0x6b10e283fc1f20f107203841800bf05b0278120011), (82,0x1ac4ba21c507f83e41e20e4070830013c09804800f806e011), (84,0x32f87141800a104f018007603701800b40520240100078030011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x730395001cc01cc007308d9001cc0a34007306eb001cc09a40073000b001cc1f8c00730a1d001cc233c007305a1001cc0a5400730293001cc30cc00730c2b001cc0e1c00730521001cc1df400730383001cc1a1c00730837001cc00e400af0247002bc076400af042b002bc20a400af0acb002bc013400af0857002bc26b400af010b002bc1c8c18790039861b800e60e5a003983f3800e6186200398148800e6003e003984e7800e60e76003983f1800e6143a00398467800e604660039820f800e6052a0039803f800e6081200398562800e6036a003984cc800e609ce003980b8800e6153a003983fc800e604160558800fc0a54003f032d048c4002e000a000b801f8002e0faa000b80018002e0012000b82058002e0aa2000b81cc8002e00ba000b80038002e0466000b82c88002e167e000b86188002e185e000b842d8002e0e5a000b861b8002e0fce000b814a8002e0526000b861a8002e0712000b81c28002e0dd6000b83f18002e119e000b850e8002e139e000b81348002e051a000b839d8002e072a000b80398002e003e000b846c8002e001600398325800e60df200398019800e6081200398562800e604ca00398084800e60206003980da800e6133200398249800e6091e00398138800e61152003984c8800e60c5a003981e2800e60eee093a8005c30cc00170c2b0005c0e1c001702c90005c0e0c0017068b0005c1714001708eb0005c04240017034b0005c12bc001700ef04364001e00120007801f8001e00ba000781488001e0b220007859f8001e1862000786178001e10b6000780018001e0816000782a88001e07320007861b8001e052a000781498001e000e000b818b8002e00160039846c800e600ae0039801c801de064e00778139801de03aa007780eb801de03b600778324801de18b60077848b801de14560077845a801de1866007781ca801de0a4600778034801de021200778081801de0f2e00778590801de04d200778058801de18ce05208034c0d2c00d307790034c03f4170d00398004800e6007e003982c8800e600160039802b800e6167e00398617800e618620039846c800e6003e00398003800e600ba0039842d800e6000600398205800e60aa2003981cc800e60e5a00398002800e6186e003983f3800e6052a00398149800e6186a003983f1800e60ed200398134800e60072006981c1801a6070e006981e3801a6186600698325801a60d420069849e801a6072a00698019801a60212006984c5801a618fe0069828f801a60392006981188241200730003001cc00240073040b001cc154400730399001cc2cfc00730c37001cc1f9c0073003f001cc01740073072d001cc1f8c00730769001cc09a400730591001cc002c00730057001cc30bc00730c31001cc23640073001f001cc001c0073085b001cc167c00730005001cc0a5400730293001cc20dc007300390034c192c00d306f90034c24f400d302650034c0e5400d300330034c042400d301030034c173c00d309970247400e6000600398004800e60816003982a8800e607320039859f800e6186e003983f3800e6007e0039802e800e60e5a003983f1800e60ed200398134800e60b2200398005800e600ae00398617800e618620039846c800e6003e00398003800e6062e0039842d800e60b4200398002800e6052a00398149800e6186600398291800e600260039801c801a61902006980ec801a6085600698500801a611020069821f801a615a2006981ca801a6009a00698084801a613160069847e801a60f6e05468026c0d2c009b07790026c03f412b900398618800e6167e0039861b800e60fce00398396800e60fc6003983b4800e604d200398619800e60a4600398009800e60b220039802b800e6185e0039846c800e6003e0039842d800e6052a00398149800e600fe0039849e800e604ca00398429800e6091e00398042800e6009200398127800e608fa00398482800e60072004d81a5801360636004d81188013605fe004d813d801360906004d80c481f6a002705910009c015c00270c2f0009c23640027001f0009c216c0027004d0009c040c0027066b0009c262c002706910009c0d2c002702d902a34002e000e000b80048002e007e000b802e8002e0b22000b859f8002e1862000b86178002e10b6000b80018002e0816000b82a88002e0732000b83968002e0b3e000b80028002e186e000b83f38002e052a000b861a8002e0712000b81c28002e0cfe000b86238002e0706000b81c38002e1866000b83248002e0c96000b83f18002e0812000b849e8002e0ed2000b81ca8002e00e6000b812d8002e103e000b817f8002e1476000b81928002e00d2000b80058004e1256001382078004e08fa001380f98004e03ea084e8005c0e0c001703870005c30cc0017052d0005c0bfc00170c370005c1cb4001706f90005c099400170c2f0005c1b8c0017056b0005c192c001703170005c30d4001703890005c2ce4001703c10005c16bc0017047d0005c002c002708010009c06c4002704a50009c1d14002703c30009c004c073900698004801a60b3e00698002801a60cfe006981c1801a6070e00698619801a6000600698205801a60aa2006981cc801a6007e0069802e801a6000e0069859f801a6186200698617801a610b6006982c8801a6052a00698324801a60e5a00698325801a6127a006981ca801a600e60069812d801a6186a006981c4801a6070a0069840f801a605fe0069851d801a60a5a00698192801a6186e006983f3801a60fc6006983b4801a604d20069837c801a604ca00698623801a60dc6006982b5801a608120069831d801a618320069833c801a60b3a0069803e801a600d200778495801de12b60ab08034c050c00d300770034c01a4011b0c370046c1cb4011b03830046c0e1c011b0c330046c1be4011b02650046c192c011b0c350046c0e24011b0b390046c0f04011b047d0046c30b4011b054d0046c06c4011b06c90046c181c0785
def a22 : List (Nat × Nat) := [(3,0x3c41c80c005b0240100011), (5,0x7883901a80c004c0240100011), (9,0xd6265d0e284441c008001f00dc03e011), (15,0x197438a10007c835416e07e), (28,0x1dace066b132f197438a10007f83f01f60f907883b81c80e006a033c1800b704f0240100061028013c040011), (38,0x1ac4cba1c50b0021410007d03081780a0020), (52,0x1ac42c00cc064030010007d03081780a0020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1652 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1652 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1652 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1652 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1652 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1652 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1652 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1652 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1652 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1652 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1652 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1652 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1652 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1652 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1652 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1652 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1652 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1652 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1652 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1652 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1652 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1652 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1652 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1652 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1652 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1652 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1652 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1652 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1652 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1652 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1652 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1652 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1652 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1652 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1652 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1652 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1652 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1652 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1652 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1652 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1652 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1652 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1652 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1652 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1652 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1652 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1652 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1652 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1652 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1652 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1652 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1652 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1652 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1652 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1652 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1652 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1652 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1652 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1652 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1652 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1652 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1652 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1652 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1652 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1652 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1652 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1652 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1652 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1652 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1652 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1652 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1652 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1652 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1652 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1652 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1652 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1652 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1652 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1652 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1652 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1652 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1652 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1652 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1652 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1652 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1652 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1652 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1652 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1652 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1652 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1652 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1652 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1652 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1652 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1652 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1652 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1652 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1652 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1652 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1652 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1652 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1652 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1652 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1652 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1652 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1652 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1652 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1652 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1652 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1652 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1652 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1652 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1652 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1652 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1652 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1652 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1652 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1652 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1652 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1652 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1652 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1652 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1652 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1652 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1652 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1652 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1652 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1652 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1652 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1652 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1652 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1652 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1652 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1652 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1652 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1652 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1652 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1652 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1652 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1652 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1652 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1652 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1652 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1652 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1652 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1652 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1652 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1652 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1652 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1652 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1652 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1652 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1652 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1652 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1652 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1652 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1652 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1652 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 51, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1652 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10163) : outRef i%2≠0 → outRef i/2<1652 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he79_119 : i<7616
    · by_cases he79_99 : i<6336
      · by_cases he79_89 : i<5696
        · by_cases he79_84 : i<5376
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
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
            · by_cases he86_87 : i<5568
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
        · by_cases he89_94 : i<6016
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
              · by_cases he92_93 : i<5952
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
          · by_cases he94_96 : i<6144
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
      · by_cases he99_109 : i<6976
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
          · by_cases he104_106 : i<6784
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
    · by_cases he119_139 : i<8896
      · by_cases he119_129 : i<8256
        · by_cases he119_124 : i<7936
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
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
          · by_cases he124_126 : i<8064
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
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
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
      · by_cases he139_149 : i<9536
        · by_cases he139_144 : i<9216
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
          · by_cases he144_146 : i<9344
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
        · by_cases he149_154 : i<9856
          · by_cases he149_151 : i<9664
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10163 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10163 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10163 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10163 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10163 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10163 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10163 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10163 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10163 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10163 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10163 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10163 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10163 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10163 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10163 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10163 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10163 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10163 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10163 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10163 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10163 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10163 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10163 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10163 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10163 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 52, newAt (1600+i.val)<10163 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1652) : newAt i<10163 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
