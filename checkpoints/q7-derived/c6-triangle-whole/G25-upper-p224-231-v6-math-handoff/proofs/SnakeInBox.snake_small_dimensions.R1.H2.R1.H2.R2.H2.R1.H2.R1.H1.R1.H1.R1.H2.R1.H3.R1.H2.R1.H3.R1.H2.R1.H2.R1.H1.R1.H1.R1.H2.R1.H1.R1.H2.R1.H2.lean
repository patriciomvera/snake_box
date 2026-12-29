import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x86f219514621c686ee1b0865033c40a033b409833a86ea1af868e1933c081ea07a0efb079cef90798621298c6392ff068f28021ae868a1922ce61a18644b330cb43292cd4b340c9a190248492c0764920247c1d6145850a0f3c3e00f543d00bc42ee0ba82ac0aec2b20ab41af06b01a9 else (if page < 2 then 0x359d5ad31f4c6b31f0c6a31ed5a25660ae42bccae351b4aed51a94631fd946652a21c013ec521148150750ac51e520a1d486d140b501d4060d143440d0947c51ee1ca86a02c150113fd4ff01f507d142a5099425350cd4f3500d54874e1be876e1d286f619623d47bd3eb878442221d1 else 0x5a7e205881220287fe1e8876a1d0871619f88061fe878a1d94dd53844dd138788021fd87861d8873a1c34b1d2d6562d2d556292d956321fc87e21f687961e0875e1cd870a1b686aa19c45e951454590e0437d0f043790ec3fc8ff14008ff03ff4ffc59261f7875a1cc87061b586a619b)) else (if page < 4 then 0x62ae0a07715dce7d2ddc27d45dc37eb1f4773b53354cd938e70052e14b7dc1b4b81e9a6b6da156851e7079b5e7564919226ca1b4e714db0d6d89b176d11c3e7409d0073fdc187065c146425908704590769b9ad063d1a6d61599d46749988665598d662998961458e5638d5fe5819600 else (if page < 5 then 0x809a0258522028852a17d8619fd084e1fcf7f5e0ff7b79edb779ddec8421d8a765dd8983e5d918491d9583d9cd173420d8736a0d183520d36eb9bb06eb1bb16eb60cc6b394dc54a9a816a020a9829e0a66869a19685e0df83799a0667e0a5828999d827609c64ae0bb64a20b682d58ac else 0x3b0d2300004e5e39608bd20f88340cb01db88ee09a4fed7175b956e35b216c459c56685985658593d63958455c356c95a956754bc522147750c53f74c3922143d5038401cf0e3b24e423604c802d30af724ec8cf20445230fa03460b101f605c215c857a15f86221588606061862a01c))) else (if page < 9 then (if page < 7 then 0x8515c2570921366fca1268486134848e12075f600275bdcb87b41caa7e9dcb27b25bd16fcde576fa9e536fb5ff56fb1f93792d89b79258776fa5be561d1be267699d8675590c63ad8ec5b050343c24f0b568d0d631710d23fa8ac74a44ad43f8c8ce3b208c44ef48c8231cec44c2c8c6 else (if page < 8 then 0x55694e813fd64758a55a055a54a4596d65a01494605b556e07ffd34b7e9128d5c296fe88d222d88b222b88a6225888e220886e218885e213884220700a5e0c6aed8d877f44766af20cb4524df037acded47b51cd6ff5afb6365464849e12985aa18579f20c082fe1728389d15851e0e1 else 0x7849e157fb994a816da9f6a5daac636a0c57a29e885cd5f0a852d2d43abca724b24ea34b950bb4f0a02a7e653977fe971a34458c56ae9b37008d7254738a71370d0b9482118647493ab543da23356165088bc00b3834010394000e20bd47854f53b94c24ebb56d55b4384966b5afd5fa)) else (if page < 10 then 0x4bfcdee54d8e8809ec27a0f1c2054f7d3e1113444b47b11ef47c44d50945dac0dc888e0dea0277f9e01f653594e8081bc562f1f3c785e11509560638192065819df4080f584a6571eee7465af479f5af665dda687fb55aa815e15383102df0a0d590747dd206ae43ba65e597b654592e else (if page < 11 then 0x53e5c92082d593784caf16b944784de1e144208f8057e52894509d7555752cb0dfdef24e241cd3a6825e423c88c0dd8ad83a142e33bc09152450b2d3791e1606f8e61724201665999e88054fef6d01b037391fa063498d47e7d9b3847953430a8a99221d1d7477cea965f58db3d68296 else 0x71096853a108193a904c123f046007f8dae0d98e9b0d2c48813b508b114c27c3ac0eae42f978746fdbb456cc33364f60146bfd1da0ecc29c08459603c218fb5c01e847d3544b717150e2195c9a74d818a56da2360924203624c08a0de0377585807774a99c83a0086688e460b1de14fd)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x358d9586c941e4827e0c128e4ee823e022158e94f51f6021921f017362cde313ebd4f10e4d5776dd9b236f4c4d984adfe12a0c0923a7c3b74d84d97543464d7a0d61c0d5434c0b4ca8a088c1fa1b9ca854b70b1f1da81df1b2d1ee2260abb21dd2c22c21dcf6579ecc0571c437b5d68c else (if page < 14 then 0x20c97815c71c0864e212f81651cb0810c707bbd4e63ffc90d57184ae64690e606c87496aa9a610f001ff0eb43ae66a4e876da569a67c16137e6cd5f4528c1a1dbc07949c045485b1ce86798817777206254449ee33ecbd62060e545c887600eb1ff169a42563f742221118d836e7c84b else 0x36e035613983fa5c9d74b5e69b0a061c28f2b303b208fc3a20e61754102950b46f8c4869287725d7c3b8239992c6c79bc976590e928c991c64110976c5567f8589d8f3e7c0bf11d07682369172487032464c8e26783ddab6c8a0f86ef1cee4cc5cba5c98e2c5ded77f7eed981686d77c)) else (if page < 16 then 0x77aa11184b9f62779211a858523788f19056008e5c4e813c13c65e9e2a75d906e31eb343b84346c5818d5fed0b82d7a13a1ffc93555f03362a2569738dd1ae7d311c860c0a9a7e3609b48792206d1a23057357f758f59dd723006e4535729019d0c100c0a8737c446124213db30283f5 else (if page < 17 then 0x4f00d62121829b30a044107ddd2b3c454e139fdb907c1c3703c192805ecde6b611c44e5cbd8be6f380910305a8a24104db023db3c389d7ff5ec58095ff14cb80dde9d81360365f51b58735204c5c7a0495dd18337d545776d5e0f56d31b47737c01f753183a5f9dde98415e715aca106 else 0x71e5b606404eb34d3993b63e546e4fd501638f8e2a38c0e4038b59a165d5b1f6778c3f00a97927b611b3739e0d6255ce3b0b160d773e1aae6a25f0d7f360d5109a09e57d972e6045d1272456ad5d298f16d2c3d7703d4cf7e456140a95264089202d357157a75c4e9c1d903bc2a3a100))) else (if page < 21 then (if page < 19 then 0x3f584c08141f4e0d217b45de84c72a8d98666157a10429acd30992a703c081b5ae9b6a76b55596cd91446cd5b383f69834673d1d16db0fb95b311e48129fa55ff8aa260c8d602b8446b1360d6a0cac04945f5faf71358666bf5bbe6455a1d7525c956efc083724ddd96339a1c61c9ab2 else (if page < 20 then 0x3ed5c4436717206f111aa1e20c42303c1e50cc9c76472987b5dcdc411e1dcd5752c77429dcd4d5341cd6782da032a19b244a28d4517acc496e017390c4e0f13974a3a6bf1bb92b19c8474f47634ef87e66cfe2067920ddc7f297f24d5d7c6379d32a120c0c40291fcb2fddf4f77217d9 else 0xf088ba2b398737f1c0754f158dd75b04271ce049c7d2535542e873919758977ea9d4074a15286531f545e180f103ad19e1f24064459410d429574f01418195fb951e4a4c4dc1389aa90c598ca310403f01097465f1c4280e1c77d1dcc4e400ec614549dc70464993524711c70782104)) else (if page < 23 then (if page < 22 then 0x22548975fccd5e3fa526710780a360bd8235f457dd5f307511e0e0695a485e15bf569135fcd47840a06a81b14eb4d1ce7c39d15d6577568357995eb59f56ce57856b6217d6794c8125d5a216db27ecd8a14e03d85e410dc1c0dd2c4818293749191332d9ce919b0708062c7610efdf52 else 0x5d1cd9128357a32d896025e617a00cd0c3b0db448c35740d02059d4f6d6509f43c5b5c6d69a225a8d1d943c90957b3881e1e9a0686194bdf10a475e2b2971011c5e114e2dd475c597a5203ce3527e9b3e03580d163c0e285840242123dd48812d60f2ab916f2d85a935e74fa6361593c) else (if page < 24 then 0x5a3404f3400e1980bc80d70b07626d8d6a45aa56ab38056aa5aa12b6293d6a65a9c72d1090c143f2c7a31e90ffe570879d1d7ccff2a21b08380006c03b4d24347cd4681b42c6757dcbd389575238852113891bb7778d7da68197de6d59813619c57e01a0a0c388909b43610a86ef4094 else 0x223f6dacad23860ac315f0fb12ae0ab92b80fb014e54a3467539d4e8937b72c0c4731750033e716af4ec4ea15ab979b466d19c7a190e1095cbe938f424e2b10c453e8cc465ab03ab7a01f9e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x87521d487521d487521d4629a1d487500df87521d4875045a5e3d1df76cd78759cd6722829aa8345dcd60ef8c392afe1d45d7dc8e30fcd220ba9ade311991d6fec2e90361c2350817ad875149e5c817a059c40d50000d2131c91e3388424a54206a328ad766709dadb3814e073829e27 else (if page < 2 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487500dd87521d487521d487521d487521d401ce1d487521d487521d487521d487521d422461d487521d487521d487521d487521d430161d487521d48750a1187521d48750ab987521d4 else 0x87521d487521d48751eef87500638751a4087521d487521d487521d487521d487521d487521d487521d487521d403b21d487521d487521d48750d4e87521d487521d487521d487521d487521d487521d487521d4875046387521d487521d487521d487521d487521d487521d487521d4)) else (if page < 4 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else (if page < 5 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4))) else (if page < 9 then (if page < 7 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d41e1a1d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else (if page < 8 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d408921d487521d487521d487521d487521d487521d487521d487521d487521d487521d4)) else (if page < 10 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else (if page < 11 then 0x87521d487521d487521d487521d41d6e1d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else (if page < 14 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else 0x87521d487521d487521d4875076c87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487500be87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4)) else (if page < 16 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else (if page < 17 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4))) else (if page < 21 then (if page < 19 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else (if page < 20 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4)) else (if page < 23 then (if page < 22 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4) else (if page < 24 then 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4 else 0x87521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d487521d4)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x97847e5e111bc056027007cb42532d08fcb423b2d088eb01680ac017ac07602d015f602d015802f580bc05a02bbc05a02b005ca423f2908eca423329088e701b80bc04fb80bc04e007ce029013801f380dc052027dc052027003e701780a404f780a404e0078403a019008e1010807c0330807c032011c202100f8076100f80740230807c03a0198f84763e1198f8447f010807c0371d08cc742230807c03a01bb603b00d802fb00f806c0176c03e01d00df601f00e806fe01d00d802e32111b202100c805eb80dc03e017dc03e017003d700f806402fb807c032017f806402e0079e02f00f803e780bc02200f8403a011006cd016807401b3405a011006da01d0088036680b401a00bb403a00d005da011006802e100c804401324052019004c901480440134806402200992029004801e900c802400f48044012007,0x9e409ce09b8098b0975095f09490933090508d708aa087c084f08390823080d07f707c9079c076e0740071306e506b8068b065d0630060205d505a80592057c056605390523050d04e004b204850457042a03fe03e803ba038c035f0331030402d802aa027c024f022101f301c60198016b013e011100e300b50088005a002d0000) else (if page < 2 then (0x30817c09e01f8103e81840bbf40c205d00ee102e813403bf40ba05b00edd02d813403b840ba05b00efd03081740b7020790308167c8164092019f206102c806708164092019f206102c8127081640ae019c205902b81278814409a049e205102780478814409e049e205102781369e11fa701b80bc050027812808c00ecf037813c01f9e05f027803f3c0de05f027e781bc09e047cf027812c01f9e06f027812e9a12da684776817409a045da04d0258116e8134096045d604f025802ed813c09600b9e04d025802f5813c09a04bb604f026812e92129a48466c812408a009d205902481174812408e045b204902381173813c08e007ae04f023801f3815c09e047ce04f024811eb813c092047fe03f017807ff80fc06e01ffc06e02f00fff01f80ec03f3b096cec23f37097cdc25b3708fcdc2233605b00f8070037019009802dc406202d008f101880b4053880b4052011e203101780b65e12d,0xad20aa40a750a470a1909eb09bd098f09610932090408d608a8087a084c081e07f007c207940766075006ec06bd068e065f0630060105d205bc05a60578054a051c04ee04c00492046404360420040a03dc03ae03800352032402f602c8029a026c023e021001e301b5019f01890173015d0147013100cd009f0071004400160000) else (0x10207f03c81c6fe17dbf85e6fe171bf8586fe137bf84b6fe129bf847efe111be85c6fa161be84befa12dfe07b02d80eff81ec0d603bfa07b02d80eff81f40f603bbc85c6f2161bc84bef212dbc84a6f211ffe07702b80dff81dc0ce037fe077033815fc81dc0ce037f2077033815ff81e40ee037fe07903b815ee2161b8853ee214db884dee212fb884b6e2129b8847ee211db88466e2111e206f02780bf881bc0ce04fe206f035813fe81b409a02de206d02680b7e81c40da02dda06b02680b7881b40d602df206902480a7881a4092029f207103480a74819c092029f206903380a7881a40ce029f2071034819ec214fb084b6c2129b0847ec211db08466c2111,0x80907da07c407ae07980782076c07560740072a071406fe06e806d206bc068e06600632060405ee05d805c205ac059605800552052404f604c8049a046c043e0428041203fc03e603d003ba03a4038e03780362034c031e02f002c2029402660238020a01dc01ae01800152012400f600c8009a0084006e00580042002c00160000))) else (if page < 4 then (0xcd064831410baa0cd0648317fc17e0af04fff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb057df82ec15e09fff05f82ec16f7e0bb05b82bfe817c0bc05d82c815409abe05e02ec1640aa04d00ebe81780bb05902a813403abd05d826c077ec0be05c02dc1640a604b7b82dc12e037b7053825c06fee0b7053825efc16e09701bd882bc15a0a9ef05782ac11fd60bb055822fac15e0ab045f482c41520a7b105782a414fce0b7057829edc15e0a7043db82a414e087e10508264123c20a104e82478414209d04cd08274132091e1050827c1234209f04c82468413e09d048d0827c13a099db05d8274137b609f04e826eec13e09d04ddf82dc13e097d705b827c12fae0b704c825f5c132097043db826412e087b704f826412f3e09904b821ec4142091046e7827c12208f9f048823c10f9a09d04882373412208d042e6824411a08b9d048823411742099048822724152099044e482a4122089c904c824411352099048822724152089042e4824411208799048822410f020790388186040fa079030c081fc0e2061,0xc5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a3009da0984095508ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x7f83ec1d60bbfd07d83ac177fa0fb075836ffc1fa0fb05dff83f41f60dbff07e83ec1d70107f83e41effe0f706b82dffc1ee0e706bfc83dc1ae0b7ff07c83dc16ffa0ed0758337e41d20c9054f483941920a9ff06f833c13ffe0e106f827f841be0db067fe837419a09dfd070837413bc20dd0668277f41c20dd066f083741aa09dfd07083741abfa0dd06d8277841ba0db066fc8364192099e106c8324133f20e106c8327841b20d504cf083641aa0c9f906c835c193c20d906b8327841a20c9048f0834419a091d10668324123c20d106782474419e0c9048f0834419e0c9ee06f034019e0ca063023bb81bc0d0067832811c04ecf065831c09fda0cd06282377419a0c5046f6834419a0c5ed066832c18bba0cd0658317ac19e0cb045ed833c19608bcf066832c117d60cf066832f6c19e0cd065f4832418a089d90648314113d20d90648317641a20c9062e4831c18a089e9064831c18bb20c906383179c19e0c7043f3835c19e0c7cf064831c10fce0cf064831f5c19e0c9063ea832418a085,0xc0f0be00bb10b820b530b240af50ac50a960a670a380a0909da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404be04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x33012f6037019da029012d60239c047d00c80576013b804eb00d802e700b801fa01cb78a0c4e2811202081fb03dfc81e7dc0efea075ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b39a04dcb025e481271c08f7e03fb901cd880c6b405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e00785002c041fa0f9070c041fe0f9070c041fe0fd070c041fe0fd07cc041fe0f706fc041fe0f7077c041fe0fb05fc041fe0fd07dff83ec1b60bb,0x662064f062f060f05fc05e905ca05b805a605860566054e05380522050c04f704e204cd04b804a3048e04790464044f043a0425041003fb03e603d103bc03a70392037d03680353033e0329031402ff02ea02d502c002ab02960281026c02570242022d0218020301ee01d901c401af017f014f011f00ef00bf008f005f002f0000)))) else (if page < 9 then (if page < 7 then (0x37c1ba0dbf706b825f7c1ae097f706f835f741aa095f506e8357741b20d5db06bed83575c1abfa0bd04efe82f41777a0bb04efc82e4133f20b9054dc82a4133f20b905bdc82dc133720b7054fa02f01700b20520253d412bea0a5a504ade8296e412b7a0b9b304add82dc167ca0a9052d4829410b5a0a9052ea825410baa09d04aea826412b32095042ce826412b9608d045d582341173608d045d3825c10f8e089043c5821fe81e40ebb40d602bce047013e9033809fd81740b7f407a02df405a01df407602df2039014f202900cf901c80df901b8067901b80a7a8057a8096500af501efa015e402bc8097d01ce6015,0x7820760073e071c06fa06d806b60694067f066a06550633061105ef05cd05ab058905670545052304da04c504b0049b04860471045c04470425040303e103bf039d037b03590337031502f302d102af028d026b02560235021401f301d201b1019001700150012f010f00ee00ce00ae009a00860073005f004c0039002600130000) else (if page < 8 then (0x1b68d5e0d606a01580a9ac0d0e0ce0275a408e00772c38b83980cdcb0e060e403270236c83680b5b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f3811b6f581a27571a1f44197f4319771a17e6fc1746d315fe61126e2d10ce2c10c7f21e5eec34fbe85a755010c0840030012000ff070837019e0cd0507702ec1600af053023b981ac0c8063821bf81f80f007083781b80d00600282000c205e02c014007c02000f806801ddc0be05802bc14c08ee283341937004001c40d004f02480c005f6004001840bc05c0280082c006102f01700b00500105800f207103081780b00500105c010007103601a00a0030b802000e206e036013c09a030de05f028013e09a04b54828013209604a0247981ac0ce063821b8a04d024fa83941abfa0f506afe83d41cbfa0f907afb839c14fee0e7063f7839c18fd60e7fb06d832f741b609bfb06e836f741b60cb,0xbe50b990b670b430b110adf0aad0a7b0a490a1709e509a609740935091008fa08e408ce08b80893086e0856083e0826080e07f607de07c607ae0796077e0766074f0738072106e2068b064206060596051904d004ad044903f2039b033702e0027c023301ea01ae018b016901470125010300e100bf009d00880066004400220000) else (0x1c20de06e03601a00a08003841bc0d80680282000f907a03a01b00b8d805c02801320940444001fe0fa07b037817dbc0be050027c12c08ede050027c1340960476f02f814009f04d023b1814c096047022010ff00f007483981c80c8f807803a41c80c80547803a41cc0e406402a33015809c0468228109e00ed07503901980ac8003f41f40ec06e5e010007903a01c40ce0378003e81d00d603b01800b4049fc0f206102800dc03e019bc02000f2071033816006f2c02680f006002d01500938a0b701bdc00e206b034014009e030016c001fc0fa06e03601780b604d01f4001fa0fa07a033418a0bce202cf8a0bb01dff83b81ce0de06b82f8175900a804c022410c084b002000c2058027812404001fd604f026012e086ee05f02bc1540a60474001c20de064826412355001400600268033014009c04882381140880425c010007f03881b009e04d0184001e40ec06102f014006e01f00cd8010006102f01700920450105c0100071037013c09a030016f803a01800b805702b01520a605200c3ab1c0c0e206f03200bee008003881b80d004d0185f010007d03a01b00b803ceac70303881bc0c804fbc04e82681320910465f810007f03e81b80bc03b00ff5638183900f207103501a7761abf901c40d4069014808802400a0030013801a00c005802781380910470230041c80d4066032008802400a0030012d207203501980c8022e405a02b015004401200500180094b03901680ac0540094321f983401940500254301f983400a1e50e8417803ce806ee0b801c69c32505200924d116c1d00de034017a4c11641d00de034017b2417d82800413089320ee0374c307a01d3811bb41c0060,0x134112f812ae1264121b11d11188113f10f610ad1064101b0fd20f890f400f030eac0e490df40d9d0d460d230cbf0c4f0bf80be20bbf0b690b200abc0a800a3709ed09bb094b08e70877081307af073206e6068f063805ec05a3053f04e604ce045203d50366031c02ad0263021701e501b401830152010600ba0089005700320000))) else (if page < 10 then (0x5e010007903b01d00b0038b002000c205e02c01400416004001840bc05c02c01425006801c00c00520260124a00d003801800a40480089400e006002901300900114c03601700a004d025003220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e010007c0340160075c00e206e03601a00a0030b802000e206e03401400617004001c40dc06c02800c25c06e01f00c005e02a0074600b00380100064028008e106e035c1a00c9050027e3803c01000740340140064700b803c01000740340148e017007802000e80500190007e83e81e80ec05dc001f20f607a03241710007e83d01d80dc05ddb828013a09904b0222e014009d04c82581110007e83e81e80dc05dee02f014009d04d02533815c090047822810dfc0c005f82e816c0ae8003841bc0dc0680282000e106f03701b00d08c016004001900b0022020fc07c03c01c00c08083f81f00f00700302020fe07e03c01c00c08083f81f80f80780303f81e00ef075039815d0007e83d01d80dc05e62029012808c0440217a01700a90530290111f40ee07603ac1940aafc06002f41740ac04e7803001620ac0540243c01800b105702b0151e00c005882b8158090e8068032418c0c40447603701a00cd0650233e41ec0f407403601717c04001f40f406c02e7f83e81ec0ee06f02fa000ff07d03d81dc0def807003641ac0d40645280d405a026012c0152803400c00520260045e010007903b01a00b1c00dd06d035019809cfc06e83681a80cc04e7702c015e0aa053023a5806c01800b405400ce806c03401920c40447403601a00c90630223601700a004c8258111a00a00488238118088,0x1377132012c91272121b11c4116d111610bf106810110fba0f630f0c0eb50e5e0e070db00d5a0d030cac0c550c0b0bc10b770b2e0ae50a9b0a520a0909c00976092c08e20898084e080407ba0771072706de0695064c060305ba0571052804df0496044d040303ba0370032702dd02930249020001b7016e012400db009200490000) else (if page < 11 then (0x3811abc0c205f02a013f841bc0dc067832414009988013c0600200088030011c08d5e07903081680b3fe0e106e03601a00a0e046af03c81680b20198003841bc0d8068030013c0980484780fe06101f008003e01a0075f010007f03e81b00b803bfd07083781b00d00505f805600b2fc02a0051b6c1c0060c680b601b63405700ba000fd07a036c17609de046af06b81680a97803c81d80e807102c00de3803c01000740340190066582b81580abed60de06d833419409a03f81ec07728034019c060029008801e5007103380dc0600290124600b0037010007c032008b802000e204f02680bc05b1c02680f004001d00d00523805c01e007c03a0140065e00fe079038812406e01994012407003001480980492d02500a803400e006002e5207603701a00ce0460135e40ec05e02c015c08c016b881d80bc05802b811802d1d03d01780b805b025006ac007f03881840b004f0107c83841bc0dc06802825006801800a401e0079601b0078030016808f841920bd05482801330007e83e81f20cd05df3832416e0a90520222ec14009d04a02441170007f83f41e80cd05dde00fa0790308124053c20cd05e0274134091e106482e0132096048fe835414009d04d7f03dc1cc0d605b7302d81500a70437302d815c0a70437c03dc1cc0d605b5d027813809b0457e03e01ea0e406a71019e04fb002000e206102f013404001db002000c205e02781240400198c01a409204501c0080032014b8033c100071036017c09e030b802000e206c034013c0612c03881b007602f0168093e41ce0d8068033c192088cf064829812c08e044021ed007803481980c80480145200d0058028012408c008,0x132a12de1288123111e5119c115010df107b10240fdb0fb60f910f6c0f470f220ed80e990e420deb0dbc0d490cf20c9b0c440bed0b960b3f0ae80a910a3a09e3098c093508de0887083e07f407aa0761071706ce0685063b05f105a8055f052304e704ab046f043303f703bb0398033402d0026c020801b1015a010400ae00570000) else (0x32416e09f04e82679f83f01e007c038703011de010007903a01a00c005a02a01200700180097103701b00d005001e00c005a02a0124001c40dc06c02800f806002f013003bc81b80ce03e01b80c806002f015005ad80bc05801f00dc04c02000f806401dc00c0052026012008002200e0060022000f207403401840bc05802800e0041c409203801480900400110064001f40f206701b80c00520248801c40c203000f804401c00c8f017807c03b010007c03a00e9701c40d603e01d80c005e00e8003c81c40dc06501d80bc05b1e02f00ec04001f00b003a5007902480c00520240044b00fa06b01d80c005a0249601c40d603b01800b40497004001f40e206802780c005bb80cc05e02b014009d04a02401097003881b80d80680278124061c407c8247ab1c0c38817e04001fc0e206402f4b0076030016809003a00bd805c02741320910447e83d01d60dc06682ef7017809d04d02501237004001c40d0067030813c061b80d803e01800bc05a02a0130032aa00a403200a004d001c00c004001900b005002200e0047c832416e0af05482901118d015c0a801b809f6016e0a004c824410fd58e061c407c03c00fe07d8003e41e80f007203601900b80547c839c19e0c905b82bf58197438a04c0247101f20c90548274133da8d5e071037819009f550027f20c905802a4148099e106782ec15e09f04ed54026804401a006bf02000fe073037017b9f1bb6300380100064026008d805001e00b40520110070030011760ad050027c13a085aa804f008803c0091c030813407802000e80500190006102f014009a03c010007402800ced46af03501980c9d58e0655409701b80c803e01800bc05a00e0026a83341760a004f8276ec14009d04a0230117da8d5e023e046af009f6a381c780bc04f01f008003e016008ca00d004901800a404c011e046af03f817c0a804f,0x155a151e14df14c7142f13b3133612ba123d11c2114510e31080101c0fb80f540ef10e9a0e430dec0d950d310cc10c5d0c3a0bc70b700b270ade0a950a3109c20983090708b10872082907d0075f071606d7068d0641062905e005970558050e04f604ac043d03f403b5035102d4029501fb01b201690144011f010700a3004c0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x3811abc0be054027807f5c1920b8050027c132088f907a8324140099048ca00f204901800a40480078003e41ec0f407403801ac0c8062eb032e87141980c88003081780a004d01680740333605b01d807c03b01c00dc04d3605b01d807c037013005a2004f02680c005a011007002358197438a065d6065d0e281c40a204feac7030b8039010007903881b809a030008c400a003000e804401c0088c01600920290100064029ac0cba1c5002eb032e871410ba20c906282e01600a905275638185c025007103701a00a004501b80b4053ac0cba1c5030814409f1c02e008003a01a0066b032e87140ab0007083701b00c90500247d41b00c90500264123e80bc05b82c815a0a904a71032813c07c03b01780b401dac0cba1c506ac001f20f4073831c171a00b005002481180600290100066aa013c05e00f0024a00de06701c00c00520249601b007803001680a4019d00e046af0bf02000fe06e03201780a803e01ddfc10007103701840bc04902280c0041abc1fc071037819009fc409a03c01680a4040019008c001f20f407803601900c505c02a3ab1c0c1cc0e40330192f017007c03c010007c03a01a0070032480f006002d01500900400110070032aa04a007003001480980480110054001e40c205e028012405202000cde02c00f804001f00c805801c008a003b01800b4048011007002c011100278124060029010007c0230007903881240600290100067a01b00b7054828013208801bce80fe06b01f00ec05a01a9401c409203801480900232801b80c005202400c801e5806c01800b404801d008dc00fa07103701a00a00308e01f409a02d010007402928033812406002901200663005801b808003e01900a5e010007d03c81600ae0378f01fc09e02f010007c035f20d7067832416e09ff906482a414c0a40444001fe0f907282dc1532c01800b405401d002e682ec13e09d04cfe839419a0c9054f3f07f03c00fc070,0x162215d61580153714e0146f143013cd1369131212ae127c123011a3114c10f510c31091103b0fa10f550f0b0ed90e820e390de30d810d4f0d050c960c570c000ba90b0f0a910a4509e30972092608aa082e07bb074b06dc066d060905a6054304ec0495043e03e70390033902e2028b023401dd0194014b010100b7007b003f0000) else (if page < 14 then (0xafc5550096782bc11e0848a0430213fc1ce0de06c035c18c096f0068030015c0a8050024411c088ed610007f83e81f00ee07303781adfe0fa07c83b81bc0beb802000e206b0278134061b00a003001680a802200e0060022c008003081780b005000efd03b81d80eb0678334155d20e706f034019e0ca02774037681c40d4069014f1026c06903380f8070016d5e0e003501980c80609700f806002f011803b7817c0a004f826810fda8d5e07203881b40cc02da003701680a402200e006001ec007d03081780b004901000477816e0a004f826811df80f007203701a00cd06202b01190007d03a01c40d603b01800b4019a00700300148090040011007003001100071034018409a03c01800b404800c8003881b00d005001e00c005a0240067101bc0d0067833018c09d04d82381150007103701a00a003801800a404c0248003841b00cf04f82478183c00e1c406d82f814009d04a022f8181c80d40660324001fc0f907a03a01cc0b805b71007e01fb802000f2071027812406002ffa079038818409203801000765806b02680f006002d0120047ab1c0caa812e037019007c03701800bc01c004f605f02dc14c09601b6af08f03801a805402780f804001f00b003b58197438a0e5e2035c1700b1057828013e09ae203e817c0bc047822ff81f20f50600047880bf04ff101fe0bfeac6af07801fc0de064027dd004c0062e8027803d74013801cfe07e03e4180011ba05a70115d827c1360860425d004e02600420118003881b80a004d01e00c005a0240064001fa0f907b0360171fa0ec06d834019e0cd0464600f2061010006402c008b802000f20710370140060029bc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d6009602000c205e026811407803001680a4041fe0de068033c1940c605782463c05e01f008003e013,0x1530150b14dc14ba146413f41381133812e11272121b11c5116f112310cc108010360fed0f940f320ece0e850e150da50d290cac0c2f0bb10b340aea0ac50a6e0a2f09cb09a8094408e2087e07e4079b070e06dc0678062e05f205cf05ac0553052e050904e404a8048304470408038b034102eb0294023001b4014500ad004a0000) else (0xfa07a03c81840b805002480f0041780b803e01d808003e01d0070033c819c09e04901f00dc06002f0076802800c0052024010006402200ed005b82741320910470220109b60d0066827413209104702133c19a0cb06282801320910427141ba0cd05802a0140098048d5409601b0076030016803000d6104001e40b004901800a4011f40f206102f014009a02d00cff035813c09a03b0168090019c409a03c01680a40400110047d03881840bc04d01000740190006102d814007801f00e8033781b60cd04f827413208e04268030812406002900c804401dc507f03c01c006f030013ee0080038819c09e0490184b00d804d01800b405201d8003f41d80dc05002741192c03e813406002d0120047781760b7050027c11c0849601f409a03001680a40191e03f818407601f00e805b3c19a0a0048822c111f20d7064827c132091fd06d828013e09d04a4001fe0fd07a036c13babc1f8071036819805b18030812405201d00cf101ec0b8054827c10f9e0c905782a412c087e204b80e206701780b7f419a09d04c82479f83e01e00780387d83dc1de0e48003841bc0d80680276e20d0050024411c06c03400f007003001680a7ab1c0caa812e037019007c02f01480440091e02f00dc04001f00d003a5007902480c0052024008c001e40ec06102f014004001900b71007e02fbf00ac05402400633a05d00f80760320168068017c20c9058027c12208c0445d004f02400c2021ff07e83841bc0d00668283f41c20d8067832414009fd6065d0e2833c1600a004c8246000fd075836c19bb00c90548280132094e283ac1b60bc05d82c815409aeb06d82f817608b01d7e83ec1f20d905d82673c19a0a00488230110084ba009c04c01840433e09104782133c13e08f0424001fe0fd07a833c17c0b7c90548228113a00cd054828012208e04667824411e084,0x153014c1145213e31374131112ae124b11e71181111d10bb10590ff70f950f320ecf0e6d0e160dbf0d680d110cba0c640c0d0bb60b6d0b240adb0a910a4509fb09b10968091e08e208a30874082a0792070506ae065705e705c40585052104cb048c043603e0037a033d02f40290024701fe01a80169013a010b00b40085002f0000))) else (if page < 16 then (0x3fc1be0d404fff83bc1c80cffd07083741adde0e406782bf7c1a80cf04fed03581a9d40e6072710067da0e7fc407b02f8152096043f101fe0cf050027c1092802480e0060029011df010007d03d01e409a03ce200f71a071005c02c01471015e0ad054f02357858010007f030814009a02000cf102000ff07e83d01bc0d404ef1015a0a9048f101600af054e8707e03c019807003680b62004f02680c005a020008803b8809d04c8247811abcaa811e062815809e04902280f804001f007001bfc1a80cf05b828013e084b801e40e206e027813406002dba00d406782f814008400f0072000f907b03a01b197438a0f0028813c02374013c09801b805f81197438a05a02b4780b604f01b808003e00bfa07903081780a00490148080033da8d5e0f003865e0600278130090010c001fc0f407103701b00bc05001f00c3b81d00e706b831816e0afb801e40e206e0308124061c80cf05f02dc1600af0425800c205e02e014009202000cf141ce0c705f02e016e0b28003e41e80e7070033c1900c7062f1419a09f04880c7c01800ae05602a00639a09f04e8247b51d04d5f97438a0e003501980c1a80cf05d82dc14009f04265d0e283c00e006a0336f035814009f04e826011c08bfd07083781a00c904f8266aa04780bc03b01b808003e00e0027563819ac0cba1c50b802000f2071037014006002fde06b03401980b6050027c1380980488220109d0023c07202f015007c037010007c03a00e0027563819ac0cba1c50b802000e206e02780c005b5500dc06801f00e005e02d0148038010004f207103601840bc05001800a4040019e046af0b002000f607703081780a0020dc05e01b80c005e029010007c03200eb603f81e40e206e02f00f806e03200b74035785f80fe07d03701900c205401f4001f40f406102f014007601f00ee802800c005202400f806402200e,0x155a152b14fc14cd149e146f144d142b141513fd13b31369131f12c812b21273124311c3115f112f10ff10a6104210120f5e0f080ea40e3e0e010db50d760d370ce00c710c3f0bf30b760b200ac90a730a0f09b80947090a08c10892086d082107cb077f071c06c6065305ac0515047b03e1035402d8025801dc015f00df006f0000) else (if page < 17 then (0x33807babc1fc05f02a013c03fabc23c0e002a013c07c03b010007c03a00eaa804500b80280136003081780b0050026808003b1e02f008003e0130075d02aa801f58197438a0cf05f028013e09dc681c40560244056028fd05e813aaa008f880af0548246000fd07a03c01c80dc06602f01591c01e008003a01300663407402e01600ae04400dc04fae0c806382f81700b7059029c06dc80d4068833c18a0910426382d81500a7e407083501a20cf06282123c06101f007c0340160076402a013009704482131413a091046821b7c1b60bc0500274129c009e030013c05e00f0025d009701c80dc06402780f806e03001780b4024004e406a034018a0b0050027412208eed60fe07c02d810006e02f00f8070037019005ad80dc06702b80f807003701900c005e00eaa804f00f803c009fa0e106f035c1a0099048dd00e202400c2021ee06a034019e0be050027c109c80de06a033c1940c8063031415e09104272033c1760b0057827c109a80cf05f02ec14009f0427f83901a80cf064824410804e8003f41ee0f406f8350179fa0f907202bc15a0a9ff07e83e41c80d406782fa000fd07a037c1ac0d405e6a033c17c0a004f8264109f20e106b035019e09d048fe83e41c20d40678334133fe0fa07b03901a80cf05f6b02e014009f04d826412c0860427f83e41c80e106a033c17ddc0e405f02ec1600af04702139019e0be05d82c015e0848003fc1f20d406782ec15f74038809d00f0042000e106682ec13a091e106e835819bac0cd05d828013a091e2027c13a091f906d0364133abc0e406a033019004400a0030012000e106f03501a00c90500277901bc0d0067832818c0af0426a033c17c0a004f8274109c20df06a027f841be0d4067f5039016e0a9053f570397f837c1a80cf,0x145a144513f9136c132d12c9127f125a11f411a81186116e113e10cd1083101d0fad0f570f280ed20e7b0e320df60dad0d570cb00c400ba60b1c0add0a870a4809e5095b090508af084c07f507ac075606ff06a9065305fd05a7053704e1047e042803d103920348031902d002a0027101fe019a013700e100b200830047002f0000) else (0x8003e41ae0c7050027c133c406a033c14009f048d4828013e09904a021e5807b03580f006002d0127030be03f010007903601980c803c01de002e015c0ac05482981480900445b8280132094048821f7683e01e00e00380164093c406002b813c03f9781f40dc06b027813407602ae282b4122021cbc0c004e02600c2021ba009e04e018404374013c09c04c0086e80278130061010f1419e0cd050026412208c0457383601a00cf06482a41119e0af0548280132091de05b828013e09d047022f2f07101800610108076aa026412208900300133c1920c005f02ec16e0af05602981320900427c83d81e80d806482a75785c01fc0f004001f80d80500278114061c407e83e41aa0c905f02f013a09a8003fc1f20e806b8326e8071012201c00c5d00e20384120021bf00a804c0240013c20da06c8327880fd07683ac17c09a8083e81dc0e106f036c19e0ca063026811dfe0e406f03641a80d0067833018a0a004e024411df80f007683301590007e83e41b00d705bc001f20e706b83274013c09203801800a4048020008803a000f907a039c1c00cf0638317579740aaa0e00306402a014e0a104882241090007c83901c20d40678314140084dd06b031413700070835019e0c90500267b583f01f0081038e802c013a09904882381099e0c905b829813208e043f2035019e0c5058028013a091ba00e106682f013202d00880371c16c09804bef03681a00cf066025c11c0870277141be0d606a02f81780bb0596af2e815f8aaa06a03301929c06e02f013c0940490228038013c80d406783341960be05b821006d780b005701f008003e0190070022000fd07a03981b80c505e65e06002d80fe03f00feb032e87140e406a03301680adfe0fd072833417609d9401e40ce03701800a4049c08dda5d00e200840232c03600ec06002f0168032fc02a010007902480c0040019fe070037c1aa0ce,0x15a81551150714be146713e71377132e12d512981234120411b81179113a10fb109710410ff80fa20f560f0a0e730e2a0d9d0d2c0ce20ca30c640c250bf60bac0b210a7d0a4109f709ba093e08da089b084507d407a5074e070f06b906630600059a056b04fb0497043e03cd035d02ee0297024b01e5019c014500f900a2003c0000)))) else (if page < 21 then (if page < 19 then (0x35785c01f008003c01c40c804f02680c00532e038813c07c030017809801dac0cba1c508003fc1fa0cf05f4001fe0e406f035016e0afba0555005f101fe0ee06a034019e0cd0488213880ee06f03501a00cf0668238109974aa81c509701b809e03e01800bc05a029007702376997438a160070020009e02000cff83901a80d0067832418a0b604f026012208e044ff83901a80d0067832418a09604882381130007203841a80cf0628274122084e807172aa04b809e03e01780b40520048003fc1dc0e407083501a00cf066032417c08ed5e65d0e285801fc08003c81840a804f026012404001dd5e17e07002000fe07903201800bc04f01f00df1a155026c12e094047819e0b605702a009e04501f00e006002000f8013579974ba05550e285801c00c00400080032012ba0555039f101c20cf04f8247880ff07e83841a00a004feda35783fc1f40e406a033c17c0b702b0153841b40c905b8264123d58e0617809703fc1d00e4067832416e08003c81c40cc06401f00ec070030017fe838419e0c905b826412300070835019e0cd04c82472e87142e00e004001c40c004f01800a7fc1c80cf05d82c015e084be05b02c015e0a804702341177004001f40e206e0278134061c80d4067831415e0a90500247b585c01f80f8038813c05a029ed60e106f034014007c03c6b032e87142e00fc07c02000e206e02780c3fc1fa0e4070835019e0bee2837c1a80be05e02ec1700b7ff06a033c1760a004f82132e87142c00f007002000e004f0100067fc1c80cf05b82c015e084d5e0e002f815009e01fe046af03081680b204500ce5d2e8071423c09c02f00f804001f00c803b2e955038a12e07001b80c806001f00c005e02d00765d0e283800be04f00fcb0078030016809003600bd5e55408f04601fc04f02280ec07002000f8064014004cba1c507801bc09e02f8003fc1c80d406782ec16fac0cba1c5070833c16e0af0500274133f00e106a033c1920bb05c02c81520a004e824410b0007c832418a0a004c8250123c20c90548280132094da06a0324140099043f803401800ae056028012208e0466b032e87141fc0fc07c03c01c20de060028013bac0cba1c508003841bc0cf0500267e41920a90500264129d58e066342aa04b816c0ae037019007c0300070012000e106f033c19a0a004cff83e41dc0de06d82ec13fc407e836c14009f04e821b401520a00488238119b00d606803381920c40488217880e106a028013e08e,0x1c1a1b8d1b291ac31a6c1a4719d6196518cb184b17a7171d16ac162c159414e01446135e12c4129f1262120b117e113510330fdd0f860f060eb00e4d0de90d860d200cc70c3a0be40b800b2a0aaa0a540a0809af0922087b082f07d8072406d806810601055d04f904b0046703f7035d02ea02a101fa01a3014d00f600ad004a0000) else (if page < 20 then (0x1f40f207102c013c07002d014eb032e83681a80cc04f8274133e40e206e03081780920300106d035019e09f04e826410c0848003e41e80c90628280132094fe07603881b00c204f01f00c2000e206802680f005a029008c001f40f404d01800b404801db002000c204f026807c03b28034012406e029012001e5803001780b404801d005ea033c1760af050027c1337003c81c40d604f02680c3880b8054828013a099042ff839016e0b00578238109c507f833c15e09f04e82665007102480e005a029008c001fa0e106f033c19a0998003841a80cf064828013b2c038813407802d0120046c007d030813c09201f00ccd816c07902b80ec06e01fde0678328192091043813a000fd07c83d81d60cd04cfe83841ae0d00678324141c407e836c14009f04e822e000f204901800a40400198003e41d00c905002641230007c83a01ae0be05b80db880e004001c40c002f00fc6005202000c804c0232c038813405a02900ef2832416e0a905302476013e09904882281092c01d80b4052011005f102000ff07e833c19b2803c81c4060029011c700c204d0168074033b00a90500264128091f906b828013e09904a4a00e204901680a4033c20b7057827c133f20e1060027c13b7403880e10108047f01800ac04e00f71a07100e2031008fe83e41c2099048f16358197438b8a0ac0540297e81e80e206102f01340410007f83e81dc0d406782df8a0e406f03501a00cf05d82dc15e09d04276a35785f810007f032015009e03e01dfe835019e0c904f8274132084e046b032e87142c008003c818409e020fd07c839019e0bb05b82bc10803ae046b032e87141fc0e0040013c07c037010007c03a00eaa811c024811407803801b80c005a029012008003a01900a0012bf04b025011c01e00e006002f01680a404001d0088013f41f20e106f03601a00b7e046b032e87142c00fe070020009e02000f80778a10007f83f41dc0de05b82bf58197438a10007f83f419e0af04fff83841a80cf057827c132084,0x16f1168f162915c715641500149e143b13d81381132a12d3127d122611cf1179112210cb1074101d0fc60f6f0f180ec20e6b0e150dbe0d680d110cba0c630c190bcf0b860b3d0af30aa90a5f0a1509cc0983093908fd08c108820846080707cb0799076a071506be063305b3055004d0046003ac02de022a01d4013a00d600630000) else (0x10007903881940a003c01800b4019c403c81c40ca02f01680535784bc1c008003f81e409e0370178067880f405e02a4128085f9072835c1920b7ed46af2aa02000e2064028013407c03001780b401c004e8070235785f81a808003f81e40c805402780fb5c1920b70530238110087e506e03601aa0bc05c02c813b4009a03c01800b4054024010004401dda8cba5540e282000e205002780c005a020008f0232e955038a17f03701780a004f01f008003e00ee283f41f20f4072033c1760b7057f3f35785f81fc0f004001c00c805402780f8077da8cba1c50b802000e2064028013c06002dd6065d2aa071422004f01800b4040011e046b032e955038a080030814009e03001000640239a0c9054827410bfe0f807b03c01dc0e407003781800be05d82de000fd070835019e0c504f8277fc19e0c505d828013e09dff07e838419e0c504f827409ff20da06a02dc1320940444001fe0e406a033c1760affd06d83301780ac050027412809004255408f017809e03b01b808003e004aa812c09404780bc04f02280f807803801800b4052024010007c0098d0afc13609704a016c0ae05402100dc04f02280f8070030e060e404001fc0e407103201780a004f01f00bc023c08d5e55408f015009e03e010007c03200e0027030e205f82f012e07f02000f207101f00e005f55025c072037019009e03e01b80c005e02d0024b01920b7054829811007103580ec06002dd4067831c16c0a004f827413008e0425d02aa046013809801b80a404000a0027141f20e406782f81760b705782981090007f83901c20d4067831414009d0424001c80e106a033c18a09d04c821009fc0c2fc08003f81b80c805e01f00ec06f6c079037019c07c03701900c005e00eeac70309701c40c803b01b80c005e00ee283fc1a00cf06682ec16e0990474b0238030016809004001d00a002f58197438a0e1067832013a0990434001c40dc04f02680c005a02400ed5408c00a404001f00c8050014004cba5d00e2816803e01900b8028009c80cf06482dc1600af04c8234109ac0cba1c5070833c13e09d04c82136014009a03c01680a40400110074001e40c205002680f003a0190064001c40d804f01f00c005e026008c001c40dc05002680f005a024008f140fa06e03580ec06e030017803aaa05200d0058027812402200a0024f024811405a02901000740320118003e41c20cf062827c13204f8003e41c20d4067831413a099cba1c506a033c12207103780bf58197438a0cf0580244118088cba5d00e2827003e01b00c805e000f207603881b80c20490184d816c03e01b80c8052019003ff83f41f20ee075835c1a80cf,0x1e311dc11d6a1cea1ca01c641bb01b161ac01a5d19e1194718a0182f17951708168815e115a5150e14aa145413f1139b134412c71254117910b810110f770edd0e430db80d3b0cbb0c3d0bbf0b410ac10a4409c4095308e2086f07ff078c071906a9063605c7055704e7047704060393032402c0025c01f60190012a00c700630000))) else (if page < 23 then (if page < 22 then (0x28813408a03001680a404001d00a4001f40e804d016808003a014e283901c20d406802ec16e0af04e82132f03001740b601f807ef008003f81e40e806701c00a71a02f81760b7057826410e03688013c092030014807402200ee046af2aa04440fa05e02a013c07c02000f8074022004e406782ec16e0b00578213b81c80cf05b82c015e0aa0427703901c20d4068033c18a0bb04e8264109c508003901c20de06a0280132084d406482dc15a0a004e82641097e0aa811005602a00a004f010004758197438a11104001f40f203001680a4023da8aaa0c0e820f006001c32f0300120010aaa0fc06001f2aa83c0180070e006682f81700ae04e018003fc00cd05f02e0138060017807f8a0cecbc63506065c06071409d9781800ba01d7f03000fc023e00600180047e00e006001c00c1c00c00398183f01e00c003e01c3f01c00c003e0183f81c00c003f0183e01e00c003c01c3f01f00c003e01e3e01c00c003c0183e0180078039f003000c0013f006001cc0e1e00c005d01c0075e00c005b01c006dfc0f006001f80e1fc0f806001f80f155025a04d01f80f0070029010007c03a019ba01c507e835019a0bb04f824410808003c8124052020ba01c40600078030010d6068706a82f013a09a016804401bc507c83341760a805002741320900425f010007d03d018409a02de045540e284781dc0e406002c015e05e01b808003e011e203f419e0a004f8277880fe07203801800800187101fa0f9070030015c09f04e82000fe060028013c060008e2033c15a0a004f82772416e0a004e826410fc407f03e01c80e0060020006001ed406782f815e0a004f826b5787101c008003f81e409e03001780b4032011e046af0b00380100079030813404001f008d5402680b401a006cbc1c40600270042011e0617f03f81e40e407103201400760300168033f41dc0eb06783341760af,0x1576150714a4142613da1376131012ac11f811a2113f10b510440fe10f6e0ee10ebc0e8a0e580e260df40d910d2e0d180cf30cdb0cc50c930c640c350bf90bca0b8e0b520b160ada0a9e0a620a330a0409d50999095d092108e5085807a4075806e506670610055c051204bb03fc03b2036902f802a20208017b013c00f000560000) else (0xcb06282b013808d0427142000ff07e83e41c80d406002b813c09d04881c40c205e01680832f03001740b6027807c03a019ff07203781a00cf05802bc15809f0488212e807141c80d4058024403c01ced60ee072035015e09f04081c40c3f20ee07203501a00cf06282741320910427f83f41f20e4070035019e0c505782741220849d02e807c03b01900b403a00be283901a80d006002b012208401880a004201de284401800ae02800c004001100665e08003fc1c80de06a033c1800bf05b82b00dc03000f807401d9781fa0eb06001fc07e01faa812c08e046006002d014808003e01d00c8012020f90708300023c507f83f41c20d40500277f41f20e10678274123dac2f00ff070833c13a09104001e40e206802780e006002ded60f907082740e206d016f141fe0f90708274123fe0fd07083781a009d048f141f00e106f03581a809d04c0244119dac38a0f80708274122081038f5638185c010007103601900c204f01876b3ab1cb41dc0cf06682ec15e07103680b78187102e208003e81c40c802f016fc83d81aa0c905c02a7ab1c0c388171038819009c04d01780b404401e009756381839010007903881b809a03001680a8023e20c0e50668264122085fa04d01d80c005a029010007c03bf409e04d01680a40400110077e038018009803e0084023dacd5e5d00e203f81f80f8070020006002f0168067f81f80e0060024010374038811e070827813005e01f007003400e8003841bc0d50680282000fd06a82ec13a09101dc001fa0e106803241760a004ef6b07f03f01f0081e106f02ec16e09f0488213b583f81f80c00408046e807142000e4070835013c09104200875815501980c003e80fc06002d014808003e01d00ceb032e87142000e106f0264123974ba05540e2827007c03001780b405202000f806400955023e03001680a404001f00e8064009c407f02a413e091047021f2f07101800910308087b583f81f8081030df82aa82b013809002800f00600200088023d01840b603e01e00ec05402000f803a000fd06d82ec14009d8003fc1f20ee072035019e0beed60fe07c02040c3ac0cba1c50b003f01c00800308178040019cbc1c5070830012207f01f80bee8028412201e00e77035c1a00cf06502e014009904a023bd01c80d4067831417e0b7052028013e09d04882123e08003e81e409a04501800b4053ac0cba1c504001f40f206102f00b4052020d601c507003401800b004f0260122088,0x1c041bbb1ae21a7c19f2198c1919188f17f8179416fc168b15bd156414ca148d143613ed132c12d31289123311b5114f10cf10420fcf0f860edf0e450e300df40d850d230ccd0c260bdd0b500b060aaf0a4b0a0c09b6096a08ea084307dd072906a90652060605c7053a04be0474041003d1034402de029f0222017e010d00800000)) else (if page < 24 then (0x7141fe0e406002bc13e08103857e2aa04d816c03e01b80c805201f00500138a10007f83901c00c003800c005e029010007f6c84001fc0fd07c83901c00d4067832418a0c005e02bc13e09804802100dc05e027813407c0218003f41f20e406a032c1920bcfe07e0300102071008c001f20f407803901c00d606a03201700a804c7142000fe072038418009f01080478a10007203841800ae054027c123c507f83901800af04f82040e3fc0fc0700300102071aaa0fe0700300102071e283fc1f20e4070030015c0a804f02641220810388082aa83f01c00c004081c6aa83e01c00c004081c78a10007f83b81800ae054027813007101f00dfb507142000ff077030006002f014808003e019fc07c0380180081038ff03e01c00c004081c78a0fe072038018009e04c82000e00300148080023c08cba5540e284440dc05e02800f804001f008803b8a0c004001e40e206e030817806002901000778a0fe070030010007103000f807603701800a78a0e1068030015e09f04c82000e2029008f142e00fe070830013208003880a4023abc1f007103501a4053c507f038018005fe283f81c20d006002b813e09904001c4060029008dd006a033c17c09f0420084023c506002000fe07001800bc05202000fd7e2aa87141fc0e40700340180080038819806002901000678a0e106a033c19209f04e0260123c50b003fc1c80e006002000e0020e046af2aa01b80c205401b80c005e029010007c01c004e8070232e955038a0e003701900bc05001d80c005e02000f80131a02b8150071027812406e02400ff1018009004000bc04201fe2038018008003000bc03fac41817e01f20d8054027c13a090004ff83f41f20e406a033c18a0a904eff83f41f20e406a033c180099ba009c0480184043bc0d406482b414009f04e826411c084ba009804801840438d015c09003880c72f030013809003080872418a0b805b02b41520a004f0264129c407f83e41c80cf064827f8a0fc07c03901c20d406002dc13e0990425782b415209d045f703901bc0d4068033c18a0b005782b41520990427203841a80cf06282c013a091e283fc1f20e40708350140084e106b02ec14009d0488216e807102020fd07803901c20d5067827813008401080432f155023c10007f83901a80cf060017809e03e010007c03a00e00265e08003fc1c80de06a033c1800af027807c03a019ba00fd07c835013e099048018404397825c0c005f827c12007102780d806002dcbc0c005d02b812008003e81c409e03e016e5e09703001740ae04801c409e03e01800b7681920a905002641298009e048013c01e004,0x1ddf1d7b1cee1c561b201abc1a7319db196a18f91895184c1800174e170216b6161e1584153b14f2144d13a6130e127611eb116d112110e4103f0fd90f5b0e9a0e290db80d040c360bc30b6c0b150afd0a970a2709c40985090808c9088a083e07c1076a06df06a305ff059c053804e2042e035302ac023901ac011f009200490000) else (0x1d58e807023441974bf055407c03c01c80e106f03501a00cf06283001500a004c024410808003c81c00c804f01c00c005a0290108067f41c20c906002ec1500a0048f4038103f41c20c0054028012208003f81e40dc03b0180067841800a804c0244062021aa812c04001f40e8068026811406002d0148066aa03001500710300084021d58e065540b8834014009104701c40d803b01c00b4053800a804882000f20710370084033f00e106002a01220710108067e01c20c0054028012208003880ec03397438a0f8068028012208e04001c40d806402800ec07002d014d5406002a00c002100c0043e41c20c0054028013209102676b39604041f80f806383001760af05402980f20370187083001500a004c82440f207002400f3841800a8050026412207903801440795501f20c005402801320910388180077c508003fc1f20b70578267881b80d005002680c005a02900ed540700300150080038818007603000ec001f20c0050026412207103480a7ab1c0caa817103880f007603701800b4053f20e106002a014009904881c7e01c00c005882a0140091038818007997438a0e004001e40e206e03381800a004901800a40495501f00e106002a014009904881c78a0f807203781a80cd05d82dc15e0990488213e01c20c0054028012208003880ec06e030e106002a014009104001e40e203c01b80c3880c00546af07001c40da06603000b6e8027013006801c00c00520240100058011e40c204f02680ec05a02000f8077880fd070033c19a0c004f8244043e4092030014809004001900a0022000e206e027812406002d01480675783e00fe071027813407603001680a403ba00a0048823810007903881b009e03c01800b4053abc1f0080038813c09a03c01800b405201dfe07e03e0180081038c001c40d004f02680f006002d01200330015a0a88003f81f20cf064831c18a0b6,0x159d13f2138f12ce127811de118510d110610ffe0f810eb30e5a0df70d430cc60c490bc90b720b030a830a120985092208a507f1077e06e6065c05d205af055604c9045a03e9037a030a027d01d9014c0103008600640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1579 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8767 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000100000000000000040000000000000000000000000000010000000000200000000000000000000000010000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101001240118021000001010102001102010010000080000101220202000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8768 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8768 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8768 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8768 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8768 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8768 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8768 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8768 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8768 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8768 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8768 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8768 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8768 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8768 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8768 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8768 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8768 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8768 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8768 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8768 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8768 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8768 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8768 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8768 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 43, refAt (1536+i.val)<8768 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1579) : refAt i<8768 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8768, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1579) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8768, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1579
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacf04d3c306c134f0acd04d3c2d14134f07c704d3c2ecc134f03d504d3c0f44134f0ad104d3c0f34134f056904d3c300c134f056b04d3c0214134f03e904d3c16c4134f024d04d3c048c134f001704d3c139c134f059d04d3c0b54134f029704d3c11ec134f0357023c42286159e08a181e78228607a608a1821182286080208a1860d82286159a08a185d9822860cd608a1856182286100608a18215822860cc208a182cc8228607aa08a181e88228615a208a181e6822860ad208a18601822860ad608a1804282286053e08a1832f82286079608a184a582286025a08a1839882286159608a184508269e058209a785798269e0cea09a7854f81a72114303650450c2ecc114303d50450c0f4411430ad10450c0f34114305690450c300c1143056b0450c021411430c1b0450c2b34114302fb0450c0f2c11430acf0450c0fa4114305b10450c093411430a270450c19b41143069d0450c0a5c11430339023c41cc6026e0731809a81cc6010a0731817d81cc61376073182ec81cc6087e073183d181cc6022205548000c2b3c000303cf0000c0f4c000304230000c100400030c1b0000c2b3400030bb30000c19ac00030ac30000c200c0003042b0000c1984000305990000c0f54000303d10000c2b44000303cd0000c15a400030c030000c15ac000300850000c192c000306af0000c2b4c000302fb0000c2adc000300010398c0b940e630bdd0398c2f6c0e63097b0398c0af40e6308a10398c1f340e6307710398c04e40e63031d0398c1cc4134f0acb04d3c29440ac508a185d98228607aa08a181e88228615a208a181e6822860ad208a1808b82286159e08a1860d82286159a08a185a2822860f8e08a18601822860ad608a180428228605f608a181e582286079e08a182d88228607e208a18004822860e5a08a1803082286026a08a185798228609e208a18273822860d3a08a1814d8228605b208a1812e81d5a0ee307cd03b8c04dc13b1000185d98000607aa000181e88000615a2000181e6800060ad20001855b80006022e0001818d8000607960001835080006159e0001860d80006159a000185a2800060f8e00018601800060ad600018042800060b560001832a800060cc20001832f800060c960001817d80006079e000181e98000612960001809a8000602b6000184ef8000609ee000181f4800060b620001800081dc6065e077181dd81dc606160771848b81dc6059205f88213c2b3c084f0bb30213c306c084f06610213c2b34084f05990213c2d14084f07c70213c0f54084f03d10213c2b44084f03cd0213c15a4084f0c030213c15ac084f00850213c0ab4084f065f0213c192c084f06af0213c2b4c084f02e90213c0f2c084f08070213c2444084f02e50213c2d8c084f042703b8c2b2c0ee3044903b8c0b040ee3000903b8c19d40ee3056f03b8c12dc0ee30bcf03b8c0da40ee3012d03b8c228409e1056f842d815be055a056f83fe815be126e056f8575815be0d3e056f802481a7208930bb30224c306c08930ad30224c2b3c0893064b0224c201c089309110224c2d8c089302e50224c197c089306af0224c0ba40893085b0224c2b3408930b450224c1f1c089303d50224c0f4408930ad10224c0f3408930c030224c15ac089305690224c0f3c089303d30224c0fa4089305b10224c092c0893032f0224c15b4089309a70224c12dc089307fd05754109e1766042781568109e1836042785698109e159e042783258109e100e042784888109e16c6042781728109e0cbe042783578109e05d20427842d8109e0cc2042785668109e0b32042785a28109e0f8e042781ea8109e07a2042785688109e079a042782b48109e1806042782b58109e010a0427817d8109e0796042781e78109e07a60427818e8109e065e042782d88109e07e2042781608109e0012042783148109e087e0427814a8109e14520427834e8109e002a042780248109e0db60427834f8109e0aca042785ce8109e0e3e042785e882f22065f02fb0197c27cc065f0a170197c049c17990125815680496159e012585d980496183601258335804960caa0125832f804960c96012583578049615a6012585668049605d2012581ea8049607a20125856880496079a01258601804960ad6012581e580496168a012581e78049607a601258211804960b420125856e8049610be0125861f80496054a01258625804960f7a01258558804960d8a012585628049610060125840380496189e012585978049605c2012585ca80496115e0125829c80496127e012583008049605ca01258165804960b02012583518049602fa0125816280496024a032f80ae80cbe0cea032f855780cbe044a032f841680cbe1146032f84d580cbe0abe032f825380cbe0d3e032f822980cbe15f6088e8112c2b4c044b0bc10472405f61836017d8569805f61766017d8567805f60cbe017d8380805f60d5e017d8174805f60c96017d842f805f61806017d85a2805f6079e017d82d8805f607e2017d8160805f60ee2017d8115805f6044a017d8253805f60902017d841f805f6065e044880aec057402fb0bb300bec0f5402fb03d100bec2b4402fb03cd00bec15a402fb0c0300bec15ac02fb02fb00bec0f2c02fb012500bec27c402fb056f00bec1a7402fb017d0213c26ac084f0427034f42cbe17660b2f856782cbe18360b2f832582cbe15a60b2f840382cbe079e0b2f81e982cbe168a0b2f83de82cbe054a0b2f835782cbe05d20b2f832f82cbe10be0b2f815682cbe07aa0b2f81e882cbe15a20b2f81e682cbe07960b2f862a82cbe05ca0b2f84b482cbe16520b2f85f782cbe09860b2f85ff82cbe17820b2f85978315e04ae0674862ac2d1418ab0abb062ac0a9418ab0c4f062ac2ecc18ab0acf062ac306c18ab064b062ac2b4c18ab0807062ac2ac418ab0803062ac1b1418ab0adf062ac0f5418ab03d1062ac2b4418ab03cd062ac15a418ab0319062ac1abc18ab02e9062ac197c18ab085f062ac0ab418ab066b062ac2b3418ab0c03062ac31540ad5) (ReplayFast.packedGroup 3 0x5b104d3c0f54134f03d104d3c2b44134f03cd04d3c15a4134f0c0304d3c15ac134f008504d3c0bec134f032104d3c1d54134f013704d34150e1142054381728150e159e054381e78150e07a6054382118150e08020543860d8150e159a054385d98150e0cd6054385618150e1006054382158150e0d5e054381fb8150e0cc2054382cc8150e168a054383e38150e07aa054381e88150e15a2054381e68150e0ad2054386018150e0ad6054380428150e05f60543818e8150e0e62054384d38150e0582054380048150e0232054382e98150e0cea054383148150e08aa0543830c8150e18320543821f8150e07de0543855f8150e0146054382aa8150e00b6054384e88150e05be054284d3c0d94134f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9a785d98269e0cd609a785618269e100609a782158269e168a09a783e38269e07aa09a781e88269e15a209a781e68269e0ad209a786018269e0ad609a780428269e05d209a781e58269e07d209a782d88269e049a09a784d3826ee157e09bb81c8826ee08f609bb84fb826ee05aa09bb819c826ee1862069c84d3c306c134f0bb304d3c2b3c134f) (ReplayFast.packedGroup 0 0x9a781b28269e159e09a781e78269e07a609a782118269e080209a7860d8269e159a))))
def a0 : List (Nat × Nat) := [(0,0xaa80f807003001500a00388180030011), (146,0xaa80c00540180042010), (174,0xf9070830015008003f81f40dc05e02e0134076030), (190,0x6f03741800a8050026012204c), (274,0x5d00e283841a80c904e0260122021), (407,0x1abc1f0080038814009e04d01e00b4052011), (531,0x2aa03841800a804c81c4042011), (548,0xe106002ec1500a004c81c4090011), (673,0x15501f20e006002a01400990388180076011), (695,0x2e803fc1c80e106a033c18a0bb04c8210042011), (920,0x32e955038a17107001c40c003b01680a4022004), (952,0xf2071037013c09a03c01800b4048011), (1104,0x15501f20e006002a014009904001c40c0011), (1235,0x8003e41c00c00540280132071030012002200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x125860d80496159a01258567804960cb20125816780496055a01258335804960cbe012583258049615a6012581738049605f6012581e580496079e012581e9804960d3a0125847380496105e012580fd8049603ea012585e5804960c76012582b28049609ca0125818980496026a012580a08049609ee0125805881bb2010b0c1b0042c2b4c010b0bb30042c2b3c010b06af0042c2d14010b0c030042c0ab4010b071b0042c129c010b07f90042c0ba4010b064b0042c197c010b085f0042c0f54010b03d10042c2b44010b03cd0042c15ac010b05690042c021c010b0acd0042c1964010b066b0042c0bec010b03cb0042c0f3c010b03d30042c16c4010b00510042c2dcc010b069d0042c239c010b0a270042c20bc010b01fb031d4014618360051856980146176600518567801460cbe00518380801460d5e00518174801460c960051842f8014607aa005181f480146031e005182408014607a20051856880146079a00518601801460ad6005182d8801460246005185a2801460e3600518253801460cd600518566801460ad2005181e580146079e005181e980146009a0051834e801460672005183bb8014610aa005182b280146122e0051810380146062600518620801461596005181b380146036e00518429801460b8e005181c082032009b00870026c0c7c181100018156800061766000185678000618360001832f800060c96000185698000607aa000181e88000615a2000181e6800060ad200018601800060ad60001817d800060796000185a280006024a0001814f80006010a0001800080136158a004d8003801360d42004d8463801360f76004d834a80136178e004d84d580136057a004d855d8013600a2004d803080136009a016d8396805b605ca016d84ed80fa200a30acf0028c2ecc00a30c1b0028c198400a30acd0028c166400a30b450028c1f1c00a303d50028c0f4400a30ad10028c0f3400a305690028c300c00a3056b0028c021400a302fb0028c19b400a304f10028c16c400a3000f0028c046c00a3072d0028c03b400a300b5050940136168a004d83628013615be004d85d98013607aa004d81e88013615a2004d81e6801360ad2004d8601801360ad6004d804280136159e004d860d801360cd6004d832a801360c96004d856680136079e004d81e9801360846004d82d08013602da004d85718013614e6004d82fe8013616c20aaa8003c2ecc000f0acf0003c306c000f064b0003c2b4c000f08070003c1984000f0acd0003c1664000f0b450003c1f1c000f03d50003c0f44000f0ad10003c0f34000f05690003c300c000f056b0003c0214000f065f0003c0bec000f03cb0003c2444000f0b630003c2aec000f00070026c0b04009b00090026c1cb4009b00610026c2bcc009b04f10026c1a74009b000f0026c28a4009b032d01f54001e168a000785d98001e159e0007860d8001e0c96000785698001e100e000784888001e16c60007855d8001e05ca0007832f8001e0d5e000781748001e10b6000781ea8001e07a2000785688001e079a000782b48001e1806000782b58001e010a0007817d8001e079e000781f48001e0b62000781d68001e0496000782be8001e0ada000781658001e1582000783eb8001e0642000781958001e0eaa000780b2810b200030acf0000c2ecc00030c1b0000c198400030acd0000c0494000305990000c2d14000307c70000c0f54000303d10000c2b44000303cd0000c15a400030c030000c15ac000300850000c0a7c000302ad0000c19ac0003065f0000c192c00030ad30000c0f2c000303cf0000c0f4c000304230000c0004000f02a50003c0c64000f00070026c013400a3005101dcc1eec0773069501dcc1f2c077303b902a1c10040a870ac302a1c200c0a87042b02a1c150c0b7702e502ddc16ec0ccb05b10332c0fc40ccb09af0332c04640ccb00610332c04d40ccb04f10332c139c0ccb06190332c0a6c0ccb02d90332c2afc0ccb025d03ab416ee168a05bb8601816ee053e05bb8254816ee159e05bb860d816ee159a05bb83e3816ee176605bb81ea816ee07a205bb8568816ee079a05bb82b4816ee0ad605bb8042816ee0cbe05bb8357816ee15a605bb817d816ee024605bb800b816ee0cda05bb82ce816ee00c205bb803e816ee063a05bb827a816ee171205bb8565816ee107a05ba82a1c2b3c0a8703cf02a1c0f4c0a87042302a1c10040a870c1b02a1c2b340a870bb302a1c19ac0a870ac302a1c200c0a87042b02a1c0f540a8703d102a1c2b440a8703cd02a1c15a40a87000702a1c300c0a87056b02a1c02140a87094b02a1c303c0a87012d02a1c19b40b6103b985d980ee607aa03b981e880ee615a203b981e680ee6079603b9815280ee60d2a03b9814f80ee60f7603b9815680ee6159e03b9860d80ee60cbe03b9832580ee60d5e03b9856980ee605d203b984d580ee60772054381728150e146e0bf081dcc2ecc077303d501dcc0f4407730ad101dcc0f340773056901dcc001c0773031901dcc300c0773056b01dcc021407730acf01dcc306c0773066b01dcc2b4c07730acd01dcc0f3c077303d301dcc109c077305b101dcc0fc4077309af01dcc046407730c0f01dcc09640773013501dcc175c077305ad01dcc18ec077303b902a1c0a3407b1042780428109e05f6042783368109e00c2042780968109e09ee0427808b825fa00030acf0000c2ecc00030c1b0000c198400030acd0000c0494000305990000c2d14000307c70000c0f54000303d10000c2b44000303cd0000c15a400030c030000c15ac000300850000c0a7c000302ad0000c19ac0003065f0000c192c00030ad30000c0b9c000303cb0000c0f3c000303d30000c108c000306a10000c109c000304010000c2b0c000308030000c10ac0003000102a1c22840a8702e502a1c150c0ccb0acb0332c269c0ccb02c10332c00240ccb01190332c19d40ccb0a9f0332c1a740ccb00490332c19941377069f04ddc01841377007d04ddc04b413770bc704ddc196c1711) (ReplayFast.packedGroup 4 0x21618360085856980216176600858567802160cbe0085838080216055a008583578021605d2008583258021610be008581ea8021607d2008580c78021609020085814d8021607a20085856880216079a00858601802160ad6008582d8802160246008580138021605ca008585a2802160e3600858253802160ad20085804380216000200858167802160cc2008581e58021617ba008585ed8021612f6008584008021614a2008584c18021612f20085815e8021615960085834f8021611ce008582b280216063a0085817e80216032e008583208021607d60085804b80216006a07248013c306c004f0ad30013c2ecc004f0acf0013c1abc004f0b450013c300c004f02ad0013c1c6c004f04a70013c1fe4004f065f0013c1c04004f02e90013c192c004f085f0013c0f54004f03d10013c2b44004f03cd0013c15ac004f05690013c021c004f00010013c1984004f0acd0013c0bec004f03cb0013c0214004f02c10013c0464004f06750013c1dcc004f01250013c0ce4004f07a70013c1dd4004f019d0013c1a7c004f07f50013c1204004f08e10013c211c004f0b090013c0a5c004f08d70013c14b4004f034d0013c0aec004f035d0013c13dc004f0af90013c10a4004f05650013c019c004f02a70013c009c10b1012585d98049607aa012581e88049615a2012581e6804960ad20125808c804961806012582b580496010e))
def a1 : List (Nat × Nat) := [(0,0x55406002a00c0021), (3,0x2aa03841800a805002640e0011), (19,0x2aa030015009904882000e2021), (38,0x6af07c02000e204f02680b405201d), (40,0x1f00c0054028013209104001c40a0048), (66,0x55407c030015009904881c4090021), (146,0x1800af05402701320800388184092021), (531,0x6af07c02000e2064027813407002d014804401c008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb300bac2b3c02eb065f00bac024402eb02c100bac19d402eb077300bac1abc02eb0b4500bac300c02eb071b00bac129c02eb07f900bac0ae402eb070100bac192c02eb085f00bac0f3c02eb03d300bac009c02eb07bd00bac000402eb02cf00bac19ac02eb065500bac198402eb0acd00bac0f5402eb03d100bac2b4402eb03cd00bac15ac02eb056900bac0f2c02eb042300bac168402eb069d00bac239c02eb07f700bac20bc02eb09e900bac07ec02eb023300bac0af402eb01f500bac2abc02eb0aad00bac052c02eb0a6500bac0b9402eb0b1b00bac2c4402eb039100bac0d9402eb08b500bac11a40d7d014b81898052e05f6014b80b88052e02e6014b82a38052e0b9a014b802b810fa01230c1b0048c2b4c01230bb30048c2b3c012306af0048c2d1401230c030048c0ab40123071b0048c129c012307f90048c0ae40123065f0048c1c04012302e90048c192c0123085f0048c0f3c012303d30048c009c012307bd0048c0004012306610048c2b34012303d50048c0f4401230ad10048c0f34012305690048c15ac012302fb0048c0f2c012303e90048c16c40123018f0048c12040123029b0048c0244029702e500a5c052c02eb0b7300bac065c02eb0b1100bac0fac02eb0a5100bac2ffc02eb00bb00bac2abc02eb069f00bac211c0069014b81728052e1836014b85698052e1766014b85678052e0cbe014b83808052e055a014b83578052e05d2014b83258052e10be014b80c78052e0902014b85a28052e1806014b838d8052e094e014b83fc8052e079e014b81e98052e0f7a014b81ea8052e07a2014b85688052e079a014b81e58052e11ce014b85bf8052e0fee014b84178052e17fe014b81198052e03ea014b860082c4201230c1b0048c2b4c01230bb30048c2b3c0123065f0048c1c04012302ad0048c1abc012302e90048c192c0123085f0048c0f54012303e90048c063c012304810048c16c401230b450048c300c0123071b0048c129c012307f90048c0ae4012300270048c1b14012300010048c1984012303d10048c2b44012303cd0048c15a40123056b0048c0bec012303cb0048c0f3c012303d30048c108c012305a10048c052c012303390048c2dcc012307770048c065c012308550048c2aec01230aad0048c0fac012309170048c081c012302c90048c1f0c012305790048c05b401230aaf0048c0c740123006d0048c11640123009100bac055402eb09d500bac184402eb069f00bac26540bf9016d81b3805b6036e016d8429805b60b8e016d81c0808ca006b031d001ac01b4006b003500b6c151408b1014b860d8052e15a6014b85d98052e159e014b832f8052e0e02014b81568052e0d5e014b81748052e0c96014b842f8052e031e014b82408052e075a014b85a28052e1806014b838d8052e094e014b80138052e0d8a014b81eb8052e15be014b81758052e0002014b84d08052e0cd6014b832a8052e0cc2014b85668052e07aa014b81e88052e15a2014b81e68052e0ad2014b81e58052e079e014b81e98052e0846014b82d08052e11ce014b85bf8052e087a014b83fb8052e105e014b84f48052e03f6014b84068052e0532014b815e8052e03ea014b85578052e0c02014b81028052e0406014b821f8052e155a014b85328052e07f2014b81ff8052e00ae014b81898052e02ea014b80a5819c2004f0bb30013c306c004f0acd0013c2b3c004f00010013c1964004f06610013c197c004f064b0013c2b4c004f03d50013c0f44004f0ad10013c0f34004f05690013c300c004f056b0013c0bec004f03cb0013c021c004f002700b6c2b7402db0ba700b6c1c8402db0ba300b6c166402db07f700b6c1c2402db009700b6c0b0402db000900b6c19d402db076100b6c181402db09f900b6c2b2c02db029500b6c18a4087d009785d98025e159e0097860d8025e0cbe009785698025e0002009781ea8025e07a2009785688025e079a009781e58025e0e42009783848025e0c96009783fb8025e0cc2009785668025e15ba009782cc8025e1746009785d38025e0cb2009781568025e1806009782b58025e0ad2009781f48025e0b62009781d68025e0bfe0097800b8025e13fa009782b28025e036a0097836d8025e08e6009780d280eea004f0bb30013c306c004f0acd0013c2b3c004f00010013c1964004f02cf0013c0ab4004f066b0013c197c004f064b0013c1abc004f0ad30013c0ba4004f03d50013c0f44004f0ad10013c0f34004f0c030013c15ac004f05690013c0f2c004f0b450013c0f3c004f03d30013c217c004f07010013c009c012f06a1004bc1c34012f08e3004bc228c012f07a7004bc1fdc012f080b004bc129c012f0675004bc0fc4012f01f1004bc07d4012f07f9004bc07ec012f0acb004bc1594012f0a3d004bc18ec012f031d004bc08cc012f0085004bc0b94012f0beb004bc2f6c012f036b05fb402160246008580438021605f6008581d0802160d260085809a802160c3a0a868013c2ecc004f0acf0013c306c004f06af0013c0ba4004f064b0013c2b4c004f065f0013c217c004f00010013c0b3c004f02ad0013c300c004f03d50013c0f44004f0ad10013c0f34004f03cb0013c2d14004f071b0013c129c004f07f90013c009c010b02e50042c0214012f02c1004bc19d4012f0773004bc025c02db0b7300b6c239c02db07f700b6c2fb402db080d00b6c2fac02db08ff00b6c0e4402db07f500b6c22d402db071903f94025e05ca009781678025e15a6009785d98025e07aa009781e88025e15a2009781e68025e0796009785678025e17ba009785ed8025e0e76009784c18239a010b00270042c0b94010b0c1b0042c2b4c010b0bb30042c2b3c010b06af0042c2d14010b0c030042c0ab4010b071b0042c129c010b07f90042c197c010b07010042c0ba4010b064b0042c217c010b00010042c0f54010b03d10042c2b44010b03cd0042c0f2c010b03e90042c063c010b04810042c0214012f0b73004bc2724012f08e7004bc2dfc012f020f004bc1fdc1019) (ReplayFast.packedGroup 3 0x159858d805661622015981b582fda00db031d0036c0bec00db01710036c05cc00db061d0036c116400db006d021f4024618360091856980246176600918567802460cbe00918380802460d5e00918174802460c960091842f8024600020091856680246079e009181e9802460caa009185a280246004e00918362802460afe0091832c80246059e009181568024607e6009186018024607aa009181e88024615a2009181e6802460ad200918211802460e3600918253802460ff2009180488056605820159833a8056602ea015985b9805660e76015983ba80566157601598478805661582015981fa805660a52015980c18056601e2015980ac813ea02eb02ad00bac306c02eb0ad300bac0ba402eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9181e6802461806009182b5802460ad2009181e5802460846009182d08024610be0091838080246012201598350805660e1a01598471805661146015983d3805660fee0159840580566057201598253805660cea015981f880566057a015980f88056603ea015980fd80566155e0159855680566147a015984068056600da015985328056605ca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x91800080246055a009185d980246183600918335802460caa00918330802460cbe00918325802460d5e0091856980246159a009181748024607aa009181e88024615a2) (ReplayFast.packedGroup 0 0x91856780246079e009181e980246168a00918013802460f7a))))))
def a2 : List (Nat × Nat) := [(19,0x55406002a00e2021), (26,0x9a04a01d80c005a02400f803801800b), (54,0xaa817f02680ec06e03001680a4032004), (66,0x2aa02000e206e028013c09a03c01b80b4052019), (72,0x55406002a0122021), (75,0xaa80c00540240090021), (165,0xaa817f02480ec06e03001680a403a004), (182,0x3b81b60d006783181760a004e825012208e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x313013fc26440ac9020983fc808261002020980f9808260d06020983798082604fe02098140808260fe60209810481fd2015702cf0055c2ecc015703d50055c0f4401570ad10055c0f34015705690055c046401570c1b0055c0e6401570acf0055c2b34015706690055c300c0157056b0055c021c015700010055c16ac0157066b0055c1954015706610055c0b9c015702fb0055c0f3c015703d30055c0a6401570bcb0055c18ec015704e50055c18f4015701350055c04dc0157013f0055c0504015705cd0055c1764015706ed0055c0ea40157043f0055c038c015700ab0150c03cc054305370150c035c054307c30150c1254054305870150c105c054305a301ed40a6617660299856780a6618360299832f80a660c960299835780a6615a6029981ea80a6607a20299856880a66079a029981e580a66175a0299814a80a660d3e029980fd820ba052b0c1b014ac2b4c052b0bb3014ac2b3c052b064b014ac2004052b03d5014ac0f44052b0ad1014ac0f34052b0569014ac0464052b06af014ac1fe4052b0acd014ac19a4052b0c03014ac15ac052b0087014ac0004052b066b014ac1984052b02e7014ac0bec052b00ff014ac211c052b0031014ac05c4052b01f7014ac1bcc052b02e3014ac1e0c052b03d9014ac298c052b0133014ac04d4052b0137014ac177c052b05cd014ac21e4052b043f014ac0bb40925018385d98060e07aa018381e88060e15a2018381e68060e1806018382b58060e063e018382b48060e0002018380138060e0232018385678060e1836018381608060e0cea0183804b8060e059e018385a28060e15a60183838d8060e094e018380438060e0cd60183832a8060e0cbe018383258060e159a018381738060e0796018381e78060e07a6018380c180a560d3e0295841780a5613d2029580fd80a56057a0295856580a5617960295831d80a5613f60295831e80a5607ca029584cb82aa203070bb300c1c0f54030703d100c1c2b44030703cd00c1c300c0307056b00c1c0c7c0307056900c1c00040307002700c1c046403070acf00c1c306c030702c100c1c19d40307009700c1c0b3c03070ad300c1c0ba40307065f00c1c1dcc03070b4500c1c1c6c030704a700c1c2b340307066900c1c021c0307066b00c1c192c030706af00c1c0f3c030703d300c1c03fc03070183014ac2b2c052b0205014ac2944052b063b014ac27ec052b04e5014ac0f94052b0141014ac161c130d0205856980816176602058567808160d5e020583fc8081605d202058325808160cbe0205842f80816168a0205825e80816097602058540808160506020584008081603e602058341808160fe6020581c6820a203070c1b00c1c2b3403070bb300c1c0f54030703d100c1c2b44030703cd00c1c300c0307056b00c1c0c7c0307056900c1c00040307002700c1c046403070acf00c1c0b040307067500c1c025c030700ff00c1c0b3c03070b4500c1c2b4c0307071b00c1c129c0307008700c1c19ac0307065500c1c192c030706af00c1c0b9c030703cf00c1c0f4c0307003100c1c05c40307015900c1c05d40307063b00c1c27ec0307063d00c1c0f9403070aa900c1c0264132d01758400825e202b30ad300acc0ba402b30bb300acc2b3c02b3065f00acc19d402b3077300acc1abc02b3064b00acc217c02b30b4500acc12f402b304bb00acc0a0c02b3080100acc05640d050171860d805c6089a01718566805c6159e017185d9805c60cc201718423805c601fe017181ea805c607a201718568805c6079a017182b4805c6023201718334805c61806017182b5805c6010e01718000805c605ce0171817d805c60aca0171857c805c60626017183cc805c6076201718033805c6016204f680acc07dc02b3082900acc09c402b3038d00acc125c02b305b901da4025e1836009785698025e1766009785678025e0d5e009785a28025e18060097838d8025e094e009783fc8025e0cbe009783808025e05d2009783258025e10be009781ea8025e07a2009785688025e079a009782b58025e0ad2009780438025e0cd6009785668025e079e009781e98025e0846009780488025e18520097861a8025e1296009782008025e1586009785658025e026a0097809b8025e0b0e009781fb8025e1006009785a78025e0c82009783998025e0536009781898025e0902009782b28025e052e009780f68025e092600978158828e201230c1b0048c2b4c01230bb30048c2b3c0123071b0048c308c184d002785d98009e07aa002781e88009e15a2002781e68009e1806002782b58009e063e0027860d8009e159e002785668009e0cd2002782b48009e010e002783258009e15a6002781748009e079e002781e98009e07d2002782d88009e0246002784e08009e00320027803a8009e026e002780648009e004e00918172802461156009180488025e01f2009782cb8025e09e6009781508025e01960097805c8025e1236009785e6830c201230c1b0048c2b4c01230bb30048c2b3c0123071b0048c2b34012306690048c0f54012303d10048c2b44012303cd0048c300c0123056b0048c15a4012300870048c19ac012303cf0048c0f4c012304230048c309c012304010048c2b0c01230c2d0048c200c0123042b02734009e1766002781ea8009e07a2002785688009e079a002786018009e0ad6002782b48009e1382002780858009e026e002780918009e063e002780438009e1836002785698009e159a002785678009e079e002781e98009e1812002782868009e1852002782898252a00030acf0000c2ecc00030c1b0000c19840003065f0000c192c00030ad30000c2b34000303d50000c0f4400030ad10000c0f34000305690000c300c0003056b0000c0bec000303cb0000c2d14000300010013c1964004f00270048c0244012f0add004bc1c9c012f0ba7004bc1c84012f0ba3004bc025c02b3059900acc1fdc02b3070900acc0b0402b3000900acc19d402b3076100acc181402b309f900acc2abc02b3029500acc18a4087d) (ReplayFast.packedGroup 3 0xab85a7802ae041200ab8273802ae0e6600ab85f5802ae062600ab84c881592012f0c1b004bc2b4c012f02e9004bc2ecc012f0acf004bc197c012f0001004bc009c012f02c1004bc19d4012f0773004bc0f54012f03d1004bc2b44012f03cd004bc15a4012f0119004bc2d14012f0c03004bc1c6c012f04a7004bc15ac012f031f004bc1abc012f064b004bc217c012f0acd004bc19a4012f0087004bc19ac012f02e7004bc0bec012f03cb004bc0f3c012f03d3004bc025c015702cf0055c060c015700ab013fc2b2c04ff09e9013fc1a7c04ff00ff013fc082404ff063b013fc139404ff0135013fc050404ff06ed013fc0ea404ff0987013fc02c404ff00fb013fc161c04ff04f7013fc0f6404ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91832f802460ee60091835780246168a00918601802460e3600918253802460ff2009183808024610be00918566802460cd2009181ea8024607a20091856880246079a009182b5802460ad200918043802460cd6009181e78024607a60091821180246012200ab8200802ae158600ab861a802ae0b0e00ab81fb802ae100600ab8565802ae0856) (ReplayFast.packedGroup 0 0x9185d980246159e0091860d802460c96009185698024605ca009184a68024605d2))))
def a3 : List (Nat × Nat) := [(0,0x2aa0300150021), (19,0xc00540280132091038812004001d), (72,0x2aa03341800a8050026412208103881a00c003c), (75,0x55406002a014009904882000e201d), (172,0x7142020f807003201800b70578280132091), (184,0x15501800b605402000e206102480ec03e01a), (186,0x4001fe0e406a033c16e0af), (258,0x38a10107c038019a0ca06002ec15e091), (260,0x1fe0f907203501a00cf06502ec15e091), (330,0xaa80ff07e03e41800af05402000e206102480ec03e01d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af008ec0ba4023b064b008ec217c023b0c03008ec15ac023b0087008ec0004023b0661008ec2b34023b02fb008ec2d14023b04a7008ec158c023b041f008ec0eac023b0199008ec04dc023b09eb01f54025e010e009782118025e0246009784e08025e00320097807c8025e0216009780648025e0eca009782798025e074e009781d48025e01960097805c8025e058e009781728025e1862009785e68025e0dce0097816a8025e06ca009783d28025e08f6009781c880f62000b0bb30002c0f54000b03d10002c2b44000b03cd0002c0f2c000b069d0002c0244000b01bd0002c1a7c000b01950002c071c000b0acf0002c306c000b06af0002c0ba4000b064b0002c2b4c000b065f0002c217c000b0c030002c15ac000b05690002c021c000b066b0002c2b34000b0b450002c0f3c000b03d30002c108c000b04010002c2b0c000b08030002c10ac000b00970002c0b04000b01190002c19d4000b0005008ec0b94023b0183008ec0d94023b011d00f6c07b404ff0acb013fc294404ff0beb013fc0e4404ff0531013fc1c440c6d01ed8567807b6079e01ed81e9807b6084601ed8200807b6158601ed8401807b6030601ed81b2807b605ca01ed85d9807b6183601ed833a807b60d5e01ed8335807b607ee01ed8566807b60caa01ed8498807b60cc201ed8423807b607aa01ed81e8807b615a201ed81e6807b6180601ed82b5807b6063e01ed82b4807b6010e01ed8000807b605d201ed817d807b6168a01ed80f6809fe157a027f85f5809fe0132027f81c8809fe0bca027f831b809fe00ee027f8409809fe0bb2027f838c80fba03db0acf00f6c0f3c03db03d300f6c108c03db040100f6c306c03db0acd00f6c2ecc03db066b00f6c2b0c03db080300f6c10ac03db066900f6c0f5403db03d100f6c2b4403db03cd00f6c300c03db056b00f6c15a403db008700f6c192c03db06af00f6c2b4c03db0bad00f6c30cc03db0abf00f6c159403db0c2b030c404761766011d81ea8047607a2011d856880476079a011d81e5804760d3e011d834e804761836011d856980476159e011d832f804760e02011d83578047605d2011d83258047610be011d8000804760cc2011d82b4804761806011d82b58047605f6011d85a280476094e011d82b180476023a01ed820f807b6010201ed80cc807b613d603ea80c1c0b9403070c1b00c1c2b3403070acf00c1c2ecc0307066b00c1c10ac0307065500c1c0f3c030703d300c1c24c40307066100c1c211c0307066900c1c0f54030703d100c1c2b44030703cd00c1c300c0307056b00c1c15a40307008700c1c00040307064b00c1c1abc03070ad300c1c0b9c03070bdd00c1c2f6c0307097b00c1c200403070b6900c1c0af40307056500c1c2e3c0307006700c1c04cc0cb5000585d980016159e0005860d8001605820005833a8001607aa000581e88001615a2000581e6800160ad20005808c80016079e000581e98001608460005820080016159a0005833580016158600058401800160856000583578001607ee000582c3800160caa00058498800160cc200058423800161806000582b58001607960005834e80016063e0005833480016010e0005832f8001615a60005817d8001612960005861780016026a0005809c8001615960005805f80016156e000581b280016023a000583fc80016169e000583668001600220005821f80016000a018384f68060e0926018382b28060e0562018380f6828e2023b0c1b008ec2b34023b0acf008ec2ecc023b0661008ec211c023b066b008ec0f54023b03d1008ec2b44023b03cd008ec300c023b056b008ec158c023b0ad7008ec0af4125500bf8566802fe129600bf809f802fe026a00bf8173802fe0bba00bf833c802fe184a00bf844b802fe087e00bf805f81e8a012f0acf004bc0f3c012f03d3004bc108c012f0401004bc306c012f0acd004bc2ecc012f066b004bc2b0c012f0803004bc10ac012f0669004bc0f54012f03d1004bc2b44012f03cd004bc300c012f056b004bc15a4012f0087004bc1abc012f0ad3004bc0fa4012f05b1004bc30c4012f0117004bc0444012f0ab7004bc18d4012f024d0283402461766009181ea8024607a20091856880246079a00918601802460ad60091818f80246159e0091860d802460d5e00918174802460c9600918569802460cbe0091842f802460002009182b480246168a0091838d80246094e009180138024605820091808c802460cea009183b980246012e0091817280246129a00918048804760156011d81b28047600de011d8565804760412011d85f5804760722011d8298804760e2206368037c02ac00df03650037c060400df02e50037c2ecc00df0acf0037c306c00df06750037c0f5400df03d10037c2b4400df03cd0037c300c00df056b0037c0c7c00df0acd0037c19a400df05690037c021c00df09a10037c19ac00df02e90037c0bec00df0b450037c0f3c00df03d30037c060c00df063b0037c2fac00df03db0037c0e4400df07a50037c18dc00df08130037c1c6400df03ed0037c047400df006f02fb4060e1836018382268060e05ca018380008060e1766018381ea8060e07a2018385688060e079a018381e58060e10d60183834c8060e0792018385678060e0cc2018383258060e0d5e018385698060e159a018386018060e0ad6018382b48060e17da018380ba8060e0d3e018382b28060e15f20183807f8060e108e018382f28060e05fa018380478060e012a018385b782ff2015701850055c0b94015700010055c2ecc015703d50055c0f4401570ad10055c0f34015703cb0055c21ac015706990055c0f2401570acf0055c306c015706550055c19840157064b0055c1abc01570ad30055c2b3401570c030055c15ac015705690055c0f3c015703d30055c2f7401570bdb0055c0f940157097b0055c294401570bed0055c05d4015705870055c0af401570acb0055c1a7c015705650055c15fc015708470055c1794015702fd0055c023c015700950055c2dbc17f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d300b8c24c402e303d500b8c0f4402e30ad100b8c0f3402e30c0300b8c15ac02e3056900b8c021c02e3000100b8c19ac02e302e700b8c00c402e3017100cac060c032b063b00cac27ec032b063d00cac0f94032b0aa900cac0264132d0183822b8060e15a6018385d98060e159e018383578060e0ff20183832f8060e0e02018381748060e0c960183842f8060e168a018384008060e02ea018384f18060e03ee0183825e8060e0506018380d18060e112a0183824d8060e0d06018381388060e071a018383fa8060e0fe60183813481a3a023b0bb3008ec0f54023b03d1008ec2b44023b03cd008ec15a4023b0119008ec0f2c023b069d008ec306c023b0ad3008ec2b3c023b065f008ec1c04023b) (ReplayFast.packedGroup 2 0x65615a6019585d980656159e01958357806560ff20195832580656168a019584008065614a2019580f980656097a01958102806560506019585408065604360195824d806560fe60195813781fd202e30c1b00b8c2b3402e30acf00b8c2ecc02e3065500b8c0f3c02e3))))
def a4 : List (Nat × Nat) := [(2,0x2aa030015009c04c82440e2060), (55,0x55407003201800af0540264102071034018407601d), (72,0x2aa03001500a004c82440e201d), (75,0x6af06782640e206102f014009e04d01680a404001d), (85,0xaa80f8070030015e0a804081c40c201d), (95,0x65d2aa07141c008003c81c40dc06002f0140092030014809001c004), (142,0x2aa038019a0c005702a013c09c04882000e2049), (184,0x2aa03e01c00cd06002bc1500a104882000e206102480ec03e01d), (193,0x38a0ff07c038019a0c005b82bc142091), (202,0x1c507f83e01c00cd06002ec15e091)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11d81e980476175a011d83fe80476103e011d8589804761242011d81ec80476057a011d82d68292201570bb30055c0f54015703d10055c2b44015703cd0055c300c0157056b0055c001401570add0055c306c01570acf0055c2b34015706690055c000401570ae50055c01cc015705690055c0bec015705b10055c27640157031d0055c2b2c0157064b0055c0244015702e50055c2b4c015706af0055c197c015702e90055c0f2c015709c10055c1a7401570a350055c0c0c015703e90055c02340157007d0055c0184015700410055c021c015706610055c0b9c01570bdd0055c2f6c015709950055c25ec01570a510055c24840157069f0055c0af412bd009185d98024607aa009181e88024615a2009181e68024618360091856780246159a009183348024600020091860180246000a0091856e8024615ca009180968024600c200918330802460b32009182b5802460ad200918043802460cd600918325802460d5e009185698024605f6009181e78024607a6009185358024600de009182d880246023200918396802460eb6009182858024609ca009181f2802460e8a009185d6818ea00df0c1b0037c2ecc00df0acf0037c2b3400df06690037c0f5400df03d10037c2b4400df03cd0037c300c00df056b0037c15a400df00870037c192c00df06af0037c2b4c00df02e70037c2d1400df03cf0037c0f4c00df01230037c2cfc00df06f10037c10ec00df050b0037c234400df03d90037c2eb417990005860d8001617660005856780016159a000583348001607aa000581e88001615a2000581e6800161806000582b5800160ad200058043800160cc20005832f800160c96000583578001615a6000581748001605f6000581e580016168a0005842f800160e0200058002801be0382006f8453801be094e006f83fc801be16e6006f8611801be00de009181f4802460b620091802880246031e009181728024617ba009185ed802460902009184ca8024614a20091814d80246032e0091834f802461596009181f580246108e0091805d800d200df00050037c070400df0bb30037c2b3c00df0c1b0037c1abc00df02e90037c192c00df0ad30037c197c00df085f0037c2d1400df0c030037c1c0400df08a70037c129c00df07f90037c2dcc00df0c230037c0ce400df03d50037c0f4400df0ad10037c0f3400df056b0037c15a400df00870037c000400df06550037c198400df0acd0037c0bec00df03cb0037c0f3c00df03d30037c0b0400df01190037c19d400df07730037c1e9c00df07750037c067400df069f0037c1fd400df04810037c238400df058d0037c24c400df0b090037c0a5c00df0acb0037c0aec00df035d0037c13dc00df05650037c019c1499000585d980016159e0005860d800160d5e00058174800160c9600058569800160cbe0005842f80016159a000583348001600020005832a8001607aa000581e88001615a2000581e6800161806000582b5800160ad2000581e580016168a000581e78001607a60005834e800160122000580e380016037a0005834f80016126200058002801be012e006f82d8801be07e2006f8160801be0232006f808e801be05ca006f8055801be06ca006f80b8801be00de01858565806160356018585f580616072201858298806160e22063680b8c2ecc02e303d500b8c0f4402e30ad100b8c0f3402e303cb00b8c1a7402e3009100b8c071c02e301bd00b8c1a7c02e3000500b8c306c02e30acf00b8c0f3c02e303d300b8c15a402e30c0300b8c15ac02e30acd00b8c2b4c02e3000100b8c19a402e3065500b8c24c402e3009700b8c16c402e3011d00b8c02ac02e3018100b8c0b9402e303f100b8c197c02e3070100b8c1abc02e302e900b8c192c02e3085f00b8c021c02e3066b00b8c198402e30b4500b8c129c02e3056300b8c2f9c02e3041f00b8c04ac02e30beb00b8c0f6c02e3022d00b8c08ac02e3039100b8c161c02e307a500b8c134402e30bbb0565402ae030a00ab8172802ae183600ab8566802ae159e00ab85d9802ae0cc200ab8423802ae07aa00ab81e8802ae15a200ab81e6802ae180600ab82b5802ae0ad200ab8043802ae0cd600ab8325802ae0d5e00ab8569802ae05f600ab81e7802ae07a600ab85ee802ae17b600ab8055805c607ca017184bd805c61002017185dc805c60b5a017185b481592023b0bb3008ec0f54023b03d1008ec2b44023b03cd008ec15a4023b0c1b008ec2b3c023b03cf008ec0f4c023b0c03008ec15ac023b0acd008ec2b4c023b0001008ec19a4023b03cb008ec1a74023b0091008ec071c023b0655008ec06f4023b069f008ec24c4023b0005008ec025c023b05b1008ec0464023b03f1008ec1abc023b02e9008ec192c023b065f008ec217c023b0087008ec19ac023b02e7008ec0bec023b011d00b8c05c4034701a300f6c2b2c03db01ab00f6c18ec03db04e500f6c04d403db014100f6c1bb403db03a900f6c261c03db00b100f6c03ec03db058700f6c13dc03db03d900f6c0c4c03db099102b2406ae100201ab8104806ae045e01ab810e806ae043601ab810f806ae0fe601ab83fa806ae102601ab837d806ae035606f880d1c2ecc034703d500d1c0f4403470ad100d1c0f340347056900d1c306c03470acf00d1c0f3c034703d300d1c300c0347056b00d1c2b3403470ad300d1c00040347066900d1c19540347093100d1c025c034705b100d1c04640347066100d1c211c0347008700d1c19ac034701a300f6c18ec03db04e500f6c04cc03db014100f6c21ec03db098700f6c026403db03db02c34068e176601a385678068e183601a383258068e0d5e01a385698068e175a029480b8c2ecc02e303d500b8c0f4402e30ad100b8c0f3402e3056900b8c046402e30c1b00b8c2b3402e30acf00b8c195402e303cf00b8c0f4c02e3093100b8c19a402e30c0300b8c15ac02e3008700b8c000402e3066b00b8c05c403470acb00d1c06540347063b00d1c27ec034704e500d1c0f940347014100d1c161c130d) (ReplayFast.packedGroup 3 0xad10046c0f34011b0c1b0046c2b3c011b0acd0046c19a4011b00010046c300c011b00050046c2b74011b0ae50046c04b4011b008d0055c01f4015700730055c0184015706610055c16640157056b0055c15a4015700870055c0f2c0157086b0055c1a64015703c90055c19ac015702fb0055c0f3c015703d30055c0fa4015705b10055c048c01570b3f0055c2764015703030055c0c7401570acb0055c02ac023b0365008ec0934023b011d00b8c1aa402e3063b00b8c11ec02e302d50273404761766011d81ea8047607a2011d856880476079a011d8601804760ad6011d82b480476010e011d8567804761836011d8335804760cbe011d8325804760d5e011d856980476159a011d817380476079e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab856e802ae15ca00ab8030802ae0ad600ab817d802ae011a00ab830f802ae062600ab82b2802ae010e00ab808c802ae001200ab8249802ae0cc200ab82cc802ae168a00ab8254802ae0cbe00ab8357802ae15a600ab82aa802ae00aa00ab821f802ae0ac600ab8314802ae15de0aca8046c0244011b02e50046c2ecc011b03d50046c0f44011b) (ReplayFast.packedGroup 1 0x2ae176600ab81ea802ae07a200ab8568802ae079a00ab82b4802ae183600ab8567802ae159a00ab8334802ae000200ab8601802ae000a))))
def a5 : List (Nat × Nat) := [(2,0xaa80c00540264122071), (55,0x1dac2e00c00540264100071026808002200e), (70,0xaa80c005402640e2048), (72,0xaa80c00540264100071), (85,0xaa80c005402640e2067), (213,0xff07c83901a80d006783341760af04c824410804f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18583578061615a6018585a2806160ffa018580468061617ba018584bd80616057a018580c2807de0d3a01f780f6807de094e01f782b1807de034601f785bb807de17be01f7808b80f9203db02e500f6c2ecc03db03d500f6c0f4403db0ad100f6c0f3403db0c0300f6c15ac03db012300f6c0f2c03db000500f6c1a8403db056900f6c021c03db000100f6c2b3c03db0c1b00f6c195403db066100f6c192c03db06af00f6c2b4c03db0acd00f6c0bec03db03cf00f6c0f4c03db0bed00f6c294403db017500f6c1a7c03db0acb00f6c159403db093100f6c0c7403db0a4d00f6c019c03db007700f6c187403db0a8703204068e176601a385678068e183601a383578068e05d201a383258068e15a601a3832f8068e10be01a381ea8068e07a201a385688068e079a01a382b48068e079601a380028068e0d4201a3818c8068e0cc201a385668068e180601a382b58068e168a01a382538068e0ac601a384518068e025601a383228068e0f1e01a380dd8068e052e0b0080c2c2ecc030b03d500c2c0f44030b0ad100c2c0f34030b0c0300c2c15ac030b056900c2c021c030b0acf00c2c306c030b066b00c2c2b34030b03cf00c2c0f4c030b042300c2c0c7c030b02f500c2c2704030b001900c2c01d4030b013700c2c165c030b040100c2c2b0c030b0ab700c2c200c030b042b03e6402361836008d8569802361766008d8567802360d5e008d83fe802360c96008d8400802360cbe008d83808023605d2008d842f80236075a008d81ea8023607a2008d856880236079a008d81e580236000a008d8350802361806008d82b5802360ad2008d8043802360002008d833080236159a008d84b4802361782008d84b2802360d3a008d834f80236057a008d85c680236164605628001c2ecc000703d50001c0f4400070ad10001c0f3400070c030001c15ac00070c1b0001c2b3c000705b10001c048c000705690001c021c000700010001c19ac00070acd0001c0f3c000703d30001c06040007012d0001c000c011b0a61056e4000e159e000381e78000e07a6000385d98000e07aa000381e88000e15a2000381e68000e0ad20003860d8000e159a000383358000e1806000382b58000e010e000382d88000e0246000380c08000e02b6000380a08000e026e0003809a8000e0796000380268000e0d3a000381f48000e000a000383508000e0632000383348000e00020003817d8000e0846000380468000e0c76000380488000e1796000384b78000e0b0e000381f28000e07b60003808b8000e0f1a0003827b8000e0006018582e080616150e01858349806160912018581858061600e20185857b81e8a01230bb30048c2b3c01230c1b0048c192c01230ad30048c0f54012303d10048c2d14012308070048c071401230c430048c244c01230c530565402361836008d8569802361766008d8567802360cbe008d838080236079e008d81e98023607aa008d81e88023615a2008d81e6802360ad2008d8566802360cd6008d8601802360ad6008d8043802360b62008d8091802360302008d80a080236026e008d809a802360796008d8002802360d42008d818c802360002008d83578023605f6008d8211802360ffa008d8046802460122018584b7806160b0e018581f280616022e0185827b8061609f20185800180616056201858543806160ede018582448061615960185815a8061603e6044280c0c25fc030301170285405c600460171817d805c602660171809a805c6026e01718274805c60c3a0171821f805c6150e0171817781222023b0087008ec0bec023b00ab008ec045c023b0bcd008ec25fc023b013702ec402ae063a00ab8091802ae180a00ab8285802ae150e00ab8099802ae004205de8048c023401230c1b0048c2b4c01230bb30048c2b3c0123064b0048c20040123065f0048c1c04012306af0048c0ba40123085f0048c0f54012303d10048c2b44012303cd0048c0f2c012303cf0048c0f4c012305690048c300c0123056b0048c2b34012305b10048c01340123069d0048c0fa4012300050048c1a84012300870048c00040123066b0048c1984012302fb0048c2d5c012301c50048c310c01230acb0048c169c012309990048c1a7c012305650048c25b4012304810048c0a6c012301970048c0fac012300910055c045c0157097f0055c2ae40157013703a840246024600918211802460b42009183f780246180a009182858024606120091819080246025e00918099802460c26009181f38024607b2009183e0802460b0e05748046c306c011b0ad30046c2ecc011b0acf0046c1abc011b07fd0046c192c011b08010046c197c011b07010046c0ba4011b085f0046c0f54011b03d10046c2b44011b03cd0046c0f2c011b03cf0046c0f4c011b05690046c300c011b056b0046c2b34011b05b10046c0134011b069d0046c048c011b03e90046c0014011b06a10046c021c011b00010046c1954011b06610046c0bec011b0b450046c129c011b05630046c228c011b0b770046c2e5c011b012b0046c153c011b06450046c06ec011b09310046c1e24011b01370046c04e4011b0b010046c1594011b05090046c25c4011b01890046c25ac011b0acb0046c0af4011b04450046c0df414b50005860d8001617660005856780016159a000583348001607aa000581e88001615a2000581e6800161806000582b5800160ad20005804380016000200058335800160c96000585698001605f6000581e78001607a6000580028023615ba008d85728023600c2008d803e80236025a008d80488023605ca008d8046802ae058200ab808c802ae0e5a00ab830f802ae0cea00ab822a802ae062600ab82b2802ae0156011d82c98047607ca011d808e805c617ea017181ed805c61056017180c081e8a023b0bb3008ec0f54023b03d1008ec2b44023b03cd008ec300c023b056b008ec15a4023b0087008ec2b3c023b0c1b008ec192c023b06af008ec2b4c023b0acd008ec1ff4023b0c33008ec2c4c023b0921008ec0af41709) (ReplayFast.packedGroup 3 0x1858176810fa0007000300c2c0b94030b0c1b00c2c2ecc030b0acf00c2c16c4030b03d500c2c0fa4030b03d100c2c2b44030b03cd00c2c15a4030b03cb00c2c0014030b06a100c2c0c64030b0c0300c2c15ac030b008700c2c0004030b065500c2c1984030b065f00c2c192c030b06af00c2c2b4c030b0acd00c2c0ba4030b03cf00c2c0f4c030b018500fbc2f6c03ef096900fbc2f0403ef069d00fbc1a7c03ef031f00fbc270403ef084700fbc2c8403ef087d00fbc2a9c1259018580018061605ca0185860d80616176601858567806160b62018581ea8061607d2018581e88061615a2018581e680616079601858002806160d4201858601806160ad6018582b480616010e01858000806160c96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x382b48000e0796000380028000e0d420003818c8000e1836000385678000e159a000383348000e1806000382b58000e010e000380008000e0cc20003817d8000e079e000381e98000e0b62000380918000e00060185856e80616118e018582cc806160c720185800b806160bde01858377806160da20185818480616179a018582df8061600e2) (ReplayFast.packedGroup 0 0xe1766000381ea8000e07a2000385688000e079a))))
def a6 : List (Nat × Nat) := [(1,0xaa80f806002a00e2048), (2,0x55406002a0132071), (70,0x55408003fc1c20c906002a0122071), (72,0x3f81f00e1064830015009d04882000e2019), (85,0x1550100071034017809e04d01d80c005a024010007c03200e), (142,0x35795501f008003881900bc04f02680ec05a029010007c03200e), (184,0xaa8171036017809a03701800b405202000f806401c004), (192,0x1abc2e00f804001c40d80640278134060029), (209,0xaa80e006002b815009d04881c40d003e), (246,0x55407f83801800af05402040e204d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69d0029c1a7c00a702cb0029c0c7c00a702f50029c270400a700190029c01d40a950013860d8004e15a6001385d98004e159e0013832f8004e0e02001383578004e05d2001383258004e10be001381ea8004e07a2001385688004e079a001386018004e0ad6001382d88004e0246001382b48004e0796001380028004e0d420013818c8004e159a001383348004e010e001380008004e0cd6001385a28004e079e001381e98004e0846001380098014e011a0053834e8014e01560053831d8014e1796005382718014e02f2005380a08014e12de005382c38014e07b6005382d18014e100600538029804f60d3e013d85bb804f61616013d8405804f6094e013d8624804f603e20aca8029c306c00a700130029c02ac00a70bcb0029c2b3c00a703cf0029c0f4c00a70bb30029c19ac00a70acd0029c18ec00a703d50029c0f4400a70ad10029c0f3400a70c030029c15ac00a705b10029c048c00a705690029c021c00a706690029c138c00a701790029c108c00a700010029c0f2c00a700050029c1a8400a701410029c25bc00a705870029c0f6c00a705a30029c200c00a7013f0029c04d400a703e90029c000c00a703190029c198400a706af0029c2b4c00a702fb0029c0aac00a708470029c014c027b0171009ec1594027b05b3009ec18d4027b0111009ec13dc027b06c9009ec1704027b0327009ec02ec01ad00ab85d9802ae07aa00ab81e8802ae15a200ab81e6802ae079600ab8567802ae0ad200ab8601802ae0ad600ab860d802ae000200ab8002802ae0d4200ab82d8802ae002600ab8046802ae0d3a00ab8001802ae0cbe00ab8325802ae0d5e00ab8569802ae05d200ab8097802ae055600ab8055804f616e200528097c2ecc025f03d50097c0f44025f0ad10097c0f34025f03cb0097c1a74025f0acf0097c306c025f065f0097c192c025f06af0097c2b4c025f0c030097c2d14025f069f0097c2ddc025f0b0b0097c202c025f01fb0253402ae183600ab8569802ae176600ab8567802ae0c9600ab8400802ae07aa00ab81e8802ae15a200ab81e6802ae079600ab82b4802ae180600ab82b5802ae000200ab8002802ae0d4200ab82d8802ae002600ab8046802ae0d3a00ab8357802ae05d200ab832f802ae10be00ab8091802ae07d200ab8001802ae010e00ab8335802ae0caa00ab8330802ae159a00ab817d802ae079e00ab81e9802ae084600ab8155802ae108e00ab8498802ae00a600ab8097802ae028200ab80b8802ae12de00ab8587802ae0aca00ab8561802ae0b6600ab84cc802ae100600ab8565802ae0c6a00ab8088802aa025f0c1b0097c2b34025f0acf0097c2ecc025f06550097c0f3c025f03d30097c24c4025f0ad30097c1abc025f07fd0097c192c025f08010097c000c025f03d50097c0f44025f0ad10097c0f34025f05690097c0f2c025f00050097c1a84025f03190097c19a4025f0c030097c15ac025f00870097c0004025f066b0097c1984025f02e70097c0bec025f0a630097c252c025f03d90097c2c3c025f03210097c2674025f01070097c0424025f010b0097c292c025f02e30097c0af40de5005380098014e1766005385678014e1836005383578014e05d2005383258014e15a60053832f8014e10be005382d88014e07aa005381f48014e07a2005385688014e079a005382b48014e0796005380028014e0d420053818c8014e1806005382b58014e010e005383308014e159a0053817d8014e168a005382538014e0ac6005385808014e0a9e0053814b8014e03120053809a8014e09ea0053802980eea011b00870046c2b34011b031f0046c0bd4011b09c10046c0064011b00750046c04dc011b059704a54004e1836001385698004e1766001385678004e0cbe001383808004e0d5e001381748004e0c960013842f8004e07aa001381e88004e15a2001381e68004e1806001382b58004e0b62001380918004e07d2001380018004e0ad2001381e58004e000a001383508004e0632001385668004e0cd2001380438004e0002001383358004e0caa001383308004e05ce0013817d8004e168a001381e78004e07a6001384038004e011a0013831d8004e144e001382718004e0d3a001380978004e02660013809e8004e172e001384168004e16be001384d58004e038a001382538004e0406001381d98004e0d3e001383fc8004e0466001381658004e108e0013843e8004e0586001380b88004e09e6001382b28004e0026020584cc80816124a0aca8046c000c011b028f00464000e1766000381ea8000e07a2000385688000e079a000381e58000e000a000383508000e1806000382b58000e0ad2000380438000e0002000385678000e1836000383308000e0cbe000383258000e0d5e000385698000e159a000381748000e0006020584d78081600ca020580318081600c20205803c8081614c20205856e80816030a020581728081603ee020585ed808161766020581ea8081607a20205856880816079a020581e5808160ad202058601808160ad60205860d8081605d20205856980816159e02058357808160c960205832f808160cc20205800080816010e02058002808160d420205800180816135e020580328081600c60205803c80816159a020580308081614c20205856e80816030a020581728081603ee0205832a80816079e020581e98081605820205833a80816040a0209834e808260f4e0209834f808261262020985ee8082600ce0209808c8082612f60209815e808260346020980ca8082602ea0209856580826149a05648102c2ecc040b03d50102c0f44040b0ad10102c0f34040b05690102c002c040b0c030102c15ac040b02fb0102c0bd4040b07430102c3044156d01f784b4807de0d3a01f7817a807de16ca01f78331807de0d3e01f7816381b1a030b0bb300c2c0f54030b03d100c2c2b44030b03cd00c2c15a4030b0c0300c2c15ac030b09af00c2c04d4030b0c1b00c2c2b3c030b0acd00c2c19a4030b008700c2c19ac030b088300c2c0f9414c5) (ReplayFast.packedGroup 4 0x13d8001804f60026013d85d9804f607aa013d81e8804f615a2013d81e6804f60796013d82b4804f61806013d82b5804f61836013d8174804f615a6013d8567804f60d5e013d8325804f60cbe013d8002804f60d42013d81f4804f60b62013d8172804f600a6013d8055804f617d6013d81c8804f61796013d81e7804f607a6013d8335804f6159a013d831d804f610be013d8091804f6075a013d8334804f6010e013d8000804f60cc2013d85a2804f6108e013d809e807b606d601ed85fb807b610ce01ed8128807b60fea01ed8101807b6048601ed845d807b60aca01ed83c4807b602e201ed82b1807b609ce01ed8406807b605aa01ed841b81f22027b0c1b009ec2b34027b0acf009ec2ecc027b0661009ec211c027b03d5009ec0f44027b0ad1009ec0f34027b0569009ec0f2c027b0005009ec1a84027b0319009ec300c027b056b009ec021c027b0001009ec1a74027b031f009ec2704027b0b21009ec2a9c125900ab8172802ae176600ab81ea802ae07a200ab8568802ae079a00ab8601802ae0ad600ab8091802ae000600ab8002802ae0ad200ab8043802ae159e00ab860d802ae0cc200ab8325802ae0d5e00ab8569802ae159a00ab817d802ae0ffa00ab80f6802ae162600ab82b1802ae057a00ab8095802ae0c8a00ab84b8802ae010200ab84e0802ae0a1200ab8097802ae159600ab8155802ae124200ab85f08159200a7085f0029c201c00a702490029c25a400a706c70029c130400a7))
def a7 : List (Nat × Nat) := [(1,0x55407c0300150071), (9,0x15501800a804882000e2048), (41,0x2e804001f20e4070835019e0c9062824410807102680b4052019), (70,0x197438a0e004001c409a02d014808003a019), (85,0x55407f83801800a804882040e204d), (151,0x1fe0c0054024403c01c), (158,0x15501800a804881c409001f), (194,0x7c03001500800388124040019), (251,0x2e8155025811c08c04001c80e106a033c18a091042012406002d0148080032004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bd0055c198401570acd0055c0f4401570ad10055c0f34015705690055c300c0157056b0055c0bec015703cb0055c063c015700050055c2b14015700ab0068c2c4401a300ef0068c0b9401a300130068c1a7401a3012f0068c070401a308470068c120401a306f70068c0a6c01a301970068c294401a303eb0068c2abc01a300bb001a4004e168a001380018004e0d8a0013860d8004e159a001385678004e079e001381e98004e17660013832a8004e0afe0013832c8004e000200138009821da01570b450055c000c015706c50055c306c01570acd0055c2b3c015703cf0055c0f4c01570bb30055c1954015700050055c2b140157057f0055c0f54015703e90055c063c01570ad30055c197c015707010055c1abc015702e90055c192c0157085f0055c16c4015700010055c1984015703d10055c2b44015703cd0055c300c0157056b0055c15a4015703cb0055c108c015705a10055c264c01570b030055c041c015705fd0055c004c0157069d0055c0ce4015701c10055c1ddc015709950055c1204015706f70055c2ab4015708550055c245c015702070055c1a7c015707f90055c29340157016d05574004e021a001380858004e0212001380828004e168a001380018004e0d8a0013860d8004e159a001385678004e079e001381e98004e17660013832a8004e0afe0013832c8004e07aa001381e88004e15a2001381e68004e0ad20013818d8004e0002001383308004e05ce001386018004e0ad60013817d8004e063e001383ac8004e00320013807c8004e08b2001380618004e023e0013832b8004e05de001383cf8004e087e001383218004e02260013829b8004e015200d68002c2ecc000b0acf0002c306c000b06af0002c0ba4000b064b0002c2b4c000b065f0002c217c000b03d50002c0fa4000b03d10002c2b44000b03cd0002c300c000b056b0002c2d14000b08070002c071c000b024b0002c15b4000b0c390002c0c841581000380008000e159e000385d98000e1836000383358000e0cc20003832f8000e0c96000383578000e15a6000385668000e05d2000381ea8000e07a2000385688000e079a000386018000e0ad6000382b48000e0796000381e78000e07a6000380438000e000a000383508000e000600138009802ae058200ab84d7802ae023200ab833a802ae00ca00ab8031802ae00c200ab809a802ae00f200ab8530802ae15ba00ab80558034605ca00d180fb8034601a2013d831d804f617d6013d82e9804f60722013d816c804f6027a01a3834e8068e06d601a3812e812ca027b0003009ec02ac027b0bb3009ec0f54027b03d1009ec2b44027b03cd009ec0f2c027b0569009ec300c027b056b009ec306c027b02e9009ec2b4c027b0acf009ec1abc027b064b009ec197c027b0661009ec0004027b0087009ec0014027b06a1009ec004c027b09af009ec0194027b0063009ec2b34027b0061009ec2984027b0add009ec01e4027b02e5009ec07dc027b00d1009ec2fac027b0391009ec0b04027b0319009ec0b9c027b02fb009ec2d14027b031f009ec0bd4027b0663009ec2634027b02c7009ec1594027b035f02da40346176600d181ea8034607a200d1856880346079a00d181e5803460ad200d18601803460ad600d1860d8034605d200d1856980346159e00d18357803460c9600d1832f803460cc200d1800080346010e00d18002803460d4200d1800980346135e00d180328034600c600d185668034600c200d185308034615ba00d1803c80346015600d181728034603ee00d1803380346058200d1833a80346023200d18001803460caa00d1817380346079e00d181e9803460ffa00d1858980346057a00d18068804f60d3a013d8097804f60f4e013d80d1804f6108e013d8358804f60f8a013d80ba8159201a303190068c0bec01a303cd0068c0f2c01a3031f0068c0bd401a30b650068c263401a3069f0068c07e40ac900ab85d9802ae07aa00ab81e8802ae183600ab8566802ae15a200ab81e6802ae180600ab82b5802ae0ad200ab8043802ae000200ab8567802ae079600ab8002802ae0d4200ab8009802ae135e00ab8030802ae14c200ab856e802ae021200ab803c802ae026a00ab8031802ae00ca00ab808c802ae000600ab8334802ae0cd600ab8330802ae0cbe00ab8325802ae0d5e00ab8569802ae05d200ab81e7802ae07a600ab8607802ae14c600ab82eb802ae0c7600ab8068802ae07b200ab8288802ae051600ab80fb8252a00270bb30009c0f54002703d10009c2b44002703cd0009c15a4002703cb0009c0014002706a10009c0c6400270c1b0009c2b3c00270acd0009c19a400270c030009c15ac002700870009c0004002706610009c197c002706af0009c2b4c002702fb0009c2d14002705b10009c048c002700130055c2b74015704a90055c231c015705990055c18e4015700170055c17bc015706ef0055c0c240157031d0055c0ac4015705bf0055c2b2c015702ed0055c10fc015700690055c158c015707f90055c1bf4076d0013860d8004e1766001385678004e0b62001381ea8004e07d2001380018004e07a2001385688004e079a001381e58004e000a001383508004e0002001386018004e05d2001384cf8004e0cbe001383258004e0d5e001385698004e0ad6001382b48004e168a0013842f8004e0e0200138009802ae05ca00ab8029802ae0156013d85f5804f60722013d809e807b60d3e01ed83fb807b603da0205834e8081616ee020585858081606d60205840580816094e020585fb80816160e0205851e8203203db0acf00f6c0f3c03db03d300f6c2ecc03db0c1b00f6c19ac03db0acd00f6c18ec03db03d500f6c0fa403db03ad00f6c16c403db066900f6c0f4403db0ad100f6c0f3403db0c0300f6c15ac03db056900f6c021c03db06af00f6c0bec03db0b4500f6c0c7c03db02f500f6c270403db001900f6c30c403db007500f6c165c03db011100f6c135c03db0abd00f6c1e8c03db02cb00f6c1da403db086700f6c0da41595) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd185678034607d200d181d6803460b6200d185a280346000600d183628034615be00d1800080346134200d1832a803460cc200d18325803460d5e00d1856980346159a00d1817380346180600d182b580346079e00d181e980346084600d182d0803460d3a00d1818f8034605ea00d1800c8034615fe00d1850d80346080200d185e0803460d3e00d18423803460cfe00d1859080346125a00d1815e80346164e00d18553803460bfa00d183ac80346127600d1808f803460c0200d185b380fb2015700030055c2d1401570abb0055c306c01570ad30055c2ecc01570acf0055c197c015707010055c1abc015702e90055c192c0157085f0055c16c4015703d50055c0fa4015703cf0055c0f4c0157) (ReplayFast.packedGroup 2 0x1df032b0077c0c8401df0ad30077c1fe401df01c50077c201c01df02e90077c0b9c01df06410077c313401df029b0077c0b5401df01130077c120401df0b550077c0fe401df02110077c1edc12d900d185d98034607aa00d181e88034615a200d181e680346079600d18350803460ad200d1818d803461836))))
def a8 : List (Nat × Nat) := [(1,0x2aa0300150071), (2,0x70830015009904881e40e0048), (9,0x55406002a00f206102c013406001d), (85,0x2aa03e01800a804c8244090030), (104,0xaa80c0054027013009104001e4090030), (119,0x1cb0e2e5540e284b01fe0f807203841a80d006482bc13c09d04c024411c08003e81e40d804d01800b4052019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb300b7c0f5402df03d100b7c2b4402df03cd00b7c0f2c02df000500b7c1a8402df0b4500b7c300c02df001300b7c1ea402df02b900b7c306c02df0ad300b7c2b3c02df065f00b7c1c0402df06af00b7c0ba402df064b00b7c217c02df05b100b7c0fa402df03cf00b7c0f4c02df000300b7c1ef402df000100b7c2b3402df056b00b7c1a7402df031f00b7c0bd402df001900b7c059402df069f00b7c1fdc02df0bc100b7c2de402df0ac500b7c2f2c02df0b1100b7c19640b290165817a805961766016581ea8059607a20165856880596079a01658601805960ad60165818f80596168a01658001805960d8a0165800080596159e0165860d805960caa0165833080596159a016582b480596079e016581e9805960846016582d080596108e0165802b805960c020165809e80596148a01658022805960086016582a680596005e0a24809ec2ecc027b0acf009ec197c027b06af009ec2b4c027b03d5009ec0f44027b02bd009ec1ecc111d00d1842380346148a00d180b7829ca0157032b057e4015e1766005785678015e0cbe005783578015e15a6005785668015e07aa005781e88015e1292005784f182dea000b0b450002c300c000b00130002c1ea4000b02b90002c000c000b0abb0002c306c000b0ad30002c2ecc000b0acf0002c197c000b07010002c1abc000b02e90002c192c000b085f0002c0f54000b03e90002c0eb4000b05b10002c1b14000b0ab10002c0f3c000b03d30002c1ef4000b0adf0002c0004000b06550002c1984000b0acd0002c0f44000b0ad10002c0f34000b056b0002c0f2c000b018f0002c001400af071b002bc229c00af0a09002bc2b1400af01bd002bc1a7400af0a21002bc119c00af057f002bc1a7c00af0aad002bc251c00af0847002bc305400af02bd002bc2abc00af0793002bc252400af0107002bc2c44130d001380018004e168a0013855d8004e1836001385d98004e159e001382d88004e0d8a001381e78004e07a6001383de8004e00020013832a8004e0cc20013832f8004e0c96001383578004e15a6001385668004e05d2001381ea8004e07a2001385688004e079a001386018004e0ad6001382b48004e0796001382118004e0b42001380558004e0d42001380688004e05ca001380098015e0552005784b48015e158a0057832c8015e1622005782bf8015e01d6005783b58015e1002005783fe8015e025e005785fd8015e0bfa005784238015e0ac6005784bd8015e130a005785288015e057a005785568015e0be2005785578015e148a0057802c8015e00ae013d818e804f600ee013d83cf804f6150e013d808f8190200270bb30009c0f54002703d10009c2b44002703cd0009c0f2c002706a10009c15a40027031b0009c306c00270acf0009c16c4002700030009c2d140027069d0009c03bc00270ac50009c03ac002500ef85d9803be07aa00ef81e8803be15a200ef81e6803be180600ef82b5803be079600ef834e803be063e00ef8350803be183600ef8567803be07d200ef81d6803be0b6200ef85a2803be000600ef8362803be15be00ef8000803be134200ef832a803be0cc200ef8325803be0d5e00ef8569803be159a00ef82b4803be079e00ef81e9803be084600ef82d0803be178200ef834f803be108e00ef8590803be148a00ef815e803be164e00ef8553803be0bfa00ef83ac803be127600ef808f803be0c0200ef85b380fb201a30bb30068c0f5401a303d10068c2b4401a303cd0068c0f2c01a300ab0068c1a8401a300030068c2d1401a30abb0068c2b3c01a30c1b0068c1abc01a302e90068c192c01a30ad30068c197c01a3085f0068c16c401a306c50068c2b7c01a300010068c19ac01a306550068c2b3401a30c030068c15ac01a303cf0068c0f4c01a304230068c168401a300d10077c0aa401df00ef009ec2b14027b096f009ec1964027b057f009ec1dac027b0107009ec05dc027b05fd009ec04f402cb060100b2c29cc02cb02bd00b2c059403470b0b03e540596057a016581b58059617660165860d80596159a01658567805960cb2016580018059600020165832f805960c96016583578059615a6016581ea8059607a20165856880596079a016582b480596168a0165822e80596178a01658447805960132016585b3805960ac601658557805960fe6016584cc805960692016580e6805961136016581bc8059606f606b2809ec2d14027b0003009ec1b14027b0c1b009ec2b34027b0acf009ec0f3c027b03d3009ec2ecc027b0655009ec15fc027b0659009ec0f5c027b0001009ec1984027b064b009ec1abc027b0ad3009ec0f54027b03d1009ec2b44027b0801009ec1ff4027b012f009ec211c027b0a45009ec0af4027b097b009ec0a0c027b049b009ec0b7c027b0439009ec1cac027b0565009ec009412a900ef8001803be168a00ef855d803be015600ef8068803be176600ef81ea803be07a200ef8568803be079a00ef81e5803be0d4200ef8567803be07d200ef8558803be100600ef8362803be15be00ef860d803be0cd600ef8325803be15a600ef8566803be079e00ef81e9803be084600ef82d0803be100e00ef80e2803be01de013d8300804f61226013d8351804f618a2013d862982aba01df0c1b0077c2b4c01df0bb30077c2b3c01df06af0077c2d1401df0c030077c000c01df0abb0077c02ac01df00d10077c0ba401df064b0077c2e5c01df04a70077c1fe401df065f0077c25a401df08070077c0aa401df03d50077c0f4401df0ad10077c0f3401df03cb0077c1a8401df05690077c0c6c01df07010077c217c01df03e90077c0eb401df05b10077c2b7c01df02eb0077c1b1401df00010077c268401df06550077c198401df0acd0077c0b9c01df056b0077c0f3c01df03d30077c0a3401df012f0077c2b0401df07d70077c0aac01df08470077c0c8401df032b0077c2c1401df0a450077c0af401df00ef009ec0554027b0165009ec1f9c027b042d009ec0b8c027b0323009ec126c027b0575009ec0b7c09fd) (ReplayFast.packedGroup 3 0x57d0009c10f4002704810009c1bdc002708bd0009c1234002703370009c074c002707f90009c0e0c09590005860d8001615a6000585d980016159e0005832f800160e02000583578001605d2000583258001610be000581ea8001607d2000580018001600020005832a800160cc200058566800161806000581e88001615a2000581e6800160796000585a280016079e000581e980016157600058009800160572000583d4800160ff200058002803ae0d4200eb80b7803ae055200eb8451803ae172e00eb85bb803ae037600eb8562803ae108e00eb8498803ae160200eb8075805de052e017780c4805de077601778010805de0d1a01778315805de00860177815e805de0bbe0177841182aba02df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc381838030e021200c380858030e021a00c383e18030e0c8600c383ac8030e014a00c380618035a00270bb30009c2b3c00270c1b0009c1abc002702e90009c192c00270ad30009c197c0027085f0009c063c0027024d0009c141c002707f30009c0d94002705cb0009c1c04002703ad0009c300c00270b450009c201c002701c70009c268c0027) (ReplayFast.packedGroup 0 0xc3800c8030e063e00c385668030e05ce00c3817d8030e0b2a00c384f78030e0ec6))))
def a9 : List (Nat × Nat) := [(2,0xaa80f806002a0122048), (9,0x3e41c20c906002a0132091), (43,0x1c507f83001600af047007c03a019), (85,0x4001f40f204d016808003a014), (97,0x381197438a08003381840bc05002680c005a029010007c03a00e), (104,0x3a01c08d5e55406a02000fe079032015009e03e010007c032004), (119,0xaa80e106002a01380980488120070030), (158,0x7141800b005781fc07e01f), (178,0xaa80c005802bc15008e026807c03a019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2383808008e0d5e002381748008e0c960023842f8008e0b62002381f48008e079e002381e98008e0f7a002383358008e0caa002383308008e159a002386018008e0ad6002382b48008e0846002382d08008e0046003d834f800f6025e003d85bb800f61616003d83e5800f60fee003d8253800f6057a003d80f8800f603ea003d83fc800f6155e003d8556800f6147a003d8036800f614ca003d8119800f605ca003d858d800f606d60bf68011c00dc004700030011c2d14004700330011c2b1400470bb30011c0f54004703d10011c2b44004703cd0011c0f2c004700130011c1a84004700050011c2b3c00470c1b0011c1abc004702e90011c192c00470ad30011c197c0047085f0011c0fa4004703ad0011c16c400470adf0011c0bac004706c50011c0f3c004703d30011c1ef4004700010011c2684004706550011c198400470acd0011c300c004705690011c108c004705a10011c211c0047003d0011c0b94004700b70011c180400470b1b0011c0e440047036b0011c219c004702510011c1fd4004702430011c22e4004708bb0011c0fe400470aad0011c223c00470023002cc0164018f014d0063c2914018f008f0337402de176600b78567802de183600b78357802de05d200b78325802de15a600b7832f802de10be00b7801e802de05ca00b78566802de0cc200b78423802de168a00b78001802de0d8a00b78000802de0caa00b781ea802de07a200b78568802de079a00b782b4802de180600b782b5802de05f600b781e7802de07a600b783fe802de162600b785fd802de057a00b782b1802de148a00b785b8802de02ea00b78033802de00ee00b78560802de155a00b783a8802de0c3a0a86801ec306c007b0acd001ec2b3c007b0bb3001ec1984007b0847001ec000c007b0b45001ec2b14007b06c5001ec0004007b0655001ec197c007b064b001ec1abc007b0ad3001ec0f54007b03d1001ec2b44007b03cd001ec15a4007b03cf001ec0f4c007b0423001ec1684007b096f001ec041c007b0169001ec2914007b02bd001ec00f4016f0601005bc2f14016f088f005bc0264016f0563005bc0d7c016f0aaf005bc0d9c016f093904cc400f61766003d8567800f61836003d8325800f60d5e003d8569800f607aa003d81e8800f615a2003d81e6800f61806003d82b5800f6168a003d8400800f60ffa003d8419800f60de6003d8560800f605c60a9c801bc2d14006f0003001bc1b14006f0c1b001bc2b34006f0acf001bc0f3c006f03d3001bc2ecc006f0655001bc00cc006f0ac5001bc15fc006f0659001bc0f54006f03d1001bc2b44006f03cd001bc0f2c006f0013001bc1a84006f0005001bc0fa4006f03ad001bc16c4006f03d7001bc0004006f0661001bc192c006f06af001bc0b9c006f0c03001bc15ac006f0569001bc1a74006f0019001bc26d4006f00f9001bc19cc006f003d001bc031c006f0105001bc0b94006f0877001bc0b1c006f00e5001bc24bc006f03ff001bc0b24006f00b7001bc22e4006f048f001bc13cc006f07f3001bc0b64006f07d7001bc118c006f08bb001bc0b8c006f027d001bc2ab4006f053d001bc2abc006f0037051d400ce000a00338170800ce176600338567800ce183600338357800ce05d200338325800ce15a60033832f800ce10be003381ea800ce07d2003381d6800ce0b62003385a2800ce000600338558800ce100600338362800ce079e003381e9800ce0f7a00338335800ce0caa00338566800ce07a200338568800ce079a00338601800ce0ad6003381e5800ce0846003382d0800ce100e00338124800ce006600eb85cb803ae0e6a00eb80e2803ae16b200eb85af803ae105a00eb84d5803ae057200eb8253803ae05ca00eb829c803ae127e00eb8300803ae0fae00eb82af803ae0d3e00eb8165803ae0b0200eb8351803ae02ba00eb8229803ae155e00eb857d8223a00670bb30019c0f54006703d10019c2b44006703cd0019c15a4006703cb0019c004c006706a10019c0c6400670c1b0019c2b4c00670acf0019c197c006707010019c16c4006703e90019c192c00670c030019c2d140067069d0019c2f04006700ef0019c1a7c006702b90019c05940f51001380028004e1836001385698004e1766001385678004e0cbe001383808004e0d5e001381748004e0c960013842f8004e07aa001381f48004e075a001382d88004e1806001381e88004e15a2001381e68004e0796001385a28004e049a001380c78004e06ca001382838004e0b960013834e8004e002600338061800ce0d3e00338019803ae057200eb83d4803ae141200eb83fc803ae144200eb8233803ae066a00eb8196803ae0a3e048a8061c2ecc01870acf0061c306c018706af0061c0ba40187064b0061c2b4c0187065f0061c217c0187018f0061c0934018705070061c1fcc018703650061c1c0401870b450061c06f4018707f70061c20bc0187074b0061c26f40187067b0061c1bdc018701fb0061c07d4018702230061c14840187080d0061c083c093d00338001800ce168a00338562800ce01f200338362800ce183600338566800ce159e003381e7800ce07a6003385d9800ce0caa003382bf800ce0cb2003381ea800ce07a200338568800ce079a00338601800ce0ad60033800c800ce063e003384d0800ce15be00338175800ce07f200338357800ce0fe6003381b2800ce0f7a00338000800ce0c96003381f9800ce0cc20033832f800ce0ad200338211800ce0b4200338423800ce018600338172800ce01d600338300800ce1636003385b3800ce0d2200338319800ce0efa00338153800ce005e0033801980436155e010d81f58043607ea010d82af8043606d2010d80ea804360e2a010d81a48148201d700030075c000401d70bb30075c2b3c01d70c1b0075c192c01d706af0075c2b4c01d703d50075c0f4401d70ad10075c0f3401d70c030075c15ac01d705690075c2d1401d70bad0075c1ff401d70bfb0075c2c4c01d70ac10075c158c01d701f30075c2d04155d) (ReplayFast.packedGroup 3 0x1380098008e0d420023818c8008e0066002385628008e0cb2002382bf8008e006e002381548008e0046003d815c800f60f52003d8451800f616ee003d80dd800f6108e003d8580800f6052e003d810b800f60312003d81dd800f60042003d801e801660c020059835180166027a005985228016614d200598344801660c560059804780166020e005983c28016606020059807280166126a005982fe8016607fe005981728016611760059850182ab2007b0701001ec217c007b09e304b64008e006e002381548008e0006002385a28008e0066002385628008e1766002381ea8008e07a2002385688008e079a002381e58008e0026002383508008e000a0023860d8008e15a6002385678008e0cbe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x581ea8001607d2000585a2800160006000583628001607ae000585588001610060005856f8001600020005860d800160cd60005832a800160cc20005832f800160c96000583578001615a6000585668001605d2000586018001607a20005856880016079a000582b4800160796000581e78001607a600058211800160b420005842f80016000a) (ReplayFast.packedGroup 0 0x58567800161766))))
def a10 : List (Nat × Nat) := [(2,0x55406002a0122048), (97,0x3e41920c0054027c132091)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e90014c0af4005306010014c2ab400530aaf0014c052c14e5002385d98008e159e0023860d8008e0cbe002385698008e000a002381608008e0c96002384038008e168a002386018008e038e0023838d8008e094e002383578008e05d20023833a8008e0ee60023841f8008e057e0023815c8008e129a002381728008e10b6002381ea8008e07a2002385688008e079a002382b48008e00060023855d8008e02360023818d8008e0ad6002381e58008e0d3a0023818f8008e0d8a002381eb8008e00020023832a8008e0cc2002385668008e05ce0023817d8008e079e002381e98008e0846002382d08008e0cfe00238011800a60e3e00298422800a60ada00298300800a607fe00298163800a6028600298248800a602a2002980a9800a602aa002982a0800a614960029833c800a600520033815e800ce111e0033804c800ce07760033857a82aba00470bb30011c0f54004703d10011c2b44004703cd0011c15a400470c030011c15ac004702fb0011c306c004702e90011c267c004700010011c071c00470ad30011c2b3c0047065f0011c1c0400470acd0011c1984004708470011c0fec004703bd0011c101c0047040d0011c0efc004703cf0011c0f4c004706550011c2d14004700030011c1b140047067f0011c1abc0047071b0011c129c004707f90011c0014004702c10011c192c004708070011c19d4004707730011c20fc004702b90011c0f2c0047069d0011c0c7c00470abb0011c30dc0047094d0011c0b940047085b0011c046c0047031b0011c11ac00470adf0011c0bac004707bd0011c2b04004705170011c12dc0047032b0011c100c004700130011c0f04004700230019c2ab40067085d0019c17a400670c3b0019c1e7c0067045f05574008e1766002381ea8008e07a2002385688008e079a002386018008e0ad6002381e58008e0d3a0023818f8008e1836002385698008e06ba002385168008e081e0023825581042002703c70009c102c002703c50009c2b4c00270acd0009c104c002704150009c0f0c002700cb0009c10140811000585a28001600060005856f8001605d600058362800160002000585678001617660005860d80016134200058330800160c960005835780016159a000581ea8001607a20005856880016079a000582b4800161806000582b58001605f6000581e580016079e000581e9800160846000582d08001607d2000582d880016075a000580028004e15ba001383938004e0f8e001382cc8004e002e0013859f8004e0bfa001380098008e072200238011800ce0d3a003381b5800ce006600378562800de006e003d8350800f6118e003d818c800f614be003d83bc800f60bde003d8172800f6064a003d8433800f607f2003d8128800f6117207f4801bc2d14006f0003001bc1b14006f0c1b001bc2b34006f0acf001bc0f3c006f03d3001bc2ecc006f0655001bc00cc006f0ac5001bc15fc006f0423001bc1684006f0001001bc1984006f03d5001bc0f44006f0005001bc2b74006f0599001bc2b44006f03cd001bc300c006f056b001bc15a4006f05b1001bc2cfc006f05fd001bc0f2c006f0023001bc1a74006f036b001bc004c006f0391001bc1f1c006f0ae5001bc1c9c006f03e9001bc0eb4006f0ab1001bc200c006f066b001bc197c006f064b001bc1abc006f0ad3001bc0ba4006f024d001bc0d94006f0bad001bc2654006f0339001bc2f64006f0601001bc1a7c006f02e5001bc1a8c006f0867001bc11ec006f0bd7001bc0944006f0219001bc294c111d003385d9800ce07aa003381e8800ce15a2003381e6800ce079600338011800ce0d3a00338009800ce000a0033856e800ce159e003381f4800ce18360033832f800ce0c9600338357800ce15a600338174800ce10b600338403800ce16c600338124800ce000e003384d5815ca00470bb30011c0f54004703d10011c2b44004703cd0011c2b3c00470c1b0011c2b3400470b450011c001400470add0011c1f1c004700010011c300c00470ae50011c01cc004700610011c00ec004705b10011c15ac004700170011c1c9c004700030011c1984004702e70011c15a4004702fb0011c0c7c0047061b0011c1adc004700c50011c1e7c004706570011c135c004709270011c0c1c0047043f0011c016c0c5d001385678004e079e001381e98004e0846001382d08004e0006001385a28004e00020013860d8004e159a001385d98004e0cc2001381ea8004e07a2001380028004e15ba001382cc8004e15a2001381e68004e1806001382b58004e0ad2001382d88004e167e001382fe8004e0f8e001385728004e0202001380208004e0e4e001382548004e07d2001383628004e0f7a0013832a8004e0cbe001383258004e0d5e001385698004e07960013855d8004e00260023834e8008e0046003384ca800ce0d3e0033833f800ce000e00338562800ce151200338172800ce1622003383fe800ce17f6003382b1800ce15360033849981592000f00030003c070c000d002385d98008e07aa002381e88008e15a2002381e68008e0ad20023818d8008e159e0023860d8008e159a002385a28008e000a0023856e8008e0f8e002380008008e1806002385728008e00e6002382d88008e0ad60023800b8008e0cc2002382cc8008e0e4e002380018008e05f6002381e58008e0d42002384638008e0ef2002382f78008e0226002383cf8008e0d6e0023808f8008e0612002382448008e0b7e002380388008e05da043e8009c2ecc002703d50009c0f4400270ad10009c0f34002705690009c0c6c00270acf0009c306c00270acd0009c2d14002700050009c2b74002707c70009c000400270c030009c2b94002700730009c01840027003b0009c1984002705990009c1c9c002704a90009c16c4002700030009c0f2c0027086b0009c1a64002703c90009c197c002706af0009c2b4c0027056b0009c0bec0027031f0009c29b4002706b70009c262c002702b50009c1e7c002705630009c2224002707f90009c2bb40ac9) (ReplayFast.packedGroup 3 0x13d0300400a6000a002985d9800a607aa002981e8800a615a2002981e6800a60ad20029808d800a6063600298000800a6159e0029860d800a60cc200298566800a61806002982b5800a605f60029856e800a60e4e002982cc822da004700030011c2d1400470abb0011c2ecc004703d50011c0f4400470ad10011c0f34004703cb0011c1a7400470acf0011c306c004700050011c0b04004706750011c1b1400470adf0011c19ac004706550011c19840047065f0011c192c00470ad30011c2b3400470c030011c15ac004705690011c0f3c004703d30011c108c004705a10011c2534004701c70011c0b940047071b0011c0ae4004704a70011c008c0053069f0014c20bc005309810014c26b40053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31b0019c0014006702c10019c19d400670b450019c000c006706c50019c0004006706550019c198400670acd0019c300c0067056b0019c0bec006703cb0019c0f3c006703d30019c108c006705a10019c0bd40067000b0019c03b400670c110019c137c006702b90019c1ea4006707ab0019c010c0067069f0019c211c00670a450019c015c0067) (ReplayFast.packedGroup 1 0x670c1b0019c2b4c00670bb30019c2b3c0067065f0019c00a4006707010019c0f54006703d10019c2b44006703cd0019c15a40067))))
def a11 : List (Nat × Nat) := [(2,0x2aa0300150048), (3,0x15501c20c00540274132011), (9,0x13087e61c507703a01bc0d006501a00bc050), (17,0x2aa03e01c20c00540270132091), (20,0x55406002a0120079), (25,0xaa80c005401e403a019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadf001bc0004006f0661001bc300c006f03d5001bc0f44006f0ad1001bc0f34006f0569001bc129c006f0563001bc107c006f0bc5001bc2eec006f022d001bc08ac006f02e5001bc2c6c006f0aaf001bc0e4409a10011860d8004615a6001185d980046159e0011832f800460e02001183578004605d2001183258004610be001185a28004600060011836280046159a001181e78004607a60011832a80046006600118562800460afe0011832c800460046001181ea8004607a20011856880046079a001181e5800460d3a001180028004605820011833a80046175a00118400800460ffa0011801b800461582001182b180046035600118557800460022003d815e800f61626003d8379800f605ca003d817181e0a00230bb30008c0f54002303d10008c2b44002303cd0008c0f2c0023069d0008c00c4002300030008c2d14002300330008c2b14002300fb0008c306c00230acd0008c2b3c002306610008c211c002306c50008c0f3c002303d30008c19540023057f0008c300c0023056b0008c0c7c002300050008c0004002305690008c0bec0023087b0008c18cc002306870008c019c002300770008c0044007b0307001ec176c007b043f001ec151c007b005b03cf400ce0046003385d9800ce07aa003381e8800ce15a2003381e6800ce07960033834e800ce159e0033860d800ce000a00338160800ce0cea003385a2800ce000600338362800ce00020033832a800ce0cc200338325800ce0d5e00338569800ce159a00338174800ce05ce00338601800ce0ad6003382b4800ce079e003381e9800ce100e00338019800f615ba003d83e3800f615ca003d8508800f616c6003d8350800f6141e003d84ee800f60d3e003d8560800f60d36003d833f800f615e2003d815e82092006700230019c2ecc006703d50019c0f4400670ad10019c0f3400670c030019c15ac006703cb0019c1a740067031f0019c306c006700050019c0e6400670b450019c000c006706c50019c000400670acf0019c1954006706610019c197c00670ad30019c2b34006705690019c0f3c006703d30019c108c006705a10019c1c0400670033001ec1a84007b0319001ec0bd4007b000b001ec023c007b01bf001ec1a7c007b0847001ec19fc007b003d0021c0ae4008707a90021c015c008706010021c04f400870a450021c1a24008700450021c010c016f0a07005bc2894016f001102ad4023e0066008f85d98023e159e008f860d8023e0c96008f85698023e100e008f832f8023e0d5e008f81748023e10b6008f80be814e2007b0bb3001ec0f54007b03d1001ec2b44007b03cd001ec0f2c007b0023001ec306c007b0005001ec0e64007b0033001ec1a84007b0acf001ec192c007b0ad3001ec201c007b069d001ec0b04007b0675001ec2d14007b0003001ec1b14007b0001001ec1954007b0661001ec197c007b06af001ec2b34007b02e9001ec300c007b056b001ec15a4007b03cf001ec0f4c007b0423001ec1684007b0847001ec2c84007b0a45001ec0af4007b0825001ec1804007b0b0d001ec223c007b009d001ec0264007b0563001ec0d7c007b0895001ec2abc007b083f001ec0d24007b0a39001ec1ebc007b01cb001ec21840769003380e3830f200470bb30011c0f54004703d10011c2b44004703cd0011c0f2c0047069d0011c2b3c00470c1b0011c0014004702c10011c19d400470b450011c000c004706c50011c0f3c004703d30011c1ef4004700010011c1954004706610011c197c0047064b0011c1abc00470ad30011c2b34004702e90011c300c004704230011c168400470abb0011c00a4004707010011c00cc0047085f0011c1a8400470023001ec2b14007b08f1001ec1964007b057f001ec00f4011f02b90047c1ea4011f07ab0047c107c011f069f0047c0664011f08470047c0fac011f002f0047c0164011f06010047c2c44011f013d01d84016618360059856680166159e005985d9801660cc20059842380166000600598000801660cbe005983578016615a6005981ea8016607a20059856880166079a00598601801660ad6005985a28016613c6005984a480166155a005985578016615f2005983978016605fa0059804a81c92007b0b45001ec000c007b06c5001ec306c007b0acd001ec2b3c007b03cf001ec0f4c007b0bb3001ec1954007b0ac5001ec15fc007b0659001ec0014007b0423001ec23c4007b03d5001ec0f44007b0ad1001ec0f34007b03cb001ec2aec007b0033001ec1a84007b0029001ec1ef4007b0001001ec1984007b065f001ec192c007b0ad3001ec300c007b056b001ec15a4007b0059001ec00f4011f069f0047c06f4011f082f0047c1c6c011f01fb02534016602360059818d801660732005985668016605f6005981e78016607a6005985888016612c6005982f680166020a0059808480166021600598188801660cf200598515810fa007b0c1b001ec2b34007b0acf001ec2ecc007b0661001ec211c007b0b45001ec000c007b06c5001ec0f3c007b03d3001ec1954007b0ac5001ec15fc007b03d5001ec0f44007b0ad1001ec0f34007b03cb001ec2aec007b0033001ec1a84007b06af001ec0ba4007b064b001ec2b4c007b065f001ec00a4007b085f001ec1c04007b0005001ec0b04007b0675001ec0004007b086b001ec1a64007b03c9001ec300c007b056b001ec15a4007b0037001ec158c007b0195001ec2abc007b0031001ec00f400b30aad002cc2be400b3072f002cc0bf400b3008f002cc025400b30b6f05fe400f61766003d8567800f60cea003d8325800f60d5e003d8569800f602ea003d80c180562006f0c1b001bc2b34006f0acf001bc2ecc006f0661001bc211c006f0b45001bc000c006f06c5001bc0f3c006f03d3001bc1954006f0ac5001bc15fc006f0659001bc0014006f02c1001bc19d4006f0adf001bc0004006f066b001bc2b4c006f03d5001bc0f44006f0ad1001bc0f34006f0569001bc248c006f0bbd001bc2eec006f0565001bc28b4155d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xac50018c15fc006306590018c0f54006303d10018c2b44006303cd0018c0f2c0063069d0018c0014006302c10018c19d400630adf0018c0004006309a10018c197c006302e90018c15a400630c030018c15ac006302fb0018c29a4006307850018c17f4006303910018c00f400630aaf0018c00c40087087b0021c18fc008700770021c0254008702e50021c1734008706210021c18dc008703eb0021c0fb4008708130021c074c008702690021c09ec0dd5003d8011800f6159e003d81e7800f607a6003d8211800f60b42003d8001800f6168a003d8019800f6158a003d85d9800f61836003d8335800f61562003d8401800f6159a003d8300800f60d46003d856f800f60caa003d8000800f60d8a003d832c800f60afe003d8330800f6108e003d8534800f60f0a003d82fe800f60722003d81b2800f607aa003d81e8800f615a2003d81e6800f60796003d834e800f6000a003d8160800f60cea003d832f800f60d5e003d8569800f605d2003d8226800f61322003d8556800f6131e003d8172800f60c6e003d8388814c2006f0acf001bc2ecc006f0c1b001bc19ac006f0b45001bc000c006f0ab1001bc200c006f03cf001bc0f4c006f0acd001bc108c006f05a1001bc1804006f06a3001bc0aac006f0ad3001bc197c006f0701001bc1abc006f02e9001bc192c006f085f001bc1b14006f0655001bc00cc006f0ac5001bc15fc006f0659001bc008c006f0005001bc0b04006f0675001bc1ef4006f) (ReplayFast.packedGroup 2 0x18c306c00630ad30018c2ecc00630acf0018c1abc006307f90018c19ac00630b450018c000c00630ab10018c200c006303cf0018c0f4c00630acd0018c108c006305a10018c1804006306a30018c1984006308470018c008c006303650018c1b14006306550018c00cc0063))))
def a12 : List (Nat × Nat) := [(8,0x55407f830015009c04c824406001f), (17,0x55407c030015009c), (24,0xaa80fe06002bc15009c04c80f806001f), (25,0x554070830015009c), (27,0x55407f030015c0a804e024406001f), (30,0xaa80fe06002ec15e0a804e026407c01f), (44,0x15501fe0c005802bc15008e02f007c03400b), (71,0x3e41c20c0054028012204c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x258423800960d5e00258174800960c9600258569800960cbe0025842f800960d8a002581eb8009615be00258175800960002002584d0800960caa00258601800960ad60025817d80096079e002581e9800961002002583fe800960066002585b8800961582002584eb800960206002580838009602120025825f800960aa200258522800960c2a00258012800de0aca0037815e800de07f2003781ff800de1332044a8019c00c400670bb30019c0f54006703d10019c2b44006703cd0019c0f2c0067002f0019c1a8400670c1b0019c2b3400670acf0019c000c00670b450019c008c00670ac50019c1964006703cf0019c0f4c006706550019c1b14006700050019c0b04006706750019c0044006707a70019c1a7c0067067f0019c1984006708470019c067400670ad30019c197c006707010019c1abc006702e90019c192c0067085f0019c2b7c006700010019c19ac00670c030019c15a4006704a70019c158c006709150019c2824006709230019c2fec006707890019c2eec006708b10019c215c006702730019c159400670aaf0019c07bc0d6500318002800c60006003185a2800c6004600318562800c61766003181ea800c607a200318568800c6079a003181e5800c6005e00318350800c601d2003182b4800c600160031860d800c6159a00318567800c60cb2003181e7800c607a60031832a800c60d8a00318160800c60cea00318008800c60f4e0031834f800c60cfe00318330800c6108e003183de800c6000200318325800c60d5e00318569800c61806003182b5800c605f600318211800c60b420031855d800c60c5a003183df800c605ca00318588800c60bfa003184bd800c6057a00318522800c60c5600318033800c60f8a003182ee800c60aca003180ba81ea2005f0bb30017c306c005f0acd0017c2b3c005f00030017c2d14005f00230017c2b14005f06590017c0044005f00050017c0b04005f06750017c0674005f0ad30017c197c005f07010017c1abc005f02e90017c192c005f085f0017c1b14005f00010017c0f3c005f03d30017c1954005f03f30017c0f54005f03d10017c2b44005f03cd0017c300c005f056b0017c229c005f03390017c0704005f073b0017c1dd4005f08e10017c129c005f0ac10017c0fd4005f058d0017c1fe4005f03210017c03c4005f0aaf0017c2dcc005f015f0017c1dfc1575002380088008e1766002385678008e1836002380028008e05820023833a8008e033a002385698008e0cbe002383808008e0d5e002381748008e0c960023842f8008e0006002380008008e07aa002381e88008e15a2002381e68008e0ad2002381e58008e168a002384038008e04b2002385cb8008e038a002384b48008e05720023829c8008e0902002381728008e1576002384e58008e0d42002380c3828a2002300050008c000c002300010008c2b3c00230bb30008c306c002306610008c2b34002303d50008c0f4400230ad10008c0f34002305690008c300c0023056b0008c0bec002303cb0008c2d140023069d0008c0c7c002300330008c2b14002306590008c004400470add0011c1c9c004705990011c2b94004700090011c00540047003b0011c0184004700730011c18c40047059d0011c0ca40047079f0011c0454004705550011c13dc0047043f0011c0c1c1455001185a2800460006001183628004618360011856680046159e001181e78004607a6001185d9800460caa0011801980046158a001182bf800460cb2001180118004607aa001181e88004615a2001181e68004607960011834e80046000a00118160800460cea00118000800460c96001181f9800460cbe001183578004615a600118174800460ad200118211800460b420011842f800460e0200118008800be0d42002f8005800be01d2002f83a1800be0166002f8081800be0f62002f827e800be01fa002f8079800be05ca002f82fe800be07ea002f82af800be0f86002f81c8800be0436002f838c800be0142002f85f9800be0fe6002f8280800be069a002f845a800be05aa002f8228800be1062002f8119800be0e6e06768008c2d14002300030008c1b1400230c1b0008c2b3400230acf0008c0f3c002303d30008c2ecc002306550008c00cc00230ac50008c15fc002300230008c0f54002303d10008c2b44002303cd0008c0f2c0023069d0008c0014002302c10008c19d400230ab10008c200c00230adf0008c19ac002306610008c197c0023064b0008c1abc00230ad30008c0ba400230c030008c15ac002305690008c108c002305a10008c0d94002300110017c1a7c005f01bd0017c1fdc005f082f0017c1eac005f071b0017c1dcc005f02bd0017c129c005f09e90017c07ec005f083f0017c07d4005f0aaf0017c1804005f0aad0017c1a8c005f014b0017c1e14005f063f0017c17f4005f02e50017c0e44005f06490017c11a40d7d0011860d8004615a6001185d980046159e0011832f800460e02001183578004605d2001183258004610be001185a28004600060011836280046159a001181e78004607a60011832a80046006600118562800460afe001181ea8004607a20011856880046079a00118601800460ad6001181e5800460d3a0011818f80046000a00118160800460cea00118000800460cc200118211800460b420011815580046108e00118008800be0572002f83d4800be083e002f814d800be0332002f81f5800be005e0031802c800c60c020031809e800c6007a003182b8800c6155e00318022800c6012a0031826d800c6060207248008c00cc002300230008c0014002302c10008c000c00230bb30008c2b3c00230c1b0008c197c0023064b0008c1abc00230ad30008c0f54002303d10008c2b4400230b450008c0f3c002303d30008c108c002305a10008c0044006306010018c00dc006300310021c0af40087088f0021c0274008700990021c2abc008709910021c28e400870af50021c12e4008701cd0021c1bec008707f30021c11a4008707130021c271c0fe9) (ReplayFast.packedGroup 3 0x5a10012c0094006f0601001bc1a8c006f0033001bc158c006f0021001bc0af4006f088f001bc0264006f035f001bc2abc006f0367001bc24e4133100218005800860632002181e78008607a600218566800860cfe002184238008605ce00218522800860c56002184498008600ce0021806c800860042003783e1800de09ee0037821f800de017a003780568035a006708470019c027c00670a450019c01fc12cd0025801880096000a0025800180096168a0025801180096158a002585d98009607aa002581e88009615a2002581e680096079600258017800960d4200258074800960ad2002580058009618360025856680096159e002583308009605820025833a800960022002583d3800960d3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe90012c306c004b0acd0012c2b3c004b06590012c0b04004b06750012c0044004b07a70012c1a7c004b06af0012c0ba4004b064b0012c2b4c004b065f0012c217c004b0ab10012c200c004b06c50012c2b7c004b00010012c2684004b066b0012c1954004b06610012c15a4004b0c030012c15ac004b02fb0012c0f3c004b03d30012c108c004b) (ReplayFast.packedGroup 1 0x4b00310012c0014004b00030012c2d14004b00230012c2b14004b0bb30012c0f54004b03d10012c2b44004b03cd0012c0f2c004b002f0012c1a84004b))))
def a13 : List (Nat × Nat) := [(8,0x2aa030015009c), (16,0x70232e955038a06e02c01500a004901f00c0052024010007c032004), (17,0x5540708300150091), (18,0x55406002a0122030), (23,0x55406002a0132091), (25,0x1d00e2e70235795500fe05402780bc05a029010007c032004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56b0002c15a4000b03cf0002c0f4c000b03e50002c0c6c000b00070002c22cc000b0be30002c0134000b05b10002c0fc4000b06b90002c2b6c000b000f0002c1a7c000b01bd0002c20bc000b0aa50002c1c6c000b02bd0002c2b2c000b04a70002c07d4000b01fb0002c00140ac9000f80738003e1766000f81ea8003e07a2000f85688003e079a000f82b48003e0636000f86018003e0ad6000f85a28003e0002000f856c8003e010e000f81e58003e10e6000f84bb8003e12b6000f85678003e1836000f83358003e0cc2000f85668003e079e000f81e98003e01fe000f82238003e17aa000f80848003e024e000f80948003e0fd208108003c2ecc000f03d50003c0f44000f0ad10003c0f34000f05690003c2d14000f00010003c2b64000f0ae10003c0f94000f01170003c000c000f0c030003c15ac000f03cb0003c1a74000f031f0003c306c000f0ad30003c2b3c000f065f0003c1c04000f06af0003c0ba4000f064b0003c217c000f0acd0003c19a4000f00870003c19ac000f06550003c0f3c000f03d30003c201c000f01c70003c2c94000f071b0003c009c000f02e50003c129c000f02c10003c302c000f0c1d0003c19d4000f02d90003c0484000f05650003c1dcc000f0adb0003c26b4000f0c210003c095c000f071f0003c2114000f069f0003c2b2c000f04a10003c18ec000f03db0003c21f4000f07f50003c0264000f01990003c1394000f05190003c05e4000f055702764000e1766000381ea8000e07a2000385688000e079a000381e58000e0d3a000385678000e1836000383578000e05d2000383258000e15a60003832f8000e10be000385a28000e00020003856c8000e1806000381e78000e07a6000381568000e0e36000382538000e0ff2000380018001e0d3e000784208001e13d2000780fa8001e057a000780fd8001e1596000782b28001e000a000786148001e0186000784598001e17d20007809280fa2000b00010002c2b84000b03db0002c2b3c000b03cf0002c0f4c000b0bb30002c306c000b066b0002c2d14000b0ad90002c2b34000b063b0002c0f54000b03d10002c2b44000b03cd0002c300c000b056b0002c0c7c000b05690002c021c000b03e50002c3034000b01450002c05fc000b05b10002c2814000b0c1d05e94000e168a000386018000e1836000385698000e1766000385678000e055a0003838d8000e094e000381ea8000e07a2000385688000e079a000382b58000e07960003834e8000e063e0003832f8000e0e02000383578000e05d2000383258000e10be000385668000e00020003856c8000e0cd2000382b48000e010e000385708000e0cd60003832a8000e079e000381e98000e0556000380258000e1166000384038000e1852000385948000e07ca000381728000e009a000386058000e183a000381f88000e05b2000380908000e0aca000383b98000e15b6000386108000e04ae0003838f8000e108a000385658000e09420003831d8000e07b60003843e8000e0fea0003804c8000e0332000383458000e0a32000380bc8000e0aae04ec8000c2b3c00030bb30000c306c000306610000c2b34000302e70000c0f54000303d10000c2b44000303cd0000c15a400030c030000c15ac000302fb0000c0f2c00030b450000c0004000700030002c0014000f00230003c2b74000f07270003c1f1c000f05990003c2b94000f00090003c00b4000f00610003c001c001f06a10007c0c64001f07790007c1854001f05470007c143c001f00af0007c1e7c001f03090007c12fc001f02ed0007c10fc001f000f0008c01c40c61000785a28001e0006000785678001e079e000781e98001e0846000782d08001e0046000780148001e0e72000780088001e17660007860d8001e000a000781608001e0cea0007832f8001e0c96000785698001e07aa000781e88001e15a2000781e68001e07960007819c8001e000e0025834f800960fee00258384800960372002583b080096136207f48003c2d14000f00030003c1b14000f0c1b0003c2b34000f0acf0003c0f3c000f03d30003c2ecc000f06550003c0f54000f03d10003c008c000f0add0003c0044000f00070012c2b14004b057f0012c108c004b05a10012c00a4004b07390012c0d94004b0ad10012c0f34004b07c70012c0004004b0c030012c2b94004b06610012c1664004b07270012c0014004b02c10012c2ac4004b08030012c19ac004b06af0012c0ba4004b05690012c0aac004b00250017c2f64005f06a90017c1804005f0b390017c0b94005f06370017c1a8c005f08130017c2f5c005f05610017c0264155d002585a2800960006002583628009618360025856680096159e002581e78009607a6002585d9800960caa002581ea8009607a2002580118009615ba0025800880096000e00258562800960afe0025856880096079a002583e3800960002002586018009615ca002580808009600c200258020800960846002582d08009600520025839c80096000a002582b480096001200258330800960b3200258393800960c96002583578009615a6002581748009605ce002585d6800960ffa002585df80096158200258172800960db20025858980096015e0025807180096057a00258249800960b0a0025817681f42004700110011c2ecc00470acf0011c306c004700050011c0b04004706750011c2d14004700030011c1b14004700010011c1954004706610011c197c0047064b0011c1abc00470ad30011c2b34004702e90011c0f54004703d10011c2b44004703cd0011c300c0047056b0011c15a4004703cb0011c0f3c004703d30011c1c04004707a70011c06740047069f0011c211c0047067f0011c008c004b0ac50012c1964004b002f0012c1a84004b000b0012c03a4004b00250018c0ae4006307a90018c228c00630a090018c1fe4006308b10018c122c006303af0018c0edc006302b50018c0af400630aaf0018c2914006308930018c0c74006301070018c1f0c00630b170018c0c8c0f61) (ReplayFast.packedGroup 3 0x1180798004609ee0011824980046083200118189800460562001181788004605e600118340800460aca001183a7800460c1e0011815e8004615960011851c8158a001f0bb30007c0f54001f03d10007c2b44001f03cd0007c15a4001f0b450007c0004001f0ad90007c0464001f03cb0007c2b3c001f03cf0007c0f4c001f08b30007c300c001f056b0007c021c001f0ae10007c306c001f0acd0007c0b9c001f03d90007c2f94001f00fb0007c175c001f0141021b4001e038e0c288002c000c000b0bb30002c0f54000b03d10002c2b44000b03cd0002c0f2c000b069d0002c0004000b0ae10002c2d14000b0ad90002c2b3c000b0c1b0002c197c000b064b0002c2b4c000b0acd0002c300c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf84398003e12ee000f84ad8003e15c2000f83358003e0caa000f83308003e0cbe000f83258003e0d5e000f85698003e05ce000f817d8003e01fe000f804b8003e0b62000f808c8003e001e001185d6800460c76001181ed8004617d2001182728004602660011809a8004602820011837680046130e001181d480046016200118071800460bf6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf81e68003e0796000f85678003e079e000f81e98003e0002000f84598003e1836000f85668003e168a000f856c8003e0cd2000f86018003e0ad6000f82b48003e010e) (ReplayFast.packedGroup 0 0xf85d98003e07aa000f81e88003e15a2))))))
def a14 : List (Nat × Nat) := [(0,0x15501800a8), (1,0x1800a804e0264122021), (2,0x1f00c00540270132091), (3,0x3e41c20c00540264122071), (7,0x7c83801800a804c808003e01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a70013c202c004f012f0013c129c004f03f10013c0af4004f01f10013c18ec004f03db0013c2fa4004f01f50013c048c004f09f50013c1ee4004f0acb0013c10d4004f05650013c053c004f01630013c0584004f01350013c154c1119002380128008e1766002381ea8008e07a2002385688008e079a002381e58008e159e002381e78008e07a6002380008008e0022002384598008e0006002383508008e1836002385668008e168a0023856c8008e0cd2002386018008e0ad6002382b48008e010e002385708008e07ca002385f18008e0046002783c68009e0c4a00278091816c2004b00110012c001c004b02a90012c306c004b0acd0012c2b3c004b09290012c04bc1795002380008008e168a0023856c8008e0022002385f18008e15c2002381f28008e1766002381ea8008e07a2002385688008e079a002381e58008e159e002381e78008e07a6002384598008e000e002381548008e0006002383508008e1836002383358008e159a002380278008e188e00238097818ea002300070008c2ecc002303d50008c0f4400230ad10008c0f34002305690008c0f2c002300030008c1a84002303190008c306c00230ad30008c2b3c0023065f0008c1c04002306af0008c0ba40023064b0008c217c00230c030008c15ac00230b450008c000400230ad90008c021c002308730008c25dc0023095b0008c2b840023066b0008c198400230acd0008c0bec002303cf0008c0f4c002308070008c0714002309690008c0b94002300110011c0b8400470b5b0011c2d640047008f0011c14e40047093f0011c18ec004702cb0011c0c84004709450011c04dc0047016b0011c1ccc004705350011c1274004701110011c23e41021001185d980046159e0011860d800460cbe00118325800460d5e0011856980046000e001181748004612d2001181728004607aa001181e88004615a2001181e6800460ad2001181e58004600060011835080046063200118601800460ad6001185a28004600020011856c80046010e0011857080046159a001181f280046188a001180c280046022e001181f4800460b6200118048800460246001185ae8004602b6050a8003c2ecc000f03d50003c0f44000f0ad10003c0f34000f03cb0003c000c000f06a10003c2d14000f00010003c2b64000f0c1b0003c300c000f056b0003c15a4000f0acf0003c0f3c000f03d30003c1a74000f00070008c22cc0023000f0008c16c4002309af0008c018c0e85000f84e08003e00ea09b48003c001c001f0bb30007c0f54001f03d10007c2b44001f03cd0007c0f2c001f00030007c1a84001f069d0007c0bd4001f0c030007c15ac001f031f0007c15a4001f03190007c2b3c001f0c1b0007c1abc001f02e90007c192c001f0ad30007c197c001f085f0007c2d14001f00010007c2b64001f00870007c25dc001f0ae10007c1984001f02fb0007c201c001f000f0008c0044004703990011c0464004709af0011c002c0047008f0011c0194004700630011c305c004704df0011c06fc004707c50011c0b1c0047069f0011c159400470a070011c288c004709890011c1364004700f701ec40046001e00118003800461766001181ea8004607a20011856880046079a001181e580046000600118350800460d3a0011817a8004600020011857080046168a0011856c80046159e0011860d800460cbe00118325800460d5e001185698004605d200118601800460ad6001182b48004607d2001182d8800461382001180298004600ea00118148800460c2e03d88007c001c001f00030007c2ecc001f0acf0007c306c001f064b0007c0f54001f03d10007c2b44001f03cd0007c0f2c001f02ad0007c0894001f008f0007c0b140ce9000785d98001e07aa000781e88001e15a2000781e68001e07960007834e8001e0006000783508001e0002000785708001e168a0007856c8001e159e000781e78001e07a6000781f28001e000e000f86228003e11d208b28003c0bd4000f0c1b0003c2ecc000f0acf0003c2b34000f0b450003c0004000f0ad90003c19a4000f03d50003c0f44000f0ad10003c0f34000f0c030003c15ac000f05690003c021c000f03cb0003c21cc000f09770003c256c000f066b0003c1984000f02fb0003c0014000f05b10003c002c18210005808b80016063e000580438001613820005800c8001618620005803a8001600f20005843280016024e0005809480016136e041c8001c306c00070ad30001c2ecc00070acf0001c197c000707010001c1abc000702e90001c192c0007085f0001c2b3400070b450001c000400070ad90001c19a400070ae10001c0f54000703d10001c2b44000703cd0001c300c0007056b0001c15a4000703cb0001c0f3c000703d30001c000c000b08a70002c0704000b04a70002c1fe4000b0b730002c0f94000b031b0002c0014000f08b30003c2f8c000f00510003c0b04000f00e70003c19d4000f09ff0003c1cec15b5000585d980016159e0005860d800160d5e00058174800160c9600058569800160cbe0005842f800160006000585a28001618060005838080016114e00058253800160ff2000585b9800160382000581ea8001607a20005856880016079a000582b5800160ad2000580008001615b2000580438001615c2000585a980016123e00058575800160aca0005860f82b2a00070c1b0001c2ecc00070acf0001c2b3400070b450001c000400070ad90001c19a4000703d50001c0f4400070ad10001c0f3400070c030001c15ac000705690001c021c00070ae10001c19ac0007065f0001c192c000706af0001c2b4c000702e70001c0f2c000703cf0001c0f4c0007069d0001c000c000b00050003c001c001f08b30007c003c0023069f0008c06f40023082f0008c1c6c002300270008c0af4002304a70008c0464002307f90008c27a4002301f50008c07ec00230b750008c2b2c002305650008c18ec002303db0008c2f2c0023063d0008c1394002304ef0008c13b400230a330008c05040f15) (ReplayFast.packedGroup 3 0x298350800a612b600298401800a60ad200298043800a610e6002984bb800a615c20029860d800a60cd600298330800a6159a002981ec800a6161e00298190800a6028200298085800a616a200298378800a60a160029829a800a60b1204208013c0094004f0bb30013c0f54004f03d10013c2b44004f03cd0013c0f2c004f0acf0013c0f3c004f03d30013c0004004f00110013c22cc004f00070013c0aa4004f00030013c1a84004f0c1b0013c2b4c004f065f0013c1c04004f06af0013c0ba4004f064b0013c217c004f0acd0013c2d14004f0ad90013c19a4004f0c030013c15ac004f05690013c021c004f095b0013c2b84004f066b0013c0bec004f02ad0013c238c004f004f0013c2134004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb450017c2b64005f0c1b0017c197c005f064b0017c1abc005f0ad30017c0ba4005f0c030017c15ac005f0b710017c0a2c16f9002985a2800a600020029856c800a61766002981ea800a607a200298568800a6079a00298601800a60ad600298091800a6004e00298012800a6079600298567800a6079e002981e9800a6002200298459800a60006) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2ab0017c009c005f00230017c0094005f0bb30017c0f54005f03d10017c2b44005f03cd0017c0f2c005f0acf0017c0f3c005f03d30017c0004005f00110017c22cc005f) (ReplayFast.packedGroup 0 0x17c001c005f02a90017c04bc005f))))))
def a15 : List (Nat × Nat) := [(1,0x6002a0132091), (2,0xf207203881900a004f02680b405202000e802800c004), (3,0x6002a0138091), (7,0x1c40c204d01680a403a019), (8,0x708300150091), (17,0x7c0300150091), (18,0x6002a012205f), (19,0x6002a0122021), (20,0x1f80c0054024410004d), (23,0xff07e8300150091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x870003c306c000f065f0003c192c000f0ad30003c0bec000f03e90003c16c4000f09950003c005c000f06cf0003c0c8407b1000585d98001607aa000581e88001600060005856e8001618360005856780016159a000585a28001600020005856c800160cd20005856880016079a00058601800160ad6000582b480016010e00058330800160c96000585698001605d20005817d8001607960005800380016000a001185b18004600220023808c8008e00120023800a8008e1356002385068008e0d3e002385c08008e0f0206a0800ac15ac002b03cb000ac1a74002b031f058c400461766001181ea8004607a2001180018004615ba001180028004616c60011800380046159e0011860d800460c960011856980046100e0011832f800460d5e001181748004610b60011856680046168a001180008004615b2001183348004615a2001181e6800461806001182b5800460ad2001181e58004607d2001182d88004604920011809180046002e0011839a8004609820011834e8004605960011818f8004613820011850e80046019200118066813ca000b00070002c2ecc000b03d50002c0f44000b00030002c2b74000b0ad10002c0f34000b0c030002c15ac000b05690002c2d14000b00010002c2b64000b00870002c2b84000b0acf0002c306c000b06610002c197c000b0ad30002c2b34000b02fb0002c0f2c000b03e50002c0c6c000b01170002c00140023069d0008c0044002b000b000ac16c4002b0625000ac22dc002b06a1000ac287c1701001185d98004607aa001181e88004615a2001181e680046079600118003800460002001185708004607ca00118002800460d3a001182b480046168a0011856c80046022e001180018004615ba0011860d80046159e00118566800460cd200118601800460ad600118043800460cc20011832f800460c96001183578004615a6001181748004605f6001181728004611520011851a8004614b20011835080046170207788005c2ecc001703d50005c0f44001700030005c2b7400170ad10005c0f3400170c030005c15ac001700170005c2d14001700010005c2b64001701230005c15a400170ae10005c0f94001701170005c12a400170c1b0005c2b3c00170acd0005c19a4001700870005c19840017065f0005c1abc00170ad30005c0f3c001703d30005c0cbc0017050b0005c0c740017012d0005c2b2c00170b6b0005c1f54001708210005c07c41701000585d98001607aa000581e88001615a2000581e6800160ad20005818d8001600060005856e8001618360005856780016159a000585a28001600020005856c800160cd2000581e58001610e6000584bb8001612b600058335800160cc200058601800160ad60005817d80016002a000580028002e0bd605b08003c2ecc000f03d50003c0f44000f00030003c2b74000f0acf0003c306c000f065f0003c192c000f06af0003c2b4c000f02e90003c0ab4000f00070005c2d8c115d000780038002e055a000b85d98002e159e000b860d8002e0c96000b85698002e100e000b832f8002e0d5e000b81748002e10b6000b81ea8002e07a2000b80018002e15ba000b85668002e168a000b80008002e15b2000b83348002e15a2000b81e68002e1806000b82b58002e0ad2000b80438002e15c2000b83358002e05f6000b81e78002e07a6000b81f28002e001600118160800460e5a0011833a80046026a0011812c800461282001182618004616c200118172800460c76068a8005c2ecc001703d50005c0f4400170ad10005c0f34001705690005c2d14001700010005c2b6400170ae10005c0f94001701170005c0c6c001700070005c0ab400170acf0005c306c0017064b0005c2b4c001708070005c197c001706af0005c0ba40017085b0005c000c00170add0005c2b34001706690005c300c0017056b0005c021c0017066b0005c0bec001703cf0005c0f4c001703e90005c16c40017080f0005c048c001702e50005c06040017032f0005c04d40017031d0005c13dc00170acb0005c1124118d000781568001e1766000785678001e1836000783258001e15a6000784038001e0cbe000783578001e05d20007842d8001e07aa000781e88001e00060007856e8001e15a2000781e68001e1806000782b58001e0ad2000785a28001e00020007856c8001e010e000785708001e159a0007817d8001e0796000781e78001e07a60007834e8001e0d2a000780248001e15d20007834f8001e05ca000785b18001e17a2000781f28001e009a000782b18001e06360007808b8001e0b62000781d58001e026a061e8001c306c00070bb30001c2b3c00070acd0001c2d14000700010001c2b64000706690001c0f54000703d10001c2b44000703cd0001c300c0007056b0001c15a4000700870001c0f2c000708730001c25dc0007095b0001c19ac000706610001c0f3c000703d30001c000c000f06a10003c0c64000f00070005c0044001708b30005c009c001700230005c16c4001703f10005c0464001709af0005c002c004b00e90012c191c004b07a70012c018c004b01350012c0424004b059f0012c028c004b069f0012c1154004b053b0012c111c004b041d0012c2b24004b002f05f24008e004e0023801180096004a002985d9800a607aa002981e8800a615a2002981e6800a6079600298567800a6079e002981e9800a6000200298008800a61166002982b4800a6000600298350800a606320029860d800a60d5e00298174800a60c9600298569800a60cbe0029842f800a6159a002985a2800a615b200298334800a61806002982b5800a6010e00298570800a60cd600298173800a605f600298014800c6072200318017800c60c76003181ed800c617d20031821a800c6026a0031809b800c60282003183ef800c60d0a003182fd800c6063a0031834c800c61596003181e4800c6178600318088800c60aa600318364800c60aca0031802a800c614ce05628014c004400530b450014c000400530ad90014c2f940051) (ReplayFast.packedGroup 3 0x93705c34001e1766000781ea8001e07a2000785688001e079a000781e58001e159e000781e78001e07a6000780008001e000a000784598001e00060007856e8001e1836000785668001e168a0007856c8001e0cd2000786018001e0ad6000782b48001e010e000785708001e15a60007817d8001e07ca0007808b8001e000e001180738004600120011839680046026a0011805a800460f6a0011806781402000f0bb30003c0f54000f03d10003c2b44000f03cd0003c15a4000f0b450003c0004000f0ad90003c2b84000f03e50003c045c000f00050003c2f8c000f03cb0003c2b3c000f03cf0003c0f4c000f08b30003c000c000f0ba70003c1c84000f0bab0003c2b74000f0c030003c15ac000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cd0003c0f2c000f0acf0003c0f3c000f03d30003c0004000f00050003c22cc000f00030003c2b74000f0ae10003c2d14000f0ad90003c306c000f065f0003c192c000f0ad30003c2b34000f0c030003c15ac000f02ad0003c2eac000f07210003c2e9c000f0bc70003c0af4000f00070008c2e2c0023069b0008c0f6400230be50008c27840023) (ReplayFast.packedGroup 0 0xf0bb30003c0f54000f03d10003c2b44000f))))
def a16 : List (Nat × Nat) := [(1,0x300150091), (2,0x3841800a8), (3,0x300150021), (5,0x1f00c0054020009a020), (10,0xbf055505602701200500180080022008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581e6800160796000585a280016000a0007840e8001e06ce000785da8001e000e000b80048002e123a000b84038002e0e02000b848a8002e032e000b837d8002e0392000b81038002e13a6000b82828002e0d96000b82ac8002e113a000b80ed8002e070e01ea8004c2b34001303e30004c0d9c00130bb30004c0f54001303d10004c2b74001307d30004c205400130acf0004c0f3c001303fd0004c08dc001305d10004c0004001303df0004c0d6c0013044f0004c0ab400130ad10004c0f34001303cb0004c2d140013036d0004c0954001302450004c2e4c001306530004c15dc00130a6f0004c2e44096d000780c88001e033a0007852e81c3a000b0acd0002c2ecc000b03d50002c0f44000b0ad10002c0004000b0add0002c21a4000b05630002c1ca4000b03cd0002c1f6c000b056b0002c020c000b0acf0002c0f3c000b03fd0002c08dc000b0b1d0002c0acc000b086f0002c1744000b03e10002c0f7c000b03dd0002c0ab4000b03cb0002c2d14000b03d30002c108c000b069d0002c000c000b0ab70002c2acc000b0ac70002c1004000b0ac30002c2714000b03170002c200c000b069f0002c2a8c000b01a10002c0bd4000b09150002c29f4000b029b0002c10c4000b00050003c0fc4000f01230003c2d24000f05c30003c2214000f042f0003c0ac4000f03250003c05cc000f00810003c0554000f02d50003c26fc000f0951052140016159e000581e78001607a60005821180016159a000585d98001607aa000581e880016163a00058200800160b0e0005856880016079a00058000800160fb6000582b58001610d2000582b1800160ba2000581fe80016055a000581e5800161826000580cd800160fd60b3a8001c0004000701910001c2b3c000703cf0001c2ecc000703fd0001c08dc00070acd0001c1744000703df0001c0f74000702ad0001c0f54000703d10001c2b44000703cd0001c0f2c00070b450001c2564000708e50001c254c000709190001c092c0007094f0001c0dbc0007025f0001c0cec000706230001c11f4000704b70001c09941071000185d98000607aa000181e88000615a2000181e6800060796000185a280006159e000181e78000607a6000182b4800061806000182b58000618360001817480006159a00018569800060d5e000183258000600020003856c8000e010e000383348000e00060005856e80016000a000784598001e000e000980058002600460009816080026023200098004800960cea0025800a80096004a00298172800a617ca002985f4800a60722002981b5800a604ba002985d6800a61002002983fe800a6096600298448800a60d4200298113800a60452002983d6800a60ebe0029814e808ca004b0bb30012c0f54004b03d10012c2b44004b03cd0012c300c004b00010012c15ac004b05690012c2d14004b0ad90012c021c004b0c1b0012c2b3c004b0acd0012c19a4004b00030012c2b74004b00070012c008c004b00090012c0054004b02c10012c19d4004b01190012c002c004b03cb0012c0f3c004b03d30012c0014004b08b30012c197c004b064b0012c2b4c004b00250014c1fdc005307090014c009c005306a10014c1d7c005300d506074009e0672002780dc8009e0ec2002784d881fd2004b0bb30012c0f54004b03d10012c2b44004b03cd0012c15a4004b0b450012c0004004b0ad90012c008c004b01190012c001c004b03cb0012c2b3c004b03cf0012c0f4c004b00050012c22cc004b00030012c2b74004b0c1b0012c2b34004b06690012c300c004b056b0012c021c004b08730012c25dc004b095b0012c19ac004b06610012c1a7c004b0b810012c189c004b00ff0012c0104004b00610012c04b4004b08750012c160c004b05c50012c1154004b02f7020e4008e0016002380038008e1766002381ea8008e07a2002385688008e079a002381e58008e159e002381e78008e07a6002380008008e000a002384598008e00060023856e8008e1836002385668008e168a0023856c8008e0cd2002383258008e0d5e002385698008e1806002382b58008e0ad2002381f48008e0b62002380088008e0d3a002380118009605ca002585f28009617d2002581c8800960ffa002583a3800960fea0025850080096117207f28011c2ecc004703d50011c0f44004700030011c2b7400470ad10011c0f3400470c030011c15ac00470c1b0011c2b3c004705b10011c005c004700070011c0014004705690011c2d14004700010011c2b64004700870011c2b34004703cb0011c0f3c004703d30011c008c004b06a10012c231c004b057b0012c00b4004b01010012c270c12b9002385d98008e07aa002381e88008e15a2002381e68008e0796002382b48008e1806002382b58008e1836002385668008e15a6002385a28008e00020023856c8008e159e002383348008e00060023856e8008e079e002381e98008e000a002384598008e000e002382d88008e00220023834e8008e07d2002380058008e15c20023832f8008e0c96002381268008e0046002584ca800961762002581ec80096064207668011c2ecc004703d50011c0f44004700030011c2b7400470ad10011c0f3400470c030011c15ac004700170011c001c004703cb0011c2b3c004703cf0011c0f4c004700010011c0014004708b30011c15a400470b450011c2b64004700870011c2b8400470c1b0011c198400470acd0011c1a7c00470b810011c179c0047012d003740046002e0011809180046063e001184e08004601f20011850e80046019200118066813ca001700070005c2ecc001703d50005c0f4400170ad10005c0f34001703cb0005c2b3c001703cf0005c0f4c001700010005c0014001708b30005c000c00170add0005c306c00170acd0005c2d1400170ad90005c19a400170c030005c15ac001705690005c021c00170ae10005c2b4c001702fb0005c0f9400170be30005c0c6c001701170005c002c002305b10008c039c002300090008c22dc0023076d0008c034c0749) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x781e78001e07fa000781e58001e0d3a000780018001e17b6000785ee8001e0d4a0007813c8001e10da000784dc8001e0e0e0007826a8001e0996000781f88001e05b20007800c8001e000e000b84cd8002e1242000b816d8002e137e000b81588170a000f0acf0003c0f3c000f0bb30003c0ff4000f0acd0003c0ab4000f00010003c0f54000f03d10003c2b44000f03cd0003c0f2c000f03730003c0ddc000f0a790003c1c5c000f07eb0472400161766000581ea8001607a200058568800160002000585668001615ba00058434800160ac6000580c880016159e000581e78001607fa0005811b80016163a000582e8800160fb6000581ef8001606b6000582278001607c6000581ee80016055a) (ReplayFast.packedGroup 2 0x130acf0004c0f3c00130bb30004c0ff4001302ad0004c002413b5000780028001e05ca000785668001e1766000781ea8001e07a2000785688001e00020007856e8001e10d2000782b18001e0e52000781e68001e0fb6000782b58001e0106000781598001e10de000782e88001e07c6000781ef8001e159e))))
def a17 : List (Nat × Nat) := [(0,0x1800a8), (1,0x3841920c004e024409c021), (2,0x3241800800388138042010), (3,0x32418009c0388138042010), (4,0x8003841920c004e8138042010), (8,0x33c0e2061028013c09a02d014808003a011), (19,0xf906f035019a09f04e826411c084)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a70012c209c004b01c904524002e1766000b85678002e0c96000b80008002e06c2000b80c98002e0cfa000b83fa8002e0cbe000b83848002e0fee000b83578002e05d2000b85a28002e10b6000b84888002e1232000b81258002e0f36000b82be8002e06a6000b846f8002e0906000b825b8002e173a000b84568002e0702000b81c18002e034a000b84c08002e0ffa000b84608002e0a3a000b8107812ba00130acf0004c2ecc001303d50004c0fa4001300050004c1454001303ad0004c197c0013064b0004c1abc001302e90004c0ab4001300010004c0f4400130ad10004c0f34001303cb0004c2d14001308eb0004c08dc001301910004c250c001307010004c10f4001309150004c0ccc001303370004c0024001702e50005c002c004b00230012c099c004b09c90012c2394004b07f70012c1b5c004b04730012c1e54004b089f0012c090c0909002381728008e0002002380c88008e046e002385ed8008e17ba002384008008e0ffa0023845f8008e04660023846f8008e0406002383f98008e04ea002384cd8008e0a3604988005c2ecc00170acf0005c192c001703d50005c0f4400170ad10005c0f34001703cb0005c089400170807059240026159e000985d98002607aa000981f480026000a000981e88002615a20009828a800260c9600098174800260d5e00098156800260002000984a1800260ac60009809580026046e000985a28002611d60009832f800260e020009848a80026075a000980c880026087a0009819980026065a000982d880026079a000981e5800260d3a000982b58002600320009809180026063e000981598002616da00098334800260a9e000985138002602620009809b8002602760009809f80026055e0009818280026061a0009817f800260912000984428002600d600098565800260012000b81b18002e04ce000b83058002e0562000b80058008e0046002583d0800960fee0025841d800960aca0025823980096057a002581518022a00470acf0011c2ecc0047066b0011c19840047065f0011c0b9c004703d50011c0f4400470ad10011c0f34004703cb0011c1a74004703cf0011c0f4c0047069f0011c239c004708510011c24a40047054b0011c1b8c004708b30011c0304004703bb0011c02a401ad000b811b8002e055a000b81248002e044a000b82838002e0ca2000b82418002e093e000b80ee8147200130bb30004c0f54001303d10004c2b3c001303e90004c0014001305150004c16c400130ad10004c0f34001303cb0004c1a74001308eb0004c15ac001300190004c192c001302e90004c1abc001302ad0004c0004001309430004c158c001302b30004c197c001302370004c2db4001301230004c153c001301370004c221400130acb0004c12240013006b0004c04ac00130a270004c0c3c001302ff0004c0c34001303050004c056c0013013b0004c04c400130b450004c1c04001309150004c0eb4001301910004c10f4001303330004c19a40013066b0004c1984001303cf0004c0f4c001300070004c0024001707a10005c1fdc001709370005c20ec001705650005c11cc00170bcb0005c0af4001702a30005c022c0017084b0005c01ec00170ae1053a40026176600098567800260b62000981ea8002607a20009856880026079a000981e5800260d3a0009800c80026063e00098335800260caa000981e78002607a60009834f8002611ce00098023800260a96000983718002615660009855b8002601ea00098087817e2000f0bb30003c0f54000f03d10003c2b2c000f0acf0003c192c000f02e90003c1abc000f02ad0003c0004000f09430003c08dc000f0b450003c23ac000f065f0003c1c04000f09150003c0eb4000f01910003c10f4000f03350003c0ccc000f0ad10003c0f34000f03cb0003c0894000f08070003c2c94000f05330003c2464000f024b0003c0d2c000f056d0003c079c000f01e90003c0a14096d00058156800160002000585d98001607aa000581e88001615a2000581e68001607960005856780016079e000581e9800160846000585668001607fa000581ef80016000a0007814f8001e110e000785428001e0b0e000780048001e05ca000780038002e0b5e000b83dd8002e1532000b85958002e0c120b9e8003c2b34000f0acf0003c0f3c000f0bb30003c0ff4000f00050003c0024000f02e50003c0f54000f03d10003c2a14000f0ad10003c0f34000f03cb0003c26a4000f03df0003c001c00170bdb0005c2f74001706a50005c20040017070703ee400261766000981ea8002607a20009854280026053e000980008002607be000981ad8002607c6000981ee80026055a000980048002e056e000b80058008e0d4e0023854c8008e03660023801180096000e002585a58009604d6069a8011c00040047035b0011c1e84004707f70011c0d140047018b0011c2a340047039f0011c077c11e9000b80048002e056e000b80008002e07be000b81ad8002e07c6000b81ee8002e055a000b85d98002e07aa000b81e88002e15a2000b81e68002e0796000b834f8002e0f76000b85db8002e0326000b84f28002e099e000b82b18002e03be000b80ed82352001302ad0004c0004001302b30004c2ecc001303d50004c0f4400130ad10004c0f34001303cb0004c15ac001307e30004c2a4c00130bb7034f4001e1766000781ea8001e07a2000785688001e079a000781e58001e053e000784218001e1352000785618001e1006000781f18001e150a000781b38001e159e000781e78001e07a6000782118001e110e000781568001e0002000785a28001e06de0007819f8001e1706000783dd8001e1532000780d98001e167a000782648001e0b6e000781ba8001e157a0007853c81faa000b0acd0002c0f8c000b03e10002c0f7c000b0acf0002c0f3c000b0bb30002c0ff4000b03d50002c0f44000b0add0002c1744000b00050003c0b94000f00070004c002400170bdb0005c2f74001706a50005c2ccc001707070005c20040fb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9828a800260d5e00098325800260cbe00098330800260cd6000982d8800260012001b856e8006e1746001b834a8006e0036002f8024800be0326002f81b0800be0d3e002f83fb800be105e002f833e800be057a002f83fa800be004a002f82b2800be0062002f8005800be005e003785f1800de17b6003785ee800de080200378561800de156e00378172800de0b32003780fd800de0ffa0037813b800de0b0e003781fb800de1006003782b1800de174a0037837a800de08560037835a800de07120037809c800de13ce03ee8018c0d84006301930018c243c0063024d0018c0d4c006303570018c120c006305a90018c182c006308d30018c0694006301cf0018c0e3c0a39002f85d9800be07aa002f81e8800be15a2002f8000800be159e002f828a800be0cbe002f8325800be0fee002f8012800be0aca002f8417800be057a002f856e800be0cd2002f8335800be0cc2002f8357800be05d2002f81e6800be0796002f81e7800be07a6002f8211800be0016002f8459800be0802002f8561800be156e002f82cc800be1006002f8215800be0052002f80fd800be03e2002f85e5800be157a002f8565800be005a002f84b0800be0ad6002f804482a0a005b07f90016c0d84005b03430016c0764005b065d05cc400a6159e002985d9800a60cd600298330800a607aa002981e8800a615a2002982b1800a6174a00298486800a6027207968012c0d84004b01930012c19f4004b07090012c1b5c004b) (ReplayFast.packedGroup 1 0x261766000981ea8002607a20009856880026079a000981e5800260d3a000985678002607d20009800280026055a0009800080026079e000981e9800260846))))
def a18 : List (Nat × Nat) := [(2,0xc906001c409c021), (3,0x38a0f8070833c1920c004e0244074021), (4,0x19e0c004e01c4090021), (5,0x1c507c038419e0c9060028013e099), (17,0x7c03901c00d406783301940c9062830014009c0488238102071), (18,0xde067832416e0a9050027c132084), (20,0x1d58e065540e2830016c0ae04802000f2071037014007c00e), (22,0x3901bc0d4067832418a0af05682a4132084), (24,0x3e41920b6054828013e099)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81d0015c007c005704e10015c04e40057007f0015c1f4c005703e30015c0d9c005702a90015c2b3c005703cf0015c2ed40057054f0015c08fc005703f10015c205c005705270015c0964005702410015c0a9c0057047f0015c0b34166d00098567800261766000981ea8002607d200098002800260002000981598002607a20009856880026079a000981e580026079e000981e98002608460009834e800260012002b8569800ae07ba002b81ef800ae07c6002b83f8800ae150a002b846c800ae06b6002b856e800ae10d2002b83ed800ae0ba2002b8437800ae0322002b82b1800ae0ad6002b8041800ae0e52002b8095800ae005e002b8172800ae006e002b85ed800ae17ba002b8200800ae1586002b855b800ae0d4a002b8401800ae0082002b8551800ae05ea002b853e800ae0086002b81aa800ae05ba002b81c9800ae0a5e002b831a800ae0e7a002b82f9800ae0292002b80ab800ae0056055c8021c09e400870bb30021c2b3c008703cf0021c13540087052b0021c0b64008703f10021c0064008707cd0021c04dc091100418095801060106004185d980106159e004181e780106003e0041856a8010609c2004181f880106027207cc801bc0b94006f0bb3001bc0f54006f03d1001bc2a14006f0add001bc1744006f03df001bc0f74006f02ad001bc2b44006f03cd001bc0f2c006f023f001bc00dc0083003d0020c2394008306a70020c20240083047d0020c130c008302410020c2314008307fb0020c0e14008303830020c301c0083039f0020c078408ed003d84a9800f60496003d8220800f606fe0652801bc08fc006f02e5001bc0ab4006f0bb3001bc0f54006f03d1001bc2b44006f03cd001bc0f2c006f036f001bc2cd4006f0245001bc254c006f0653001bc2394006f0253001bc0984180d002f8002800be1766002f81ea800be07a2002f8568800be0002002f8569800be150a002f856e800be10d2002f82b1800be0256002f8394800be079a002f83ed800be0ad6002f8041800be0322002f8159800be10de002f82e8800be0796002f834e800be11b2002f83f8800be07c2002f81ef800be07ba002f843f800be055a002f8567800be079e002f81e9800be0846002f801d800be07e2002f811d800be005e0037801b800f61166003d8200800f61586003d855b800f6138a003d8401800f60bc2003d834f800f61546003d801e801060526004181a2801061482004182978010602ae004180b3801060082004383018010e0c6a004382f98010e0056045a8020c2b3c008303cf0020c0f4c008304230020c100400830abf0020c04840083032b0020c118411ed003d81f1800f607be003d8385800f60ea6003d8381800f60ffe003d80cc800f6163e06fa801bc00bc006f0bb3001bc0f54006f03d1001bc2b4c006f0a85001bc2b74006f0acf001bc0f3c006f0005001bc2b44006f03cd001bc0f2c006f069d001bc0f84006f0001001bc21a4006f0563001bc1f6c006f056b001bc00ec006f03f1001bc08ec006f012b001bc1ca4006f0083001bc0644006f02b3001bc21bc006f05d1001bc0f7c006f035b001bc0f8c006f02ad001bc00dc007b0901001ec2024007b001b001ec067c007b0345001ec066c007b01ff001ec14bc007b0723001ec12c4007b0357001ec00f4008300410021c095c008705c90021c180c0fe5004185a280106096e004181d98010608fa0041812082062007b0ad3001ec1a9c007b044f001ec0f7c007b0001001ec2d14007b0957001ec00e4007b04dd001ec1b54007b039b001ec09940945003981ad800e6049e0039840c800e6118a00398138800e6035e00398243800e603a201e2801bc08ec006f069d001bc0ab4006f069f001bc2394006f0039001bc007c006f0953001bc092c006f0525001bc1384006f024f001bc0a8c006f007f001bc11fc006f02cd0275400be1766002f8567800be079e002f8002800be07aa002f81e8800be15a2002f81e6800be0796002f834e800be15a6002f81f0800be0002002f8542800be15ba002f8434800be0ac6002f83ed800be0ad6002f801d800be07e2002f80c8800be11b2002f8156800be005e003780fe800de006e003d81a2800f60682003d80cd812c2006f0bb3001bc0f54006f03d1001bc2b44006f03cd001bc0f2c006f0001001bc2b4c006f0869001bc158c006f09c5001bc1a7c006f0acf001bc0f3c006f069d001bc0f84006f07db001bc15ac006f003b001bc0fc4006f023b001bc0644006f03e3001bc0f7c006f070b001bc1d4c006f0703001bc2204006f0199001bc00dc007b06fb001ec0724137d003b8041800ee0246003b800c800ee0a9e003b809b82212006f03df001bc2ecc006f03d5001bc0f44006f0ad1001bc0f34006f03cb001bc0004006f0869001bc158c006f09c5001bc1a7c006f03e3001bc1c2c006f0753001bc1a9c006f0ac3001bc200c006f05d1001bc2adc006f0acf001bc0f3c006f03d3001bc108c006f0401001bc1f6c006f056b001bc2d14006f0905001bc0a6c006f0037001dc00ec007b0abf001ec0e54007b0279001ec14ac007b04d5001ec10f4007b0465001ec0ccc1185003b8095800ee07c2003b82f0800ee0106003b8090800ee169a003b8195800ee0a16003b836981092006f06a7001bc0004006f03df001bc0d6c006f044f001bc0f8c006f0b45001bc12f4006f0283001bc0a24006f0369001bc1d04006f06fb001bc1a5c006f033500f5400be06de002f81b6800be1766002f81ea800be07a2002f8569800be150a002f856e800be07be002f8002800be055a002f8568800be079a002f81e5800be047e002f8122800be12a6002f8472800be0036002f81008240a00370bb3000dc0f54003703d1000dc2b44003703cd000dc0004003707db000dc15ac00370869000dc158c00370083000dc0f8c003703e1000dc0f7c00370acf000dc0f3c0037070b000dc2cb400370905000dc09840037029b000dc2c7c003706fb000dc0664003703f1000dc048c0037054f000dc04dc1109) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3df0015c0f74005700090015c2b3c00570bb30015c0f54005703e90015c0014005702ad0015c0004005702b30015c0f4400570ad10015c0f34005703cb0015c0f3c005703d30015c108c0057029f0015c21a4005707db0015c17440057086f0015c2c74005701910015c2054005707d30015c2074005705630015c15ac005707c50015c23bc0057001f0015c020c0057012b0015c1934005704e10015c04e4005700810015c00ac006f002f001bc2f6c006f0bdd001bc1004006f0ac3001bc2adc006f05f3001bc1f34006f06c1001bc0fc4006f02d7001bc28fc006f088b0402400be05ca002f85d9800be07aa002f81e8800be15a2002f8000800be10d2002f82b1800be0fb6002f8159800be10de002f8095800be079a002f82b5800be0106002f840a800be11de002f81e5800be053e002f840e800be003e002f8270800be0126002f809c800be07c2002f8326800be07ba002f8154800be1196002f818a800be0fa6002f83e2800be0ba2002f81f1800be159e002f81f4800be079e002f81e9800be0846002f82d0800be0fde002f811f800be1036002f8598800be07e2002f8454800be01b6002f8091800be0f9a002f82c5800be09ce002f855a800be07ce002f8372800be11da002f820d8140a00570bb30015c0f54005703d10015c2b44005700010015c21a4005705630015c1f6c005702b30015c21bc0057012b0015c0f340057056b0015c020c005708150015c23bc005703cb0015c0a7c0057) (ReplayFast.packedGroup 0 0x15c1fc4005703e30015c0f840057))))
def a19 : List (Nat × Nat) := [(4,0xc004e01c4090021), (13,0x7101c20d0060028013e09104202000e204f), (21,0x3880c004881c4090021), (23,0x3880e1060028013a09104081c409e048), (28,0x1fe0e106e834019a0c906202f816e0b205882a413e088), (29,0x4001c409e04d01d80bc05a01d), (30,0x4001c20c905b8280132091), (32,0x1c00c005f02e0138079038818009e03e01780b405401f), (33,0x2000ff07e83d01800bb03c81c40dc04f01800b405401d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f856e8017e0cbe005f81748017e0002005f85688017e168a005f84d58017e00de005f82b28017e00ba005f84898017e03f6005f85d28007200bb0235002ec1c2400bb071d002ec273c00bb08c5002ec085c00bb0215002ec1e7400bb01b5002ec1d2400bb06fb002ec11cc00bb034f002ec0cc4095d001d84d580076159e001d85d98007615a6001d843880076057a001d8334800760cd6001d81748007607aa001d81e88007615a2001d81e6800760796001d81e78007607a6001d852a8007603f6001d852b800760ac6001d8565800760256001d800e80176127a005d8096801760272005d8278801760dc2005d82f18017612fa005d834c8017600be005d802e801c607920071844c8169200df09ab0037c2ecc00df0acf0037c197c00df0ad30037c1c2400df064b0037c1fdc00df0b450037c1b5c00df07cf0037c06d400df09130037c23140e39006785d98019e07aa006781e88019e00c20067856e8019e159e006780158019e0b62006781f48019e000a006783348019e0cd60067832a8019e0cc20067832f8019e0c96006783578019e05d2006780048019e055a006780008019e15a2006781e68019e0796006781e78019e07a6006782118019e0d3e006783dd8019e0e42006785c08019e03260067819c8019e06c2006782668019e1232006785c18019e08f2006784878019e0546006784948019e1166006782008019e1586006782b38019e06e2006781638019e156e006784018019e07fe006782158019e00c6006782b58019e0112006785a38019e0cce006780328019e014e006780528019e087e0067803881e8a00cb013f0032c035c00cb053f0032c02e400cb014703714018e06c20063819c8018e15ce0ba08030c2ecc00c30acf0030c00ac00c305b10030c198400c3065f0030c192c00c306af0030c2b4c00c302e90030c002400c302a90030c0f5400c303e90030c001400c302ad0030c000400c303d10030c2b4400c303cd0030c0f2c00c308eb0030c08dc00c301910030c250c00c308a30030c1c0400c3056b0030c158c00c302b90030c241400c301230030c04ac00c3029b0030c065c00c308550030c013c00c302e50030c276c00c3005b0030c191400c303eb0030c01a400c3003f0030c122400c307cb0030c020400c302bd02704016e0002005b85f18016e17ca005b85d782fa2007f001f001fc02ec007f0069001fc1224007f0081001fc1514007f003f02704013e0246004f85d98013e159e004f83348013e0cd6004f83308013e0cbe004f83258013e0d5e004f85698013e05d2004f81548013e0002004f81ea8013e07a2004f85688013e079a004f81e58013e079e004f81e98013e0a9e004f809b8013e0276004f84428013e0912004f85658013e056a004f817c8013e00d2004f80358013e0d32004f81f58013e0792004f85708013e1132004f837f8013e05a6004f81788013e0fe6004f80278016e0aca005b802f8016e00a6005b834f8016e0f96005b852b8016e057a005b81ed8016e029a066e8029c04ac00a7001f0029c026c0be9004f81b38013e0392004f81a48013e14e2004f83fa8013e036e07148015c002400570acf0015c2ecc005703d50015c0fa4005700050015c0ab4005700010015c0f4400570ad10015c0f34005703cb0015c0f7c005703e30015c14540057035b0015c0d9c0057002b0027c2b74009f08c90027c00dc009f07bb0027c1a9c009f01b30027c013c00a702e50029c014c00b70059002dc015400b706a9002dc2ce400b704d3002dc158400b7026d03fa4016600a20bda8029c148c00a7005305ee4013e0012004f81f18013e0056004f85d98013e07aa004f81e88013e0002004f81568013e159e004f81f48013e006e004f83dd8013e0366004f83538013e15ba004f85688013e079a004f81e58013e0d42004f80068013e000a004f806f8013e134a004f84218013e1192004f81b38013e0a2a004f81ef8013e009e005980298016600aa0059854b801660d360059855e8016614ee005981a380166152a005983fa801660b7a005984e681c1200ab06a7002ac0f7c00ab035b002ac113c00ab03e3002ac09ac00ab07ff002ac1d0400ab06d7002ac0e7c00ab01af002ac1fd400ab0909002ac0a0400ab01eb002ac1aac00ab01d702634014e07c6005381b38014e0002005381ef8014e06b6005384678014e16960053813581a6a009f00090027c0f8c009f002b0027c2ecc009f03d50027c0f44009f00010027c0ab4009f0acf0027c0fa4009f00370027c1eec009f01b30027c2b44009f03cd0027c0f2c009f06a10027c210c009f08c90027c2b0c009f08030027c0f3c009f03d30027c108c009f0add0027c221c009f09a50027c0f7c009f035b0027c1f94009f044f0027c0014009f0b450027c2adc009f004b0027c013c00a700510029c12ec00a70abd0029c16dc00a70a8b0029c2cf400a705630029c2c5400a707d90029c1ab40fe9005181f1801460366005183538014607be005181ee80146168a005183ff801460dbe005181cf80146035e005180f0801460fea005184838014605020051825e811da009f01b30027c037c009f03670027c2ecc009f0acf0027c0f3c009f033f0027c2a84009f058f0027c1324009f0a7f0027c0fc4009f03750027c10ac009f07710027c0abc06b1004b81f18012e0366004b85618012e1006004b85d98012e07aa004b81e88012e15a2004b856e8012e134a004b81b38012e0a2a004b82278012e07c2004b81ef8012e07ba004b80008012e0566004b81e68012e159e004b81e78012e07a6004b82b58012e0fc6004b82cd8012e0fc2004b800e8012e008a004b80238012e152e004b855e8012e05a2004b853d828ba008f06a70023c0f8c008f03df0023c1ffc008f07530023c1b7c008f039f0023c131c008f01af0023c1aac008f028103fa40116067e004582648011606ea064e801bc0f7c006f035b001bc0f74006f0193001bc0ce4006f09e5001bc133c006f0a91001bc2e0c006f01db001bc1b0c0df5) (ReplayFast.packedGroup 3 0xb3d003ac04e41289007183fb801c60dae00718306801c6036a07f48014c2b0c005308030014c2b3c005303cf0014c0f4c005304230014c100400530bb30014c0f54005303d10014c2b44005303cd0014c0f2c005308b30014c2b4c005308710014c0af40053065f0014c1c24005300010014c01c4005307050014c1bec005300730014c159400530029003ac07ec00eb01f1003ac1cfc00eb0bcb003ac2af400eb0acb003ac0a8c00eb02fd03c3401ce0362007380e48141200e30acf0038c2ecc00e30ad30038c21c400e302bd0038c197c00e307090038c192c00e307f70038c000400e30b9b0038c236c0051005f85698017e1766005f85678017e0c96005f83fb8017e10e2005f81ea8017e07a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f7003ac2ea400eb0ba7003ac001400eb05b1003ac000400eb0343003ac2b7400eb06a1003ac003400eb005f003ac100400eb0587003ac19a400eb0661003ac22cc00eb0599003ac19ac00eb0ac3003ac200c00eb042b003ac00a400eb03e5003ac01c400eb0871003ac0af400eb06af003ac0ba400eb01fb003ac2ebc00eb0ba5003ac243400eb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3e9003ac002400eb002b003ac2b4c00eb064b003ac019c00eb065f003ac1c2400eb03cf003ac0f4c00eb0423003ac018400eb03d1003ac2b4400eb03cd003ac0f2c00eb) (ReplayFast.packedGroup 0 0xeb02ad003ac2b3c00eb0bb3003ac0f5400eb))))))
def a20 : List (Nat × Nat) := [(14,0x7141fe0e1060028013e09d04001c409e04d01b80c0022008), (20,0xe283801920c0056828013e09d04802000f207103701800a000e), (21,0x1c406001c4090021), (27,0x3880c9054828013a099), (31,0x1b80d804f02680c005e02d010807c01800b), (34,0xd505e02dc1640ad054828013a09a), (35,0x7101fe0d406702f015c0a004f8268120084), (37,0x1c0c3880e0060028013e09d04802000f2071030013c058019), (39,0x1c5064830014009d047022811008704001c409e04d01800bc05a00c), (40,0x1c407f83e01c00d4060028013e09d), (41,0x100071036014009e03701800bc04c01f), (42,0x7101fe0f906a03381780a9050027c134090), (44,0x3880f807003501800a004f8274102071), (45,0xaaa0e4070035019e0c50600274102071), (46,0xfd070837819e0c906282a41480a004f8274130084), (47,0x7141c20c9060029014009f04e8260120080038813c09a008), (48,0xc004881c4090021), (49,0x1a80c906282b41520a004f0274132084), (50,0x35785c41c007903701900c005e02c015c0a004f026811802c00e), (51,0x18009e04001c4090021), (55,0xe283841920c005b828013e09d), (56,0xf906a033c1920b7050027c13a08e), (57,0xcf06482fc16e0a904f8238110087), (58,0x3fc1800ad04001c4090021)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd000ec1bec003b04b7000ec0724003b01a9000ec23cc003b0257000ec11bc003b0357000ec0e2c003b05c9025a4005e055a001780008005e1766001781ea8005e07a2001785688005e079a001781e58005e0d3a0017834f8005e00920017856e8005e0e02001784738005e10d2001782b18005e138a0017811c8005e120a0017814d8005e11ca001780048005e100e0017828a8005e0fb6001782b58005e0106001781598005e10de001780c68005e000a001785678005e079e001781f88005e087a001780708005e02460017819b8005e0912001781188005e026e0017816d8138a001b06a50006c0024001b08070006c08e4001b03df0006c0634001b074d0006c25d4001b090b0006c1bec001b02870006c06a40fd90009812380026067a09b28002c0ab4000b00010002c2ecc000b03d50002c0f44000b0ad10002c0f34000b03cb0002c2d14000b0acf0002c0f3c000b03d30002c108c000b03e90002c0014001300090006c00ac001b02e90006c2b4c001b06af0006c192c001b065f0006c1984001b06550006c19ac001b05b10006c0fcc001b00610006c2b74001b00170006c0b94001b09db0006c016c001b05990006c0074001b08710006c0af4001b00290006c017c001b056b0006c0224001b006f0006c00c4001b06a10006c2e9c001b00670006c003400e304010038c2b0c00e30b390038c1d7400e30bcb0038c19b400e308030038c0dac00e30bf90038c01f41219006f85d9801be07aa006f81e8801be00c2006f856e801be15a2006f81e6801be00be006f82b5801be0112006f800e801be0012006f8015801be15a6006f8567801be0c96006f8156801be07d2006f800b801be05ca006f84ed801be0cbe006f85ed801be17ba006f84ca8019a00bf02ad002fc2b3c00bf0bb3002fc0f5400bf03e9002fc002400bf002b002fc2b4c00bf064b002fc197c00bf0017002fc007400bf0029002fc1c2400bf07f7002fc21c400bf02e5002fc276c00bf0061002fc16c400bf06af002fc001400bf03d1002fc2b4400bf03cd002fc0f2c00bf0ba9002fc2e9c00bf005f0037c01bc00e30bed0038c2e9400cd006f8000801be04ce006f81b1801be05ca006f85d9801be07aa006f81e8801be15ba006f859c801be0d52006f841a801be0d7e006f8262801be1172006f858a81fd200cf0acf0033c2ecc00cf03d50033c0fa400cf00010033c0ab400cf00050033c002400cf002b0033c16c400cf00610033c005c00cf0ad30033c192c00cf02e50033c276c00cf001d0033c197c00cf00290033c0f4400cf0ad10033c0f3400cf03cb0033c2e9c00cf005f0033c099c00cf06a10033c159400cf03150033c19ac00cf03cf0033c0f4c00cf04230033c100400cf0ac30033c200c00cf042b0033c159c00cf08710033c0af400cf0add0033c198400cf02e90033c1abc00cf005b0033c166400cf06550033c295c00cf0baf0033c2fb400cf08cd0033c2b2c00cf0b3d0033c158c00cf03ff0033c0bf400cf0a150033c21240dc5005f85678017e1766005f83358017e079e005f81e98017e0846005f82008017e1586005f84018017e0856005f81ea8017e07a2005f85688017e0aca005f85698017e10e2005f815e8017e15ba005f83308017e05d2005f83578017e0c96005f802d8017e0b32005f81728017e17b6005f85ee8017e156e005f852b8017e1306005f85658017e0ac6005f85d28017e121a005f817e8017e0272005f85188017e13ce07a28014c1c24005302e50014c276c005307cf0014c01c417b5001d8004800760056001d8569800761766001d8567800760c96001d81568007607aa001d81f480076002e001d81728007613b6001d803080076075a001d832f8007605d2001d80008007607a2001d83dd800760672001d8031800761706001d84878007617ba001d81b58293a002f0bb3000bc0f54002f03d1000bc0184002f0add000bc2b3c002f03e9000bc00ac002f03ad000bc16c4002f066b000bc1984002f065f000bc192c002f06af000bc2b4c002f02e9000bc0024002f0005000bc0ab4002f0ad1000bc0f34002f03cb000bc0f3c002f03d3000bc108c002f0067000bc21c4002f02bd000bc00a4002f056b000bc0224002f0123000bc005c003b001d002fc017c00df05650037c01bc00eb06a1003ac2e9c00eb000d003ac22cc00eb0401003ac2b0c00eb0599003ac200c00eb066d003ac10ac00eb012d021a401be1766006f81ea801be07a2006f856e801be15a2006f81e6801be0ad6006f8044801be0fee006f8000801be168a006f8567801be0326006f819c801be06c2006f84fe801be08f2006f847d801be0426006f8106801be042a006f837d801be0442006f8406801be0ac6006f8252801be10c60a18802fc2ecc00bf0acf002fc197c00bf0ad3002fc1c2400bf064b002fc1fdc00bf0871002fc000400bf03d5002fc0f4400bf0ad1002fc07d400bf08db002fc158c00bf0705002fc013c0df5001d85d98007607aa001d81e88007600c2001d856e8007615a2001d81e6800760052001d82b5800760112001d80158007615a6001d8567800760c96001d8033800760fee001d81f480076075a001d82d8800760cbe001d800480076000a001d8156800760796001d85a2800761356001d850f8007600de001d8350800760aca001d80068007600be001d800e801d606a2007581a9801d612260075812d817520053002b0014c2b3c00530bb30014c0024005302ad0014c2b4c005300670014c21c4005302bd0014c197c005307090014c192c005307f70014c0f54005303d10014c018400530add0014c16c4005303e90014c0014005306690014c19ac005306610014c1abc005300010014c2b44005303cd0014c0f2c005303cf0014c0f4c005304230014c0d0c00530ba90014c1a8400530ba70014c00340053005f0014c22cc005304010014c2b0c005305990014c161c005308030014c10ac00530029003ac0f9400eb0075003bc2f2c00ef0abd003bc1a6c00ef0a47003bc20d40ac5) (ReplayFast.packedGroup 3 0x1981a2800660676001981ce8006603be001980d6800660866001983fa8006605aa001980148006607e20019800c800ae01c2002b8091800ae0912002b809b80e8a00530b430014c086c005306e90236400760106001d856780076079e001d81e98007601ba001d800f800760256001d8270800760272001d835d800760eb6001d82718007607ca001d855a81b72002f0001000bc0ab4002f0bb3000bc0f54002f03d1000bc2b44002f03cd000bc0f2c002f08e5000bc1a74002f069f000bc0124002f0add000bc239c002f0869000bc158c002f09c5000bc0024002f05d1000bc0f8c002f03df000bc0634002f0b45000bc08e4002f0807000bc1c04002f0017000ec1d34003b090b000ec25cc003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17834e8005e0d3e001780248005e15ba001780008005e11ca001781b08005e11ce001780028005e0582001781568005e0566001785a28005e159e001781e78005e07ba001781ef8005e0d7a001784348005e0fb6001782e88005e10de001782b18005e0ad6001780418005e138a001780048005e003a001781fe8005e0472001784038005e002e) (ReplayFast.packedGroup 0 0x1785d98005e07aa001781e88005e15a2001781e68005e0796))))
def a21 : List (Nat × Nat) := [(2,0x6001c4090021), (4,0x1c20d50548280132091), (6,0x3880ff070833c19a0a90500264122084), (11,0x71018009e04e02000e2021), (14,0x3e0180080038813c09203e01780b405401f), (20,0xf807803a41bc0db068033c19a0c804c824410a04e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa410033c04e40d75001f85618007e1006001f82e88007e156e001f85678007e079e001f81e98007e0846001f82008007e1766001f81ea8007e07a2001f85688007e079a001f80008007e0fb6001f82b58007e10d2001f82b18007e0106001f80028007e055a001f847e8007e0342001f80308007e059a001f81318007e003e0abc8030c0d0400c306a70030c0f8c00c303e10030c0f7c00c303dd0030c0aac00c300010030c2d1400c304710030c11d400c301e50030c078400c30a790030c0e5c00c30a8f0030c1ff414b5004985d98012607aa004981e88012615a2004980008012610d2004982b1801260e52004981e6801260fb6004982b5801260106004981598012610de004982e88012607c20049800280126055a0049856780126079e004981e98012612b2004981fe8012601ba0049801d801260256004981f880126047a004980cd80126120a0049814e8012609c20049809c801260d76004983ad8012609c6004981f280126156a06dc8015c2ecc005703d50015c0f4400570ad10015c0004005708690015c158c005707290015c0f34005707db0015c15ac005700830015c0acc0057086f0015c1744005702f50015c2364005703e30015c0f7c005703dd0015c0014005702ad0015c0f2c00570acf0015c0f3c005703d30015c108c0057070b0015c1d4c005702cd0015c006c00570ab30015c100400570ac30015c2adc005708030015c29f4005704310015c007c00570abd0015c1fac005703fd0015c1aec005701370015c04e40057060704274007e07ba001f82e78007e02f60548800dc2ecc003703d5000dc0f4400370ad1000dc0f3400370001000dc1f6c0037056b000dc21a400370563000dc0f8400370acf000dc0f3c00370959000dc0ff40037003b000dc006c003f023d01f84005e1766001781ea8005e07a2001785688005e079a001781e58005e0d3a001780028005e0582001781568005e0002001785678005e079e001781e98005e08460017834f8005e11ce001784728005e0092001781b08005e15ba001780c68005e002e001f81748007e159a001f85698007e0d5e001f83258007e0cbe001f83308007e0cd6001f833a8007e11d6001f838d8007e10be001f846e8007e0e9a001f83878007e0ad6001f815c8007e0ac6001f81158007e1416001f800f800ae00560061802f801861166006182008018615860061856b8018610060061815e801860f220061809c8164200bf0807029c400ae1766002b81ea800ae07a2002b8568800ae055a002b8000800ae11ba002b82b1800ae003e002b837d800ae079a002b82b5800ae0e02002b8002800ae0582002b81e5800ae159e002b81e7800ae07a6002b800c800ae0aca002b804d800ae003a002b817c800ae00d2002b8035800ae0d32002b81f5800ae0792002b8570800ae1132002b83bd80f9200330001000cc23740033018d000cc0d8400330b45000cc0724003301a9000cc23cc0033046f000cc0d4c0033020b000cc11b40865) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x563000fc15ac003f0083000fc1ca4003f002b000fc0a4c003f0049000fc22cc003f0401000fc2b0c003f0ab7000fc200c003f0a7d000fc10c4003f001f0033c0ff400cf) (ReplayFast.packedGroup 0 0xfc21a4003f07db000fc1744003f))))
def a22 : List (Nat × Nat) := [(11,0x18009e04e02000e2021), (12,0xf8072033c1900c005b82b0140099048823810e030), (13,0x3880e1060028013e09104202000e201d), (15,0x6ed3581abcd0e6342fc17403880c0054827c12208003881800920370108074032014), (47,0x3e41c20dc06a034019e0a0), (48,0x1c407c03801bc0d5067830014009f0470214100030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1580 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1580 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1580 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1580 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1580 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1580 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1580 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1580 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1580 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1580 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1580 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1580 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1580 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1580 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1580 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1580 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1580 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1580 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1580 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1580 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1580 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1580 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1580 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1580 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1580 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1580 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1580 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1580 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1580 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1580 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1580 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1580 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1580 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1580 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1580 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1580 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1580 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1580 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1580 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1580 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1580 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1580 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1580 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1580 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1580 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1580 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1580 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1580 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1580 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1580 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1580 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1580 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1580 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1580 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1580 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1580 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1580 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1580 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1580 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1580 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1580 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1580 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1580 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1580 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1580 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1580 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1580 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1580 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1580 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1580 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1580 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1580 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1580 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1580 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1580 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1580 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1580 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1580 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1580 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1580 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1580 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1580 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1580 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1580 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1580 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1580 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1580 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1580 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1580 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1580 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1580 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1580 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1580 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1580 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1580 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1580 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1580 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1580 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1580 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1580 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1580 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1580 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1580 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1580 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1580 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1580 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1580 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1580 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1580 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1580 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1580 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1580 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1580 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1580 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1580 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1580 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1580 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1580 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1580 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1580 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1580 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1580 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1580 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1580 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1580 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1580 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1580 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1580 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1580 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1580 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1580 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1580 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1580 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1580 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1580 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 20, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1580 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8660) : outRef i%2≠0 → outRef i/2<1580 ∧ newAt (outRef i/2)=i := by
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
      · by_cases he119_127 : i<8128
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
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
        · by_cases he127_131 : i<8384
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
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8660 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8660 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8660 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8660 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8660 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8660 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8660 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8660 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8660 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8660 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8660 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8660 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8660 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8660 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8660 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8660 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8660 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8660 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8660 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8660 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8660 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8660 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8660 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8660 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 44, newAt (1536+i.val)<8660 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1580) : newAt i<8660 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
