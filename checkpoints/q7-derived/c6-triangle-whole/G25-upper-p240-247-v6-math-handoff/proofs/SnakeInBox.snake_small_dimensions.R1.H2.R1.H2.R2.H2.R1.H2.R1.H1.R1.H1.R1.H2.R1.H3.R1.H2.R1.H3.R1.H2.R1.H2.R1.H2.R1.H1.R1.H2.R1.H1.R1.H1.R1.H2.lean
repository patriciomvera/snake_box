import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1f04e815bc497525e4d4d25c970b378c7d25c5170a5bf16ed359c66329d066e168c5b82c217125bacbea08b16f95ba814d131050b1cd849814f8759129c8731c757015be16e91a196e81fa021d08707e508656e7075c67e1a0c6811a0013f0a2c2860a0c1fa07cc1d1076c1d50748126 else (if page < 2 then 0x3dacfe43f957495d217465d0d7365cc57115c016f638fd7455d097105bd4dec37dcf2837e4f295d117415bd0d7235f4d7e3e997405cf973c5cb97215c6170e5c156fe5bcccd63eacfaa2fd80013af8c023eb0b3c2d1ce892d04fa25ce170d5c116fd5bc89f73c6c8c73ad08c63c907b4 else 0xf203c70f103c20ef43bb40dd03140a90174054ffc3fe0fbc3ebcfa73e58f783cfcf2f3ca8f1f3c48ef93b64e99394ce4933acc042db0b492a40a0e263c8ca1fcc7c51a5029308d41e104216b0574569952a166d4fd13ea5a50db75369531493952f492d1bd53611ba48a4f693da8fe3)) else (if page < 4 then 0x1ff87fd1ff07fb1fd87f51c3470a1c246ff1bc86ee1b606d51b446cb1aec6ba1ae06b71a986a21a8469c1a6c69611c84711190455114c44d10ac4281098425109042310544121044410103c40c10084000ffc3fd0fec3fa0fd83f40fa83e90fa03e50f903e30f883e00f7c3dc0f2c3ca else (if page < 5 then 0x5db0ffe3d48ea63a90e74397ce5e3970d0033f4ba12e6cb952e2cb852b70ada2b64ad42b4cad22b40abf2ae0a9c2a60a972a58927247491a243c90c242c90424088ff23f08f923b08e923988e523688d923608d723588d3217485a213c84e20f483a20dc836209081a2060814200c7ff else 0x5d3102100750323544ddc05cd1910c652bc27716e054d94e05b116c24e396955a593634dbd5a0530136a48ad228467119d450513f3fd8fee3ed0a8f3e8c7f11fc0f251a448ba2fc48b537348b72fb47af2cdc7931ea0a63384c6512984cf6297064a088421f07e41f6051012e5ded778))) else (if page < 9 then (if page < 7 then 0x21947134b052ba00601151d745cf117ce073e00a1225e8fa82ff576d1ed85f537f8d932968f30350cba92b7cfbf37206493da0ee01c4839d3e84f8d3e30ef03bbceaa3ec8fb100f4e77402901340bd0285ddd7725dad76a5da57665d957645d8d7625d857605d757595d597555d4d750 else (if page < 8 then 0x463521557a90c25a0938a22d8132096cd8e3cc8e0f2760ec128d01b106c026f362cd9109f816438a8e2d0bd02f30bec31a3b1cca932b0175065c63509641995add6143cad62750612b909e1038475d2d258a162a53b14ef4b79661413025d5dd475e35cd35b112523f36906fb5dbccec else 0x357c1c85dc016a11d8f6653985cd07106194f382b03e78f311de17733540f7d3b6977633c8edc3b7c23f3b90f8e2ea8ae03510dc939e0eab2eacae13c8cdca3514e793b846ad2a94aa6121cede09701392908e0209787ab37d0b5819dc1202d5c1ed46e52222b00d9003dd2be20ec6f4)) else (if page < 11 then (if page < 10 then 0x5e42f2175c7ba1cf04c529d416f18a4d8c0a902ac098c7c01d595d409d0dd12c98f8132b826e26b45b5058076a056c5b9092c1a415f43f2052050f05d0d8418b8eb63c390200fb44040f406c720306af3470ac1014066c26cc1c005d8d6108e84840ca82f9379820b294908e498c1a3 else 0x1e6561f062420203c82755828bf32ff873a52e4d6f40449293d44b0a17c831815f14f00988a762d40b18196840727f8a0a2240d3648340323c4d03b3560e19463816b058c8882300b3e299464c2feca09357160e15f8d301edc4771c50edd24c0866285ca18232d1e415e4ff309b4b24) else (if page < 12 then 0x22ec77a19c848d3904b3f391cff2321cc851ee488728b4f5c25f89c354fc2d0066d2b619b4a7727f15d253e5080499d59f3fb567e5af95275de4db11de4b3254a4fad3848020111d2461a38658322d5670ee100e47a0d835db805432309de19bc2a90ae05a40a841a643f01fd0a68790 else 0x49c119428e4777352c19e00a002900b87171dd8d63061506e325cbec0b9014922d0593269146c1204b40165047e2d211a1133ce632738959124097305fc9783518ff908348c94d58ae61e451b857d84d5020807e5d794fc278801b2a8cdb4084cdf033ccf562ccc05507895f03fa41ba)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x5b8d47a50892cb519545a4501508546956957b56c33ab91435b15548554148652103c0527c24a1ca83bf22304410fcc41f3fa873901308a32bd41964e513602d0c2bc4285435415124419fcf853db4e1611e451702701de13c409d40d06651e30b3642286aa03ecdbd277cbd9045d42e else (if page < 15 then 0x5a256c645d0f8f3c349833c9c9843ce8fb53e956333ad42915294f37037c6524ea839f26149873f096e252814c745914a1586d44057a56bb4b1c1030380ef13bc8e855999207481913a4dc96465a2d66359905e039f4ecd559156656b96b4522942d52a56765af13e355dd6e455c16bd else 0x576943a1f7517751d94233e6517a0c28b202ffc80a1aac18c123169c5a00d4e3ba13791c2d0043d61374402cf882f38d804981431588cdfb4e8451d5a04cc357783eb51f91dc27bc97b1dc9670523564f12b157342208ee4d90631590d478552550954292a1595023408c8a624540f90)) else (if page < 17 then 0x45d8f983e51139268d6c953a168f278ced53bf0f9704311755a384a0401817858f16905b29438305c3ce26095034920e6c27506a94b0d11a12dd4503e194e73f0545b124ce251ac080d1b20e6d174c1d013044ff46a8b8039ac4ed3e1c559122c5513ba806b026ce263bad17145c8850 else (if page < 18 then 0x4dd5471533d767370510d4da07de19ad4c3440402a0644de1443cb843764f4952212a521a14823b5877e388950b36246323e704f0520116059a010d2d116c8459560f479d6d14ee0ee63c04efd155562254a14c952dcbe72c3874940794bf4b682fa4adc9903c0831b51e549c4230981 else 0x44106c344310d7400d5ab01b916a4ed90ff0eb906a0ef96013d80f93478959d43b9100497920e483115944f512244a11dd3e540f90428ced1f4c6592a7c9803bb07df47bcd744088a5e2dfcb0c15d032814e49d92f28cbc2c8557f3be927c4924ed73458c8f49d0f483e74cc253ed11e))) else (if page < 22 then (if page < 20 then 0x78d1050c3434932c09e64b4516b4d9950751d0d4a03cc9da029909c26246413330ce444484fa4860ef80bbd2c23434d0939181bf3d190263d68efb5ae1173376d130265515d4598bcc50f525c50f143e2dccb70478539b3c156103900f3e25c43ba2e9c86041a46c54a892bf45b110b else (if page < 21 then 0x39a0a3a15504950ad071f219cdaf50fcdae32a86cc2628cd33718bd139a473143e0d0550e52d75a315be2c3d3d027a09c914248c500e404d2fa139f27a48925178afe0404ca2388c988262cd794f05081444078537494174370b2a34f01090e9c9dd2280b0d56b4e3732fc0ad331c732 else 0x14c857243e44a5130067102684f4140c4dd40cc2f00d289e702f09e4136c75814109c227805640b587800d1808403d09bf1db909b14ec53c158ce270b693fb43ccb2b4864cd2342ce38156855d02d818e02ec0813208bda27c8501456c502441c33b14d008b3758d590c1c3273984e62)) else (if page < 24 then (if page < 23 then 0x24d4bc81ca030321ed5681e3c1774f6c78e569c2d2414476715e107b0b304f52c8c9a832cc52f2ca494641cd07a17487a343c830812990e11c70757334111535949ae1d307ae332452e2fac55c14b0be12f8089423047471d9497c55a93951900cbe3e0c0c02f8c4b82f780e7153073f else 0x2c005b64b5514f32e509a409cafd20c88332f0829910f06b22ca14141accbc640152af55bc27742548a644a80b2145546716e8bc14ef8bdd0b3912b2f1052252f55f45711391454ce482dd8ab630590a238792d9428cb1a5214caf55f8b7b3f144ee2db839e0b18b7d2cc048812b876b) else (if page < 25 then 0xbf43131cf8742355107e1d8407724c8db0024c09833893dd41bd0014560ef74b20993143909f269c87f291d09d13693b2400055b401d4ee29602b50ad8bf84b74cb10acc52006a0792064cfc742507041aa108213a0e2c3548aa20f0ccd930142e855c8e3c301ccd443e93bb03745b7 else 0x177c148451c147cc39172c43b0fe489f25785372ef4b1b2c0497726a8976153454b150c54215185452520cca21bc3250b98405142052b0b082c3252c99c30a088f30c472644b85314294314)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x5c9c7735c9c3b23f1cc7c12147bb32744af3f0d00212d113f2ca0fc213647a55c9c4ce3f194a92c5cb1b2be47310ab57275c9d7270ab97270c0029d2c280401c9c2d30000b094514b080a68299260c2b10f50c250f2c4d40f184880a5c3be155475e10d83cd1638c210fed12512d8c24 else (if page < 2 then 0x5c9d7275c9d49f1aa57275c9d7275c9d72715017272a117275c9c5305c9d72712a107c0ff04a45c9d7275c9d7275c9d72733657270bd0d3351157275c9ceb23f0449a5c9d7275c9d7275c9d7275c9ccbd02617275c9c29326b43c55c9c2ff5c9d7275c9d7275c9d7275c9c52421885d3 else 0x5c9c04e5c9d7275c9d7275c9c5a35c9d7275c9d72715257275c9c4ab5c9d72712657275c9d7272d9c48715303c712f0fc55c9d7275c9d7275c9d7275c9d7275c9d7275c9d7270a257275c9c92a5c9d7275c9c7570a5849b5c9c3c42c6572712f57270a6c7580b244ad0a717275c9c2fe)) else (if page < 4 then 0x5c9cf4a5c9d7275c9d7275c9d7275c9d7275c9caae5c9c9765c9d7271d9572714c97275c9d7275c9d7275c9c0bb5c9d7275c9cfbf5c9c9ae5c9d7270ff57275c9d7275c9c9995c9d7275c9d7275c9d7275c9cca81e789485c9d72721b44b25c9c4285c9d7275c9d7275c9cc8e5c9d727 else (if page < 5 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9c70f16d172715697275c9d7275c9d727138972713557275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else 0x5c9cca25c9d7275c9c9615c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727028d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9cf495c9d7275c9d7275c9d7275c9d7275c9c9605c9d7275c9d727))) else (if page < 9 then (if page < 7 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d72731b57275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else (if page < 8 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7272c697275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9c94c5c9d7275c9d7275c9d727 else 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727)) else (if page < 11 then (if page < 10 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d72716357275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727) else (if page < 12 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else (if page < 15 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727)) else (if page < 17 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else (if page < 18 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727))) else (if page < 22 then (if page < 20 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else (if page < 21 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727)) else (if page < 24 then (if page < 23 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727) else (if page < 25 then 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9c8d75c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727 else 0x5c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d7275c9d727)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3c81840b2019f206102c81269e111fe03f01b807ff80fc07601ffe03f01d80dff01d80dc03f3b08fff03d80fc0773a05d00f807803b01900a803537094cdc23f3708ccdc223fc0ee03f01bcd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b7101880a4023c406202d008f101880b40532d094cb4223c40da031016eb01680ac0172908cca4223b80a404e007c202100c80470808403a011c202100e8066100e80640238404201f008e1010807c0330807c032011c202100f8076100f80740331f08ec7c2331f088fe01f00d805e3a111b603b00f806ed807c03600bec03e01b005f601f00e806fe01d00d802e32111c805c02a0098403e01900bd701b806402f5c03e01900bee01f00c805fe01900b801e680b403a00d9a02d0088036d00e804401b3405a00d005da011006802e100c804401324052019004c9014804401348064022009c8044012007,0xada0aac0a7e0a680a3a0a0c09de09b1099b096d090908f308dd08c708b10883081f07bb0757072906fb06cd06b706a106730645062f061905ec05be059005620535050704d904ac047e0451043b0425040f03e203cc039e03700343031602ea02d402a8027b024d021f01f201c60198016a013d010f00e200b500870059002c0000) else (if page < 2 then (0x2040fe071030c081fc0f20718103f81f40e37f0bedfc2f37f0b8dfc2c37f09ddfc26f7f08fdfc2337f088ff03d81dc07f7d0b8df42c37d08fdf4223fc0f605b01dff03d81ac077fc0f606b02dff03e81ec077fc0fa07b02dde42e3790b0de4223fc0ee05701bff03b819c06ffc0f207701bff03c81dc0cf710b0dc429f710a6dc426f71096dc42537108fdc423b7108cdc4223c40da069018c081c40da069e206f03681a7881b409a02dfa07103680b7e81c40da04de206d03580b6040f2071034f10348124053e40e2069014f903881a4093c40d2067014f903881a40cf610a4d8423f6108ed8423361088e102e81640430206102e8167e81840ba01dfa06102e8137081740b601dfa06102e816fc8164092019,0x89e086f0840081107fb07e507cf07b907a3078d07770761074b071d070706f106db06c506970669063b060d05df05c905b3059d056f0541051304e504cf04b904a3048d04770461044b0435041f040903db03ac037e0350032202f402c602970269023b020d01df01b1019b0185016f01590143011500e600b8008a005c002e0000) else (0x33013009002600600217409804800e8030010ac04c024005801800854026012002800c00427813009000f0060021380980480070030010808207fc0fffa07dfb03dfc81e7dc0efea075ed036f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cb025e3811efc07f62031ad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e3401b1600b89004c28017f41f60f506eff83e41ee0b7ff07c83dc1afc20dd06c8287f41c20dd066fc83641ae099d906b8324133f20e106c835ef81780bb05902a813403ab105782ac14fd60bb05782aeec15e0ab045f582bc15a0abaf05682ac1176e0af053821f9c15e0a9053d782a414e087ad04e8234117020790388186040fa071030c081f40f2071,0x8c20879083007e7079e0755070c06f606e106cc06b706a2068d06780663064e06390624060f05fa05e505d005bb05a60591057c05670552053d0528051304fe04e904d404bf04aa04950480046b04560441042c0417040203d303a403750346031702e802b9028a0234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 4 then (0x33013c09c02600780399009e04e012003c01cba04f027007401e00e5b027813803600f0072b013c09c01600780395009e04e00a003c01cfe07e02600fc07c00c7f03e013007e03c0063f01f009803e01e0031fc0c804c01f8090018fe05b02600fc03600c5d02d813003a01b0063f815809803f00b0031740ac04c00e8058018fe05402600fc02800c5602a013002c0140062e813c09801d00780316c09e04c00d803c018ac04f026005801e00c54027813002800f0063f813809803f00700317409c04c00e8038018b604e026006c01c00c56027013002c00e0062a013809801400700313c09c04c0078038018fe07c02400fc0780087e03e012007c03c0043f01c009003e0180021c00c80480180090010cc06402400980480087002e812006001d0043f815809003f00b00215809003980b0021c00ac0480180058010cc056024009802c0086402b01200480160042e815809001d00b0021f00a804801e0050010e005402400c00280086602a012004c01400432015009002400a0021740a804800e8050010ac05402400580280087f027812007e00f0043e013c09003c00780213c0900398078021c009e048018003c010c804f024009001e0085d027812003a00f0042b013c09001600780215009e04800a003c010fe04e02400fc01c0087e027012007c00e0043e013809003c0070021c009c0480180038010cc04e024009801c00864027012004800e0042e813809001d00700215809c04800b0038010a804e024005001c0084f027012001e00e0043f013009003e0060021f009804801e0030010,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10998094f090608bd0881083807ef07a6075d071406cb0682063905f005a7055e051504d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 5 then (0x3611abff81f80f803f01f00f1f80f807001f00f0060fe07e03300fc07c0267e03e019807c03c0133f81f00c803f01e0091fc0cc06401f8098048fc06603200f804c0247c03301900780260123801740b603000e806d900ba05b0120074036fc07c02b00f80780167f038015807e03000b3801980ac0300130059fc0b605601f806c02cba05b02b00740360167f03f015007e03e00a3f81f00a803f01e0051f80f805401f00f0028fe07002a00fc0600147e038015007c03000a3e01c00a803c0180051c00a80398180051fc0b605401f806c028ba05b02a00740360147c02b015007801600a3301580a802600b0051740ac05400e8058028b605602a006c02c0147f03e013c07e03c007bf81c009e03f018003df00e004f01e00c001efe06402780fc04800f70032013c060024007b3019009e026012003dc00ba04f018007401ec805d027809003a00f7c02d813c07801b007b8016c09e03000d803d740b604f00e806c01efc05602780f802c00f7002b013c060016007ae815809e01d00b003d6c0ac04f00d805801ee005402780c002800f6602a013c04c014007b2015009e02400a003d740a804f00e805001eb6054027806c02800f5602a013c02c014007bf81f809c03f01f0039fc0f804e01f80f001cfe07002700fc06000e7e038013807c03000738017409c03000e8039fc0b604e01f806c01cc805b027009003600e5d02d813803a01b0073f815809c03f00b0039fc0a804e01f805001ce005402700c002800e5602a013802c0140073f013c09c03e0078039c009e04e018003c01c,0x120211ea11a11158110f10c6107d10340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xc905fbda41fc0fc03f01f2aa02181080060024eb0800202fc08003f81f40dc05e01d80defc08003f81f40dc05e01f00ee2007103080a40400110070023981ac0c8063821a000c205e02c014007c02000f806801ddc0be05802bc14c08eb002000c205e02e0140041fa0f907af5832c157d20e7053f583979c1cbb20d704bfb83641afb60d7f405e02e01640a404a598256ec16e0b3ad054829674132095ab046822e6c11a08bc7044821e2c10f1608587042fd03c81d7b81cfd81b40d7dc0ce027ee069033fb02d806ee816c037ec0ba05bb205700bfd01e8077e80f405be80b403bf407a03bf407601df407602df203900cf901c80a790148067901b8067a8097a80f7d00afa025ec06e033b4052025e806402b2c03600bac03600bac01a00bd80340173805c00f6007ed4757e8072d,0x9800969092a08eb08c6086207fe079a075e06e106980641061f05fd05db05c605b1058f056d0558050f04fa04d804b6049404720450042e0419040403ef03ce03ba0399037803570336031502f402d302b20291027102500230021001ef01ce01ae018e017a0166015301400120010000e100c000a0008000610041003000180000)))) else (if page < 9 then (if page < 7 then (0x2d30270039698130018ee05f02c015e0aa0477702f815e0aa053023aaa002800c004aa8085005001a000f207603081780a003700f8066e008003881b80d604d01800478012006a03301900c0010be02000fa0740360170079d58e0606a0330193f01f00f606a03301900b4022bf02000fe07d037017807601feac70307201e40e206a034f5638183900e206d03300b7761abef007d03c81c4092019e406a03301900b405602a0088025e60e8417c0bc01f00f3a01bb82e0071a70c9414802493045907403780d005ec6c5f905b00dafd174415802cbf45d105400a26112641dc06ecbc63505d00eafc1698250029c08dda0e00306da35783581a805602a5a82bf826003169023801dcb0e2e0e603372c38183900c9c58dda0e40326da35883500a9b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078ed60fe03f76b07e01f39f1c5f811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315fe75130e2c10c6180fd7f41e6eec34f,0xc9e0c790c540c0b0bc20b900b5e0aee0a8a0a3409dd099e093c08d8087f0826080e07c40755070a06d906a8065c062a05f805c605940562053104ff04b30481045d042b03f903c703950363033102ff02cd028e025c021d01f801d301ae0196017e0166014e0136011e010600ee00d600be00a6008e0076005e0046002e00170000) else (if page < 8 then (0x1cc0b6054029c10db40ba04e026c115f80fb0750368175a809c04c0254109f80f807a83901a9900c7053825e740ba03f816c07c03b0190076300370100064028011003c700fa061010007402800cbc02000f207603a01600717e04001fc0f4076037017af808003e81e80e806c01e58010006102f01600a0020b002000c205e02e01600a12803400e006002901300925006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c5300d805c028013409400c88014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0075c010007103701b00d0050b802000e206e03401400617004001c40dc06c02800c220050018008002200e0044600b003801000640280088e017007802000e80680291c02e00f004001d00a003230058010006402c0088083f81f80f80780382000fd07a03b01b80bcbe02000fa07a0360173fc1f40f6077037817dc00dd06d035019809cee05802bc1540a60474b00d803001680a801990098048022410c084d805c028013209404470028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fbe01e00e90720320151f00f007483981c80a8f007003441980c80487e03c01da0ea07203333015809004682281091c01d807c03a019006740381ff03c81840a003700f8066f008003c81c40ce05801beb831c1700a004c8252d81200360087702f81600af04d822f801980c805d0180075980c805d0260074018e046b19b02d80ae04701f00e006e032,0x1349130d12d112951259121d11ee118a113310dc1085102e0fd70f800f290ed20e7b0e240dcd0d760d1f0cc80c710c1a0bc30b6c0b150abe0a670a1009b90962090b08b4085d080607bc0772072806de0695064c060305b90570052704de0494044a040103b8036f032602dd0293027b022601cf01860157010e00c5007c00640000) else (0x2fc08003f81c40ce05e01f00deaa00a403200a004f57358d001c00c004001900b005002200e00457e04800435883800c10007c83d01e00e406c03201700a8eac7030b802000fa0710370190092030008d5400c8044014009aa8013f906482c01520a404cd54088014009a030010006402200eed46af03e81c40da066bf02000fe073037017ac008003f81840ae05001000679f1bb6fc08003f81b80d605e01d80dfb51abc0d40660326af07001800b405602a76a381ce817407f02e816c07c03c01d80cbb501c80d406603201680ac054d6205a02b0152000c205e02e01400600200088038019ac41ae05a02a7140720192e982b005974c150028bf60b601b63705d00eb2f8320091a2419804cbf00ac0165f805400a36d83680b597017403ac680b601b68606401235883581a805602a57f04e0260038018ba20ac05400b00517e81580a801600a230058014807c032016008f0235781680ac0548e00f004001d00d006401928034019c060029008801e5007103380dc0600290125f010007d03601840aa03c8e017007801f00e80640197803f81e40e204901b8066f808003e81d00e206b01ddc40f406e03601ac09402abf81d80bc05802b811802d19023009802c00e004001ec207a03701b00d604a01544409402a00d003801800be805c02c01520a4043de02bc15a0a9046022f301900b605400d80517804001e40e606801c47005a02000e806800bdc0be05782a815208ed505b027006c01ce505b026006c018,0x111a10b61077105f0fe30fbe0f990f280e9b0e5c0e440dfb0d880d3c0cf20c8e0c760c120bd30b870b6f0afe0a980a6609e909b70992096d0948092308fe08d908b4088f086a0845082007fb07d607970758071906da0683064405ed0596053f04e80491043a03e3038c033502de0287023001e7019e0155010b00c10078003c0000))) else (if page < 11 then (if page < 10 then (0x5e01f00e004001f00c805802800e0045e02e00f807602000f807402800ebf40ac05401c4062011b002000c205e02e01400330006102f014009a02d00e8066e9027813802100c80466c0b603b00f807603801b809a20050018007402200e0044600b00490148080032014bc02000fa079034016007110038814005201f00c804401d10038814005202000c804401d1c02e008003a01a0066b103c81680b20198c01e40aa037010007c0330007c83d01ce0c705c4b00d803c01800b405200ce8070235785f810007f03701900bc05401f00efab1c0c2e008003e81c40dc05001800a7ab1c0c1cc0e40330193ab1c0c2e00e403e81e40e206e02800c2000e206e03601400780300168090019fc0fa06e03081780b805001d80dc0417c09602000fa06102680c005a011d0030014809804001100700300110007903081780a0049014808003340076030016809002200e0058022000fa07a03a01c40dc05001680478812406e02d014808002200cf2071030817809202000c80225007102480e0052024008d602a013c09001280780212801b80c005202400c801e5806c01800b404801d008c400a002d010004401c008bc01e40e807103081240711802c015c06e02000c8052f807d03d01c40c204dbc01fc0f2068030815f9f83f81f807e03e5d204e0240038010ba409e048007802174813009000c0042e9027813001e00c5d204f027003c01cba409c04c0070031c00b6042818006d69c16c0a801b00a358955023c0d402f015007c02000f807401c004b604001fc0ec06e02f00f8070037019005a000f207403401840bc05802800e00417809402000f207603400c00520088801c40c2030010004401c008bf01fc0f2071037017807c0378801c40c203000f804401c00c8e016c09a02000e80680280118f017807c03b010007c03a00e8f017807602000f805801d7c04001fc0fa07402680ee5803b01800b4048011005cb00e206b01d80c005a024dc06602f01580a004e8250120084dc05e028013a0990464600c205501c0080032008,0x175b16df1670162415cd156a151e14ba1463140c13b5135112ed12a31264120d11c3116c10d2105210060f860f090e8d0e1c0dad0d3d0cce0c5e0bfc0b9a0b430aed0a960a3f09e80991093a08f008a60867082807e907aa076b072c06ed06b1067205d8054e04d1046003fc0398033402d0026c021501be0167011000a000570000) else (0x7d03c81840bc05002680b40330007f83f41dc0e406f035017dc409a03c01680a40400110045001e00c003e01d00a00440171801b80a404001f00c80165807d02680c005a0290067e83e41d60e106682f2f807d03c818409a02dd5e0fc03881b40cc02d8c018409202900e8067f41d60b005782b41497803e81e40c205701bf3f07f03e00fc078e820f804f01e003dabc1c0073030756381955025812803881a80cc03c01c00b40537e04001fc0fa06e03201780a803e01b80880251e02f00dc04001f00d003a5007902480c0052024008e682f01600ad05502a6000c205e02e014004001d00d0032d80fe07903701840bc03b01b809a740ba03f81f407c03b01900aaf012804001e40ce03701800a6000f206803081780a002000c805ae90278130090030808402174013c0900308086e80278130090010eb10b003e010006102f014004001df907403601ae0be05b825806db00b8050026412808d04557e01b806402e00a0026db06d015e2810c084d6217e04001fc0dc06402f015007c037d6217e04001fc0fa06e03201780a803ef705b02a014e086b005001c00c004001900a004401c008d805001800b40540110070030011f40f2071030817809a02000ed8010006102f01600a001db802000e206e03601400537e8ba20ac0540096e9027813809800f0057b51abc0e4071036819805b74813c09c04c02400430007f03d01e40e805e02c00f806f0007f83f41e80ec06d82f25806c01e00b4054024008fb02f816e0a604b00db8185e01f80f807801c8092019ba00900085d004c0063b5169c0b405602a5d004f007ae80270039740b4e022ba45a90115d22d3827804401ef807803901900b805802a4148088ba009c04c0084023ac40e700071037014009a03c01800b404800cb802000f20710370140060029,0x14b3145113ed138b132912d2127b123211e8119c1152110910bf10801041100f0f750edd0e860e2f0de60d760d060ca20c3e0bce0b750b360af70a840a2109cb097f095a093808b8083807fc0780071106af0658060105c20576051d04d10461040a03b3036a030402df02ba027b02560231020c01e701a8013800f900e100640000)) else (if page < 12 then (0x10007f03b01b80c205e02c014007c01dd6216004001fc0f606102f0140040019bf0118054027013009001c005ae8046013809801c00a402c011c680b604f01fc07f7803c81d80e206102c00a72e02e816c09e01ff5635781ce000f207603a01c40dc06802800e0061e40e807103701840920380186b10b002000fe06102b01500a004d00cd800c205e02c014009a02000ed54011f4107f03800fc060b002000c205c02c014003f6007e03e01980c804001840bc0500240082000fd07a03c01c80dc06602f01590006102f013406001d008803ae802d813809801f00e006e032013008002c008de06e83641a80be050027c11ddac1fc0f805b02000dc05e01f00e006e03200b76b07f03e016c06e03081780760370135d204f0270120061010c001fa0f906f83501780b8fd07c839015e0ad054f7039017c0bb05802bc11c084dc06b02ec14009d0465d02d8167d5c0e5b40d606a7503981c9f20ea07482a7b41cfef81780bb055028013a08c04580eb58858010007f03081780b40500100066f007f03c81c407a037014fe83a81cc0bc05802b415597c1700b0054829011407903881a6f007903b01c40d006101edd208c027813809801c00dc04402000f0028010004cbc0ba05b0240066010cb05e02c015a0a4045dd004f026006e0178003081780aa05001c00800320168003f81e80e206e03601780a003e0187703a01ce0d706302dc15f7481380980480054021dac2000ee07203781a80be03f01e3a01600a90530223b583f81f808003c81d80dc06802f00f8071da8e826afaa811e02f00ec06e02000f80380098d016c0a803f81e40e206e02f014007c030e046af0b002000f607703081780a0020b603f81e40e206e02f00f806e03200b790280124060029010006402200ec205e02680f807601f00e804401d0007903a01c40dc05802800a4023a00a0030014809003e019008803a000f206803081780a002000c8023b81bc0be05802bc14009f0425001d80c003a01900880380174006002d00e80680320110074001f40e206e02480b4052019,0x178d17101690162a15c41585152e14ef14ca144d13eb136b130712ef12b0125911ce115d10fa10600ffd0f630ee30e970e400df70d940d4b0d290d110cef0ccd0c9e0c860c160b960b3f0ae90a760a1f0978092c08e308a4083407b70761071506a2066605d905b4054104b4043403b7034802d9026901fa018a012700c500630000) else (0x1d80bc05782b414808cd706482dc14c08e044021fab1c0caa812c09401c40cc03c01d80e006002d01480935899742c00cc06402000fe06102a0140040019e0617e04001fc0dc06402f00f8076037b601f00dc06403001680a404c01600455402f00f807001f00c805002200a00255409400dc0600290120044014004aa8118014808003e01900a002800955023003f01c00a403e01d00d806758858010007f030814009a02000ceb10b881fc0f2071037018407c037d005001c00b405202000e8044011f20ee05782b415209d0470212000f207603881b80c20490187d03d01e40ec07103400e005b00071037013405a020008803a6c0b601f00dc06402900c801ef807d03c81c40c203c0168076aa044410a03b01b80b4052011f207103701840bc0490180082000ff07703901a80b704fc600f20490100064028011e006401c40d406903000a65007102480e005a029008c6006e02900f8064028011bc02000fa07903b01c4053f20ee05782b415208e043d8010006102f0124032011d6065d050027413204c0245800fa071030817809a0209d01f40b603e01d80a803f1c01e00b403a01a00c80466c0b603c815c07603700fc6006e01f00c8050022008bf01fc0f206e03080dc03f0007c83a01ae0be05b80da100fe07d03d81e40ef2c01d80b4052011005df00fa07a03c818403bf20d7050027c1320949601f40e202d01500a65007102480b4052019af05682a4132087fd07c83841b20bb8e018409a01d00d0046aa04780bc03b01b808003e0110025d02aa027813005001e00e006001d00880139f169f5819741fa0f907202c015a0a9d6216007c02000fa06102f0140041abcba00e003001580a801f00d80180097e01c80af055829c058028be05d82c815e09d04580ebb01800b404802000e8064017c0c2f80fc04001e40e406c03301900773a05d01b40d603e01e00ec065d041f00e003c01835885e010007903881a00c205a01b80a6aa04780fe06101d80dc04001f0070012fc02a0130090004c001fa0ec07083781b80d006482efb583f01f0081038dfa2e884a01580a801c00c004c008,0x182517dc178616d2163815b8153b14bb144813d5136212ef127c120d11aa114710e51082101e0fba0f540ef20e9b0e440dee0d970d400ce90c930c3c0be30b8c0b350ade0a870a3009d90982093908ef08a5085c081207c8078c075007060693060605ee058805150495043c03e60385030502a1026201e20162012300b200730000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x4041fe0f9ff06f827e8413e09daf04f823efc15e09fe1050827e2410b620af054dc82a6fc1760afbd05df483978814409b1a085ed072d882bc15b7a0ad8002f01700b00505f02f01700b00505fa04c00b004201800865f07c8384141550220050018008003e0110066b104001fc0e206102480a404001d00cdd205b82bc12001e00c0042c008003f81840b605001000771a02c405c010b104f00b805001e0086362fc82c405c02c00876b07f03e0102071e206102680b405201d00cd540b881b00bc04d01b80c005a029010007c03200e0027103701a00a004d01800b405201deac7032aa05c40e203c01d80dc06002d014f902480c005202401000640280088003e41e80f007203801ac0d406402e0150098fd06682b414009d04a6af07c01c40d4069014d540880140060029010007402200eec06602f01600ad05202701200848003f419a0af05682773014209b04802341095e0ad0548274117ac41f20d405f02dc16405401b007c032017eac70332f83901600af05482640f20710348193b583b81c80d4057827c102071030eb10bf01fc0fa07103701900bc05401f5d02aa04b023811804c01b00ae0300168074024011d6217c0bc04b010007d03c81c406002d00e8046aa04b023811801800b405202000f8074032004ba40980480124052009d1211c07e83841ba03b00f807402355023e03001680a404001f00e8064009ac41f80f80700206d810007f03b01b80bc03e01b809802d0007d03c81240600290120066f008003f81e40e806701c00a7e01c00d606a03201700a8050026412809004265c06e02300380188e00ec05a02000f807400bfa0db05f02ec16409d01d6b10b003e010007b03081780a0020e0617003f81e40e407102800c005b55003a011006801bf41aa0bc05c02c814809d,0x148f146c144a1428140613e413c213ad138b13761354133f132a130912f412df12bd12a8126b122f11e311b1114b10cb1072100e0fdc0f930f470f080eb30dff0d900d030c940bfc0bb30b670af40a840a3a09f109b50928088e081b079b06f4065a05c0057405010481044203c5036202fe0267022801d1017b0108009500560000) else (if page < 15 then (0x728357d41cbca085d2065fe05f02bdf02b807ff817c0b77c0b601fde05fe206f035f1037819f9c1920c7da05d026dd0268036fc17a0a1fe06102fc8016a80568413a099f804401f840be01ffe05f00fff03881be020fd07cdc82c4143ca0a5a5042de82c4143fa0bdbd04efc82e6020f9070f703781a00ca063023a48017400b640ab740ab94093aa0cdd106482272418e089e406a0330190084d504aea8327d41abba0d1066f0834419bc40a2011e2051024f10308146fc1620afbf05b82bee416ffe0e106fc0017c0b005070828413b010708287841bc0dc06c0342020fd070dc8267fc1de0af8083fc1fbfe0bf057c041fe0e1,0x7a3078e077907640750072f070e06ed06cc06b80697067606540633061205f005cf05be05aa0588056905480527050604e304c104ac049704750460044b0436041303ca03b603a50391037d036903540332031002d402bf02aa0295027302510230020f01ee01cc01aa019501730143012100fe00c2009f008a0068004500230000) else (0x10007c83a01aa0b8f907082f817609d9d01e807c03c01d80dc035ab810bf20e105f02f013f7c0b8058027c13bab80cb900a8048022410d1e02b80f804001f00c803bab1c0c2e0080038819009a030014f5638181c40da066016e6032013c09c00f00733019009c04c007003155022008402800c00400110044780c203e00f8058023fa0f90740363841be0d4fe07d03c8134076037d6206102f8152dc1640af053025be01980c804c01e0031f80f806603200f8078fc070033019007c030648274132096ed610103e01e3ab1c0c0e206f0325c0100071037013406002db701bce826813208cec06682b415209dff07c83901a80bebb01dee0274134099b001fc0fa06100e8047fc1be0d4b802000e206c03400c2000f90728360171980c804e02400380108002b41520a0d804e82641116003f81c40c20580105f80fe07d03880ec03f6004001840bc04901000679419b0005f02f016e0a0e5064db01d80bc03e01b80a403e019008f7839015f5e08f04256027810a02c00f7a02ec16e0a404a4600d204901c0080032014cd064ef835013fc20be05c02bc15bc20bb05782a6000bb05782a7fc17c09f04d025811db60cd065eb025802e6812c0179404b2a085da065,0xe110dd40d980d410d290ced0cb10c990c5d0c060b930b470afe0ab50a4f0a0509d609b4096c093a08fe08b5086c082307f407c20783072c071706e806ac0670065b062c05e205c00576053904f004c00491044703fd03a603910354033f02cf02ad028b024f021301bc01a701850149011a00ea00a1007f005e003d002900140000))) else (if page < 17 then (0x32f82172f81975802140cb0007e83b01c80cc06402f0109ac40f207103201840a804901800832f8396000f907803541700a8cbe0d5e0465d0b002000fa06102f0140041ac0cba071028eb032e81575819740cbac0cba005d6065d042eb032e83578817807c037014808003e019008f6b07603700f807888013406002d0088038011ac0cba0cc0646ae06aeae072c001c20be05c02771a02fc06c02ecc06402601200180086b102f815003f0005f02b4153c80b005782b414c08bcbe04c02458010006102a81400417401b808c00e0063b81d60be05782b411dc80be05782a410955022008402800c005a02000c8046000fe070835414009ed5e0fe03881bc0c90007c83d01e00d806402e0151c541fc0fc03e01c40dfc80be05782a814c09f9202d014808003a019008df80fe07d038816c07d74014201c00c5d0050807803974014201e00c6ae0260122e008003f81c40d8030008d5402800ec06001d00c8044013ab8aa81100180080032011aa811002480c004001d008e482bc152096043e3405880b8059ac0cba04c0247f03e81c407601f00e8047b51abc0e206f032554088012406002d01000463c05e01f008003e016008d54088014005a02901000475783800fe05f02a554008803c00955029c06e02b814009201f00d805c009c0c2fc0e404001fc0fa066032017807dc08d5e07f02f81532410b9a085e006a82700c001c,0x10120ffa0fe20fbd0f590ee60ece0e840e6c0df90dc70da20d7d0d580d330d0e0c9f0c600c090bd70bbf0ba70b6a0b380aef0abd0a8d0a440a1f09d50996094d0911089e0854081507b10765071c06c7067d064b061905e705c2056b050504ac0453041703e503b3035e031f02c6026f021601d701a5012500a500660051003c0000) else (if page < 18 then (0x6c0274132096fd07082f817009fd705f02e016e0b20537163581977e81760b205782a8075c80cc06402f01700b20520213941780b80590252000fe07d037017807603700d7563819abc1c80e005b02000fe06402b80f8070037019005ac415e0a5ee06a034017c0a004f8212aa05200d00580248044014004aa808003e81e40e206e02680a4022008cbe17e04001fc07c03bee05f02c015e0a60427202f81600af04200e806c02cbf02000fe07102d80f8077fc0f007001bc0c1fa0e105c02c0141c20be04f825811d7402000af054827c0390005e02e015e0a0cbe071028e5f0b002000fe0610280080033ac42fc0d404001fc0fa06402a00fa000be05e02bc1537804001e40ca05801c5e023008003c81d009202000c80532f81a80cd1e03f80ec03e01d008df02e015e0ad0505e02e814009e04e8217f41f20e106f036819b97c00bac40e206a03480a75819741cb700b0054829810b0007e83941b80bcad0548298111fa0f907b03a3f41b60bb04e82675783f80c205f02a65f02d015b2f8157581974aa811001800a4040011ff07d03d81c80d405f7282f01600ad0556482e01600ad054829bb01600ad0550293ab1c0cd6065d0b802000e206e01800b6e007d03c81c405a029d6065d03e81e40c205e0280074033cfc2020e103f01f2b01500a5d5056028013a090d5e11e07003500a803e010007c02c00eee05802bc15409f047580258080030817809a03c01800b4052020dd805a02b4780c203e010007c03400ee106a827e000e106a8283601900a80500264128090042702357817c0a801f,0x121b11ec11b01167114210f91096105a0ff70f360f140ebe0e580dd80d8c0d430ce00c890c4d0c110bd50b890b4c0b270ac10a4e0a1109c70956093108e708ab08620819080107c2079d0761072406f506c6068a064b0626060e05a8055f052304da049e041e03d403610322030002c4024401fb0170014b00f400d200a2003f0000) else (0xe405782a413e084ba00d405f021003c018fd07203841a80a004272037c1a809d04c8213b5837c1a80b803e01e3f81f20f407403981c20b6aa801f0078012dc1600af0548217501760b704e82675016e0a004f82128803ffc1a809f04c823810974814209000f0060021fe0fd06f02ef2e835413e060cba085032f382bc1520a40447a03901a80cc06402f01700b2d4057827c13a084d405d828013e084db050027412808cd8050026412808d0456602b012008d0456b82e0140099042f203841a80d10427f839015e0ad0427202dc1600af0426e836813a09904465d06603200cb980c804e007000bac01980c8002eb109b02d80b405901f00e006e0329d00f807803b01900a80351802a80e004001900b5f80530220058028d5e0fe02f815003fac40fe05f02a76b07f03f01f008003700ec06e01ae505c02c0152088ed617808081e40d005801bf6b08081f80f98d8ba20b105400b804b8d8ba20b101700b3e81e40e205801c00b40536004001840bc05801000475784781c005401f00ec04001f00e803a3c05b01f00ec04001f008eaf0b003f810006102c0140041d58e0617007202000e206e02480c005b9742e00cc06402000f20710370190061abc2e00f804001c40dc04d01800a7fc1f20be05e02c32e83940abca0bc05802b4119ce0e405782b415208bf00700330120051f005b02400a2036cba0fe07e03c01c006001f00c3b01600ad05202332e83800d406603073e035019ae00800388194061920c705c02c015a0a9e405d82bc15a084,0x1180114410f810af1066101a0fc40f920f560f1a0ede0eca0e810e350e060dd40daf0d730d100cd40c980c5c0c130bd70b9b0b5f0b230ae70aab0a790a3d0a0b0998094108f708b80879084707d40798073f070d06c10682062d05d6055604ff049904190399032602ea02c502890240020401c80162012600e700c20085003c0000)))) else (if page < 22 then (if page < 20 then (0x1abcaa811e08c038010a03e01c008003e019007002bb81c80af056827c109974ba011e04e017807c02000f806401dac4ba011e04f02600a803e01d808001dd58e06170066032015808003e81c40dc0500185801fa0f904001840bc0500106c032016e0a80500264128090e805c02c0152085f405902b4152094e505b82c015e0a98003fc1c80d405d827e000fe07d03c816007c03b01bc6006e02000f806400bac42c008003081600a0020aa811e042018407c03b00f8064009fa0e406f03501a00c905782b014009d04c82401099741c005f00fc700da06102680f004001d00a6b032e85c01f80f804001c40dc030ff057828013e084018f2032c1740b005782b0152084ba016102800c005a02000e8047a816e0af053822b2e8330190055b005701f00e004001f00c805001dd80bb05802bc15a08ecbc5f905f02bc13e03a01b5d82dc15e09f04280e806d5e08501fca00ca03801800a4011c00cc06401940c1dac1fe0ee07203781a80be03e7f03801980c803f01835803940abfa0f907283875410b7e04001fc0d605e01f00effc1fa0f007202bc109ac42fc1700b003f81e00e0040014007c03001480828013a09a042f582b4152085d6217004001c40c804d01800b7fc1fa0e106a033017809dfc07003501980bc050027412808cfd07083781a80cc05e0277f41c20d406802f013b8d8ba20ee05d80e805c02cd6065e2e8823807402e0165b82bc1520a40444001f20e50700350190098d6207d03081740ad0007e83d01cc0dc05e6603201740b604f01fc07ffc0e0066032013c05f9d01fc0b603c01d80dc03f7481b80900460070030010c680bb057829011802cba00de06a02f813e08e0420073781a80be04f826411c084ba00b70470078031bc09f04d025811d6e0af054823abc15a0aa042c001f20e40708350140084,0x14e1143a13f1137112f1125711f311901154111810dc1092102f0fe50f8c0f190e750e430ddf0d6c0d230cc00c5a0c1e0bec0b7d0b340adb0a850a630a1909dd0977092e090908da08c5086e0825077e074f072006ba066405f4059e055504fc04a30467041003d10387033102e80291023801ec0186013000f100b5008600570000) else (if page < 21 then (0x32e8354098048cba12c09403800de06001e00e006002d01480932e955022008501800a4040011aa811002800c004001d00c8047581974aa811001800800320110075d00ec06e01f00e80671a03841a80b7057827c13a01cfd07c83901760b70578210075fa0e106f035017809dff06a02f81760b7057827410803aeac7030b802000e206802800c2fc03f415e02c01400638103800be01fed465d0b803f01f00f004000c32f18d41dc0af05680ebb519742e008003881900a0030016eb006a8130091ac0cba17c0bc047023008003e81e407802000e8067901bc0d406802ec16e0af04e8213901bc0d406802f81760b7057827410803a01b4001fc0fd06a82e813baa0b80540280132090fd07c8356000ff07e83b81bc0be05bf6b0b803f01f007101680a7f415e0ad05482672e97402c00f807002781300800308140041ac0cba16004001e40c205e02600835899742c00fc070020004001d008d8010007103081600ae01daa811e02f00f806e02000f8028009c08d5e55408f015007c02000f806401c004d5e17007f033019008003f01c406002d8003e41ca0e004c6b10b003f41f20800308140041ac42c00fc07002000a002000edb82c015e0a904fdf025808003e81d009a03001680a72e84a00d403801800a400b7004001f40e206e02680c35885f810007f03e81900a803ed860fe070017c03f9741fc05f00fe5d07f01e40ee05a01bea02ec15e0a004f8267b81c80bb05802bc11c084f907202f81760b70578298109c08dda65d0b0038010002000ceaf32e85f81c80e004001fc0f2064030015007c03b8003f41ca0e005e0273781a80af04f82641099742e00e004001c40c0030014fb02ec16e0a601b65d066032000b980c8048007c01fabc2c00fe04001840b80500104001c40dc04d01800b404801dd6217004001c40dc05001680a77c1a80be05e02ec1700b7cba17e066032010007f03e81b807d97c2e008003e81c40c8030cba55408f021407c02000f80740099742e008504001e40e206e0187023578580100061028008003a019,0x1782175016b6165015ea1577152e14c81465141c13ac134612fa12c81262121611a3117110ca105a0fc30f790f300f0e0eb70e5e0e220d950d220caf0c580be50b580ad80a9b0a3509cf0993092208c90872080c07cd079b074f070606b0064d05e7054004f604ad0447040b03d9039d033702d4026e021801a5014c00d900730000) else (0xd6065d2aa05841c006101f00c004001f008df82aa04401580a80280080023c80e106a03401760b7057827410997caa8110018008003e019008e5f2aa044006002000c80472f85f02f013607f03e01c80b604001f40dc06402f00f806e016d6255404001f40e806102a014007602000f806c02e004aa811003080c005202000e8047581974ba05540880278138090018008003a011d6255408f01fc07c037010007c03a011d620f807203801a80be040eb10a704601dc0e106f03641a00c904701b80bc05402800e004001900a003b5897402fe09e04c02000fe07d01f00ec04000ed6216007c02000fa061028008358997caa80f804202000f206102a014007c037010007c009ac4cbe16004001f40c205e028008358997caa80d402f00f806002000f807402397caa808003f81f40f203e010007c03397caa8110018008003a011cbe0fe07e038010003e0106b132e858010a08003e81840bc0500106b12e8044013809802800c0040011fa04d01680a40400110076b032e85801f80e004001840bc02000ceb132e97401c009e04e026012005e01f00c004000ed5e55408883901c008404001fc0c806002a00f804001f00880135883901a808003f81e40b003e01c0080032005d6265f072035010007f03c818407c020d6208003e81e40ec06102800e0040019f906682ec1500a004e82641200848003f81b80c205702800ec04001f008eb132e98d0aa80f807202d813c08404001fc0c2050010007c023ac4cbe5540a7044010807f02f0140060020008e5d0bf03f010808003f81e40dc06402f00fb5819741000790308178098030014808002200ed405f02bc14009f04d7c83b815e0ad0548274109d58e0617004001f40e206f01800a75819741c20bc05802bc15a0a904565d0b803e01ca08003880c32f18d8bf20e504e8264074036d6265d0bf035410007f03e81b807dda8cba55404001c40a00300168080023ac0cba55408800c005a020008d5409604a023c05e01f00f007003001680a404802000f8012aa04400a0030010004401155023c05e01d80dc04001f00257e08f017807c03b01b808003e0110027030bf05c010007f03881840a003e01d80dc061ac42e008003c81c40a0030016f0235819742c008003c8184041ac4cba5d007282000c205e018008003a011f807002e0140099042e5d2aa044010a0300100074023c20bb057827c109c08cba5540bf81b80bc05001f008003e00ecba57e08f018407c03b01b808003e011ed46af2e8047813c09802a00f804001100276a35785f810007f032015007c03bd6217e07202000fe06402a00f806fac423c05401f00ec04001f00c803bb51ac0cba0fe070020007c037010007c03a00ecba0850260123580214098048,0x1f241e971e311dc11d5b1d021c341b801b1a1a801a0019a718b2181817b216f1167e15f11571151814bf143f13cc137712f71250118210e810680fe80f780efb0e2d0d930d060c6c0c230bcd0b5a0ae70a8e0a2809b5093508cf080e07b5074f06cf063505cf056904dc0493042d03f1036402e4025701e4017100fe006400320000))) else (if page < 24 then (if page < 23 then (0xd5e1700b003801000710370140092030016808003f9742e00f804001c40dc064028012406002dcba0e004001c409a02d014808003a019d5e55407c02000e206402f013407602d014808003e0190076af04c81c40c205e028013405a0290100076000ff072035016e0afaa808003881b80a004d01e00dc05a02900ceaf07c02000e206402680e005a02900880380110007f83e416e0af04cc001c40dc04901800b40520198003f81f20c906382db811974aa811103701780a003e010007c02200efc07c83801a80bc054028013a09904802301090007103701840bc05002480c005202000cdd006a02f813e0840108047e41dc0e406f03341780b005682a411c084cbe11007c83301600a9052008003a01100755408801c40c20290100074023d58e0665f0b802000e206402800c0053ac4cbe07903881900c20540180083ab1c0c2e00e404001f40f207102800c2bf05840bc05001f00ec06e030010007c023d58e0617004001f40e205001800a758858010007903881840b002000fe5f07e83901bc0d005802bc15a0a90470213b81ce0de06803241780b005682a411c084d625d00880270130050018004758997c1f80f807800dc060019e407083781a00cd05802bc15a0a904e82135899741fc0d506402000cc03e01d808003e0190076b10be03f01f00b603880f8076037010007c032011e406f03501a00b005782b41520990426b12e803901a809e04c021010007f03c81c40a803e01d808003e01d00ce5f2aa04780bc03e010007c033ac4cbe17007f83901c20d404f02000e2030ee05f02bc15a0a90426b132e974023c0fe04f027013008404001b807c037d625d00be827813008401f00dc041ac4cbe17c0bc03f01e008003c8074033ac4cbe17c0bc03f01e008003c80dc033ac4cbe17004001e40e206e0186b12aa03e00e206102f00b404001f008e5f0be04e817407f03e81c40d206101f00ec06402dd6265f2aa039010007101800b4040011d6255407c02000e206102f00c005a02000f804758974013009003f81c40c2030016eb10b801e40e206101800b758997c2c00d404001840a802000eeb132e97402c00d404c02000c205000eeb132e85801a808003081780a004c00e80675899741aa080038818405a02901000672f85f810007f01d807ffc1f20e106a02ec15f97c2000fd07c03841a80c704c6b108f82000fe06e03381780a803e01e008003a014eac70332e85c01ca08003e81c40c8030eac70332f83901bc0d005802bc1580a904201e40e20690326b12aa047810807f02a00dc04001f0026b132f85c01c8080038819006002daa811002800c005a02000c8046e8155022009e04c024010805001800b620050010004401c005d6265d088838010003e01b807c023ac41fc0fc07c01fc0f203c01d80dc03a019,0x1fd01f291e9c1e1c1d5b1cce1c841bf71b5d1b131ab01a6619cc193518ab185217c8173b16d5165515e2156214d5146213ef136212d81272120c118210db10340fb70ecf0e690ddc0d930cec0c790bf90b790b130a9309ec096c08d2085f0806079307130686060605ba0571050b046403e4032302a3023001ca014a0100008d0000) else (0x2e00fc07002000e206e030014006002d014dc01f00e004001c40dc06002800c005a011fc07c83901c00d405682a013a0990487e03801a80a004e825010b9742020f9078038017e0600187e03e41c80e005682a014009d04c8240109dac1fe0e406a02f80f9dac1fc0fc07c02000e206e01f80c005a029cba0fe07e03e01c80ba05b0278138080038814007c03000e6b132e83f81f80f807202d813c09c04001c40a003e01800735883fc1f80e4070835017c07102800f006002dd5c5f805f02bc0e205001800b403a018008803b1a026410a02e00876b3581970aa80fe078038017c0af04c82100fe07103700c005c02d00e8063b585c01fc0f803881b80a0030014ff83f41e00e00578273b59ac0c6855407f83f01e00e0057826410807101800b805a01d00c65d07f03e01c007103000f806002ded60d106681f00f10007e83e41dc0eb06a034019a0990476b032e83fc1c20be057ff03e81c40dc05001e00b405200ce505782a413009004265f2aa039017c0af04201fc0fa07103700c005a02900ef203841a80be05802bc1095502580e405f02bc10808003e81c40dc05002480c005a02900e8012fc95501c209f038814007c03001700b403a011ff07082bc13f974b4e55407f035413c09c04c01c40a002d008eb107e03e00f407102800f006002dd505802bc14009e04ceb10b803f81f007102800c005bac0cba5d108802a0100071037014006002d00e804401dfc0f807203781a80d006682f81760b805b82bc109ac4cba0fe07e03e010007102f00f806002de060fc07c027810007a03881b80a002d00f0047541760b70527f83901c20d405dff83901c20d405bf203841a80bb05b829014009c04c7c82ec1480a004f026410bc80af05680ff2f17441c80e106a02c015a09f03700b80597441c80d505802b405c028c6c5f907082f01600360174001fa0eb05802b415209c04802135885f81fc0f806a01c40c805401f7282c015a09c0487f82c015e0ad04e02401095500fe07903901c40dc06402f01500a003e01d80c0053fe0bc05c02c0141d58e066b032e85c00fe07d03881b80a0030fd07c82f81700b0c680b8050027c05c02ccba0fe03881bfb583f81f807101d807c03a011c680b805000d805c02caa80b705880b8058018008803efc15502200e805c02c015a050018008003a0110076362e882dc14002e01676a35782d810007d03c81c40dc06402800f807803b01b80a6aa01c40c203e01800b403e01900b0047881a006e02900f8064023da8cba0e004001c40c805001800b4040019,0x1d061c7b1bf01b731b1d1ab71a2d19e11954189317d21738169e165f156a14f714ae13d31360132112a3125711e8119f10eb10950fba0f200ef10e570de40d9b0d350c810bdd0b500ab60a870a4b0a0f099f0949091a088d083407db076a06f706bb066505b1057504e804ac0460042e03c8037c0316026f0223016200e2008d0000)) else (if page < 25 then (0x65c072038414809f04802300a003a017006803200ecb855407a03b01a80a8052027813809004201fc0a002e00c803b2e03901c20d4057827812008401700740339701dc0e1057827812008e01d0074033dacd6065d07f038413a08403700ec06f0007e83e41c80e106a02b411c084e8070232f1974bf211f07702e816c0b005782380fe06402a00f803e019cbc5f92e8155023c11807203781a80d005b82bc10805e01d00e004001f00c8044009c08d6065d31a95501f20e105b82bc12008403f80c005a029010007f2f18d41f20e406f03501a00bc05b82bc10803ae046d932f18d4aa80fd05f02c80bc03a01800b405202000f80740320160026362fc95501760b7057821003e01900b80135803fc1e00e0057827c120084018ff83f41e00e00578266000fd07c83b81c80e006a027411c084ed60fe07803901c00af04f024010807c03c7c038013e099042eb00428156000fd07c83901a80c904776b35819741fe0be030817805a0290104b006002d015009003a011be054027c1320900427023581974ba055404c024010006102800c0041fc0fa06e030814007603701000774419742500e006a032014009904a01e40600290127e83501920b7056028013a09904802139f1ab8aa812c09404701dc0af047018406002e01680a404001f00e8046000b80578274133dac1fc0e407002bc15209e04802100f8078d6055408802a00a00300168080023dac1ca0e003e01e3fc1f20f006a82a3f01c00d4050027412807d03c818409a03001680932e95501fc0fc07c03c010007e03c81c40dc030016806402200ebf00a804f01e40e2030016806402200ebe02000fa079038817005be00e006882c015a0a90485c015a0a904c024010808003881b80a0030d6065d2aa03f01f00f007002000dc030010006402200ed6065d2aa040413c07e03881b80c005001800a403c011d620fe07e03e013c08003881b80a003801800a403c008d620fe07e03e0100071037014007c0300148066e815501bc0d405f028013e08402800e006001100465d07f03c00dff00f006f03501a00c805802b41520980480212aa01800317401c00d4066025011808800e0062000ff07e03e01c80b00578238109974aa808501f00c003e01d008eb132e85f80fe07d03c81b80bc03eed610107f03f01e00e4070035015209d04c82100fe06e02f00ec06f7e8ba20e407082c015e09d01600a2fd03901740af050027813a09801400600217e015809003880c6e895501fc0f807001fc0f2072038818007c03001765f2aa05c40dc05e018008002200eff07c83901a80afcbc5f907083781a00ba05b02000fe07d03c80fbb598d8ba20fe07e03e01620a803880fc06002ecba0fc07c03c01c20d505782740610007203841a809d0427e83e41a809d04cd7e2aa03f01f20e006a02ec15e0ac04e82641200840025c01f80e004001c40dc06002800c005a011,0x20db20341f661ed91e591dd91d681c801b711a9619fc1907187a180717be174016b31677165215fb157b152414db144113d2132b12ae11c6118910fc1089104a100e0f6a0e9c0e1c0dc50d6f0ce40c300b7c0ac80a2e0987095508be0899082607b5074f06dc0601058e050104c2041b03a8036c02d2023801c5017b013f008b0000) else (0xee05f02bc15009e04e023810007f03e81c40dc06101800b403c011d6255407002bc15009e04e026410807f03c81c40dc03f01800b403c011d6216007c038010006102f014003a011aa812808802dc15e09e04e026410807903880c005a02900f0047581974aa80fe07803901c00af04f026412008401776a3581974ba255405602a010007203881b80a003b01800472e95501fc0f0072038015e09e04c824010802e0086b107f03c01c80e0057827812008403881b80c203b0180078021daccbe55407f03c01c80e005f02bc13c09004201fc0e206e03080c005a02901200772e95501fc0f0072038015e09e04c824010802e00feb032e95501fc0f0072038015e09e048021010007f0388178076037010007c023ac41fc0f807202000f2071030817807c03b01800b6aa02000fe07903881b80c805e02a014007c03b01800a72e85c01fc0f0072038015e09e0480210100071032014006002d014eb032e95502fc0fe07803901c00af04f024010808003f81c40bc03700feb032e85fc10007103701840bc03001076b2aa05f81fc0f0072038015e09e048021010007f03881b80c805e02a00dc03fac40fe07d03881840ac03b00f8047589974aa80fe07803901c00af04f0270120084038818407603000f80475883f81e00e407002bc13c09004201c40dc06101d80c005201f008eb104001e40e206e03080f8076030014807c023da8d6065d2e895501c80af04202000e206101800b803e011d6065d2e895501fc0f0072038015e09e04802100fe06101d80c005c01f008f5635885e02e013a07f03c01c80e0057827812008403f81c40dc06101d80dc062029010807f2f85c01fc0f0072038015e09e048021010007103700c35895501c0080030814007c03b010007c03bda8d6065d2e883f81c80e005782000e205001d80c004001f00e803b2f95501fc0f0072038015e09e04802100e206e0308178060020008803aaa03f81c80ba057827012008403881b80c203a017008003e010d6065d0b003f81e00e407002bc13c09004201fc0e206102f008003a011d6065d0b805801c008003881b80a0030016808003e011cba5d12aa03f81e00e407002ec15e09e04802100c205e01d00b804001d008803b581974ba255407702f81620af05402380e203a017008003a0110075fb0bf05e01a80be05d82e010007f03c81c40dc06101800a404801fd625d10b803f81e00e407002ec15e09e04802100dc0610170083ab1c0cc6c5d10b803901620a804001c40dc0500176b10b0038010006102f014004001df003800bb2f17e41740b600f8074033c80e106a032818c0af04250027413208003081780a003e018008003e011e046b02aa03fc1c80e105782401098d01dc0ba050027c13809b04b824011408602800b803200e,0x1f9c1ec41ddc1d5c1c8e1be71b261a7f19b118a217fb16f91652159e14c313db135b125911e610fe10230f890ec80dd30caa0bf60b690a8e09a608d807f0073c063a055f048403b6030f029c027a022101cb013400c10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1643 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6012 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x4000000000004000810050004001a0024002000000000001200040020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6013 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6013 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6013 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6013 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6013 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6013 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6013 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6013 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6013 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6013 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6013 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6013 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6013 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6013 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6013 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6013 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6013 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6013 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6013 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6013 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6013 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6013 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6013 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6013 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6013 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 43, refAt (1600+i.val)<6013 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1643) : refAt i<6013 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6013, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1643) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6013, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1643
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x327011bc1d84046f00ff011bc05bc046f02af011bc02a4046f0bbb011bc209c046f0b67011bc03d4046f00bd011bc0394046f0131011bc1084046f03dd011bc1e140a71022383ad8088e0e120223852a8088e07060223822c8088e064e022382898088e061a022381928088e18c2022385918088e0176022383348088e046e0223810f8088e06a6022382ad80c5a023b075b008ec1c24023b0a55008ec3124023b0745008ec04d4023b0c25008ec0e0c023b0459008ec0c9c023b00ff008ec1c74023b011d0111c0a9c044700750111c01bc04470223014ec05bc053b00a9014ec1324053b03b7014ec209c053b029d02b0c2d9c0ac300bd02b0c04c407b9022380a28088e0eb6022383848088e14aa022381688088e026a022386128088e07060223822c8088e064e022383b08088e01fe0223823d8088e0a26022383d08088e064a022386308088e180a022385918088e01ea0223805d8088e017a022381f58088e018e0223811181586069e0561810f8158606260561862681586062e0561834781586073e0561843e81586071a056182d281362044702a70111c11ec044703830111c0a4c044702a3033d404760eb6011d83848047614aa011d8624804760e8a011d809a80476184a011d81c18047608b2011d81938047601fe011d838e80476023a022380b78088e055e022380548088e076e022384138088e16ce0223805e8088e01ca022380988088e09a2022385ea8088e044a0223856280882023b0145008ec1d6c023b0709008ec2954023b0979008ec04d4023b0c25008ec0e0c023b0459008ec0c9c023b00ff008ec144c023b0325008ec3184023b0b23008ec02ec023b0561008ec08dc023b055b008ec0884023b021f008ec22bc023b0063008ec1714023b0663008ec088c023b09e1008ec04740b73073103d84156e1152055b85918156e01a6055b805d8156e0526055b804f8156e0546055b82ad816e6096605b981f0816e6088605b98219816e6025a05b9808e81ec2046f0145011bc1d6c046f0709011bc2954046f096f011bc3134046f0221011bc08dc0b73029302ad41586026a056186128158616460561806981586017a0561805d8158601ea056183b08158601fe0561823d815860706056181868158606220561818b815860696056181898158612de056181a78158606a60561804f81586054605618031815860aa2056182dc815860c16056181f58158601b2056080fec04d403fb0c2500fec333403fb038300fec116403fb032700fec1d8403fb0c8b00fec03fc03fb0cc900fec330c03fb071d00fec1e8403fb0c2900fec1e7c03fb01fd039ac051c0e6b0059039ac016c0e6b0a25039ac2ab40e6b0841039ac05240e6b07350667c3144199f06df0667c2934199f06290667c0c94199f053d0667c0bd4199f00d70667c043c199f00f30667c03e4199f05590667c1ef4199f04b500ff431460ec20c5182898314606a20c5182258314603ee0c518189831460ba60c51818b83146191a0c518079823920e6b0841039ac05240e6b0c8b039ac0e0c0e6b0459039ac0c9c0e6b00ff039ac144c0e6b030d039ac0c440e6b07350628c0d2c18a301fb0628c293418a30045056c42ab60f420aad83cf82ab6144a0aad84a582ab619160aad81c182ab608b20aad819382ab601fe0aad828982ab60e3a0aad811082ab603ea0aad81a782ab6085e0aad810f82ab6008a0aad818982ab6175a0aad85d482ab618a20aad818b82ab615920c6080fec04d403fb0c2500fec333403fb038300fec116403fb032700fec1d8403fb0c8b00fec03fc03fb0cc900fec330c03fb051300fec0c3403fb0c2900fec1e7c03fb0aad00fec333c03fb01fd0669c210419a709850669c052419a70cd50669c03d419a708e50669c0bd419a703d30669c237c19a703170669c318419a70a2901a94333e155a0ccf809a8333e184a0ccf86668333e07060ccf822c8333e064e0ccf83b08333e19160ccf807f8333e19920ccf86618333e0a260ccf81868333e18520ccf86678334e19a60cd783708335e12960cd7866a8335e01ea0cd784728335e05ea0cd781e98335e11be0cd7818b8335e18c20cd7851480d4a19ab0383066ac116419ab0327066ac1d8419ab00ff066ac144c19ab030d066ac1c7419ab0ca5066ac241419ab0317066ac0c4c19ab0353066ac0c3c19ab0677066ac129c19ab05d3066ac03cc19190cd381c18334e08b20cd381938334e0ec20cd3807f8334e0a260cd3838e8334e06a20cd382258334e03ee0cd381898334e0ba60cd3818b8334e191a0cd3806283292199f0c250667c1d84199f05130667c322c199f0bad0667c01d4199f03510667c112c199f02290667c0c4c199f05d30667c252c199f0b8d0667c327c062d0aad809a82ab6184a0aad866682ab607060aad822c82ab6064e0aad83b082ab619160aad807f82ab619920aad866182ab60a260aad818682ab606220aad83d082ab618520aad83cf82ab6119e0aad839a82ab603fa0aad837882ab6144a0aad81a582ab603f60aad802282ca2119f03830467c1164119f03270467c0c44119f07a10467c1b84119f0bad0467c2404119f0a630467c252c119f04450467c21f4119f08a90467c3294119f03530467c03d40a75073581c181cd608b20735819381cd60ec20735864581cd601fe0735828981cd60e3a0735822581cd60456073580fb81cd60ba60735864881cd6018a0c8c80fec04d403fb0c2500fec0e0c03fb045900fec0c9c03fb00ff00fec30a403fb0cd300fec333c03fb0c6100fec0abc03fb00a900fec209c03fb00f500fec02f403fb00c500fec039403fb0aad00fec1ef403fb04d100fec108403fb08cf00fec07fc03fb073500fec1e5c03f90ccf809a8333e184a0ccf83b08333e01fe0ccf838e8333e02d60ccf85918333e01660ccf805d8333e018a0ccf83348333e19a20ccf80fc8333e199e01f48669c04d419a70c250669c0e0c19a704590669c0c9c19a700ff0669c1e8419a7079f0669c052419a70cd3066ac335418c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6381938018e0ec2006386458018e01fe006382898018e061a006383d08018e0bce006384678018e0456006382258018e043a006384d18018e12de006382858018e062e006381148018e06160063843e8018e11520063845e8018e194a0063819c8018e01ea0063805d8018e01a6006385448018e00c600d981f58036601b2022380b78088e180603b6806cc0c9c01b3022f006cc318401b308af006cc154401b3043b006cc0364118d011d83ad804760e12011d852a80476026a011d8612804760706011d822c80476064e011d83b08047601fe011d861480476023a0223811b8088e064a022386308088e0446029d8602832fa046f075b011bc1c24046f0a55011bc1d14046f0383011bc1164046f) (ReplayFast.packedGroup 2 0x18f075b0063c1c24018f0a550063c0b44018f04590063c0c9c018f07a10063c08bc018f0c610063c3014018f0c4d0063c031c01b3068f006cc0e7c01b304d9006cc0e340b49006383ad8018e0e120063852a8018e18920063809a8018e184a006381c18018e08b2))))
def a0 : List (Nat × Nat) := [(49,0x1ac4aa80fe07803901c00af054027813a09904802100dc03a01800b805801e), (99,0x3ab1c0c1fc0f0072038016e0af05602a013c09d04c824010807c03b819005801e), (142,0x1ac4cba55407f03c01c80e005782a013c09d04c824010807101800b403c011), (254,0x65d2aa03f81e00e407002bc13c09c04c824010802e), (283,0x6b132e83f81c00a804e826412008403e81c40dc06101f00c005a011), (685,0x6b132f835013a09903f81e40e206101800b4052011), (1127,0x6b12fc83f81e00e407002bc15a09e04802101000710370178074030), (1576,0xd620e0056027813809004001fc0c205001f00ec05801e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d801f80a761962029d864f80a76062e029d818980a76045e029d828880a7615aa029d804783232045f030d0117c233c06a1022381c18088e08b2022381938088e08ea0223838e8088e08f60223828c8088e0446022f801e808be00de022f807a808be018a022f8646808be0bfa022f80c4808be175a03d08037c116400df0ca50037c01bc045f03170117c05ac045f03130117c3184045f0b5301a74088e0a32022381868088e08ea0223838e8088e02f6022380ba8088e175a022384678088e00720ca280c8c04740323038300c8c11640323032700c8c322c0323031900c8c0c740323036100c8c11840323000500c8c0e940323047500c8c07f40323071d00c8c09fc03230a2d00c8c30a403230b2500c8c0c340323031100c8c0644044707590111c00fc04470cb10111c2ca4044703170111c0d2c044703130111c324404470c970111c0c3c0447034f0111c02cc044704e902524064607060191822c80646064e0191823a806460e3a019180c88088e18c2022380b78088e0152022381e18088e018a022380cb8088e02ea0223801e8088e08c6022384cd813e2032f047500cbc00e414710191838e8064602d60191859180646018a019180c88065e02ea0197801e8065e00fe0b5080c8c00e40a8d011d800280476074a011d818c80476063a011d81b0804761852011d864580476063e011d84338047610d6011d84348047610da011d818d8047612e6011d818b804760626011d8187804760a4a011d808e80646184a019181a3806460ac6019181c98064608b2019182e3806460bca019180cb8064603220223853b8088e0166022385cc8088e03620223807e83182036300b300d8c0c640363031d00d8c2b3403630bad00d8c286408590191818b806460a32019180c8806c6037601b18186806c6171201b1848083222032f031900cbc0c74032f036100cbc0d1c032f039300cbc1794032f056300cbc171c032f045900cbc21b4032f0c2900cbc065c03630b9900d8c1a1418c1019786128065e10ce019784b98065e016e0197805a8065e01660197805e8065e14ee019780c88065e0d3e01b0808ec0014023b031f008ec0c6c023b0317008ec0c4c023b030f008ec1494023b0867008ec25cc023b0c8b008ec21b4023b03a5008ec0c64023b031d008ec09fc023b0a2d008ec0d84023b0461008ec30a4023b079f008ec07f4023b011d00cbc088c032f032700cbc1164032f0c5300cbc2684032f0cab00cbc3284032d022386458088e18520223818c8088e063a0223813f8088e145a022380028088e063e0223818d8088e062e022381898088e061e022382928088e06c2022382308088e074a022380fe8088e196e0223865c8088e0446022f8186808be171203528111c1464044705110111c2bbc0447008f064d407f60b7e01fd80b9807f6020a01fd8081807f601fe01fd82b3807f605fa01fd83a1807f60e8e08d4808ec21b4023b00d7008ec3114023b008f008ec02cc193100d7818f8035e063600d7818b8035e062600d781878035e10da00d7828c8035e095e00d782558035e069e00d785bd8035e16ca081a8002c1e84000b0c290002c1e7c000b0c8b0002c04d4000b07090002c3094000b0cc30002c144c000b0cc90002c3334000b03830002c11ec000b04590002c0c9c000b00ff0002c1d84000b01fd0002c1d14000b075b0002c3124000b0005006bc051c01af0059006bc016c01af094b006bc289401af06db006bc2f0c01af0149006bc25e401af00d7008ec0364023b022b008ec0d44023b0229008ec0c4c023b0295008ec306c023b0317008ec05bc023b087d008ec2394023b0c61008ec03dc023b0593008ec1aa4023b0133008ec24c4023b0155047f40366186e0b40806bc1c2401af0c49006bc1d6c01af0513006bc10bc01af021f006bc088401af0295006bc031c01af016f006bc2fd4076d00c781688031e0eb600c781938031e064a00c786308031e0d7200c782c98031e0e5a00c7809981f42000b07090002c07f4000b0c490002c1d6c000b01350002c3094000b0ccd0002c0e0c000b04590002c0c9c000b07610002c322c000b00ff0002c330c000b07a10002c30a4000b079f0002c0014018f06f10063c2104018f09850063c2894018f0bc30063c0524018f00630063c031c01af00d7006cc05bc01b30c1b006cc0edc01b3066501144035e108200d780a48035e0f3e00d784c28035e070600d7822c8035e064e00d7807f8035e0a2600d781928035e18c200d785268035e06a200d781148035e062600d783348035e194a03168063c0e0c018f04590063c0c9c018f07610063c03fc018f071d0063c031c01af00d7006cc02a40b4d00c781c18031e08b200c781938031e0ec200c7807f8031e064a00c786308031e180a0cbe8031c0e0c00c704590031c0c9c00c705130031c0c3400c703110031c08c400c7034b0031c21f400c708a90031c329400c700f5029d400160e12000580fe800161892000583ad80016026a0005861280016199a000581c18001608b200058193800160ec2000586458001601fe0005823d80016199200058661800160a260005838e8001618520005852a80016023a0005803180016000a00c780638036602de00d9817a80366076e00d9807a8036617f600d985a980872018f075b0063c1c24018f0a550063c322c018f03830063c1164018f03270063c03fc018f030d0063c1c74018f03250063c3184018f0c050063c01bc018f00f50063c19a4018f08e50063c0c5c018f0b8901a9401be194a006f85f1801be062e006f818980d3a000b075b0002c1c24000b0a550002c3124000b07450002c04d4000b0c250002c1164000b03270002c1d84000b0c8b0002c03fc000b05130002c1c74000b01490002c2eb4000b00750002c01bc000b06db0002c0874000b02290002c24ac000b0b8d0002c0c5c000b087d0002c3294000b00f50002c02cc000b00e50002c0fac000b00c70002c05bc000b04b50002c0edc000b08490002c2d9c000b0005006cc04c407a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f584f180bd6197202f5804a80bd6064e02f5822c82882053b05bf014ec05cc053b0105014ec040c053b00ff014ec159c053b0c63017e4088e10da0223818c8088e063a0223813f8088e145a022386148088e03220223801f8088e188a022380478088e01660c9880c8c0c7c0323031b00c8c0c5c0323031300c8c0c3c0323086d00c8c21a40323031900c8c0c7403230c2900c8c1464032304ab00c8c15340323034f00c8c2e0403230cbb00c8c2db4032300c500c8c206c0323092100c8c190c0323007f0630404760632011d818e8047604fe011d851680476000a011d81b08047608c2011d8614804761916011d81d280476023a0191823a806460e3a019180fe8064603220223811180a760eb2) (ReplayFast.packedGroup 2 0x2f5818f80bd6063602f5818b80bd6062602f5818780bd610ce02f5818c80bd6063a02f5813f80bd6145a02f5800280bd606c202f5861480bd60f3e02f5864580bd60a3202f5825580bd60a9a02f5818680bd6134202f5849580bd606a202f5865b80bd6129602f585d680bd606a6))))
def a1 : List (Nat × Nat) := [(2,0x32e95501fc0f0072038015e09e04c824010802e), (49,0x1ac41fc0f007203801740b6057827812008404001c40dc05e01f00e806001e), (55,0xeac7032e885c01fc0f0072038015e0a804f024010808003881b80a0030), (99,0x76b07f03c01c80e006a02d815e0ad04f027413209004201f00e206e02f00f806e032), (107,0x35819741c00a804e026012008003881b80c205e01800b4040010), (108,0x7803901c00de06a02c015e0ad0548264120084), (142,0x1974aa80fe07803901c00af054027813809004200c005c01f), (200,0x1ac0cba0fe07803901c00af054027813009004202000e206102f00c005a010), (203,0x35885801f80e0040014003e01d), (216,0x65d2fd15502220e407002bc15008404001fc0e2064030015006002c010007c022004), (254,0x1cfc1fc0af05002040e2061), (273,0x1ac0cba55407f03c01c80e005782a013c098048021010007103080c005a01f), (279,0xd625fa2e883f81e00e407002bc13c09004202000e206e02f00e806002c), (334,0x39f83f81dc0e4070035013a08e04202040e2061), (378,0xd6065d2aa03f81e00e407002bc13c09004202000c203001700b003e010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f822c80e7e064e039f807f80e7e0e3a039f83d080e7e0f3e039f837880e7e144a039f859280e7e164e039f818680e7e02d6039f818880e7e188e039f81a580e7e15860cb281c6c30a4071b047501c6c0c64071b031d01c6c09fc071b0a2d01c6c1d64071b003f01c6c327c071b0cb101c6c2b3c071b034b01c6c0c44061902fd823a80bf6070602fd822c80bf6064e02fd807f80bf60f4202fd83cf80bf60de202fd851280bf6130a02fd80a080bf6063202fd818e80bf604fe02fd851680bf6185202fd823b80bf6071602fd814480bf6037602fd809e80bf6007a02fd80be80bf605ea02fd801c80bf6086202fd860b80bf6062e0312817ac329405eb00f5058c40a2608b20289819380a2601fe0289842080a2602920289807980a26018a0289831c80a2608fe0289848280a2610120c468111c0304044708410111c0524044700050111c0c640447031d0111c0d8404470c8b0111c219c0447086b0111c21a4044709730111c088c05130c250144c0d1c051305630144c2434051303930144c11640513016f0144c179405130c470144c07140513016b0144c304c051305190144c152405130acd053b4088e10c6022380028088e0f420223818c8088e063a022381b08088e08c2022383cf8088e19160223811180a2603fa0289814e80e92044708670111c25cc04470c8b0111c21b4044700c10111c2104044701490111c1e7c044709850111c0c640447031d0111c09fc04470a2d0111c0014044702230144c0bd40513003f0144c0e3405130cab0144c0bf4064d022384368088e18520223811180a26007e0289855480a2615fe02898059832620447031f0111c0c6c044703170111c0c4c0447030f0111c21b4044708690111c0c640447031d0111c09fc04470a2d0111c30a40447038b0111c12ac0447054d0111c2e0404470cb70111c32e4064d011d8257804760716011d82558047614ea0c9c8060c0c640183031d0060c09fc01830a2d0060c001401830c290060c322c0183011d0060c0304044704750111c1c74044702230144c0a24073f075901cfc00fc073f0c9f01cfc0c5c073f031301cfc0e7c07bb051701eec0f7407d704eb01f5c02cc07ad03dd818980f7608ea03dd801f80f76070603dd822c80f76064e03dd807f80f760e3a03dd821e80f76085a03dd846780f760dc203dd856180f76129603dd865980f7606a603dd81c88318207af047501ebc0e0c07af045901ebc0c9c07af00ff01ebc1c7407af047b01ebc140407af04db063040e7e08ea039f81c180e7e08b2039f819380e7e01fe039f81a780e7e195e022e8144c11d4051303830144c1164051303270144c03fc0513071d0144c11ec051303190144c0c740513027f0144c28b405130c290144c14640513030d0144c01bc051300f50144c0314051301bb0144c00f40513017b0144c1b64051308cf0144c0c4c05130b19018b4088e08ea022381c18088e08b2022381938088e01fe0223838e8088e08f60223818c8088e063a0223813f8088e145a022386148088e164a022380378088e01660223811180a260eb20289801f80a2618220289840880a26062e0289818980d3a04470c290111c0e0c0447047b0111c11d40447071d0111c1164044703270111c03fc04470b250111c01bc044700d30111c0314044700f50111c0514044703190111c0c740447027f0111c28b4044701bb0111c04f40447003d0111c1534044708930111c05e40447030f0111c0a4c044703130111c0c5c0447087d0111c22a404470b190111c32d40447017d0111c0e2c044706ed0111c0b54044707170111c185404470c930111c14f4044703290111c0434144501bb823a806ee070601bb822c806ee064e01bb807f806ee0e3a01bb8490806ee05d601bb80d8806ee062e01bb8189806ee061e01bb8255806ee0b7601bb803f806ee01060c6080d8c11d40363071d00d8c0e0c0363045900d8c0c9c036300ff00d8c211c0363087d00d8c2d6403630ae1063040306023a00c1818c80306063a00c1813f80306145a00c180028030606c200c1861480306191600c1818f8030610ce00c184358030610d200c1843680306063600c184b980306062e00c1818980306044600c1861280306068e00c182b180306072600c1822c803060b8e00c182f280306038a00c18060806c6037601b1801d806c603620a7680ddc322c0377045900ddc0e4c037705e500ddc07140377031f00ddc0c6c0377031700ddc1e7c0377051900ddc06ec0513030d0144c26840513092b0144c01bc05130bad0144c252c051300f50144c19dc06a501c5807d8071601fa0c608060c0514018303190060c0c74018303610060c0d1c018303930060c1794018305630060c171c018304590060c30940183031f0060c0c6c018303170060c0c4c018308670060c25cc0183086d0060c21a40183086b0060c218c0183027f0060c28b401830c290060c2274018300b90060c03d4018300b30060c02ec018300bd0060c0304038b0cb900e2c2c1c038b030d00e2c0d3c038b052b00e2c0d4c038b0b6d00e2c13ac038b01c50144c206c051300ab0144c0a24073f013d01cfc0e7c07af007701ebc1eb407af0a1f063040e7e0f2e039f838c80e7e0e2e039f80a280e7e0e8a039f83cf80e7e0382039f816a80e7e1416039f830a80e7e14b6039f829e80e7e065e039f84a980e7e0e62039f808680e7e0cfa039f83c380e7e001a039f82e580e7e02b203d68144c3094051302a10144c0a24073f02a701cfc01dc154d0289838c80a26184a028984b980a2603820289816a80a2618d20289830a80a26079a0289819780a260512039f814680eaa044708670111c25cc04470c8b0111c21b4044708630111c0474044703190111c0c740447027f0111c28b4044700050111c1e84044703610111c11840447079f0111c0a740447022301cfc0bd4073f003f01cfc0e34073f0cab01cfc0bf4064d038d828b80e3614ee038d804780e3615a2038d84fa8292a05fb031f017ec0c6c05fb079f017ec32a41341) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x22f818b808be0626022f8187808be0a1a022f81c6808be073e022f811780d0e068603dd828780f76061603dd81ee80fae01ea03eb806280fae0bfa03d081eec0c5c07bb003f01eec03fc07bb071d01eec30d407bb043f01eec0c4407bb035301eec0d2c07bb0a8f01eec03b4153d0343818980d0e0f3e034384c280d0e061a034381a880d0e06a60343855b80d0e072203288117c0c4c045f04750117c0bf4045f003f0117c0e0c045f04590117c0c9c045f00ff0117c1c74045f08410117c0524045f079f0117c2614045f03190117c0c74045f027f0117c28b4045f0c290117c145c045f03430117c0c34045f03510117c08bc07bb035301eec30d407bb00b9054740e7e08ea039f801f80e7e0706) (ReplayFast.packedGroup 2 0x306000a00c183d080306063200c1818e8030604fe00c18614803060f3e00c182f380306191600c18516803060182022383788088e1082022384c28088e144a022380a48088e0446022f81c1808be08ea022f822c808be0e3a022f8193808be01fe022f817e808be0eb2022f801f808be193e))))
def a2 : List (Nat × Nat) := [(96,0x65d2aa03f81e00e407002bc13c09004200c005c01f), (142,0xba455407f03901740b6057827013009004201c40dc061017008003e010), (216,0x1ac4cbe16007f03c01c80e005782781200840388178060020), (221,0x6b135785801fc0f0072038015e09e04c024010807102f00c0040010), (226,0x3b583f81e00e407002bc13c09004202040fe071), (324,0x7030b083f81c80e005782a413c09004201c40dc06102f00dc06001f), (378,0x32f83f81e00e407002bc13c09004202000fe07103700ec06001f), (491,0xd6217007f03c01c80e0057827812008403881b8060029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99301c6c2cac071b08ab01c6c18f418c1011d828c80476061a011d8188804760706011d822c80476064e011d81c58047600f2011d808e80e36053e038d800b80e360722038d863080e3602de038d856c80e360b5e038d81a580e36093a038d826980e36019a099a808ec12ac023b017d008ec0c3c023b0313008ec0c5c023b08a9008ec22f4023b0b19008ec03b4161900c18002803060f4200c1818c80306063a00c181b08030608c200c183cf80306191600c18431803060182011d80fe80476053a03a48060c322c018300010060c30a4018300050060c051c0183094b0060c1e840183079f0060c2894018300c1008ec0164023b003f008ec21ac023b0867008ec0474071b019f01c6c10fc071b0bad01c6c0b5c071b045901c6c0c9c071b086701c6c21ac071b0c8b01c6c30a4071b000501c6c0004071b014701c6c252c071b07a101c6c1e7c071b0a2501c6c0304071b003f01c6c0474071b005901c6c067c071b043f01c6c2eb4071b02d701c6c1164071b005b01c6c10f4071b084101c6c179c071b030d01c6c143c071b097301c6c0c7c071b031b01c6c1c74071b038d01cfc2adc073f032901cfc292c073f039101cfc0254073f085301cfc278c0695038d801f80e360632038d818e80e3604fe038d851680e3606fe038d84fd80e36012a0c9a816bc25cc05af0319016bc0c7405af0361016bc288405af009505204067e063e019f818d8067e062e019f84338067e0632019f818e8067e04fe019f85168067e06c2019f81888067e06a6019f81a58067e0c46019f86608067e012a019f81938067e08b20a20808ec322c023b0001008ec30a4023b0005008ec051c023b094b008ec1e84023b079f008ec2894023b00c1008ec016c023b0059008ec00fc023b031f008ec0c6c023b0317008ec0c4c023b0867008ec25cc023b0319008ec0c74023b027f008ec28b4023b0361008ec1184023b0517008ec0c34023b09a1008ec0d44023b034f008ec0d4c023b0cc1008ec1664023b0073008ec0c9c023b0095008ec1164023b0a85008ec2a6c023b01d7008ec2adc0acd00c1818f80306063600c1818b80306062600c181878030610ce00c184b98030610d200c1843180306063200c1818e8030604fe00c18516803060f4200c181b08030608c200c183cf803060a3200c181c580306095600c182a680306061a00c1808e80306062200c1814e80306069600c182cc8030600e600c1804a8030601da00c18510803060cee00c1819381162000300050000c0c640003031d0000c0d8400030c290000c1e7c00030c8b0000c03040003000100cfc3094033f034700cfc11d4033f024300cfc0684033f045900cfc0c7c033f086700cfc21ac033f086900cfc203c033f01c500cfc0c6c033f080d00cfc0c5c033f031300cfc0c3c033f019f016bc03d405af00b3016bc29dc05af013d016bc002405af04f5016bc1d1405af02d701c6c08bc071b022701c6c1bbc071b084101c6c2354071b014901c6c2fdc17b902d7823a80b5e063e02d7818d80b5e062e02d7828980b5e045a02d784d080b5e171202d785d680b5e0cee02328117c2db4045f085d040d4067e0632019f818e8067e0ac6019f82e38067e06c2019f81a38067e08b2019f81218067e038a019f823a8067e10da019f82898067e1852019f844e8067e00de019f861a808b2000300c10000c144c0003030d0000c001400030c290000c1e7c00030c8b0000c08bc000303830000c1164000303270000c03fc000307610000c067c00030001016bc011405af0047016bc073405af04a9016bc0c3c05af0313016bc0c5c05af087d016bc22a405af0ca5016bc03d405af00bb016bc02f405af00d3016bc0bf405af044b016bc0b5c071b01d901c6c2104071b098501c6c0524071b053b00ee40bf6194a02fd807a80bf6070602fd822c80bf6064e02fd85d680bf611ca08ce816bc12a405af030f016bc0c4c05af0317016bc22f405af047b016bc0e0c05af0293016bc0b5c05fb01dd017ec0bf4071b063301c6c121c071b037701c6c22ec071b0425046340bf6095202fd818780bf6062602fd818b80bf610e202fd845480bf600c601de816bc0a4c05af08bd016bc108c05af0671016bc0d8c05af08c7016bc002c05af004f01d54018e0dda006381c18018e08b20063838b8018e05aa0063830a8018e0a7a006380868018e14460063847d8018e0652006382198018e013e04b28000c0e0c000304590000c0c9c000307610000c03fc0003071d0000c144c0003030d0000c1e840003079f0000c0b5c000306f10000c2104000309850000c2894000301490000c018c000302fd0000c0c5c000303130000c0d4c0003030f0000c12a4000303430000c2a940003083f0000c04b40003075f0000c0004071b035101c6c0bec071b0109045940d0e01fe0343838e80d0e01d20343805982a7a05fb08bd017ec2034193d02d781c180b5e08b202d7819380b5e08f602d7828980b5e00de02d7805980b5e018602d7855280b5e157e02d7818b80b5e062602d7818780b5e069e02d78001812a2033f038300cfc1164033f032700cfc1d84033f0c8b00cfc03fc033f047b00cfc1c74033f051300cfc0c34033f07a100cfc1e7c033f04ad00cfc05dc033f0cc700cfc0674033f030f00cfc233c033f06eb00cfc1bb4033f05cd00cfc0c4c033f019b00cfc2104033f06cb00cfc0c5c033f029300cfc2db4033f006f00cfc22a4033f087100cfc3314033f019f016bc212405af00c5016bc0ce405af0185016bc1e5c05af066b016bc17ac05af04f9016bc04f405af053f016bc056405af0087016bc121405af0325016bc0b5c0d11022f83d0808be0632022f818e808be06c2022f8230808be0f3e022f818f808be10c6022f8433808be10d6022f818d808be115a022f818b808be0626022f8187808be0952022f8256808be008e022f8406808be14ee022f8047808be0166022f8111808be03fa022f814e80e92044700470111c1c74044702eb0111c191c044703c30111c1d9c1035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x39807f800e608f60039838e800e60f42003983cf800e6028e00398512800e61296003981c5800e600f20039808e800e6027a0039801c805f6007a017d82a6805f602ea017d80be80e46061e039183a280e46052a0391818980e46062e0391843e80e4616320391819e80e4601e20391807a80e4601ee0391865380e4608920391837780e4611aa039181c680e4608960391816980e46156e0391835680e460302039181db80e460b6a0391806480e460ad6039181e380e460b660391830780cca071b032701c6c03fc071b0b1901c6c03e4071b00f501c6c03c4071b00ef01c6c0a54071b007901c6c1c74071b07a101c6c1e7c071b014701c6c2894071b094b01c6c0144071b02a701c6c0f1c071b) (ReplayFast.packedGroup 2 0x8ec0c44023b003f008ec1d64023b0383008ec1164023b0327008ec03fc023b071d008ec0c64023b031d008ec09fc023b0a2d008ec30a4023b0317008ec0d2c023b0353008ec01cc023b0ac3008ec2c0c023b0cb3008ec2c14023b0c61008ec1824023b00ed024a400e607060039822c800e6064e))))
def a3 : List (Nat × Nat) := [(0,0x32e95501fc0f0072038015e09e048021006002e), (28,0xd6255407f03c01c80e0057827813009004201c40dc06102f00c403e010), (49,0x1ac42f00e406a02ec16e0af04e82100fe0710308150074029), (96,0xd6065d2aa03f81e00e407002bc13c090042018405c01f), (142,0x1ac4cbc65d2fc95501fc0f007203801740b60578278120084038818403e011), (207,0x3581974bf255407f03c01c80e005d02d815e09e0480210100071010007c032011), (273,0x35819742e016004001c40dc06102f00c0032011), (279,0x6b032e844010007103700c005a02900c804401c008), (363,0x1c08cba55407002000a803e010007c032004), (382,0x6b132f97e41fc0f0072038015e0ad04f024010808003881b80bc030), (417,0x70308881fc0e206101f00ec06e030), (454,0xed665f07f03c01c80e0057827812008403881b80c203b01b80c405a01f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7090041c0c34010703110041c21d4010703170041c0c4c0107015f0041c0d2c010706eb0041c1bb401070aaf0041c1b6c0107053b0041c1bc4010706c90041c03d401070a0d01a7400e608ea003982e9800e6095e00398646800e6012a049e8002c1464000b030d0002c11d4000b00ff0002c21d4000b03170002c0c4c000b030f0002c01dc000b00790002c0e2c000b0aaf0002c2614000b05d30002c12bc000b034f0002c3234000b00c50002c2834000b092b0002c2e8406a10001818c80006063a000181b0800061852000183cf800061916000183d0800060002000580a380016129600058512800160072000580028020e184a008381a38020e08ea008381218020e0ac6008380d08020e04660083811c8020e08b2008384358020e10d2008384078020e038a008382e38020e00b20083802d8020e052a0083814f8020e00ea008380608020e033e008381168020e044e008380788020e01ee0083822d8020e07e6008381008020e156e008383568020e0482008382eb8020e0a7a0083820e8020e02660083840f808f2000b00390002c144c000b030d0002c1e84000b079f0002c0004000b01470002c2894000b094b0002c001401070c290041c322c0107071d0041c042c010703830041c1164010703270041c03fc010707610041c05dc010700590041c016c010701cd0041c011c010701db0041c0774010701df0041c0c5c010703530041c0304010700f30041c13e4010709e50041c16ec0107007f0041c020c18c101df84728077e01e608d080eec052403bb0bad00eec2104043901db82898076e061a01db81888076e045601db81a58076e046201db85d68076e10fa01db84548076e11a201db807982a22039b038300e6c1164039b032700e6c1d84039b0c8b00e6c03fc039b047b00e6c1c74039b051300e6c1e84039b079f00e6c2894039b094b00e6c12a4039b01dd00e6c077c039b01db00e6c0764039b030f00e6c0a54039b007500e6c0b4c039b0ba900e6c1bbc039b031300e6c0304039b031700e6c03c4039b00f300e6c03d4039b00f700e6c21f4039b033d00e6c0704039b013d00e6c0114039b07b300e6c073403cb0ab700f2c1ab403cb032900f2c0edc03cb05b500f2c032403cb056b00f2c0f1c03cb05b300f2c183c066501c181c18070608b201c18193807060ec201c185648070615c20c6080bbc0e0c02ef045900bbc0c9c02ef076100bbc03fc02ef047b00bbc1c7402ef031900bbc0c7402ef0c2900bbc12b402ef017700e0c06740383038b00e0c0c3c0383007500e0c0a540383031300e0c03040383031700e0c03c4038300f300e0c21f4038304f900e0c23440383008d00e0c067c038308ab00e0c266c038300dd00e0c115c03830c6100e0c0a6c0a45019f814f8067e003608ee8085c144c021701470085c1e84021703190085c0c74021703610085c11840217079f0085c0c7c021708630085c0c6c021703170085c0c4c0217030f0085c12b4021700590085c016c021703510085c0d3c0217010b00cfc07f4033f029d01d24042e175a010b818f8042e0636010b818b8042e0626010b81878042e095a010b82548042e008e010b82898042e061a010b84a58042e06a6010b81888042e0f42010b83cf8042e144a010b81a58042e0632010b818e8042e10d6010b84568042e10d2010b847c8042e10ce010b838e8042e023a010b80488042e01e6010b80688042e033e010b81938042e0b36010b81408042e021601c18122807060cca01c18324807060a5201c181f880bea021706ef0085c0b4c0217007f0085c0e3c0217033f0085c042c0383095f00e0c22840383012d00e0c1314047d019f818c8067e063a019f86148067e01820a8a808ec011c023b0319008ec0c74023b0361008ec249c023b0ad1008ec2884023b007f008ec27d4023b056501c94030605ee00c1824a83182007307a1001cc1e7c00730001001cc051c00730a25001cc252c00730005001cc0c640073031d001cc0d840073027f001cc30a400730c8b001cc28b4007300390060c3094018303470060c11d4018303930060c1164018308670060c21ac018308690060c1794018309730060c0714018300c1008ec00ec023b0059008ec067c023b030d008ec10fc023b0bad008ec04740383026d00e0c05f4038300ed00e0c0d9c03830a1f0630405f6091a017d81e4805f60fde017d800a81862023b0319008ec0c74023b027f008ec28b4023b05ab008ec32e4023b00ed04094030608ea00c1818f80306063600c182b1803060b8e00c181b080306068e00c180e080306071600c182d78030600ee00c1833b80306053e00c1800b8030601da00c1847780306079e00c180158116a00730319001cc0c740073027f001cc28b4007307a1001cc1e7c00730001001cc051c00730a25001cc252c00730005001cc30a400730c8b001cc1c74007300c1001cc0e0c00730459001cc0c9c007300ff001cc00e4023b003f008ec0164023b005b008ec05f4023b011d00f2c22a403cb08bd00f2c234403cb009500f2c03cc03cb0b0d00f2c2cf403cb0b1900f2c052411c1011d80be80476007e011d81c18047608b2011d81938047601fe011d838e804760b92011d83d0804761852011d808e80796061a01e5821e80796087e01e58377807960dbe01e585d68079605a601e580f2807a6069601e98561807a6194601e98659807a60a2201e98192807a618c201e9855b807a60d0201e98152807a600fe01e98525807a6159601e9804a8278a03cb0bad00f2c179c03cb050f00f2c00fc03cb038300f2c116403cb032700f2c0c6403cb031d00f2c09fc03cb0a2d00f2c1e8403cb079f00f2c2b0403cb043700f2c199403cb037f00f2c2cdc03cb00950646405f6007e017d81c1805f608b2017d8193805f601fe017d838e805f61852017d828b805f6061a017d808e805f610fa017d8454805f6117a017d8438805f602fa01e585618079600ee01e586598079615920c6080bec079402fb01e900bec2eb402fb0a8900bec03b41619) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8750002c0c5c000b03130002c0c3c000b07a50002c1ea4000b0a150002c245c000b06e30002c1e7c000b05190002c0c34000b03110002c001401070bd30041c1534010708510041c0d3c010706790041c0254010700c50041c28340107092b0041c0d44010709cd0041c0d2c0107007704f1400160a32000583d2800160f52000585098001608ea0005807f8001610ea0005818b80016062600058187800160e9a000583be800160efe000583cf800160e12000580028020e0072008383ad8020e05a2008380418042e0e8a010b816c8042e0f82010b82e48042e0e32010b84c28042e1712010b84f98042e1186010b81a78042e141a010b80aa8042e090a010b80628042e02b205e28041c1d6c0107) (ReplayFast.packedGroup 2 0x21708750085c0c5c021708b90085c051c0217092b0085c2a640a210083845c8020e08ea0083801f8020e07060083822c8020e08f6008383d48020e0f4a008380af8020e00b20083832f8020e164e008382208020e02d6008381968020e18860083840a8020e016604708002c22e4000b04750002c03fc000b))))
def a4 : List (Nat × Nat) := [(0,0x1974aa80fe07803901c00af04f024010802e), (2,0x32e95501ca0e0057827812008403f81c40dc05e02800b803e010), (28,0x6b12e915501c00d404f027012008002f01500a003e00f804001c004), (65,0x32e95501ca0e004001c40dc05e016807c02200e), (96,0xed617e07f03c01c80e0057827812008404001fc0e206e02f00f8076037), (133,0x19741ca0b104e02000c205e01700b0040011), (142,0x35819742c00e004f02000c205e0280078032011), (190,0xd5e5d008f03800c005e02a00f807602000f806401c004), (207,0xeac70335783901c00b604001fc0c805701f00dc064019), (224,0x6b132f85801fc0f007203801a80af04f0240108080030814007c020), (238,0x7202bc13c08401f80b005001e), (239,0x65f04001fc0c205001f00ec040019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4928100c0164040307210100c10f404030c450100c02cc040303c50100c0f0c040309050100c02840403009b0100c02940403045d04144001600020005818a80016062200058186800160a9600058289800160eae000583d08001619160005828c800160e42000582f3800160a1e000583cf8001608da000583a980016000a0201822c80806044e020181be808060402022d840e808b6087e022d84a5808b6144a022d85d6808b6086e022d821c808b6053e022d800b808b61586022d814a808b60b52022d83f1808b6093a022d804a808b601da022d8160808b60196022d81e8808b608be022d846f808b60b2a022d83f980d72040307530100c1d5c040307590100c0c440403079f0100c01640403065f0100c0804045b01410116c2104045b01e90116c0524045b001705c24089e08b2022783a98089e0eae022783d08089e0eb2022783908089e062a022781888089e061a022783cf8089e026a022783848089e044e022d840e808b6087e022d84a5808b6144a022d836f808b6175a022d82e4808b6086e022d821c808b61586022d8116808ce00b60233821e808ce14d202338314808ce05a60233829e808ce021e02338356808ce1096023382ac808ce0a220233809f808ce11ea0233840c808ce0b1e023382aa808ce08d602768116c1d5c045b05e70116c143c045b030b0116c1d64045b01db0116c2d54045b05110116c211c045b08c50116c1b3c045b058f0116c00c4045b04290116c20841051022783a98089e0eae022783d08089e0eb2022783908089e062a022781888089e061a022783cf8089e00b20227832f8089e0402022783788089e1082022785128089e02920227821c8089e03b6022782888089e118a022780078089e006204928100c0164040307530100c1c840403043d0100c3114040300e90100c02cc040304650100c0f14040303c30100c02840403009b0100c149c105100058645800160ea60005800080016062a0005818880016061a000582a5800160a26000583ab800160bce000582878001606160005828c800160e42000580f28001600b2000580028080606fa0201858380806011e0201805980806124e020181e18080600fe020180548318203cb0c8b00f2c1d4c03cb031500f2c0c4403cb030d00f2c152c03cb051300f2c1d5c03cb07a100f2c146403cb075900f2c1c8403cb079f00f2c207403cb043f00f2c252c03cb0a2500f2c2eb403cb043700f2c10e403cb00c100f2c03b403cb00e900f2c2c1415410005809a800161916000583a98001600020005818a80016062200058186800160a9600058289800160eae0005828c800160e420005802c8001603420005838d800160de2000580028079617ca01e58622807960f2e01e5828880796105e01e580478079605a201e584938079602aa088280d0c1d4c0343031500d0c0c440343030d00d0c152c0343051300d0c1d5c034307a100d0c14640343072100d0c1e7c0343094b00d0c2894034305f700d0c10dc0343043900d0c076c034300c100d0c1444034300ed04624001619160005818a80016062200058186800160a320005802c80016028a0005809a800160ea600058390800160e36000583788001617ca00058622800160a220005841780016011e000583a28001605a2000581758001602b204848000c322c00030c290000c0004000b08750002c1e94000b07a90002c22e4000b09170002c0c5c000b09110002c2654000b0a150002c0e0c000b04750002c0c4c000b04590002c0c3c000b03270002c03fc000b000500d0c144c034304ad00d0c20340343017700d0c2f4c034304a900d0c0d3c0343004700d0c19e40343008f0274405de0a260177843a805de062e01778189805de0e9a01778371805de0efa017783d4805de0f3e01778384805de02ee01a184958068606a201a1836f80686139a01a18359806860eb601a1816880686171201a182e480b6202ef070900bbc21d402ef031700bbc0c4c02ef030f00bbc12b402ef051300bbc11d402ef074d00bbc1df402ef07a900bbc1e9402ef014500bbc042c02ef013d00bbc174c02ef074500bbc0b4402ef02d900bbc121402ef015900bbc05dc034306f100d0c27b4034306db00d0c1bb40b91017781a7805de110601778506805de02aa0177806280f92021700590085c0e0c021704590085c11d40217047b0085c1ea4021707a50085c057c0217065f0085c08ec021708770085c205402170c430085c02cc08e10005845c8001608ea0005807f8001610ea0005818b800160626000583d2800160f520005850a80016122e00058371800160f3e0005850980016000a010b801f8042e0106010b8085805de17a6017780bb806860a2e01a1833c80686012a01a1804780686161a01a182758068603d201a18216806860dc201a184e680686069601a1803b8278a02ef047500bbc00fc02ef00ff00bbc0e0c02ef045900bbc21d402ef031700bbc0c4c02ef050500bbc1b8c02ef015f00bbc0c3402ef092b00bbc0d4402ef034f00bbc0c4402ef09cd00bbc016c02ef034b00bbc01dc02ef0ac300bbc2e7402ef0cb306214042e007e010b807f8042e0f4a010b83d48042e142a010b848b8042e1172010b843a8042e02be010b83cf8042e0342010b80e68042e02ee010b80858079603ca0201802d8080603d2020181a580806158602018229808061246020180768237a03d3031100f4c10dc03d30985021e40796007e01e5843a80796062e01e5818980796117201e580ed80796174201e581a880796153205108085c00fc021701470085c042c03b7075b0642407360a7601cd807682c320343070900d0c00fc034300ff00d0c21d40343007700d0c01e40343017700d0c0d2c0343031100d0c2e3c0343081d00d0c10fc0343075b05d0405de10ea0177818b805de0dc6017780bb8068606a601a1821f806860dc209cc80bbc21d402ef031700bbc0c4c02ef08b900bbc1b8c02ef077f00bbc261402ef096f00bbc042c02ef09cd00bbc0d4402ef04fb00bbc2a640a21) (ReplayFast.packedGroup 3 0x7210119c0c34046701350119c08cc0473005b011cc10f404730a69011cc18a40473053d011cc043c047306ad011cc103404730559011cc144404730131011cc00940473058f011cc155c04730089013c408ce0e12023383ab808ce0eb202338390808ce061a023380ed808ce0a2202338247808ce00620233805c808ce1716023380b180f12045b03150116c0c44045b030d0116c144c045b07570116c1e84045b07590116c1c84045b05e70116c143c045b079f0116c0164045b065f0116c0804045b01410116c1bc4045b08410116c07a4045b0a250116c0524045b04390116c089c045b05110116c076c045b037d0116c16ac17090227802c8089e0eae022783ac8089e091e022780078089e0062))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x233840e808ce087e023384a5808ce144a023385d6808ce086e0233821c808ce052a02338119808e606fa023982d5808e6053e02398430808e614ea023983f1808e6087a02398288808e600d20239804a808e60dde0239855b808e600c202398493808e60c8e0239809f808e600fe02398450809d20467043f0119c1b7c046707570119c1d640467) (ReplayFast.packedGroup 1 0x8ce064e0233818a808ce062202338186808ce0a26023383ab808ce0f42023382f3808ce0a1e023383cf808ce045a))))
def a5 : List (Nat × Nat) := [(0,0xcba55407f03c01c00af04f024010802e), (2,0xd6055407f03c01c80e0057827812008404001fc0c202e), (133,0xd62554072838013c08003881b80a802d010007802200e), (187,0xd62554072838015e09e04c824010808003881b80bc05402800b803c00e), (208,0x76b32e03f81e00e407002c015e09e04c824010808003f81c40c2030), (230,0xd6255404202000fe06e03201780a803e01b808003e004), (237,0x27413208003081780a003e018008003e011), (242,0x3b59970afc0fe07803901c00af04f024010808003f818405c02c), (244,0x634057823806c028), (256,0x3b51ac0bf055405402000e206e02600b4040011), (275,0x7103080f807602d010007c03a011), (278,0x1da8d6065c2aa039015e09e04202000e206e03080b4040011), (281,0x3581970aa80fe07202bc13c08404001f80e206e03080b8040011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3011cc211c04730b7f011cc28fc04730435011cc17dc0473053b019a400960eb20025832f8009600b2002580a2800960e420025821e8009615fa00258047800960166002585bf80096141a0025819a810d2000b00010002c0c54000b03110002c0c34000b05130002c0794000b05190002c1e7c000b0c8b0002c1e84000b00050012c3094004b08dd0012c00ec004b0025011cc002c0473081d011cc10fc0473094b011cc289404730bad011cc10dc04730439011cc218404730017011cc0a5404730a75011cc10f404730813011cc1444047306ad011cc00cc04730071011cc14f4047309e7011cc04240473032f011cc0eb40473093b011cc009c04730143011cc04b40473093f011cc0a640c75000b818a8002e0622000b81868002e0a32000b801d8002e026a000b83d08002e0e42000b83cf8002e00b2000b85848002e0042000b80188002e0096000b80298002e0016023984a5808e6144a0239821b808e60872023984f38188a004b03150012c0c44004b030d0012c144c004b05190012c3094004b003b0012c1e84004b079f0012c00940473081d011cc10fc0473094b011cc289404730437011cc10e404730295011cc29d40473006d02884079614ce01e583aa80796064e04588036c005c00db029f0036c1e8400db079f0036c289400db094b0036c172400db0bad0036c1b7c00db003b0036c1c8400db08610036c204c00db043d0036c01a400db00b90036c1bbc00db02d30036c1ab400db00610036c14f400db013f0036c103c00db08a10036c058c00db08f50036c0f1c00db016503e240096184a0025809a800960f4200258390800960f3e0025802c80096161200258059800961802002585fe800960e8e00258529800960ea200258631800960e86002581d282352000b05e70002c0004000b03150002c0c44000b030d0002c143c000b030b0002c322c000b05190002c1c84000b05130002c1d5c000b054b0002c0094000b00050036c0e0c00db047b0036c116400db03270036c079400db01450036c016400db0b250036c2c9c00db01a10036c05ac00db06f10036c318400db043d0036c2bf400db00b305a94009600020025818a80096062200258186800960a9600258289800960eae002583d0800960bce00258287800960a32002583cf800961916002580b980096020a002580818009601fe002586308009604720025840e80096087e002584a580096144a0025836f80096175a002582e480096086e0025821c80096052a00258012801b606fa006d82d5801b610c2006d814f801b614ea006d83f1801b6087a006d8288801b600d2006d8377801b605a6006d855b801b600c2006d813e801b6027e006d8358801b6114208f48012c10fc004b06df0012c1d5c004b07590012c0c34004b01350012c1c24004b0c490012c1444004b048f0012c009400db058f0036c0aa400db00310036c01c400db006d011ec2d74047b0143011ec10f4047b0a69011ec156404f10239818a808e6062202398186808e60a9602398289808e60eae023983d0808e60a3202398390808e60bce02398287808e60f3e0239802c808e60466023981be808e6160e02398010808e6006202398025808e600a602398005808e6129602398512808e6086e0239821c808e613ce06228005c179c0017030d0005c143c0017037d0005c1464001700590005c1c6c001706f10005c10f4001706070005c0a84001702930005c0f84001703df0005c02bc0017013f0005c0de4001701430005c0eac0017051f0005c1cec0017000b011cc0a640cdd0233802c808ce02e6023383d0808ce062a02338188808ce061a02338289808ce0eb2023383cf808ce0e1202338624808ce0a2202338007808ce092602338029808ce0466023984a5808e6144a0239821c808e60be602268119c0c34046701730119c1c2404670c490119c1444046702ad0119c003c046701350119c0164046700ff0119c040c046701050119c1e84046707210119c1e7c0467071b0119c1bc404670be90119c10f4046703610119c166c046704df0119c1184046701650119c1e04046700a50119c07f4046705670119c12c40467033b0119c1d24046708730119c0ba404670c5b0119c0ed4046703310119c21e40467072505ec4001600020005818a80016062200058186800160a9600058289800160eae000583d0800160bce00058287800160a32000583cf80016191600058002808ce0466023983b5808e60eda02398483808e60472023d840e808f6087e023d84a5808f6144a023d85d6808f6086e023d821c808f6047a023f81be808fe0b56023f8430808fe14ea023f83f1808fe087a023f8288808fe012a023f855b808fe124e023f803f8159a047b043f011ec1b7c047b0907011ec1d5c047b0721011ec0c34047b0135011ec0214047b005b011ec10f4047b0a69011ec18a4047b04b1011ec14f4047b06ad011ec1034047b0511011ec04c4047b0025011ec02240aad008583ab802160a1e00858185802160eb2008583908021616aa008580ed8021605d60085828880216091e0085815480216004a0085804480216010a023d8038808f60172023d83fd808f6120a0368811cc1dac0473076d011cc241c04730315011cc0c440473030d011cc152c04730513011cc1d5c04730519011cc1c84047305e7011cc143c04730059011cc08e4047b037d011ec2c1c047b0053011ec023c047b00b3011ec037c047b0927011ec191c047b0905011ec01fc047b044d011ec20ec047b0567011ec20a4047b09f5011ec1344106d0239802c808e6062a02398188808e6061a02398289808e60eae023983d0808e60eb202398390808e60f3e0239811c808f61296023d8512808f60872023d82f9808f6044e023d80ed8144204730135011cc016404730721011cc0c340473071b011cc1bc404730c45011cc023c047300b3011cc249c047302eb011cc241404730155011cc05640473083b011cc2fa404730511011cc20bc04730845011cc1efc047302d1011cc0b3412a9) (ReplayFast.packedGroup 3 0x23f8010808fe0062023f8047808fe0166023f8228808fe16ca023f8246808fe07ce023f81e1808fe0a02023f811f80906090202418099809060b560241800c8090602aa024183b38090604de024184a180906086e02418429809060a8a0432811fc00c4047f032f011fc009c047f0411011fc278c047f0787011fc01dc04e5023d8188808f6087e023d836f808f60e12023d83ad808f605a2023d85c7808f611e6023d83e4817220473015f011cc215c0473083b011cc1ea4047307a5011cc0c440473030d011cc144c047301e5011cc1d6404730721011cc01640473065f011cc009404730141011cc1bbc047306f1011cc27b404730933011cc07a40473012d011cc125c047300e9011cc023c0473))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2398371808e60efe023983d4808e60dd2023983d2808e60a26023980f2808e60a32023983ac808e60e42023982f3808e60a1e023983cf808e60472023f840e808fe087e023f844f808fe1216023f84e6808fe1742023f80a1808fe021e023f8098808fe0872023f811e808fe17a6023f81be808fe0c0e023f821e808fe0542023f8179808fe00b6) (ReplayFast.packedGroup 0 0x239818a808e6062202398186808e60a96023980af808e610ae0239841d808e60e9a))))
def a6 : List (Nat × Nat) := [(2,0xaa80fe07803901c00af04f024010802e), (5,0x32e15501c80af048021010207102f00b403e019), (18,0xd5e5f82aa03801980c805402000e206e016808003e011), (54,0x2fc03901600af056827410808003881b80bc037019007c032011), (66,0x2e8026410007e03881a80cc06101f00ec06e030011008003e011), (242,0x7f03800be01f), (281,0x1da8cb80fe078039015e09e04c821010207103080b4040011), (284,0x65c2aa03f81ca0e0057827812008404001c40c202e), (286,0x18d01ca0ba04e826405c02c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0b005bc0d8c016f05af005bc032c0939001381c58004e0a32001381868004e06220013818a8004e1456001380ae8004e184a0013818f8004e10ce001384348004e06360013818b8004e1912001381a58004e0626001385518004e061e0013805c8004e095e0013863b82982000b05190002c0c34000b03110002c0c54000b0a2b0002c30a4000b015d0002c3094000b0c8b0002c051c000b06f10002c0014002703830009c1164002703270009c004c016f014f005bc25ac016f08d3005bc1c7c016f06e7005bc0c5c016f0a7f005bc0c4c016f030f005bc0d3c016f00b70073c0d2c01cf00770073c030c01cf04af0073c1d1401cf09a50073c301c01cf074105dd4030e091e00c3801a8030e0d160698805bc1464016f06f1005bc322c016f030d005bc0c44016f0315005bc30a4016f0a2b005bc0014016f0013005bc234c016f0317005bc24b4016f071f005bc1b9c016f0a7f005bc053c016f0383005bc1164016f047b005bc1c6c016f0147005bc1bac016f00b70061c1ff4018709a50061c302c177500b7828c802de0de200b78469802de062e00b78189802de069e00b78187802de0e3e00b78186802de062200b7818a802de0dce00b7853f802de0f3e00b784b5802de068200b7822c802de064e00b78476802de0e3600b780a3802de145600b78614802de02ba00b78612802de026a00b781fc802de095e00b782d1802de069200b7817f802de06ae00b78180802de018600b7805b8039e016a00e7805e8039e01ce011982bb81a7a018708d30061c0c5c018703130061c0c3c018704af0061c0ab40187015d0061c3094018701350061c168c018705190061c0d3c018702a10061c1c7c0187030d0061c0c44018703150061c1b9c01870a7f0061c25ac0187014f0061c116401870a2b0061c30a4018709050061c0cf4018700c3008cc04640253038b0094c005c025303cb0094c13fc0253075f034c404660dd6011983e0804660fbe0119822c804660f420119838b8046618da011985d88046606b201198194804660e1e011981ad80466013e0119817c804660606011983dc804660612011981828046606c6011981a680466060e011980b080466073a03548061c1c7c018703150061c1b9c01870a7f0061c0fe4018706eb0061c1f04018707df0061c234c0187014f0061c0c9c01870c290061c01e40187090f0061c1c5c018702d50061c31b401870bb10061c1e6c01870bbd0061c0ca401870bf10061c1c3c0187072d0061c027c018707b90061c0594018700a50061c1814018703330061c04a401870115047b4004e07060013822c8004e064e001383788004e028e001380a28004e0a32001381868004e06220013818a8004e1456001380ae8004e184a001380098030e022e00c38061804660e22011984498046612f601198603804660e82011985f8830b2022f0519008bc06ac022f034f008bc0c4c022f0317008bc21f4022f0b19008bc03d4161500c3828c8030e061a00c381888030e062a00c381508030e052600c385068030e016e00c3805a8030e017200c3807a8030e017600c3805e8030e01860117859e8045e0696011781538045e136e0117851982a9a018700770061c08e40315001381c18004e08b2001381938004e0e36001380a38004e028a0013828c8004e061a001381888004e062a001385158004e002600c383888030e0ffa00c384498030e0fbe00c384a78030e12f600c3852d8030e177600c3803c80e2a002706eb0009c1f04002706f10009c23b40027071b0009c051c002705190009c1e840027015d0009c3094002701350009c1e7c0027014d0009c0d3c002704490009c061c002703130009c168c002703170009c21f4002708a90009c22f4002708710009c2c2c002709730009c253c002703f90009c02dc002700b50009c02e4002700c30009c034c00270b0d0009c0e2c002702d50009c1e6c002701670009c004c022f01b3008bc1aac022f0a23008bc0f34022f0117008cc04dc02310013828c8004e069e001381898004e062e001384388004e0fbe001384548004e055a001381528004e1192001380d68004e1092001385748004e0026019383868064e02b203ba80a6c0574029b0c2500a6c2834029b00b500a6c02e4029b00e700a6c005c029b057700a6c01e4029b097301e54039e01ea00e783758039e0f8200e784768039e028e00e780ae8039e184a00e7809a8039e071600e7838b8039e176e00e7816a8039e176200e781fc8039e0e1e00e7816c8039e01ce014d81e88053607a6014d80b68053602d2014d847b80536022e0a168073c059c01cf00e50073c034c01cf00bd0073c02ec01cf00b50073c02dc01cf015d0073c309401cf0b6d0073c0a4c01cf02a10073c04d401cf02390073c12bc01cf018d0073c0c3c01cf07970073c0c4c01cf018f0073c0c5c01cf00ab0073c28d401cf01950073c0ba401cf01930073c2c5401cf009f0073c1a4401cf0c870073c0f8401cf03d90073c231c01cf014d0073c11f401cf00e7011fc013c083102398150808e60d3e023983368101a000b06f10002c051c000b05190002c0c34000b03110002c0c54000b03190002c0c74000b015d0002c3094000b031f0002c218c000b08670002c21a4000b031b0002c253c000b09730002c0c5c000b03130002c24b4000b030f0002c0d3c000b0b6d0002c206c000b07cb0002c02ac000b0a0f0002c1b0c000b04af0002c0e2c000b0c070002c2bec000b07410002c2de40695000186458000600020005818a80016062200058186800160a3200058289800160e42000583ac80016000a023980af808e610ae023981b0808e610760239811c808fe184a023f82b1808fe068e023f809a808fe0b8e023f822c808fe17a6023f821e808fe00b6023f8275808fe0166023f85f1808fe02d6023f851e808fe1886023f80b982d4a04730857011cc0d8404730461011cc1dfc04730239011fc05cc047f0105011fc040c047f00ff011fc159c047f04b1011fc28f4047f0747011fc30141439) (ReplayFast.packedGroup 3 0x5af00a7c0534029f05d700a7c1d14029f071100a7c1d0c029f0741036e404a610fa012880a6c1464029b030d00a6c0c5c029b0c8900a6c0c4c029b030f0257404a600f201298454804a6117a01cc808cc06ac02330a7500c34039e02ba00e786128039e129600e781c58039e002e00e7814f8039e0f4200e783cf8039e144a00e7828c8039e061a00e781888039e062a00e7809a8039e063e00e784318039e10ce00e7818d8039e179e00e784b98039e062e00e782d78039e029200e781e58039e062600e780348039e017200e781a78039e00c200e781e38039e13ae00e7809f8039e02c600e786438039e0b3e00e781658039e0e5e03a8805bc11ec016f0383005bc0e2c016f0905005bc0f0c016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x581868001606220005818a80016145600058614800160f42000583cf800161916000580028004e1296001385128004e029e001384368004e002600e7802b8039e00a200e680a7c0574029f0c2500a7c0e2c029f001700a7c0a7c029f051900a7c0c34029f031100a7c0c54029f0a2b00a7c0e0c029f045900a7c0c9c029f007900a7c04a4029f) (ReplayFast.packedGroup 0 0x580a2800160a32))))
def a7 : List (Nat × Nat) := [(0,0x55407f03c01c00af04f024010802e), (2,0xaa80fe07803901c20af048021010002e016808003e010), (91,0xd6217007202e816c09004001fc0e206e02f014007c03801800b402c010), (97,0x2aa017807c03b01800b405202000f807403200e), (139,0x6b107202e815009004001fc0e203001680a003e010), (140,0xba0540270120037014007c032010), (148,0x1ac4cbe55404202000fe06e02f00dc04001f), (166,0x32f02e816c09c048007c032010), (167,0xd6255407f03841740b60580240108080037008003e010), (284,0x2aa04b023811801f80c005a029010007c03a019)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb784bd802de062e00b782d7802de029a00b781a5802de029200b78189802de180e00b7863b802de183200b783a0802de016e00bf844b802fe039600bf815582e1a016f038b005bc1464016f030d005bc0c44016f0315005bc0c64016f031d005bc11dc016f030b005bc164c016f00bf005bc0aac0391002b80ae800ae184a002b84a5800ae0716002b800b800ae053e002b83d0800ae0f3e002b8512800ae0a32002b8186800ae0622002b818a800ae1456002b818c800ae063a002b823b800ae0616002b830f800ae029e002b818f800ae10c6002b8433800ae10d6002b8434800ae10da002b818d800ae179e002b818b800ae0b5e002b80a6800ae0696002b80a4800ae0626002b8603800ae18ee002b8551800ae1832002b822c800ae0b36002b8034800ae0172002b8639800ae00c2002b802e800ae0a5a002b844b800ae057a04668009c0014002705190009c0c34002703110009c0c5400270a2b0009c30a4002700010009c057400270c250009c04d400270c8b0009c051c0027071b0009c1bc4002706e10009c1b24002701a90009c112c002701bd0009c06fc002703170009c171c0027031b0009c21f4002708710009c234c0027031f0009c1f7c0027094f0009c0e0c00270b5b0009c02d4002700b90009c03d400270b190009c1114002700130015c04f4005705250015c1b5c0057097b0015c296c00570b4901c54004e117a001384b98004e06360013818f8004e10e2001381508004e026a0013859e8004e0252001381c58004e14b20013816a8004e095e001382d18004e0cda001383378004e079a001381428004e02660013817d8004e021a07d88002c1464000b030d0002c0c44000b03150002c28ac000b0c290002c1e84000b00010002c0574000b0c250002c1e7c000b0c8b0002c00140027001d0009c004c0057094b0015c28940057038b0015c0a7c0057002b005bc234c016f071f005bc1b9c016f086d005bc16bc016f014d005bc0d2c016f0a7f005bc0e0c016f0c07005bc01cc016f0459005bc1d040bad002b80ae800ae184a002b84a5800ae0716002b814f800ae0f42002b83cf800ae144a002b801b800ae003a002b809e800ae028a002b828c800ae061a002b8188800ae062a002b8515800ae026a002b8015802de070600b7822c802de064e00b7803c802de01ce00b78077802de01ea00b7807b802de01f200b7805b8058600a2016181e3805860ef20161808b80586112601618603805860fbe016184a78058612f6016183a080586064a016181948058615ea0c0c808bc0e2c022f0327008bc01e4022f029f008bc1464022f030d008bc0c44022f0315008bc28ac022f018b008bc0534022f0295008bc1b5c0bad00e7803c8039e027a00e780b08039e092a00e784498039e180e00e783a080ca20057015d0015c30940057094b0015c0e2c0057029f0015c1e840057079f0015c2894005701450015c14640057030d0015c0c44005703150015c28ac005703190015c0c74005704770015c0c2c0057031f0015c218c005708670015c21ac005708f90015c21a40057031b0015c2f3c005709730015c0c5c005705af0015c05340057034b0015c0524005703130015c301c00570c770015c0a9c005707410015c166c005702810015c00ac01cf0a610073c015c01cf00510073c0d3c01cf03c70073c275c01cf0c870073c02fc01cf01cb0073c027401cf00990073c0cb401cf0769019f402fe151600bf824e802fe01e200bf8066802fe132605148015c0e2c005705190015c0c34005703110015c0c5400570a2b0015c0c640057031d0015c02e4005700f50015c02fc005703cf0015c2a2c0057005d0015c00ac01cf0a2900e54004e0002001380ae8004e184a001380028004e006e0013809e8004e0a32001381868004e06220013818a8004e1456001386148004e1916001380a38004e0de2001380098039e11a600e7838f8039e0dce00e784368039e062e00e7853f8039e070600e781898039e12f600e7822c8039e061e00e781a78039e095e00e786038039e0e8200e785f882eea002706f10009c051c002700010009c057400270c250009c0014002700370009c04f4002701450009c14640027030d0009c0c44002703150009c28ac00270c290009c04d400270c8b0009c004c01cf00e7008bc0e0c022f0459008bc0c9c022f011700c9c2834032700f500c9c05840327089300c9c301c0327097b00c9c1d0403270bf105dd405860a4a016180c580586061e0161858c80586062e03128073c051c01cf05190073c0c3401cf03110073c0c5401cf03190073c0c7401cf015d0073c309401cf031f0073c218c01cf031b0073c0c5c01cf034b0073c0c4c01cf092d0073c0a9c01cf030f0073c0d3c01cf04af0073c0a8401cf0b6d0073c301c01cf081b0073c1d0401cf07cb0073c140c01cf00bb0073c02f401cf000d0073c121c01cf047d0073c1adc07c1001383788004e11da0013838d8004e028e001380ae8004e184a0013801b8004e027a001380a28004e0a32001381868004e06220013818a8004e1456001386148004e002600e7807380586069e016180c3805860626016183fe8058611260161818b805860fbe016184a78058612f60161852d805861692038a8073c0e0c01cf04590073c04f401cf01450073c146401cf030d0073c0c4401cf03150073c30a401cf0b6d0073c039c02c307fd00b0c224c02c3097b00b0c2fc4185900e7809e8039e026a00e782928039e031a00e781878039e0e5200e781898039e12f600e785d88039e062e00e781c58039e0dae0b488009c1bc40027071b0009c051c002704770009c0c2c0027061f0009c16fc002705190009c0c34002703110009c0c540027015d0009c30940027031f0009c218c002708690009c0c6c0027094f0009c25ec002703170009c0c4c0027030f0009c0d3c002704af0009c2db4002707fd0009c2bec00270c070009c206c002709db0009c0e2c00270b730009c03d4002702af0009c225c0027032b0009c01e41579) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x581868001606220005818a800161852000583d0800160002000580ae80016184a000583cf8001619160005851580016000a00138009800ae1296002b8512800ae0716002b814f800ae002e002b8015800de027a0037801b802de016e00e781c18039e08b200e781938039e022e00e7803c8039e0e8a00e7805f8039e065200e782eb8039e092a00e782d78039e01ee00e7807c8039e10e200e784bd82cc2017f0743005fc1d040db900b784a5802de071600b7800b802de053e00b783d0802de0f3e00b78512802de0a3200b78186802de062200b7818a802de145600b7818c802de063a00b7823b802de061600b7830f802de063e00b78431802de10d600b78434802de10da00b7818d802de179e) (ReplayFast.packedGroup 2 0x27031b0009c0c7c002703830009c1164002701a70009c22a4002709370009c21c4002705190009c0c34002703110009c0c54002701470009c1bc4002706e10009c1b2c002704c10009c066c00270b6d0009c212400270a0f0009c0614002707450009c1c44002709a50009c1b5c00270bf105dd400160a32))))
def a8 : List (Nat × Nat) := [(2,0x2aa03f81e00e4057827812008404000b803e010), (9,0x197c1fc0e106802c415e09e04802000e206e0170078032010), (95,0xf907082f01600a0)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29f00b0c005c02c3029500b0c2a8c02c3035100b0c0d3c02c305d700b0c03b402c3061d00b0c157c0649014f81868053e087e014f821e8053e0a22014f836f8053e1566014f85c88053e021e014f84898053e0e16014f85d2816da028b015d00a2c3094028b010d00a2c219c028b031f00a2c0c6c028b034b00a2c2684028b031100a2c10dc028b051100a2c10fc028b043d00a2c0a7c028b029100a2c1b7c028b0ab300a2c04bc0ce500db80ae8036e184a00db84a58036e0f4200db83cf8036e144a00db80868036e10c600db85e78036e029200db85158036e007600db83ac8036e0e4200db853b8036e01b6014581938051608b20b688086c0c54021b04390086c0c44021b04370086c0c34021b0a7502884036e0eaa00db818f8036e063600db80ae8036e184a00db801d8036e0eb200db83908036e0f3e00db84318036e10d200db853b8036e179e00db80188036e01d200db80598036e029200db82328036e078a00db85b48036e13f600db81e88036e07a600db82e38036e134200db806d804360576036a8015c057400570c250015c00ec005707590015c1c84005700590015c2c240057002b0086c0084021b00310086c0194021b00b30086c0c54021b05f30086c10e4021b09050086c0f0c021b04370086c248c021b07ef0086c0294021b029f0086c005c021b09e70086c2a8c021b02950086c0184021b005d0086c24f4021b07550086c0af4021b02c10086c0c9c08a9001b80028006e0002001b80ae8006e184a001b801d8006e0eb2001b86458006e0e42001b83cf8006e028e001b838d8006e0de2001b83708006e0036010d81c18043608b2010d81938043601ce010d808680516062e0145818980516022e01458216805160e22014584498051609d601458603805160166014583a082f8a021b07550086c11ec021b03830086c00ec021b07590086c1c84021b087d0086c2be4021b0c110086c2d6c021b010d00a2c03a4028b0b1901244045e087e011781c18045e08b2011780a38045e0076011783ac8045e1916011783908045e026a011781898045e1256011782168045e0a220117856a8045e0542011780018045e0522011780108045e0166011782fc8045e0c9a0117829a8045e078a011785f18045e0032011781a98045e0e72011780b18045e0e86011783a08045e10e60117831b810ca021b07c10086c1d54021b03830086c1164021b047b0086c1d64021b07210086c21f4021b0c110086c04a4021b0b5b0086c2cbc021b0a070086c091c021b024d0086c29c4064900e781c18039e08b200e7823d8039e028e00e783908039e02ba00e786128039e161200e780598039e120a00e785e08039e078600e7819e8039e0e8600e783a08039e10e600e780b28039e015200e780528039e066600e784c08039e064a00e783a48039e18b600e782b9821e2003706e1000dc1bc400370147000dc1d6400370721000dc057400370c25000dc0c7c0037031b000dc0c5c00370313000dc006c01cf07110073c224c01cf097b0073c301c01cf07410073c02dc01cf081d0073c10b401cf03150073c13ac01cf00b304ed402de02ba00b78612802de007600b783ac802de0e4200b78584802de0cbe00b78015802de016600b7818a802de078600b78188802de015200b78192808020037031f000dc0c6c00370317000dc0c4c003706e1000dc1bc400370147000dc1c84003707a1000dc057400370c25000dc04d40037079f000dc02dc0037001b0073c207401cf092b0073c10b401cf03150073c0d2c01cf05110073c0a8401cf08670073c0aa40c41001b83788006e028e001b80ae8006e184a001b801d8006e0eb2001b83908006e1612001b832f8006e0062001b80158006e062a001b800d8039e062200e781868039e040200e782888039e118a03268015c1c840057015d0015c30940057003b0015c2c24005700b30015c0f0c005700a90015c00ac01cf0aab0073c1d1c064900b7818f802de063600b7818b802de062600b78370802de0de200b780a3802de02ba00b78612802de007600b783ac802de0f4200b783cf802de0f8200b78375802de003600b78515802de10c600b78433802de14ee00b783ef802de129e00b78010802de006200b78015802de087e00b78495802de085a00b78288802de054200b78148802de18e200b7832680d4a0057015d0015c30940057003b0015c1d640057065f00094006e062a001b863c8006e0622001b818681442002707210009c057400270c250009c2c24002700b30009c0f0c002700a90009c0594002709050009c0c6400270aab0009c206c002703350009c0c9400270b7d0009c04840027070b0009c0ba40769000583d0800160002000580ae80016184a000583cf800160bce00058645800160a320005823b80016061a000581858001606220005818a800161852000580028004e0a16001380d38004e061e001381898004e062e0013818d8004e10fa001384548004e10e20013818f8004e126e001384a78004e0706001380098006e1296001b85128006e179e001b81c58006e033a001b80a48006e053e001b814a8006e0cee001b80778006e01e2001b807b8006e01f2001b80158006e0336001b836f8006e016e001b80c28006e07e6001b84558006e1282001b81c08006e003600e780668105a016f031b005bc0c7c016f0871005bc1c44016f09a5005bc1b5c016f0b3100d2400de052a0037814f800de06360037818f800de0522003781f9800de1156003784a0812da005708710015c2f3c005701490015c252c0057038b0015c0c6c0057031f0015c0e0c0057087d0015c069c005708a90015c24dc005707a10015c1e7c00570a250015c0674005706770015c03d4005700eb0015c0a7c005703930015c253c005707df0015c234c005701a30015c171c005701450015c283400570b0b0015c0664005700510015c275c005703c70015c321c00570b0f0015c1594005707410015c1b5c00570b6b0015c301c0057013d0015c110c005701850015c0a440f31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb5805f802d6129600b583d0802d60f3e00b58512802d6005600b580ae802d6184a00b5801d802d60eb200b58390802d6026a00b580a7802d6062a00b582f9802d6087200b58188802d6086e00b5821f802d6053e00b5800b802d6052a00b58036802d60eaa00b583b8802d60eea00b58193802d6111600b5822c802d608c200b582b3802d602c200b5821e802d6186a00b5805a806160172018580598061613ce0185849e806161482082280b0c027c1705014f83a28053e02ba014f86128053e0076014f83ac8053e10c6014f853b8053e129e014f84d28053e016609da806dc1e8401b7079f006dc289401b7094b006dc057401b70c25006dc00ec01b70759006dc1c8401b7010d006dc0c6401b70a2b006dc218c01b70867006dc21ac01b70869006dc0c7401b70bcf006dc052401b700db00a7c016c029f014500a7c053c02c3045900b0c166c02c30a9100b0c290402c304dd00b0c00d402c3006900b0c0584030b029f00c2c005c030b0a7500c2c0a54030b020900c2c082c030b006100c2c1b7c030b013f00c2c212c1565016181318058604a201618108805860dbe0161855980586072a0161809881032029f015d00a7c3094029f094b00a7c1e84029f079f00a7c2894029f010d00a7c218c029f0bcf00a7c0524029f086900a7c21ac029f086700a7c28ac029f031f00a7c0c6c029f031700a7c0c4c029f003b00a7c179c029f046d00a7c0c9c029f014f00b0c322402c3035300b0c144402c3) (ReplayFast.packedGroup 0 0xb583a2802d60e22))))
def a9 : List (Nat × Nat) := [(2,0x15501fc0f007202bc13c090042020005c010), (9,0x6b032e95501c20bc04001c40dc04c01800b4040011), (13,0x55407f03c01c80b1057827812008404001b805c01f), (21,0x6b02aa03f81c20ba05b027810007103700b403e011), (27,0x65f09d04d82300ba05b01fc07c03b01b808003a019), (90,0x6b02aa03f81c80e105802bc13c09d048021010007103700c003e011), (91,0x35815501f80e105402000e206e01800b403e011), (109,0x6b02aa03f81c80e105802bc13809004202000e206e01700b003e011), (115,0x35895501fc0f007203841620a8047021010007103700b4040011), (134,0xcb80ba05b027003e019), (139,0x6b131b03f81e00e105f02c41580a804e02000dc02e016007c032011), (162,0x6b02aa03841740b605802bc13808e02f00f807402e01600a003e011), (176,0x1e40e2037014807c032011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71831a801c601aa0071827280fb200130c8b0004c057400130c250004c144c0013030d0004c0c44001303150004c30a4001300330004c11ec001303830004c051c001307210004c04d4001300090038c087400e3092b0038c112c00e301f70038c0c5c00e305250038c29e400e3087d0038c02cc16b5000980a3800260a26000981868002606220009818a800261852000983908002602ba0009861280026026a0009807380026027a00098004801c600820071827a801c603ea007181bf801c6061e00718150801c6178e00718189801c612f60071818b801c60dae0c2e8019c051c0067030d0019c0c44006703150019c0c7c006708670019c0c6c0067080d0019c0c5c006703130019c24ac0067034f0019c000c00670b6d0019c08bc0067081b0019c02cc0f95001b80028006e0f42001b80008006e02ba001b86128006e0f3e001b82f38006e08da001b86458006e0eb2001b801d8006e0036003383b7800ce1726003383b5800ce0eda003383a9800ce062a00338483800ce064e00338188800ce08b20033805a800ce129600338512800ce0be60033821b800ce087200338086800ce053e0033800b800ce10c20033814a800ce0e8a00338388800ce10260033821e800ce017e00338019801c600d2007180388056e0dde015b82b38056e09c6015b831e8056e00ba015b80308056e11b6015b81608056e027e015b82588056e075a015b80a18056e0c82015b81ae8056e085207f2805ac0c54016b0311005ac0c34016b0c8b005ac051c016b071b005ac1bc4016b081d005ac30ec016b0567005ac1d0c016b0741005ac21cc016b0855005ac31ec0a21001b80028006e0002001b80ae8006e184a001b801d8006e0eb2001b83d08006e0f3e001b86458006e003600b584a5802d6144a00b5805a8056e0706015b822c8056e064e015b80528056e02b60193802d8064e032a0193821b8064e088e019380c98068e183201a383a28068e0e2201a3805f8068e065201a380ce8068e034601a58192806960e1601a5852b825ea0347031500d1c1d540347013500d1c2b7403470c1d00d1c2b9c0695019d80a48067600ee08e080cac1d54032b003b00cac1c84032b029f00cac005c032b007900cac204c032b003300cac02e4032b09e700cac24f4032b01cd00cac1de4032b078101e34064e02ba019386128064e1296019383d08064e0f3e019385128064e021a019381c18064e08b2019381938064e0eaa0193801d8064e0eb20193821b8064e0326019580a88065610e201958394806560e6601958201806560696019584cb8065605220195815480656118a0195858982d120327015d00c9c30940327003b00c9c02940327038300c9c11640327032700c9c1d54032707a100c9c1e7c03270a2500c9c252c03270bcf00c9c05240327019300cac21f4032b08a900cac2cf4032b00ed00cac2c64032b0ba300cac1a94032b024f00cac0984032b05cf01924064e086e019381c18064e08b2019381938064e0eaa0193801d8064e0eb20193809a8064e062e019381a58064e06a6019381868064e087e019382888064e0522019385c88064e09fa019383858064e18ea0193839b8064e167e032880adc057402b70c2500adc00ec02b700a500adc0e0c02b7045900adc0c9c02b7075500adc11ec02b7072100adc036c02b7015b00c9c064c032b007900844064e0e22019383d08064e0f3e019385128064e1296019382e48064e086e0193818a8064e030a019383958064e0e52019383998064e0e4e019384498064e13de040a80c2c0e0c030b045900c2c1d14030b071100c2c02fc030b032900c2c11ec030b094f00c2c2694030b0bcf00c2c0c94030b014900c2c3074030b00f5026b4056e0eaa015b83d08056e0f3e015b85128056e1296015b80ae8056e184a015b801d8056e026a015b80868056e029e015b80ad8061602a201858438806160e520185839980616062e0185864480616128a018584cb80616128e018580e680d4a02b7075500adc1e8402b7079f00adc289402b7094b00adc057402b70c2500adc00ec02b70bcf00adc052402b7010900adc038402b7035300adc0c5c02b70af900adc03a411c9014f83908053e061a014f821f8053e087a014f856a8053e01660c348084c1d540213003b0084c0a7c021300170084c204c021300330084c02e4021300ed0084c24f402130905029d40386086e00e181068038615be034a806dc116401b70759006dc1c8401b704eb006dc02cc01b703c5006dc0f0c01b70be3006dc140401b70b53006dc058c01b70165006dc1d0c01b70741006dc1ffc01b70325006dc217c01b70981006dc048c0fc100a581c18029608b200a5823d802960e4200a580ae80296184a00a583cf8029600b200a5858480296016600a5848280296078a00a585e080296078600a5819e8029602c600a583a1802960e8200a583ff8029602ca00a5805480296014a00db84c08036e179e00db81928036e066600db83b18036e18b600db82b9821e2016b07a1005ac1e7c016b0a25005ac252c016b05c9005ac0574016b0c25005ac179c016b031f005ac0c6c016b0317005ac0c4c016b002b005ac036c016b0745005ac02d401c3005b0070c306401c3050f0070c0c2c01c300e10084c0c54021304390084c0c44021304370084c10fc0213043d0084c0a54021306ef0084c0b4c021306ad0084c01b40213053d0084c056c0213010900a7c2284029f08f500a7c1c8c168d00e183a2803860e2200e1805f80386063e00e1818d80386062e00e183d0803860f3e00e1851280386129600e1801d80386063200e185158038610c600e184338038610d600e1847c8038610d200e1818e80386180e00e185e780386064600e180a480386029e00e181888038606a600e181a580386053e00e1800b80386052a00e185508038618ee00e180348038601c2018580768061600ba018580308061615160185815e80616112e018582b38061608ba018581618106a029f074500a7c10fc029f043d00a7c1ab41565) (ReplayFast.packedGroup 3 0xf5006ac2a2c01ab0c3d0122402d6053e00b5818f802d6063600b5818b802d6062600b58187802d60a2600b58186802d6062200b5818a802d610ce00b58406802d6026a00b582f3802d60a4a00b58253802d614ee00b58412802d60b0a00b58010816c20013001b0004c144c0013030d0004c0c44001303150004c30a400130c8b0004c0014001307210004c00040013015d0004c30940013079f0004c051c001306f10004c1b84001300330004c0e0c0013047b0004c0e4c001304590004c0c9c00130009005ac1c44016b0893005ac301c016b097b005ac1d04016b0325005ac1594016b04d7005ac0b0c016b02a5005ac034c016b0071005ac1324016b021d005ac000c185d00718152801c60586))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd58406803560fbe00d584348035610d600d5818c80356063a00d58614803560e4200d580ae80356184a00d5805a803560e8a00d5838880356180e00d5863b8035614de00d5805f8035601aa00e784ed8039e183200e7807a8039e15160c30806ac144c01ab030d006ac0c4401ab0315006ac0c6401ab031d006ac30a401ab0721006ac298401ab) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd5818680356063e00d5818d80356062e00d581a980356062600d5818880356062a00d5843180356179e00d580a4803560f4200d583cf80356144a00d581a58035610ce) (ReplayFast.packedGroup 0 0xd584a5803560a26))))))
def a10 : List (Nat × Nat) := [(4,0x15501fc0f007202c415e09e048021010002e), (13,0x15501fc0f007202bc13c090042020005c01f), (25,0x1ac0ba255405882a010007103700b8032011), (56,0x6b10bc021010007f03e81ec0f2019), (82,0xd6255407f03901c20b0057821010007103700b4040011), (90,0x358155013c09c04801400760370180078032011), (106,0x35815501fc0f007203841600af04f024010808003880c003c011), (109,0xeac70307f03901c208404001c40dc030014807c032011), (112,0xd6255406a02e816c09c02f00f8074036018008003e011), (132,0x1ac410007f03881b807c037018007c032011), (167,0xd625f804e026012008404001c40dc03001600a0040011), (194,0x1ac4cba0e407083501600af04e82100fe07103701780a0030), (202,0x1ac4aa808404001fc0e206e01b807c032011), (206,0xe405802bc10807f01f80d805801f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f01004002610ea0009818b80026062600098187800260efe000983ef8002602be0009842b800261076000980ae80026184a0009809a8002617a6000983d4800260f4a0009828c80026095a0009818680026069e000981888002605420009818a8002614560009845c8002607060009822c80026064e000980048006e001a001b83a28006e0e22001b84d38006e017e001b85d38006e0652001b803c8006e0192001b804f81672001b08750006c0c5c001b03130006c1464001b034f0006c0c3c001b07a90006c1e94001b0ba10006c12bc001b03510006c14ac001b00570006c2db4001b0a0f00e14002607060009822c800260a32000981868002606220009818a80026142a0009818b800260626000981a780026061e000983ef8002602ba0009861280026028e0009838d80026125a000984958002616da000980e1800260dce000984d680026141e0009807a80026017a00098257800260e8a0009838880026134e0009819280026055e000985ea800260c5a000983d680026026200098006800260286000981a5800260b7a032e8002c0004000b015d0002c3094000b079f0002c322c000b07a10002c00140013001b0004c144c001300090033c252c00cf0a250033c019c014b03830052c0e4c014b04590052c0c9c014b00a5006ac016401ab005b006ac077401ab00e7006ac1f7c01ab00d50075c1d1401d707110075c306401d70a6f0075c02fc01d703130075c111c01d703250075c159401d703170075c111401d707dd0075c27a401d7008104244039e10e200e785d48039e062e00e7818980d4201ab00a5006ac016c01ab0059006ac019c01ab07a1006ac1e7c01ab0a25006ac252c01ab05c9006ac057401ab0c25006ac04d401ab03f9006ac035401cf08bd0073c203401cf00e70075c04f401d700410075c25ec01d706d70075c07d401d701f70075c0fdc13dd00e784548039e10fa00e7809a8039e07f200e785e78039e129e00e783ef8039e03ba00e781c18039e08b200e781938039e0f4200e783cf8039e144a00e784a58039e0b9200e78073803ae0dae00eb83b1803ae01ee00eb8544803ae01d600f98074803e601de00f98078803e601f2016780c98059e006e016780fa8059e03ee016785a78059e13de016785b08059e0406016780b38068e091601fe80c9c08ac032701fb00c9c0884032702d300c9c2d8416bd00f78118803de045200f780fc803de043e00f78472803de05a600f785b0803de01d20b5e8073c22a401cf087d0073c077401cf03830073c116401cf03270073c0e4c01cf07a10073c1e7c01cf0a250073c252c01cf05650073c2e8c01cf00eb0073c03bc01cf00f10073c03dc01cf00f90073c039c03270b3100c9c064c0347003700d1c07d403470b4f00fb4064e0f42019383cf8064e144a019381158064e169e02208073c252c01cf079f0073c08a401cf01f90073c087c01cf0b4f059940356129e00d583ef803560f4200d583cf80356144a00d584a5803560a2600d5818680356062200d5818b80356069600d581898035606a600d581878035606a200d581a780356094e00d5836f803560dde00d581698035601aa00e783248039e16c200e7829e8039e0e5a00e782d68039e12060c86806ac0aa401ab02d3006ac1b7c01ab0383006ac116401ab0327006ac0e4c01ab07a1006ac04d401ab079f006ac159401ab0b01006ac309c01ab056b006ac2d340b8500a5803380296070600a5822c80296064e00a581c9802960a2600a5818680296062200a5818a80296185200a5839080296014a00d583a2803560e2200d5805f803560aca00d5806a8039e110a00e783858302201ab0711006ac0e0c01ab0459006ac1e8401ab079f006ac289401ab094b006ac0c4401ab0315006ac1f7c01ab094f006ac2f3c01ab097b006ac061401ab0149006ac0c9401ab0773006ac1ddc01ab08ab060640296129600a5828980296061a00a5818880296062a00a583908029602ba00a5861280296014a00d5806a8039e027a00e780208039e09ea00e780fb8039e061e00e7836f8039e175a00e781898039e017e00e7818b8039e17da00e78438825ea01ab015d006ac309401ab0721006ac252c01ab07a1006ac1e7c01ab0a25006ac0e0c01ab0459006ac0c9c01ab00a5006ac035401cf047b0073c144c01cf030d0073c0c4401cf03150073c039c0327015100c9c21c40327072900c9c1ccc0327093700c9c0d2c0327094700c9c265c032707e900c9c19dc032700e9053c4039e08b200e781938039e0f4200e783cf8039e144a00e780ae8039e184a00e785e78039e029200e780738064e02b6019381898064e062e019382228064e15ee019380748239202b7051300adc1c8402b7013500adc0c3c02b7035100adc0d3c02b704a700adc30d402b700b3053c4039e08b200e783908039e02ba00e786128039e000600e783f28039e016600e781e18039e17c600e782808039e16a600e780b28039e0e8200e781928039e10be00e783a38039e18b600e78090821e201ab0513006ac0c3401ab0231006ac08a401ab0353006ac07e401ab0bad006ac0c5c01ab0041006ac29e401ab00e9047240296070600a5822c80296064e00a583d0802960f3e00a5851280296129600a5828980296061a00a5818880296062a00a583908029602ba00a5861280296026a00a5805280356027a00d580208035609ea00d581bf8035603f200d580fd80356061e00d585e38035600ea00d581898035612f600d5818b803560dae0bee8033c1e8400cf079f0033c289400cf094b0033c144c00cf030d0033c0c4400cf03150033c057400cf0c250033c04d400cf05e70033c0c7c00cf08630033c219c00cf031b0033c2f3c00cf03170033c0d2c00cf01490033c0c4c00cf03530033c0a5400cf030f0033c0a7c00cf050b0033c0c2c00cf00d50033c016400cf005b0033c0d4400cf034f0033c306400cf06df0033c2acc00cf05250033c04bc00cf084b0033c11bc00cf05b10033c150400cf013f0033c019c00c1) (ReplayFast.packedGroup 3 0x1b801d8006e0036006783a28019e134e0067803380296070600a5823d8029608b200a581928029613ee00a580598029609d600a58234802961612024a8033c051c00cf08b90033c02dc00cf0315040e4006e02ba001b86128006e0076001b83ac8006e028e001b86458006e0e42001b80af8006e10ae001b841d8006e10ea001b818b8006e0e9a001b83718006e0efa001b83bf8006e0036006781c18019e08f60067808b8019e08b2006785848019e064e006780598019e18fa006785888019e1562006784dd80c920037003b000dc1d6400370721000dc057c00370857000dc20ec0037074d000dc1b8c0037077d000dc1dfc003708b9000dc0c5400370c7d000dc0c440037081d000dc0c9c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a5000dc051c0037071b000dc1b840037001b0033c144c00cf030d0033c0d3c00cf00330033c24ac00cf03110033c000c00cf0b6d0033c283400cf03150033c08ec00cf00b30033c285400cf080d042e4006e028e001b86458006e0e42001b83bf8006e0fbe001b80af8006e10ae001b841d8006e0f52001b83d28006e02ba001b86128006e0eb2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc8b000dc000400370005000dc002400370721000dc21d400370317000dc0c4c0037015f000dc215c0037083b000dc057400370c25000dc04d400370bd3000dc1ea40037) (ReplayFast.packedGroup 0 0x37))))))
def a11 : List (Nat × Nat) := [(2,0xaa80fe078039015e09e048021010002e), (4,0x2aa03f81ca0e1057827812008404001c405c010), (6,0x1ca0b0054027012008003881b8032010), (13,0xaa80fe07802c415e09e048021010002e), (115,0x17441c80d505800b8058028), (173,0x2fd155013c09c048021010007103700c00580280100078032011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x317001ac0c4c006b0147001ac1c6c006b06f1001ac24ac006b0c95001ac2094006b034f001ac20cc006b02ad001ac15ec1035002f8003800be1916002f8000800be000a002f805b800be08b2002f81c1800be0f42002f80b9800be02ba002f8612800be0f3e002f8017800d6129600358512800d6006a00778431801de107a0077838880432006b07a1001ac1e7c006b0a25001ac252c006b015d001ac3094006b003b001ac1d64006b0c8b001ac1c84006b0459001ac0e0c006b031f001ac0c6c006b0317001ac301c006b0bcf001ac0434006b0149001ac0c64006b0c29001ac219c006b086b001ac21a4006b0a2b001ac2da4006b031d001ac13ac006b0a77001ac166c006b0a41001ac0164006b0035003bc01a400ef0145003bc01dc00f30353003cc322400f30c73003cc0a7c00f30017003cc0a5400f3020b003cc082400f30061003cc1b7c00f3013f003cc212c156500778186801de087a0077860a801de0a220077836f801de072a00778559801de0262040c8017c322c005f00010017c0014005f00b70017c1164005f03830017c0574005f0c250017c00bc00ef0151003bc216400ef0863003bc24e400ef0315003bc002c1039002f8003800be000a002f80b9800be0002002f80ae800be184a002f8603800be005e0077818a801de18f600778188801de061a05108017c05cc005f0c070017c253c005f07df0017c1b84005f06f10017c051c005f015d0017c3094005f003b0017c1d64005f0c8b0017c1c84005f00b70017c1164005f03830017c0c7c005f031b0017c0c5c005f03130017c30a4005f0a2b0017c29dc005f002d0017c0084005f0b690017c01dc005f034f0017c10b4005f05110017c0a44005f000f0017c0ab4005f05830017c15e4005f041f0017c00bc00f3046f003cc056400f303b9003cc05540e190077801d801de0eb2007780a3801de14ee00778029801de009600778018801de004200778515801de10ce00778370801de0e420077818f801de06360077818b801de0f420077809a801de0f3e00778150801de01aa00778495801de087e00778288801de0bf200778310801de00ee007982d5801e60552007986388098a00ef003b003bc0c5c00ef0077003cc01e401d70c7101a940356000600d58150803560e3600d580a3803560eb200d5839080356052600d58315803560b1600d581ef80356103600d5805780356027e00d580088035606f200d580a180eaa000f0c8b0003c0004000f00050003c02dc000f04590003c0e0c000f031f0003c0c6c000f03170003c0c4c000f030f0003c001c095900b780b9802de0f3e00b78193802de0d8e00b7807d802de0e8600b78192802de0e8e00b78529802de0ba200b78174802de18b600b78396802de024200b7845f802de133200b783c5802de09c20c868003c1464000f030d0003c0c44000f03150003c0014000f01730003c0004000f015d0003c3094000f01350003c0c7c000f08630003c0c6c000f0c070003c0c5c000f03130003c0c3c000f05250003c006c000f014700034006e0f42001b83cf8006e1296001b851280532000f015d0003c3094000f01350003c05cc000f05190003c0c34000f03110003c0c54000f08630003c301c000f031f0003c0c6c000f03170003c0c4c000f030f0003c168c000f04af0003c219c000f09730003c253c000f07df0003c21ac000f0a2b0003c0c64000f031d0003c30a4000f0c8b0003c1c6c000f08ed0003c1bc4000f092d0003c24ac000f034f0003c0a84000f06990003c006c000f03270003c1164000f0a410003c001c016f01cb005bc2604016f0749005bc028c016f0c6d005bc0e2c016f055d005bc19b4016f0023005bc0134016f04bf01bb4028e12e600a382468028e0c2600a3800a80dda000f086d0003c028c000f06c10003c206c000f0007035e4006e0a32001b81868006e0622001b818a8006e10ce001b80b98006e10c6001b86038006e063e001b818d8006e062e001b81898006e061e001b82578006e02ba001b86128006e069e001b834c8006e026a001b82d18006e07f2001b818c8006e063a001b84358006e066e001b84b98006e1456001b83cf8006e01f6001b80048006e08b2001b85208006e00ee001b803c8006e0696001b81c58006e05aa001b83cd8006e18d2001b86378006e18d603f68004c05cc001306c70004c0c94001307430004c0ba400130c5b0004c20e40013032d0004c05540013062b0004c013409dd000580008001602ba0005861280016026a0005864580016000a000980af8002610ea000983d28002610ae000983d4800260efe000985e980026062e0009841d800260fbe0009818980026061e000980048006e0e42001b800d802de016e00d5828980356061a00d581a780356062200d5802d80356054200d5800180356062a00d5845c80356142a00d5805280356101a00d580598035609e200d5855280356094e00d5809e803560e8a00d584d380356017e0c2e805bc21d4016f0317005bc0c4c016f015f005bc215c016f083b005bc0574016f0c25005bc019c016f0383005bc1164016f0327005bc0654016f00b7006ac016c01ab04fb006ac10f401ab06df05d3402de02ba00b78612802de02be00b7842b802de107600b78033802de070600b7822c802de064e00b780ca802de0eb200b78390802de10ea00b7818b802de016e00d583a2803560e2200d585d380356017e00d5821e8035617c600d58059813aa016f0759005bc1c84016f0875005bc0c5c016f0313005bc1d34016f06e3005bc1df4016f077f005bc0574016f0c25005bc04d4016f0c7d005bc0294016f00b3005bc13ac016f034f05a540296070600a5822c8029608f600a580af80296162200a5855880296137603248033c1d6400cf07210033c1ea400cf08570033c1e9400cf015f0033c22e400cf03150033c0c4400cf043d0033c016c00cf04eb0033c02cc00cf03c50033c028400cf009b0033c10d400cf03350033c0dc400cf091b0033c28c400cf045d0033c26ec0649) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x780008001e02ba000786128001e026a000783cf8001e0bce000786458001e0f420007805b8001e08b2000781c18001e063e0007818d8001e062e000781898001e061e00078003800be0e42002f8017800d60a2600358285800d6061a00358185800d606220035818a800d610c600358433800d6180e00358406800d6094e00358292800d6006a007784a5801de144a007781a9801de06960077814f801de016a0077802c801de00b6007781a8801de069e0077836f801de05a600778559801de025e007782d6801de109600778237801de06ee007782a0801de190e0077809f801de0b62007780a581052006b030d001ac0c44006b0315001ac219c006b080d001ac1c84006b031f001ac0c6c006b) (ReplayFast.packedGroup 2 0x5f03110017c10f4005f015d0017c3094005f07210017c13ac005f00530017c012c005f00210017c00b4005f02a10017c016c005f030d0017c250c005f07df0017c1c6c005f081d0017c30ec005f064f0017c1a7c005f04350017c1444005f03350017c1d14005f09a70017c2154005f0ad30017c1d0c0655000780028001e02e6))))
def a12 : List (Nat × Nat) := [(2,0x55407f03c015e09e048021010002e), (3,0x55407f03c01c80af04f024010802e), (4,0x76b34419741fc0f0072035015008e04081f00e202d0148080032014), (13,0xcbc0e405802bc138090042007c032010), (23,0x1da4d606342aa04001c20d406603201620af05402780e202e010007c02200e), (51,0xd600e507082a0100071037007c032011), (81,0x2aa04780bc03b01800b404802000f8074032004), (82,0x35899742e00e507082000e2030), (91,0x3b583f81c80e10578210102071), (106,0x1ac0cba12c09403b81620af04702040e202d014807c032011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ad0027c0c34009f034f0027c14ac009f03510027c1c84009f04fb0027c0c44009f03150027c0c64009f08690027c0524009f031d0027c0d84009f004f003cc045c00f30b81003cc116400f3004701a34013e0a26004f81868013e0622004f818a8013e11f2004f81918013e0b7e004f818c8013e063a004f84da8013e0e06004f84208013e01f2004f80a48013e10d2004f84338013e10c6004f84a68013e063e004f818d8013e062e004f81898013e061e004f82568013e09f6004f83908013e06a2004f82958013e069e004f83838013e184a004f82548013e0016004f81418013e1556004f85328013e102e004f82f88013e0ba6004f805d8013e017a004f86658013e00f2004f81a58013e14da004f811a8013e0656004f83388013e0846004f83168013e009e045c8005c218c001703290005c293c00170bf30005c0a8c001709290005c01f4001700bd0005c0394001704d1040d400160002000583818001610820005807c80016136a000583cf800161916000580028002e01d6000b80b98002e0c06000b86108002e08b2000b85338002e0292000b818a8002e0016081c80a4c180c0293045900a4c0c64029308f900a4c0c740293032300a4c0d84029305bf00a4c0d1c0293010500a4c040c0655014583018051608b20145836680516062a0145818c80516063a014581b080516068e0145808280516020601c88075c04d401d7031f0075c0c6c01d703170075c0c4c01d707030075c210401d700f90075c26d401d7094d0075c1c1c01d7079f0075c048401d705190075c152401d707210075c1d6401d704fb0075c03ac028b031500a2c0c44028b043d00a2c2bf4028b043f00a2c181c028b02a100a2c012c028b005300a2c02cc028b0c3b00a2c0a4c028b03e100a2c0f7c028b0a4f00a2c026c028b013f00a2c0de4028b014300a2c18b4028b027b00a2c0cac028b022d00a2c16fc028b076d0483403ae063e00eb818d803ae062e00eb8189803ae09f600eb83ac803ae13be00eb8619803ae01d6014583b5805160eda09088090c0c7c0243031b0090c0c5c024303130090c0c340243034f0090c14ac024303510090c0c44024300570090c0c54024303190090c21b4024308690090c0c74024303610090c045c024304590090c2e040243003d01a34045e10c60117802b8045e0652011785278045e17e6011781618045e0d260117805e8045e01ca0117851a8206a000b00010002c1c0c000b08410002c03e4000b09b50002c2534000b07070002c1e7c000b0c8b0002c3094000b071d0002c0014022f0173008bc0414022f0103008bc3084022f01c9008bc0cac022f0269008bc07bc022f025b008bc051c022f003f008bc16fc022f0c45008bc1c24022f0c49008bc1184022f061f008bc00b4022f004b008bc014c022f037f008bc0d84189500f986208303a000b0c250002c1d5c000b0c8b0002c1c74000b031f0002c0c6c000b03170002c0c4c000b00010002c1c0c000b08410002c26d4000b094d0002c001401f30759007cc13ec01f3003f007cc03ac01f30315007cc0c4401f3030d007cc2bf401f3043f007cc145c01f3008f007cc02cc01f302eb007cc0f9c01f30905007cc056401f30155007cc03dc01f30bdf007cc2fa401f308170116403de062a00f78188803de061a00f7828b803de0e1200f78288803de105e00f78346803de05a200f783df803de059a05428075c0c7c01d7031b0075c0c5c01d703130075c13ec01d7071d0075c218c01d707c30075c00d401d7042d0075c311401d70aab0075c014c01d7008f0075c037c01d703290075c2fcc01d704d10524400d610c6003583e1800d6114e00358047800d6016600358532800d60652003585f9800d60c860aba8002c3094000b071d0002c0c7c000b031b0002c0c5c000b03130002c0c3c000b07030002c2104000b094d0002c1c1c000b01710002c1464000b04ab0002c0c34000b034f0002c14ac000b03510002c1c24000b03110002c015c000b03150002c0c64000b08630002c219c000b08690002c0c74000b07c30002c0014006b0745001ac3124006b075b001ac0b44006b00350075c298401d708170075c02ec01d700bd0075c01e401d701c90075c02a401d702af0075c18b401d704d50075c0a2c01d701310075c0cbc01d704830075c26a401d709570075c0b2401d707970075c1fc4129100798168801e60eb6007983a2801e60f3e00798151801e6013e00798627801e607c6007983cb801e6027e007984d4801e606f20079816780e5a006b02d1001ac1d6c006b0863001ac015c006b092f001ac0ca4006b0a4f001ac0a8c006b0c3f001ac0b0c006b00d3001ac12e40c890007828c8001e061a000781888001e062a000784348001e00ae0007838e8001e18b20007822c8001e14c2000780628001e15360007843780722000b07030002c1464000b030d0002c0c44000b03150002c218c000b07c30002c0c64000b031d0002c21a4000b08670002c11dc000b030b0002c187c000b05bf0002c0c7c000b031b0002c0c5c000b03130002c2104000b034f0002c2534000b03510002c015c000b071d0002c0c3c000b05d30002c12bc000b0c590002c2ddc000b0a610002c205c000b081b0002c02f4000b0bcd0002c195c065500018645800060002000580ae80016184a0005809a80016000a00078003800d617a60035803b800d608b2003581c1800d611720035801a801e6062a00798289801e60622030c803bc0c9c00ef06c7003bc03ec00ef09bb0192400d60f4a003583d4800d614260035842b800d606c200358230800d60b7e003583bf800d602e6003580ae800d6184a0035809a800d61172003584de800d612860035818a800d6062200358186800d6087a0035828c800d60a920035802d800d60e4200358275800d6005a00358010800d6006200358029800d6005e0035801a801de0e8a00778388801de017e00778389801de0d8e007780a482a32006b05e7001ac0c34006b050f001ac2e84006b037f001ac1a7c087d) (ReplayFast.packedGroup 3 0x7980cb801e60d0e0079861c801e60ae20079809e801e6011a007984cd801e602a6007982b4801e607160079838b801e6009e007980bc801e6030e007980d7801e614aa00798168801e60f2e068e8027c0a8c125100058000800160e06000584208001601f2000584da800160e0e000583cf800161916000580028013e02ba004f86418013e0e02004f838a8013e17ae004f86128013e08b2004f86108013e0746004f81d08013e062a004f81948013e064a004f80b48013e02da004f81888013e103a004f81528013e0cc2004f804f810f2000b031f0002c0c6c000b03170002c0c4c000b030f0002c0004000b07030002c2104000b00f90002c26d4000b094d0002c322c000b00050027c144c009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa250075c05e401d704490075c0d3c01d704a10075c06ac01d707090075c0c4c01d700730075c0c5c01d708a90075c22f401d708710075c25cc01d70ae30075c00e401d7013d0075c1d141735007981c1801e608b200798192801e6055e007983ab801e60e3a007980ae801e60c0600798194801e61646007985e2801e6018a00798069801e601ca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc250075c1d5c01d7071d0075c057401d703830075c116401d706030075c0ca401d707030075c210401d707070075c1e7c01d700790075c051c01d700570075c252c01d7) (ReplayFast.packedGroup 0 0x75c11dc01d7030b0075c146401d7))))))
def a13 : List (Nat × Nat) := [(0,0x2aa03f81e00af04f024010802e), (2,0x6b02aa03c01c80af04f024010802e), (3,0xd600ff07e03e017c09004001c40c205e01680a4040010), (5,0x1dacd6065d07f83f01f00e405f02000e206101800b4052011), (26,0x6b032e95501fe0fc078039017c08003881840bc030014808002200e), (39,0xfa079038816005a029), (59,0xed60fe0728384102071), (60,0x6b107e03e015009004201c40c2030016807c030010), (117,0x1ac4aa80ff07e03e01c80af04f0240108071016807c030010), (123,0x65c06e0360038018), (124,0x1fe0f9078039015e0a8), (144,0xd605d107f83f01f00e407002f81580a804001c403e019), (162,0xfc07c038016209004081c405c010), (164,0x1ac0cba0fc07c0380102071)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f8200804be10a2012f8254804be0a2e012f8082804be00e6012f81a7803ae00b60cac804dc000401370005004dc1dfc013707bb004dc1b8c013707a9004dc215c013707a5004dc1c0c01370707004dc1e7c01370c8b004dc22e401370943004dc0c5401370311004dc0c3401370519004dc144c01370721004dc1d64013700eb004dc04d40137003b004dc2f4c01370607004dc10f40137005b004dc0a84013704eb004dc01940137005d004dc026c025f043f0097c2074025f06df0097c2454025f08a30097c2734025f0ba10097c0bb4025f09190097c04c4025f01070097c050c025f04390097c04fc025f04cf0097c0cbc025f06b70097c009c025f078902084026e0e42009b83ac8026e09d6009b80298026e0096009b81508026e00b6009b81498026e0c56009b82c58026e07be009b821a8026e0136012f809f804be066a012f82b7804be06f2012f8008804be028603aa802ec0c5400bb0311002ec0c3400bb0513002ec1c1400bb0965002ec294400bb03a3002ec10e400bb05f3002ec10dc00bb0169002ec0a5400bb0017002e403ae000a00eb845c803ae062a00eb8188803ae061a00eb8289803ae0a3200eb83ac803ae191600eb8390803ae0f4a00eb83d4803ae128600eb83a6803ae0dd200eb8000803ae0e0600eb8383803ae0f3e00eb8612803ae0a2e00eb80ae803ae0eae00eb801f803ae0e1200eb8632803ae02a600eb8075804be00b2012f80a0804be0de2012f84f6804be1266012f8202804be081e012f80f4804be025a012f829e804be0782012f80978059e0226016780188059e0be60a428075c1c2401d7003f0075c1d5c01d707210075c179c01d708b90075c0c5401d703110075c0c3401d7050f0075c215c01d703610075c118401d705bf0075c1ea401d707a50075c10f401d700eb00b3c05cc02cf010500b3c040c02cf0c4900b3c0cac02cf037f00b3c2dbc02cf0b7700b3c003c02cf043700b3c131c04e100eb8390803ae117200eb818a803ae062200eb821e803ae00b600eb801f803ae188a00eb8047803ae0eae00eb80ae803ae01d6016784938059e0dfe016780aa81eda02a7031100a9c1b8c02a7043f00a9c207402a709cd00a9c08f4174100eb845c803ae062a00eb8188803ae087a00eb802d803ae0e4200eb83d4803ae10ae00eb83d2803ae02be00eb8622803ae004a00eb8059803ae149e08168002c0004000b07030002c322c000b094d0002c26d4000b08410002c03e4000b00050075c0e0c01d7047b0075c116401d703290075c180c01d703250075c03ac02a702a500a9c054c02cf051300b3c059c02e3072100b8c05c4030f021d00c3c0d44030f005b00c3c000c030f0b5300c3c0c4c030f00bb00c3c034c030f031700c3c2714030f035f00c3c2124030f07cd0473405c60e42017181c1805c608b201718192805c600b201718157805c602960171809e805c6008e0171823a805c60e020171844282faa02cf02c300b3c066402cf019b00b3c013c02cf089b00b3c02a402cf02af00b3c139402cf00e500b3c0fa402cf02b501b64054e01d60153809a8054e07060153822c8054e064a015383018054e06520153823d8054e0e06015384208054e129a015383838054e0f3e0153804c8054e0076015380a58054e02a6016780a38059e00b6016784a58059e144a016782178059e048e016781248059e00e60167859a82d0a02a7003b00a9c1d6402a7072100a9c2d5c02a700b300a9c13ac02a70af900a9c10b402a7031701894052e0e42014b802c8052e1612014b805982a7201330383004cc116401330329004cc0a9401330325004cc180c01330703004cc21040133094d004cc1c1c0133079f004cc14640133009900a5c11d40297070100a5c1c5402970c2100a5c0e84029703a300a5c051c0297016d00a5c05a40297014b00a9c06a402a7092b00a9c192c02a7031700a9c034c02a70871059d4052e0706014b822c8052e064a014b81948052e055e014b83308052e178a014b804f8052e11a6014b81a78052e062e0312804cc0e0c01330459004cc0ca4013302a5004cc0c94013302c3004cc180c01330505004cc11ec0133079f004cc1c740133003d004cc01fc01330757004cc2b940133049b004cc0314013300e3004cc1de40133009f004cc026402970b5700a5c06a4029707eb00a5c18440297014700a5c2894035500eb81c1803ae08b200eb8192803ae0c0600eb8194803ae08f600eb8381803ae108200eb84a6803ae184a00eb80758052e0a26014b80a58054e02a20153810e8054e06a20153802d8054e022e0153818b80c4a02a3071d00a8c057402a3038300a8c116402a3032900a8c016402a30b2300a8c02f402a300c500a8c034c02a300e500a8c2b9402a306a100a8c30e402a304d100a8c04f402a3008d00a8c266c02a3004f00a8c054c02a301d900a8c07d402a3022500a8c1c2402a30a5500a8c0b4402a3079703474052e095a014b80cc8052e0336014b81878052e00ae014b81898052e022e03168075c309401d7071d0075c0e0c01d704590075c0c9401d706030075c0ca401d7047b0075c1c0c01d708410075c253401d707070075c1e7c01d707570075c03ac0297075900a5c00fc02970ae500a5c2cb40297009500a5c023c029700c500a5c2c1402970b5700a5c051c0297005b00a5c252c02970a2500a5c091c029705990124403ae184a00eb83ab803ae0e3a00eb80ae803ae070600eb822c803ae064a00eb8301803ae065200eb823d803ae0e0600eb8420803ae129a00eb8383803ae0f3e00eb828c803ae01d6014b80d48052e0896014b81a88052e02f6014b81898052e0e12014b818b8052e1152014b845e8052e10e2014b84b98052e022e014b80a38052e1296014b85128052e0716014b80da8052e00e6014b85718052e0072014b809e8052e0e8a0b9a808bc21f4022f07cd008bc21c4022f02a3008bc027c022f071d008bc0b0c022f0b53008bc17bc022f05ed008bc0394022f0169008bc2124022f08a5008bc05b40969) (ReplayFast.packedGroup 3 0x738202801ce081e007381a9801ce0a7a007381c4801ce022600738167801ce0696007383e3801ce00e6003880b3c146402cf030f00b3c059c069d01718384805c60a3201718186805c610ea0171818b805c60626017181a8805c60d92017185d0805c60eb608c280b3c1c2402cf038300b3c116402cf032500b3c040c02cf071d00b3c057402cf0a0d00b3c015c02cf00c500b3c01e402cf019700b3c1bfc02cf0c490257404be02ba012f80af804be0706012f823d804be0f9a012f822c804be10ea012f818b804be0626012f8187804be0efe012f83dd804be0f52012f83d2804be0e06012f8383804be02de012f83a3804be0e0a012f84b2804be14a2012f8632804be1886012f8466804be070a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73838e801ce02ba007380af801ce08f6007383e6801ce10ea0073818b801ce062600738187801ce0e9a007383bf801ce0f5200738374801ce0f4a00738381801ce0e0e007383cf801ce0a3200738256801ce10a200738186801ce1426007383ab801ce0e1200738188801ce062a0073848b801ce142a007380b8801ce02ce00738378801ce13da) (ReplayFast.packedGroup 0 0x1ce184a007381c1801ce08b200738192801ce0206))))
def a14 : List (Nat × Nat) := [(2,0x2aa03c01c80af04f024010802e), (46,0xcb813607f83f41dc0de05f0278070019), (57,0x6b12aa03fc1f80e5057827812008403880b8030010), (76,0xd620ff07e03e01c80af04f0240108071017007c032010), (77,0x35815501e00af04f024010802e), (117,0x1ac410007903881b80c203e01d80a403e011), (139,0x756381997c1fe0e405f02000fa0790388184060029), (151,0x1ac41fe0fd078039415e09e04801c40c2018), (165,0x6b12aa02000f20710168080032011), (168,0xd620f8054027812008404001f40e20610168078030011), (169,0x31a039415e099048023805c02c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12782928049e0b0a012782a0811e2010705130041c0c34010703110041c0c54010700030041c016c010707210041c057c010703830041c11ec010707cd0041c1164010708750041c0c5c010703130041c0c3c0107077f0041c1eec0107074d0041c1b8c010707030041c1c1c010700830093c0c94024f01710093c02cc024f04e90093c0f54024f013d0093c011c024f04f50093c04c4024f04750093c1d14024f067f0093c1c04024f08d50093c0d44024f03a10093c1d0c024f016d05dc4020e0efe008383dd8020e0dc6008383be8020e0e8e008383828020e0a42008381d18020e0b8a008380b48020e024a008381948020e15620083804f8020e0176008380698126200330135000cc2f4c00330383000cc116400330875000cc0c5c00330313000cc1dfc003307bb000cc1ea4003307a5000cc0b8c00330703000cc1c1c00330a13000cc00f400330325000cc020c00330173000cc040c00330603000cc0e84003303a3000cc11d400330743000cc2c5c00330127000cc1edc00330855000cc0fec00330155000cc043400330157000cc245c00330453000cc006402ef012f00bbc10f402ef034f00bbc32240a21012f8390804be09d6012f8010810aa010703830041c1164010707070041c1c0c010701350041c2f4c010707a50041c1ea401070a130041c00f4010703250041c00ec0107015f0041c11ec010707cd0041c21d4010703170041c0c4c010700830097c11d4025f07010097c041c025f043d0097c0c44025f03150097c044c025f042d0097c1b84025f0b9f0097c1c440e25011383908044e02be0113802c8044e16120113805982c42020f07210083c05c4020f00b302754020e07060083822c8020e0e0e008383818020e026a008385e98020e0f4a008383d48020e14260083801e8020e064a0083801d8020e0e42008380af8020e08f6008383e68020e10ea0083818b8020e0626008381718020e0f3e008380ae8020e0eae008380b38020e01060107804a8041e011e010782758041e160a0107821e8041e085a010781888041e0dbe010783708041e122a010785318041e173e010781768041e020e011383118044e13a60352801ec0e0c007b0459001ec21d4007b0317001ec0c4c007b077f001ec1eec007b06e3001ec1df4007b07a9001ec1e94007b015f001ec1d1c007b0705001ec2594007b0a51001ec1484007b08b5001ec0e8c007b05c5001ec0564007b0169001ec0494007b0329001ec00f4022701050089c11d4022709ab0089c044c025f043d0097c0d3c025f0c8902884044e021a0113801d8044e0e420113802d8044e09d6011382c88044e02c2011380168044e065a011381078044e0d36026a801ec1eec007b0965001ec1d1c007b0721001ec0e0c007b047b001ec1f34007b0317001ec0c4c007b003d0089c11d4022709ab0089c04340227010f0089c10f40227034f0089c32240a21010f83908043e00b6010f82758043e0166091c801ec1d5c007b04f9001ec01fc007b0373001ec0344007b05f502054009e00e60027804d8009e07060027822c8009e000a0027843a8009e062e002781898009e061e002780008009e0efe002783dd8009e0e06002783838009e1916002782568009e0226002781928009e004e003d80b9800f60206003d8301800f60746003d823a800f60e86003d858b800f6024e003d842a80532004f05190013c0c34004f03110013c0c54004f09170013c213c004f08750013c0c5c004f03130013c04d4004f0bd30013c0d3c004f015f0013c0e0c004f047b0013c1f34004f077f0013c1eec004f07a90013c1e94004f02e30013c1c0c004f07070013c009c007b0475001ec1c04007b03a1001ec05b4007b003d0087c1b24021f03510087c2e7c021f07110389400f60a32003d8186800f60622003d818a800f602be003d83e6800f60f52003d83d2800f60152003d802b800f60b02003d8588800f60386003d805e800f601ca003d82ba800f60eca03b28013c1464004f030d0013c0c44004f03150013c2854004f0a130013c0c5c004f03130013c1c0c004f07070013c1e7c004f071d0013c00f4004f012d0013c1b24004f03510013c0bb4004f037b0013c1b7c004f0a630013c043c004f09190013c0cbc004f09d30013c2b94004f00270097c0e2c025f009502ae404b60e3a012d8157804b6141a012d802b804b60b02012d805e804b6018a012d84468070a022705190089c0c34022703110089c0c54022709170089c213c022703830089c11640227077f0089c1eec022707a90089c21d40227016f0089c1d1c022707050089c259402270a510089c0e8c0227014d0089c0e2c022701690089c26ac022704750089c244402270c430089c041406e500738002801ce02be00738645801ce0136007381c1801ce08f6007383e6801ce08b20073843a801ce062e00738189801ce061e007383d4801ce0f4a00738000801ce184a007380ae801ce0e3a00738097801ce064a00738081801ce00e601138089804b60a26012d8254804b6061a012d8188804b6062a012d848b804b6142a012d83ed804b6101a01768089c3094022701030089c1c740227015f0089c0e0c0227047b0089c1f34022708750089c0c5c0227074d0089c1ea4022706e90089c1e94022707030089c1c1c0227079f0089c284c022707570089c00fc022701670089c02540227008f0089c031402270b050089c05c4022701870089c1bbc022706f10089c27b4022709330089c2f4c02270b390089c10140227040f0089c04b4022709f70089c14f4022704bb0089c30540227011300c9c054c0327035300c9c2a8c0695018786128061e007e018783ab8061e0f4a018783d48061e1426018780ae8061e10ea0187818b8061e0626018780418061e085a018781a78061e0dc2018785d08061e0a2e018783ad8061e0e1208c280b8c016c09b50167801f8059e0eae016785728059e124e016783a18059e0dfe016780aa81eda010707a90041c215c010707a50041c00940107008300b3c0c540621) (ReplayFast.packedGroup 3 0x77d000cc1b8c00330317000cc0c4c0033030f000cc026c00330383000cc116400330073000cc04d400330bd3000cc009c00330721000cc0064010705130041c142c0107030d0041c0d3c0107030b0041c0c440107005b0041c0a84010700030041c0c5401070a150041c2034010700830092c05cc024b01250093c180c024f07430093c28f4024f07b70093c2154024f01550093c14a4024f0525029a404960f76012580b98049607460125828980496061a01258188804960e420125809a8049607060125822c80496062e0125818980496061e012583a38049612ca01258528804960a42012581a58049606a6012582e280496024a012781948049e020a0127823a8049e1356012782538049e0a52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbe7000cc0c5400330865000cc274400330383000cc116400330005000cc00e400330173000cc03fc00330103000cc041400330327000cc25dc0033070302d0400160e12000583a5800160e8a000583ad800161182000585d782a5a000305e70000c322c000300010002c1c1c000b07030002c001400330875000cc1e94003307a9000cc1dfc0033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x87f000cc0c5c00330313000cc0c3c0033077b000cc1e84003309c7000cc26e400330805000cc200c0033012b000cc12b400330851000cc284c00330757000cc1c240033) (ReplayFast.packedGroup 0 0xcc30940033071d000cc05740033))))))
def a15 : List (Nat × Nat) := [(0,0x15501e00af04f024010802e), (2,0xe004f0274132085), (12,0x554057827812008503880b8030010), (30,0x35883fc1fa0ee07282f815007100f806402200e), (131,0x1d58e0608003e81c40dc02900f806402200e), (135,0x65d066032010007903881b80c802900f806402200e), (137,0x3ab1c0ccba55407282000fa0710168080032011), (150,0x1ac41980c804802000fa07103701840bc02d0148080032010), (151,0x38816005201f00c805802200e), (179,0xd6216007f839410007d030814003e011), (184,0xeac7030b802000fa0710370140052011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87f004ec1bbc013b06f1004ec1e44013b0971004ec1424013b014d004ec1d04013b0745004ec1c4411a90097828c8025e061a009781888025e062a009784328025e07060097822c8025e1006009784028025e13a2009784278025e08f6009784b08025e0f9a009785098025e10fe0097818b8025e02820097804b80276064a009d829c8027601da009d807a80276150e009d8506802761346034a804bc26e4012f07df004bc1464012f030d004bc0c44012f0315004bc2194012f047b004bc0e0c012f0961004bc1f34012f0803004bc2014012f09d1004bc21fc012f0317004bc0c4c012f030f004bc1dec012f012b004bc1d1c012f09a7004bc12bc012f0a05004bc02e4012f00ed004bc323c012f0a8905d3400fe109e003f804a800fe01e6003f83f7800fe0792003f81e8800fe057204528011c12b4004705190011c0c34004703110011c0c54004709d10011c213c00470a130011c04d40047071d0011c1534004706790011c0254004700f30011c1fbc004708890011c0f44004702b902294006600020019843f80066062e0019818980066061e001983bd800660dca001983a5800661372001984028006610060019864580066184a001980ae800660e3a0019800c8008e0046003f8289800fe0952003f8186800fe000a003f8188800fe0ba6003f8253800fe062a003f8432800fe13a2003f81c1800fe0fb6003f81c9800fe08b2003f801f8025e0e06009783e18025e17e6009782b28025e15d60097830d8025e0112009781588025e0586009780478025e01c6009781b68025e152a0097832d8025e02ca009780a38025e1216079c801fc0c34007f0311001fc0c54007f0865001fc0e0c007f0459001fc3094007f0803001fc2014007f09d1001fc1f6c007f0961001fc1c74007f015d001fc21fc007f0317001fc0c4c007f09c7001fc1dec007f0327001fc01ec007f00ff001fc0d3c007f0c8d001fc1bc4007f0971001fc03cc007f0a8901a94008e0256002384068008e1916002386128008e0e3a002380ae8008e0ef6002383d08008e138e002383798008e0e96002384dc8008e100a002383ab8008e007e002380118025e07060097823d8025e08b20097804b802760e06009d83e18027617e6009d857580276165a009d8194802760c36009d816180276012a009d8062802761112009d81e58027616ae009d80a38027600b6009d804e8047e062a011f81888047e087a011f837781422013b0c25004ec0574013b087f004ec0c5c013b06e5004ec1bcc013b0783004ec26e4013b0805004ec200c013b012b004ec2744013b0083004ec2bcc013b0c23004ec268c013b030d004ec0d2c0621009781c18025e08b2009786128025e007e009783ab8025e0e3a009780ae8025e138e009783728025e0de6009783c18025e1372009784018025e064e0097807f8025e0ea60097803d8025e012e009d8192802760136009d818a802760622009d818680276087a009d8611802760de2009d84b8802760f7a009d821b80276012a0aec804dc201401370803004dc2b5c013700f305044025e138e009786128025e007e0097803d8025e07060097822c8025e064e0097807f8025e0eae0097838e8025e02ba009783728025e0de6009783c18025e1372009784018025e012e009b818a8026e0622009b81868026e14d2009b86118026e00b2009b84ea83232012f0c25004bc0574012f087f004bc0c5c012f0313004bc271c012f077b004bc1b94012f06f3004bc1e0c012f074b004bc26e4012f0805004bc200c012f0961004bc2744012f0083004bc308c012f030d004bc0d3c012f06ef004bc1bc4012f0971004bc1424012f0353004bc28ec012f00f305444020e0eae008380ae8020e0256008385028020e012a0c8c803dc309400f70383003dc116400f70327003dc03fc00f7071d003dc057400f706e5003dc1bcc00f70783003dc26e400f70803003dc016c00f70027003dc29ec00f70b5d003dc0c5400f70c23003dc0c440619002780748009e011e00278059826ca00470c250011c0574004707f90011c0d84004704610011c16fc0047077b0011c1b94004706f30011c1e0c004709b90011c2014004708030011c216c004703150011c0c440047030d0011c145c00470c230011c1c240047007b0011c1c0c004707c30011c3194004700230013c040c004f010501954008e18ba0023843d8008e1006002384028008e10b60023801f8008e0eae002380958008e101a0023838e8008e138e002383fc8008e004e0023840b8008e064a002381948008e0112002382988008e05d6002385408008e012a0023804b8008e013a0023803e8008e11d2002380118222200f70803003dc201400f7085b003dc0c5400f70311003dc0c3400f70517003dc1c2400f706f3003dc309400f7015d003dc26e400f706e5003dc1e0c00f70c23003dc317400f7087b003dc00fc00f707f9003dc0d8400f70461003dc271c00f7083b003dc009c00f70173003dc03fc00f70103003dc041400f70327003dc12c400f70567003dc116400f702e9003dc0c8400f7007b0041c29a40107043d0041c089c0107078f021c401ee0e12007b862e801ee007e007b83ab801ee0256007b8406801ee0e3a007b80ae801ee0ef6007b84dc801ee100a007b83fc801ee0282007b802d801ee15e2007b8239801ee0062007b803d8020e011e008380aa8020e023e008384448020e1122008382f48020e068a0083840582a02004f03150013c0c44004f003f0013c1c74004f077b0013c1bcc004f074b0013c2014004f00270041c10f4010706f10041c27c4010705090041c058c010705c10041c26bc0107043f0041c30540107000f0041c0f14010700b3036a401ce061a0073801f801ce0eae0073838e801ce14d20073802c801ce13aa09f48013c0c54004f03110013c00fc004f012b0013c2034004f015d0013c271c004f06e50013c1d2c004f08050013c200c004f07f90013c0504004f005b0013c2bc4004f00250013c00c4004f098f0013c24940871) (ReplayFast.packedGroup 3 0x9784328025e08f6009781c18025e12c2009783e68025e10fe0097818b8025e0626009781878025e095a0097800c8025e0ef6009783d08025e138e009784028025e1006009780118025e08ea0097804e8025e003a0097804b80d3a0173071f005cc1b9c1505001d84dc800760fbe001d828c80076061a001d818880076062a001d8432800760706001d822c8007610fe001d818b800760626001d818780076095a001d840180076100a001d84e880076109e001d819c800761426001d809a800760dca001d83c180076027a001d800e802e60a4a00b984d8802e612ae00b983a2802e6134e00b9809b802e6087600b98192802e6079e00b98076820c2013b077b004ec1bcc013b074b004ec2014013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b9000ec322c003b0327000ec025c003b0173000ec03fc003b06c7000ec03ec003b00fd000ec11d4003b0743000ec0c94003b0977000ec0274003b001d008fc1d1c023f09a7008fc0ba4023f034f008fc11cc023f05a3008fc0a84023f0155008fc046c023f09cf02194025e1916009780008025e0a32009781868025e06220097818a8025e0172) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x865000ec0e0c003b0459000ec200c003b0805000ec2744003b087f000ec0c5c003b0313000ec0c3c003b04ad000ec284c003b0019000ec04d4003b09c7000ec1dec003b) (ReplayFast.packedGroup 0 0xec0004003b0519000ec0c34003b0311000ec0c54003b))))))
def a16 : List (Nat × Nat) := [(12,0x15501e00af04f024005c018), (14,0x2aa03f81e00af04f024005c010), (17,0xd625d2066032013c09004001fc0e206e03080f8032010), (19,0x1ac42220fe078038010005001f00c0052020), (31,0x1ac42c208003f81b80a803e010007c03200e), (57,0x2fc03f41f20af04001c40c202800f8074030011), (61,0x1ac4aa80fe07802140e203e0148080030011), (65,0x1ac4cba55404282000c205001f008003e01d), (77,0x358997410a08003f81f40dc06102f014007c020), (92,0x32e82140e2051)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d0012c00ec004b00010012c04ac004b080d0012c322c004b07210012c21fc004b03170012c0c4c004b077b0012c1e84004b09c70012c1b94004b074b0012c26e4004b08030012c0094012f0383004bc1164012f00970058c1c0c016307bb0058c1f0c01630bf30058c0194016303290058c05bc0163014b0058c0254016304750058c1c04016303a30058c05a4016300b10076c10b401db06df0076c260c01db067f0076c0444073100b18390802c609d600b180678192a012b0383004ac1164012b077b004ac26e4012b07c3004ac0ca4012b02a5004ac2fcc012b07bb004ac11ec012b07f9004ac0574012b0757004ac186c012b0ac7004ac01fc012b0091004ac0254016300c50058c0344016301690058c232c016304ed0058c0bbc016309ff0058c2d5c016303b10058c1f34016303650058c02c401db028d0076c0a3c01db016d02094025e004a009781c18025e08b20097800c8025e003a0097801d8025e0002009780958025e101a009786458025e0e42009784e38025e064e009783a98025e012e00ed823a803b6023e00ed807680496087a01258377804960de2012584f88049600ca012580b1804960b82012584d780496087e0125860a8049616120125805980f1201db03830076c116401db03270076c1d5401db07530076c11ec01db087f0076c0c5c01db09c70076c1dec01db06f30076c1d2c01db03110076c0c5401db09610076c03b4024b06f10092c1e44024b09710092c257c024b034b0092c0d4c024b04d90092c0a54024b029f0092c005c024b00cb024e403b6100600ed8402803b6062200ed818a803b613a200ed84b0803b6138e00ed8095803b6101a00ed81c1803b608b200ed8193803b6023e00ed801d803b6026a00ed843f803b6062e00ed8189803b60ef600ed83d0803b6137200ed81a7803b6024a00ed83a1803b60e8200ed8093803b6028e00ed827d803b60dbe00ed8531803b6174e00ed84fc803b601da0a888093c179c024f087f0093c0c5c024f03130093c271c024f012b0093c2034024f011f0093c0d3c024f050f0093c1d4c024f08050093c200c024f01090093c307c024f040b0093c0dfc024f0719042a4049607060125822c80496064e0125808f8049600760125818b804960626012585d180496065201258076804960296012585438049614c6042c808fc1d54023f0753008fc11ec023f0383008fc1c84023f005b008fc13ac023f00e9008fc02cc023f03d1008fc209c023f0a6b008fc0afc1175009781c18025e08b2009781938025e0ea60097801d8025e0e42009784e38025e100a009784018025e02ba0097804b8047e0202011f818a8047e0622011f821e8047e0dde011f83788047e13e2011f84b88047e00ca011f82e08047e086e011f84d78047e182a01088080c27440203003f033c4025e0076009783908025e00b600978013813aa004b00190012c0074004b003b0012c0004004b012b0012c2034004b0c8b0012c1c84004b01350012c271c004b077b0012c26e4004b08050012c200c004b07f90012c216c004b0c5d0012c0c54004b03110012c0c34004b0025004bc1c0c012f07c3004bc0194012f043d004bc016c012f02a1004bc13ac012f0031004bc02cc012f00cf004bc2904012f0a8d004bc2fcc012f0329004bc2d4c012f009f004bc10240b8d006583bd801960de6006583a580196100a00658377801960de205088015c1d5c0057003b0015c1c84005702a10015c13ac005700650015c023c0057005d0015c1eac0bc100258000800961006002584028009610b60025818a8009606220025862e8009610f60025809580096003a00258406800960032002583bd800960de6002583a5800960ff2002586458009612720025841d80096012e00258012800ae013a002b821e800ae0dde002b8378800ae0f22002b84f8800ae12e2002b8284800ae0056010182e080406135e043e804ec200c013b0805004ec216c013b0315004ec0c44013b003b004ec1c84013b09c7004ec016c013b0861004ec13ac013b0853004ec10dc013b00b3004ec1c5c013b03c5004ec1e4c013b00a1004ec10fc013b065f0540400960ff20025843d8009610760025862e8009612720025840180096100a0025842d80096062a002581888009606c2002584e3800960ef600258379800960e96002584df80096068e002582b1800960b8e0025801280276087a009d8377802760de2009d845b8027612e2009d84af80276027e009d82518027609b2009d800b80276019606948012c1fe4004b05630012c171c004b03610012c0d1c004b04590012c0c44004b003b0012c04ac004b080d0012c1c84004b08050012c200c004b01410012c016c004b08610012c13ac004b01070012c0094013b04a3004ec214c013b00b3004ec0c94013b081d004ec1c5c013b0b9705f14025e1006009784028025e10b60097818a8025e0622009780958025e101a009784e38025e0ef6009783798025e0e96009780148025e087a009783778025e0de2009784f88025e12e2009782848025e0b820097821b8025e135e0097800b8025e087e0097860a82e12005307f90014c21ec0053083b0014c3174005309390014c00ec005307210014c016c005304eb0014c2d940053008f0014c02cc00530a810014c2844005307670296400760032001d80008007610fe001d818b800760626001d818780076138e001d83bd800761372001d8645800760a32001d825680076061a001d818880076062a001d8432800760706001d822c800760172001d800e800a60e06002983e1800a617e600298194800a60202002980148025e08ea009785da8025e1766009780a68025e0e8a0097838882302005302a50014c21fc005303170014c0c4c0053030f0014c12b4005305190014c0c34005303110014c0c54005308650014c200c005308050014c27440053084f0014c284c005301350014c1fe40053015d0014c153400530ad70014c01fc005300910014c0254005302ef0014c1fbc005309ff0014c00a408a5) (ReplayFast.packedGroup 3 0x3b000ac2034002b0721000ac04d4002b0361000ac1184002b05bf000ac0504002b005b000ac13ac002b0861000ac00c4002b00b3000ac10dc002b0853000ac1fbc002b0a8d000ac0f24002b03cb000ac2f8c002b0717000ac0c9c002b00150017c03ec005f06190017c0c94005f002f05cb4025e1006009784028025e10b60097818a8025e0622009781868025e18ba009780b98025e0076009783908025e026a009783fc8025e06c2009782308025e138e009783bd8025e1372009780958025e01fe009780818025e020a009781938025e0962009782b38025e151a009783a38025e05d2009783a18025e0062009784ae8025e09d60097821e8025e0de2009784b88025e0f1e05c88012c0064004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158401800560ff20015842d8005610f60015862e80056062a0015841d8005612720015818880056012e0015800a8005e087a001783778005e0de20017845b8005e12e2001783c78005e027e0017821b8005e08720017814f8005e002e002f814a800be0c46002f803480182002b085b000ac0c54002b0311000ac0c34002b0939000ac05cc002b) (ReplayFast.packedGroup 0 0x5602e60015801d8005602560015840680056138e001584dc80056100a))))
def a17 : List (Nat × Nat) := [(10,0x35815501fc0af04f0214102071017007c032011), (14,0x15501e00af04f024005c010), (18,0x2aa03c015e09e048020005c01f), (20,0x1ac01fc08504001c40c202900f806402200e), (21,0x65c07f83e01dc0de066032017c09e04001c40c202900f806402200e), (50,0xf807802bc152085), (74,0x1ac4aa80ff07702f810a08003881840a003e010007c03200e), (78,0xd600e10578214100071037017805c02900f806402200e), (128,0xd6265d066032010007f03701840a003e010007c03200e), (143,0xd6208003f81c407c02900f806402200e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94f0040c1bd411d5005184698014610e20051823d8014607060051828c80146061a0051818880146062a0051827b8014600860051842480146163a0051804880146018a0051848f80146028e00518028802061296008181e38020607160081814f81e62003f07a1000fc27f4003f005f000fc1464003f030d000fc0c44003f0315000fc007c010308710040c258c010303170040c0c4c0103030f0040c0d4401030b1b0040c04f4010300430040c224c095d001f83d08007e00be001f837b8007e003e0081823a80206129e0081837a823aa003f095b000fc1e84003f09fd000fc017c003f0383000fc1164003f0327000fc1bdc003f071d000fc1d84003f001f0040c1e5c010300870040c0204011303290044c0224012703250049c01f4012700c50049c2834012701b70049c1b4c0311008983a1802260e3a008984fa80226172e0089806280226028e008985068022616ca01b68043c256c010f07950043c1e84010f09fd0043c1bdc010f013d0043c010c010f05870043c0634010f01890043c051c16d90081803f802060ec20081838e802060f5e0081826680206018a00818506806da003f005f000fc0e0c003f0459000fc0c9c003f0761000fc1c74003f095b000fc1e84003f09fd000fc1be4003f072d000fc007c010300690040c0204010f00c50043c13e4010f00890043c021c031d00818506802060a5a00818053806e200fb0761003ec13e400fb046304cd401a602d600698192801a60f9e0c5a800fc017c003f0383000fc1164003f0327000fc1d84003f095b000fc1e54003f07a1000fc27f4003f06f7000fc0ca4003f001f0034c04f400d300430034c256400d3096d0034c161c00d301890034c062c00d3038b0034c051c00d30075065f4007e013e001f803f8007e0706001f822c8007e064e001f83b08007e0e3a001f81508007e0a32001f81868007e0622001f818a8007e0632001f818e8007e1242001f82c48007e0a9e001f824d8007e0126001f80628007e003e0069814d801a6141a00698296801a60372006984ee8062200bf0519002fc0c3400bf0311002fc0c5400bf031f002fc22e400bf0863002fc0c6c00bf07a1002fc25fc00bf09fd002fc256c00bf0317002fc0c4c00bf030f002fc0d3c00bf052b002fc0d4400bf04af002fc015c00bf0b6d002fc283c10350019861280066002a001981c18006608b20019819380066003a0019807f80062003b07a5000ec1ea4003b077f000ec2144003b0795050d40066184a001983b080066002a001981c18006608b20019838e800660dee001983d08006612fe001984fe8006618aa001980bd800660956001980bc8006605260019802b80066141a0019818780066018a0019818980066062e001984548006610e2001984ad8006602ea0019859080066141e001982978006617a20019809e8006602fe001984248006611d60019803e82f6a002b0519000ac0c34002b0311000ac0c54002b06f7000ac0c7c002b08b9000ac0c6c002b097f000ac0c5c002b0c55000ac0c4c002b030f025540006191600018000800561372001583bd800560f420015800c80056003a0015800a8017e0a26005f81868017e0622005f818a8017e10ca005f81c18017e08b2005f802f801a602e600698030801a60e06006983dd801a60f86006982be8180a00c301730030c0e0c00c304590030c1dec00c306f30030c1d2c00c309b90030c201400c308030030c1b1c00c303270030c1d0c00c300ff0030c03ec00c304750030c0c9400c307470030c0ba400c3002f0030c257400c308390030c267c00c3079102e44017e0a26005f81868017e0622005f818a8017e10ca005f81c18017e08b2005f81c98017e08f6005f84b08017e0f9a005f80958017e101a005f83908017e10fe005f818b8017e0626005f83bd8017e1372005f84028017e1006005f80128017e0e06005f83e18017e17e6005f82b28017e00ca005f81618017e069e005f82c68017e0006005f84738017e0102023a8012c0c34004b03110012c0c54004b08650012c0e0c004b04590012c11ec004b08030012c2014004b09d10012c2584004b087f0012c0c5c004b03130012c0c3c004b09c70012c1dec004b06f30012c1d2c004b09b90012c0c9c004b0025002fc11d400bf0061002fc0d3c00bf06ef002fc1bc400bf08b7002fc267c00bf095f002fc1e4400bf013f002fc0d4c00bf04d9002fc0d2c00bf029f002fc2a2400bf00cb002fc0a5400bf00ef002f4018607060061822c80186064e0061849b8018608f6006183e6801860e420061802d801860062006183a1801860e820061801d8018609d20061809e8018609ea006183a282352007700e9001dc02cc007703d1001dc14b4007703c5001dc0afc1175003181c1800c608b20031823d800c60f9a003185d1800c601ea0be28012c0c34004b03110012c0c54004b09d10012c1c84004b03130012c011c004b06790012c03cc004b008f0012c2a24004b04e90012c0d4c004b099f01a740056003a0015800c800560002001583bd800560f42001584e380056137200158402800561006001583fc800561916001580128005602e60015800a800c60e06003183dd800c60f86003182be800c616ea003181d1800c600ca00318301800c602d20031822c800c607060031842d800c618ba0031818a800c6110200318188800c6086e003183d1810f2002b0173000ac1dec002b09b9000ac2014002b0803000ac322c002b00150018c0e0c006304590018c1b1c006303270018c1d0c006300ff0018c03ec006304750018c0c94006307470018c0ba40063095d0018c00bc006308390018c1bc4006309710018c1e3c0b91002f8401800be100a002f83bd800be0e8e002f84dc800be0e86002f8174800be12ba002f846a800be0c4e002f8091800be0b92002f82ef800be0e320792800bc1d0c002f003b000bc1c84002f0141000bc016c002f02a1000bc000c002f04eb000bc11cc002f0031000bc0554002f011b000bc1fbc002f0535000bc1d740865) (ReplayFast.packedGroup 3 0x981a78002602e6000981868002606220009818a80026064e0009836380026016e0009807d800260e86000980e3800260012005183a380146027a08d48026c1b14009b081b0026c18ac009b004d02b64007e026a001f828c8007e061a001f800f8014610ea005183d2801460f52005183bf8014617a60051818b8014612b60051818980146001a005183da80146069e005180a3801460d92005184968014616da005185078070a003f005f000fc0e0c003f0459000fc0c9c003f0135000fc1464003f06f7000fc1e84003f097f000fc27f4003f001f0028c112400a3034f0028c10bc00a303130028c0c5c00a308a90028c21c400a309370028c256c00a304af0028c168c00a300510040c11d40103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x97f0004c04d4001305190004c0c34001303110004c0c54001303190004c0c74001303610004c1be4001306f70004c0c7c001308630004c0c6c0013095b0004c0c5c001303130004c0c3c0013034f0004c0d44001304af0004c168c0013004d0004c002400a304590028c0d1c00a3094f0028c1bd411d50009828c8002606360009818b800260626) (ReplayFast.packedGroup 0 0x1307a10004c27f40013))))
def a18 : List (Nat × Nat) := [(0,0xaa80f0057827812002e), (4,0x35803f81e00e4057827c12008404081c4032010), (10,0x1ac015e09f0480210030010), (11,0x35884001f20f407803901c20d406401c407c02900f806402200e), (12,0xaa80fe057827c12008403881b8030010), (14,0x39415e09f0480210030010), (15,0x3f815e09f048021010007103700b8032010), (18,0xba20fe057827810a080038806402200e), (23,0x8003f41f20f0070836415e085), (24,0x1ac41fc0f806a01c40c805402800f8060029), (29,0x1ac422208003f81c40dc05e02800f8060029), (38,0x35819740e206101680a403a019), (47,0xd600af04f824010808003881b8032010), (48,0x1ac41fc0f00578214102071), (52,0x1dac1f20e406a032411c07c), (62,0x6b10b002000fe07d0308140040019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51808180146020a00518028801660f4a005983d4801660efe005984b480166133a07d68028c1bdc00a3097f0028c26d400a300f90028c315403dd001d800c800760e0e001d86128007602ba001d837c800760dee001d809d80076003a0051843a801460f4a005183d4801460efe0051818b801460736005184ad8014612d2005184be801460626005184758014617c2005183f38014617a60051818680146069e0051809e8014606220051802d8014615e20051818a80146011e00518523822e2003b0019000ec1c1c003b06f7000ec25fc003b09fd000ec26d4003b00f9000ec3154003b0517000ec0c34003b0311000ec0c54003b005f000ec0e0c003b047b000ec1164003b0325000ec007400a308710028c1ca400a307330028c0c5c00a309470028c0c4c00a307cd0028c0144069d001d828b8007612fe001d86128007612b6001d800e80166069e005980f080166039e005981898016600b2008180228020616520316800ec256c003b0383000ec1164003b0329000ec0b0c003b047b000ec3094003b015d000ec1c84003b005b000ec007401030ab50040c0a8c0103009f0040c1dbc010300c50040c034c010300e50040c0f6c01030cd10040c2b940103008d0040c30e403a1005f837b8017e12fe005f862a8017e0a2e005f81868017e0622005f818a8017e0032005f807c8017e136a005f83838017e13fa005f86128017e02ba005f83908017e063e005f86338017e10c6005f818d8017e12b6005f818b8017e0626005f81878017e069e005f81a88017e094a005f80058017e008a0aaa800cc30940033015d000cc1be4003306f7000cc006400bf0173002fc03fc00bf0105002fc017c010307a50040c1dfc010307950040c262c0103099d00f84017e184a005f800c8017e01fe005f81938017e08b2005f81c18017e063e005f818d8017e062e005f81898017e061e005f80828017e0206005f80b98017e02ba005f837c8017e0dee005f83d08017e12fe005f84fe8017e18aa005f827d8017e03ce005f81be8017e03c6005f80f88017e03e6005f830f8017e0e86005f85298017e18c6005f862d8017e05d2005f80fe8017e03ae005f80f68017e0d76005f841c8017e027a005f80078017e0e7a005f834e8017e0142005f82638017e05be005f816e8017e101a005f82678017e03d6005f809f8147200330c25000cc057400330721000cc1be4003306f7000cc04ec00330019002fc21d400bf07a5002fc1ea400bf077f002fc0c5c00bf0795002fc256c00bf098b002fc25f400bf0313002fc1f9c00bf0bd3002fc0c3400bf034f002fc011400bf0311002fc016c00bf0af1002fc0c5400bf008f002fc22e400bf0917002fc1f6c191900198612800660dee001983d08006612fe001984fe8006618aa0019828b80066061a0019818880066062a00198614800660032005f80288017e0892005f81a78017e03c2005f81898017e00b2005f818b8017e10e2005f85948017e12b6005f80228129200a305170028c309400a307210028c007400a308710028c0c5c00a303130028c0c3c00a303510028c283400a300b30028c204400a3013d0028c011400a3089302524007600b6001d823d800760706001d828b80076184a001d83908007612b6001d800e8014606a2005180e88014606260051802280146062e0051856d8014610fa0051805982d6a003b005b000ec11ec003b0383000ec3094003b0721000ec2834003b00b3000ec2044003b013d000ec0114003b0959000ec25b4003b01d5000ec074c003b02a7035f400660a2e001981868006606220019818a8006606320019818e80066184a0019839080066063e001984318006610ce00198435800660636001984ad80066101a0019845680066062e0019818980066061e001981a78006609f6001981a880066094a001982ee80066177e0019840d8006601660019805080f12001300010004c322c001305190004c0c34001303110004c0c5400130009000cc2f2400330019000ec04d4003b000d000ec05cc003b001d0028c1e9400a3077f0028c22e400a3099d0028c256c00a30be1034b4007602e6001d85e4800760df2001d86458007612fe001d84da8007601f2001d80a283082001b01350006c2f24001b07070006c1464001b030d0006c0c44001b03150006c1bdc001b0c8b0006c0074001b015f0006c21d4001b07a50006c1ea4001b077f0006c22e4001b09170006c2f4c001b03170006c0e6c001b095b0006c0e0c001b047b0006c11d4001b07db0006c0c4c001b08eb0006c2f84001b04590006c1f34001b034f0006c04f4001b03250006c003400a3012d0364400761792001d83838007612fe001d84fe80076136a001d807c80076003a005181c18014608f60051823a8014608b20051838e80146064a005181948014600fe005180288017e01a6005f80688017e16ae005f84f28017e027a09d88028c0e0c00a304590028c0ca400a3007f0028c0a9400a303250028c1c7400a305050028c146400a3051b0028c13b400a3009f0028c0d3c00a3042f0028c06b400a303130028c1e5c00a303170028c06bc00a308a90028c1f6c0afd001d85e4800760a32001d8186800760622001d818a800760632001d818e800760dee001d818f8007610da001d84318007610d2001d802f800760636001d84ad800760ede001d83b5800760eda001d840b80076062e001d81b78007617e6001d8194800760626001d844c80076061e04ae800cc1c1c003306f7000cc309400330015000cc007400330383000cc11ec0033097f000cc27f4003309b5000cc1164003300f9000cc315400330179000cc05ec00330183000cc060400330603000cc12ac00330057000cc045c0033030f000cc0c5c06250009828c80026061a0009818880026062a00098000800261916000986148002600320009809a80026003e000980b98002600120051845c8014607060051822c801460d8e0051803b828f2001300090028c0e0c00a304590028c0c9c00a300b70028c03fc08e9) (ReplayFast.packedGroup 3 0x5980478016601660059803e8016617c60059851d80c9200a307950028c011c00a307210028c0c7c00a3031b0028c0c5c00a303130028c13ec00a30051002cc10f400b3034f002cc10b400b30311002cc263400b309d5002cc2c2400b30315002cc211c00b300b3000e40146063e0051818d80146062e005181898014609f6005183ca80146008e0051809a801460e4200518150801460006005183f280146005a0051801080146011e005180598014609020051800e80146062a0051818880146061a0051821f801460bf6005184c680146055a00518099801460c7e0051809b8261a003b0319000ec30a4003b0223000ec22b406390019837c80066184a001980ae800660032001d800e8014602e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1470040c13ec0103094b0040c2894010303130040c111c010304450040c0c5c0103007500ef4017e087a005f81888017e062a005f83908017e00be0081821780206040a008185a580206011e0b1e802fc2c9400bf0b29002fc0d3c00bf031701894016607060059822c80166064e005983a980166008e005983908016600b600598001801660fca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x190028c011c00a307a10028c27f400a3097f0028c04d400a307210028c1be400a306f70028c256c00a30051002fc0e0c00bf0459002fc0c9c00bf0059002fc017c0103) (ReplayFast.packedGroup 0 0xa3))))))
def a19 : List (Nat × Nat) := [(4,0x15501e00af048021005c010), (6,0x1fe0f0057827c12008404000b8032010), (12,0x55407802bc13e09004201c4030011), (14,0x6b032e85c02c00fe07802000e206102a00c0032011), (40,0x55407f03c01c80d4057827c12008404001c40c2011), (44,0xd6255407f021010007103080a4032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53002ac02cc00ab03bb002ac109c00ab0319002ac21ac00ab0159002ac04dc00ab02b7002ac0c7400ab0ab9002ac0d8400ab06f5002ac0d1c00ab0259002ac094c00ab045b002ac116400ab0685002ac03ec00ab06a3002ac059410bd0011837b800460df2001184bf800460f42001184fe8004612b60011804380046063e0011818d80046062e001181898004609f6001181508004600060011804480046027a001185b1800460082001184ac8004612da0011847580046061a001182958004606a2001180088015606a6005584a78015606220055802a801ae00d60075810b801d604260075818a801d6052a0075803a8022e0912008b84338022e0cba03768044c000c011302a10044c1bdc011306f90044c25fc011307a10044c27f40113095b0044c021c011307950044c0c7c0113031b0044c0c5c011303130044c13ec011301350044c1c84011307e50044c00b4011300210044c012c011300110044c2634011305f90044c30ac011302910044c04cc011306f50044c0efc011309870044c0554011307390044c0acc011301370044c0224011703150045c0c440117043f0045c0ab40c7d0089814880226063e0089818d80226062e008981898022609f6008980b9802260e420089818c8022610ce0089818e80226101a008981b08022608b6008982c180226068e008982488022604ca008981338022607260089822c802260f2e0089807d8022601fa0089830680226064a008983a18022605d204728008c0c7c0023031b0008c0c5c002303130008c13ec002307210008c1bdc0023030d0008c14ac002303510008c1804002303110008c0f84002304c30008c04fc002303150008c02bc002308350008c219c0023081b0008c050c0023080d0008c00440a65008783ca8021e063e0087818d8021e062e008781898021e09f6008780b98021e026a008783908021e02ba008780238021e01fe008780818021e020a0087804380226085a008981048022604ba0089812f80226161200898156802260e860089862d8022605d200898016802260c7e00898239802260d760089809b8022605be09868043c0414010f01030043c03fc010f00470043c1e54010f031f0043c0c6c010f03170043c0c4c010f04fb0043c05cc010f01350043c1c84010f02a10043c000c010f07e50043c00b4010f00210043c012c010f00870044c2634011305f90044c0a44011301330044c0efc011309870044c022c011301370044c0ef4011304e70044c0a5c011306830044c0a1c07bd008781508021e063e0087818d8021e062e008781898021e061a008782958021e06a2008781888021e09860087818a8021e009a008781968021e04320087862d8086a00a30c8b0028c000400a300090028c006400a301350028c1c8400a306f90028c1bdc00a300510043c0b84010f015f0043c21d4010f06e90043c215c010f077f0043c1df4010f0bd30043c20ec010f03170043c1e54010f095b0043c0c4c010f005f0043c0e0c010f04590043c0204010f00870044c11d4011306f50044c2a4c0113096d0044c25d4011303290044c0a94011300890046c10f4011b034f0046c0c44011b098d0046c30ac011b082501a5402260652008981528022612da00898193802260f2a00898390802260006008985f180226013e00898615802260176008980698022609320089818680226019203528043c0e0c010f04590043c0c9c010f08750043c0c5c010f03130043c1dfc010f07950043c011c010f00590043c1d84010f043d0043c0d3c010f03110043c2634010f0a99018a4020610ea0081818b802060626008180a380206174204fa802fc1dfc00bf0795002fc1ea400bf07a5002fc04d400bf0721002fc22e400bf0943002fc0c5400bf080d002fc0c4400bf030d002fc10f400bf0607002fc263400bf0b63002fc016c00bf02a1002fc0a4400bf0c2b002fc11e400bf0133002fc261c00bf0137002fc1abc00bf0583002fc10fc00bf081d002fc1b7c1229005180048014600020051837b801461916005183d08014600a2005f802f8020608ea0081837a80206110e008184a7823aa00bf0c8b002fc000400bf0009002fc014400bf07a1002fc27f400bf097f002fc006400bf0721002fc1be400bf06f7002fc0c7c00bf031b002fc0c5c00bf0313002fc13ec00bf005f0040c1e54010300810043c10f4010f034f0043c10b4010f03110043c2634010f0b630043c2c24010f03150043c0a44010f000f0043c0ab4010f002d0043c0084010f00b30043c30a4010f0aab0043c0eec010f03c30043c1f2c010f01590043c0594010f00a90043c206c010f0653042f4017e110e005f802f8021e027a008780208021e112608008040c000c0103097f0040c322c010307a10040c27f40103031f0040c0c6c010303170040c0c4c010304fb0040c1c84010306f70040c1e54010300810043c1f94010f013d0043c2d8c010f08eb0043c161c010f00330043c253c11b9008183ca802060006008181508020612fe008183d08020613fa0081818f8020606360081818b8020606260081827d802060e420081837b802060166008180408021e087e008781a88021e0622008786158021e062a0087837a82862010300530040c012c010307950040c000c010302a10040c25fc010307a10040c27f40103031f0040c0c6c010303170040c0c4c010304fb0040c1be4010306f70040c0a4c010303df0040c04fc010308350040c238c010301430040c315c0103098d0040c0c34010300330040c0c4401030b93018a401460f42005184fe8014612fe0051800c80146026a005180238014600a20081843880206062e008181898020609f60081802f8020607060081802c8020608b2008181a780206085a0081859280c9a00bf0871002fc0c5c00bf0313002fc13ec00bf0733002fc1ca400bf0859002fc1c8400bf0863002fc0c5400bf0311002fc10f400bf043f002fc2bf400bf02a1002fc0a4c00bf004b002fc02cc00bf04c3002fc28fc00bf0a5f002fc02ac104d) (ReplayFast.packedGroup 3 0x1350008c1be4002306f70008c014400230011003ac2f4c00eb005f003ac0e0c00eb0459003ac0c9c00eb0077003ac03fc08e9001183d08004612fe00118035800460022007581c1801d608b20075805b801d60d4e04748035c05cc00d708590035c221c00d703610035c118400d700550035c1b1c00d704590035c0d1c00d700ff0035c04140acd005583a1821ca0023097f0008c1e84002309fd0008c0c7c0023031b0008c0c5c002303130008c13ec002301350008c1c84002306f90008c1bdc0023046d0008c1e540023095b0008c021c00230011002ac10f400ab034f002ac10b400ab0311002ac263400ab0b63002ac2c2400ab000f002ac0ab400ab0315002ac0a4400ab002d002ac008400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x721003ac0a8400eb0003003ac1f9400eb002d003ac008400eb008f003ac02cc00eb0051003ac263400eb05f9003ac0a4400eb056d003ac04cc00eb03bf003ac1e3400eb007f003ac04dc00eb0329003ac189400eb0459003ac28041051005181868014606a20051818880146149e0051853280c5200230c8b0008c0004002300090008c00640023) (ReplayFast.packedGroup 0 0x3ac011c00eb06fd003ac04d400eb))))
def a20 : List (Nat × Nat) := [(8,0x15501fc0f0057824010802e), (40,0x17e8ba217007e03e01e00ac04001c4060029), (42,0x10007c83c01aa0a8), (47,0x6b02aa039417c0a804f824011c08403880b8032011), (53,0x3f81e00d5054027c102071), (58,0x2fd15501fe0fc07c03c01a80be056027c13808e04202000e206101800a4032011), (64,0x39415009c04801c4062011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8050007c2744001f09610007c1dec001f07a10007c271c001f06f30007c1d2c001f087f0007c0004001f06f90007c1bdc001f0c8b0007c0184001f03270007c003c003300190019c1bbc006706f10019c27c4006708b70019c28dc0067095f0019c0194006704050019c17040067013f0019c0e2c006704d90019c04540067029f0019c2a24006700cb0019c0d2c006700ef0279400661916001980008006600120019828c80066061a0019818880066062a001984328006600c2001981c18006608b20019819380066001e001984b08006608f6001983e6800661006001984028006613a20019805c8006610fe0019818b800660626001984e3800660ef6001984dc80066069e0019800c800ce08ea00338016800ce028e0033802b800ce175603508016c0e0c005b04590016c0c9c005b047b0016c1f34005b06f70016c00c4005b07430016c23f4005b07930016c0c94005b09f70016c03d4145d0019843f80066062e00198189800660a32001981a780066061a0019818880066062a00198432800661006001984028006613a2001981c18006608b20019819380066126e001980308006612c20019823d800660f9a001983bd800660f4200198372800660e960019816380066058a0019837c800660dee0019800c800b6028e002d802b800b6111e002d8176800b606a2002d8088800b6027e002d84e9800b607fe002d829b800b614c6002d8485800b60716002d8172800b60baa002d845880e620033015d000cc14640033030d000cc0c4400330315000cc219400330383000cc116400330327000cc200c00330805000cc2744003300b9000cc25840033087f000cc0c5c00330313000cc0c3c003309c7000cc1e0c003309b9000cc00c400330743000cc00440033013d000cc010c003304af000cc1d1400330bf9000cc1d4411a900118432800461006001184028004613a20011849b8004612c20011823d800460706001183e6800460172001185b2800460cf20011854180046018a07ec8007c200c001f08050007c1464001f030d0007c0c44001f03150007c2744001f09610007c2194001f087f0007c0c5c001f03130007c0c3c001f09b90007c1e54001f09c70007c1dec001f06e50007c1bcc001f07830007c1be4001f06f70007c04ec001f0c250007c2144001f06d10007c259c001f07090007c0e2c001f03a70007c2544001f0a890007c0554001f05d90007c10cc001f00f30007c2914132100098000800260df20009837b800261916000980048003e0032000f809a8003e0022000f85e48003e001e002d80b9800b6005a003383bf800ce17a60033851e800ce12b60033802f800ce17c206968016c05cc005b0bc90016c0064005b01350016c1c84005b097f0016c26d4005b00f90016c1a5c005b06030016c0524005b04590016c0c54005b03110016c0c34005b043d0016c181c005b02a10016c00b4006708590019c0d84006704610019c0d1c006705bf0019c040c006701050195400b60df2002d8610800b6028e002d8383800b613fa002d84bf800b6112a002d837e800b60dee002d84ad800b607ee002d84f5800b60caa002d8615800b607f2002d82e4800b60e9e002d83a480b62001f00010007c0044001f06fd0007c2f24001f07070007c322c001f00090007c0064001f01350007c1c84001f06f90007c1bdc001f000f0016c057c005b08750016c1e94005b07a90016c1dfc005b0bd30016c0c5c005b039b0016c256c005b005f0016c0c4c005b08eb0016c2f84005b00810016c0e0c005b047b0016c04f4005b04590016c1f34005b03250016c000c005b034f0016c2634005b0b4b0016c023c1471000383908000e0006002d80b8800b6016607e48007c0004001f00110007c1bf4001f0bc90007c1c1c001f0c8b0007c0024001f00190007c1c84001f06f70007c25fc001f09fd0007c26d4001f00f90007c003c005b03830016c11ec005b04750016c1164005b00470016c0ca4005b03250016c0a94005b014b0016c2b94005b0ac70016c0314005b00e30016c05a4005b0b570016c0ec4005b09d90016c016c005b016d0016c1bec005b063101024003e0022000f80008003e12fe000f807c8003e136a000f83838003e13fa000f837e8003e1792000f86458003e0012000f800c8003e026a000f86338003e001e002d8016800ce10b200338394800ce0e6600338431800ce06c2003382b1800ce0fa6003384e1800ce062a003381a3800ce0b8e00338188800ce0726003383e6800ce087a00338303800ce087e00338306800ce16da003384738297a005b031f0016c0c6c005b03170016c0c4c005b0c8b0016c1c84005b06f70016c256c005b00330016c10f4005b034f0016c10b4005b02070016c095c005b02550016c0c44005b0b630016c2c24005b02ad0016c0c54005b002d0025c0084009700cf0025c037c14b9003384ad800ce063e0033818d800ce062e00338189800ce0df20033837b800ce191600338150800ce000600338025800ce027a003385b1800ce0082003382c3800ce061a00338295800ce06a200338028800ce042a003380198014e06220053805d8014e017a005381578014e14fa03148025c1c84009707e50025c014c009700b30025c2864009700510025c0c540097098d0025c0c440097043f0025c0a4c00970bff0025c199c009700ad025e4003e063e000f818d8003e062e000f81898003e1792000f86338003e12fe000f807c8003e0e0e000f84fe8003e0032000f809a8003e0e42000f80238003e001e004b842c8012e0e52004b83998012e10c6004b84a18012e062a004b84068012e0622004b821e8012e0c0e004b821f8012e15fa004b81508012e009600758327801d6138a007585b88297a001f00470007c25fc001f00f90007c26d4001f07070007c27f4001f06fd0007c1c84001f06f90007c1bdc001f095b0007c01d4001f043d0007c0d3c001f042d0007c0c44001f098d0007c2c24001f000f0043c0c54010f02910043c00b4010f03ef0043c27041555) (ReplayFast.packedGroup 4 0xce10ca003381c1800ce08b200338193800ce184a00338401800ce100a003384e8800ce0fb600338614800ce12c2003380ae800ce0e420033843f800ce062e00338189800ce138e00338372800ce0de6003383c1800ce13720033802d800ce00f600338018800ce027a00338022800ce02d6003383a1800ce184600338461800ce061a003381a8800ce141a0033807a800ce0a7600338517800ce06a6003383e7800ce064a003383a381e9a00330c25000cc05740033012b000cc203400330721000cc1b94003306f3000cc1e0c003309b9000cc200c003306f9000cc04ec00330315000cc0c440033030d000cc10f400330517000cc308c0033082b000cc26240033005b000cc1c2400330a27000cc0114003306b5000cc10dc00330b95000cc19640871000f80048003e10fe000f818b8003e0626000f81878003e0ef6000f83c18003e1372000f84028003e1006000f80008003e0dee000f86458003e0a32000f81868003e0622000f818a8003e10ca000f805c8003e13a2000f81c18003e08b2000f8007800661792001983e18006617e60019823a8006615d6001980328006618be001981948006602de001983ed80066069e0019825580066054a0019803f8006605860019804f8006609360019809e800660086001985fc812ba001f00090007c1464001f030d0007c0c44001f03150007c2194001f03830007c1164001f047b0007c200c001f))
def a21 : List (Nat × Nat) := [(1,0x756381955010808003e81c40dc0300148080032011), (4,0xaa80f0057824010802e), (7,0xaa80f0057824005c010), (8,0xcba08504001fc0e206101800a4040019), (12,0xcb855405782a013e08503880b8030011), (22,0x35883f81c20d4066032015e09f04001c40c805402800f8060029), (25,0x32e95501fc0f005f02bc10a08003880a4030011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47860a8011e08720047814f8011e052a004784128011e0b0a004782a08176a00430c8b0010c00040043013b0010c0024004307f90010c0d84004304610010c00cc004300610010c2194004303150010c0c440043030d0010c0114004301350010c05cc0043012b0010c003c0043080d0010c1c84004309c70010c1dec004306e50010c1d2c004309b90010c2014004308030010c1be4004306f70010c10f4004306070010c016c004302a10010c0084008f06f50023c2364008f0ab90023c1c4c008f01330023c04dc008f081d0023c31fc008f02930023c160c008f04cb0023c1444008f03750023c29cc008f04370023c0a54008f0049033a40086026a002180b98008608c20021837b8008602760021802b800860e86002180108011e137e0047807d8011e0fa6004783a38011e05d2004785cb8011e11aa0047835d8011e0dc20047837d8011e05b6004781d78177a004307430010c05cc004300470010c03fc004301030010c07f4004304970010c12c40043082d0010c008400f702e9003dc0a4400f70473003dc0554077d005782308015e0d8e0057822c8015e068e0057807f8015e020a05668022c3094008b082b00fe400ce001e00338004800ce0ef6003383d0800ce10fe0033818b800ce138e00338402800ce100600338000800ce0df20033837b800ce19160033801980116026a004580228015e0282005783778015e0de2005784f88015e116e0057851b8015e00ca005782028015e172e005783fa8015e02c6005782e08015e0286005784d78015e022a0057802b801ee0706007b822c801ee064e007b8192801ee0ea6007b803d801fe182a007f8188801fe06a6007f818a801fe0696007f814a801fe1412007f80788154a00f70753003dc1c8400f703c5003dc03d400f700b3003dc282400f70b4b003dc0c5400f7031101864015e026a005783908015e0ef6005783fc8015e10ca0057843d8015e062a0057841d8015e0622005781868015e0c2e0057860a8015e0a0e005785848015e016603c48022c00cc008b000f0022c0024008b087f0022c0c5c008b03130022c1dec008b07a10022c1b94008b074b0022c200c008b00010022c1be4008b06f70022c322c008b0045002bc015c00f7043d003dc017c00f706f5003dc01ec00ff0147003fc13ec00ff0713003fc242c00ff0843003fc1c2c0731007b821e801ee0622007b818a801ee10fe007b818b801ee0626007b81a7801ee0e42007b84e3801ee0dee007b803a801ee0e86007b83a0801ee0f26007b842a801ee085a007b85e58144200eb0803003ac201400eb09d1003ac258400eb0383003ac116400eb0327003ac1d4c00eb09b9003ac2e8c00eb0329003ac03d41405005f81c18017e08b2005f81938017e1006005f84028017e0622005f818a8017e13a2005f849b8017e12c2005f83a98017e026a005f83908017e138e005f83bd8017e1372005f843f8017e0dee005f823a8017e008e005f804d8017e0cf2005f81928017e01e6005f85d18017e0a76005f81e88017e0e86005f81748017e0ea2005f84e58017e01ba005f822781aea00af0c8b002bc0e0c00af0459002bc0c9c00af0753002bc00cc00af0009002bc04ac00af000f002bc203400af0721002bc1dec00af07a1002bc000400af09b9002bc1e5400af09c7002bc1b9400af074b002bc200c00af02c7002bc0b1400af06f9002bc1bdc00af005b002bc012c00af06f5002bc236400af0ab9002bc04dc00af0053002bc0c5400af0c7f002bc1f0400af0c81002bc1d1400af09a7002bc1fdc1859005384e38014e1372005384028014e1006005384b08014e13a2002c8025c016c009707210025c11d4009700470025c009c09d10045809580116101a00458390801160ff2004581b08011608c2004583bd801160f42004584dc801160f2a004584e3801160dca004583a580116100a0045840180116058e00458162801160df20045837b8011610ca0045843d8011618ba0045818a8011610760045818880116087a0045802d80116008a004b837a8012e11b2004b855c8012e026e004b863f8012e0f82004b86408012e0272004b83a28012e14e6004b84d38012e0fee004b821b8012e126a004b822c8012e0096005382b38014e09620053815582e1a009708070025c32f4009708f103ea401160256004584068011610ca0045818a8011606220045821e8011600860045802d80116061a004583fc8011610f60045841d8011618ba0045809a801160e42004581b080116138e004583c180116137200458402801161006004584df80116068e004584078011608b2004580228012e0652004b83a18012e0096005382748014e027a005382838014e0e8a005385fc8014e0ea208d48025c03a4009700b30025c0f44009703c30025c0f14009702bf0328401160ff2004584078011606220045821e80116138e004584028011610060045865e801160b2e004581c3801160f9209c88021c016c008707f90021c21ec0087083b0021c3174008707210021c011c008708ad0021c2d94008704e90021c2a040087008f0021c02cc00870a110021c1d9c078500338007800ce0012003383bd800ce0f4200338000800ce1372003383ca800ce0de6003383a5800ce100a00338401800ce058e00338162800ce0df20033837b800ce184a003380ae800ce0736003380198010e0dde004383788010e13e20043845b8010e12be004380328010e080a004383fa8010e0b820043808a8010e05ce0043839f8010e07ea004381788010e130e0043816d80ff200670c250019c057400670c8b0019c1c840067087f0019c0c5c006703130019c271c006706e50019c1bcc006707830019c26e4006708050019c200c006706f90019c1bdc0067013b0019c0064006708650019c274400670c290019c0e0c006707db0019c1164006703270019c00cc0087043d0021c0d3c008705170021c308c0087082b0021c2624008707090021c317c0087062f0021c0e9c008703530021c10cc008701550021c03340bfd) (ReplayFast.packedGroup 2 0x2181b08008608c2002184e38008600020021837c800860dee0021809d800860bce002180198008602e6002180308008610ca0021818a80086062200218186800860a1e0021818580086008a0021809a800860042004180a0801060dde0041837880106116e0041851b8010611ae00418426801060f1e004180f4801060fea0041809f801060082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4590019c02cc006700c50019c2fcc00670a7b0019c33440067016f0019c04f400670bf902524008600120021809580086001e0021840680086191600218390800860ff2) (ReplayFast.packedGroup 0 0x6703830019c11ec006707db0019c1f340067005b0019c0f140067))))
def a22 : List (Nat × Nat) := [(16,0xaa80fe07802bc12002e), (25,0x1ac4cba5d22aa03fc1f00e4070035017c09804a021410007103401900c205402800a4030011), (33,0xd600fe04282000e2061014806402200e), (37,0x1ac41fc0f007002000e203e014806402200e), (41,0x35899741fc0e1057827c10a0800388140060029), (43,0xdda0fe07c0380102071), (47,0x6b12fc83f81e00e005782a013e08504001c4032011), (58,0x6b132e83f81f008504001c407c030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1644 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1644 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1644 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1644 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1644 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1644 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1644 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1644 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1644 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1644 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1644 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1644 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1644 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1644 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1644 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1644 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1644 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1644 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1644 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1644 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1644 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1644 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1644 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1644 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1644 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1644 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1644 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1644 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1644 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1644 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1644 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1644 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1644 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1644 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1644 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1644 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1644 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1644 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1644 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1644 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1644 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1644 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1644 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1644 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1644 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1644 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1644 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1644 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1644 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1644 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1644 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1644 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1644 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1644 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1644 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1644 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1644 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1644 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1644 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1644 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1644 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1644 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1644 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1644 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1644 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1644 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1644 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1644 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1644 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1644 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1644 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1644 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1644 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1644 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1644 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1644 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1644 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1644 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1644 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1644 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1644 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1644 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1644 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1644 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1644 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1644 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1644 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1644 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1644 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1644 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1644 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1644 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 39, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1644 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5927) : outRef i%2≠0 → outRef i/2<1644 ∧ newAt (outRef i/2)=i := by
  by_cases he0_46 : i<2944
  · by_cases he0_23 : i<1472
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
      · by_cases he11_17 : i<1088
        · by_cases he11_14 : i<896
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
        · by_cases he17_20 : i<1280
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
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
    · by_cases he23_34 : i<2176
      · by_cases he23_28 : i<1792
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
          · by_cases he25_26 : i<1664
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
        · by_cases he28_31 : i<1984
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
      · by_cases he34_40 : i<2560
        · by_cases he34_37 : i<2368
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
        · by_cases he40_43 : i<2752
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
          · by_cases he43_44 : i<2816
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
  · by_cases he46_69 : i<4416
    · by_cases he46_57 : i<3648
      · by_cases he46_51 : i<3264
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
        · by_cases he51_54 : i<3456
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
      · by_cases he57_63 : i<4032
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
        · by_cases he63_66 : i<4224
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
    · by_cases he69_81 : i<5184
      · by_cases he69_75 : i<4800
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
      · by_cases he81_87 : i<5568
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
        · by_cases he87_90 : i<5760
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5927 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5927 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5927 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5927 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5927 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5927 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5927 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5927 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5927 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5927 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5927 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5927 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5927 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5927 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5927 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5927 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5927 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5927 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<5927 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<5927 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<5927 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<5927 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<5927 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<5927 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<5927 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 44, newAt (1600+i.val)<5927 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1644) : newAt i<5927 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
