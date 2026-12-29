import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x42f01e542e475f2cdc6d51c2cde61cac72a2bcccc2a3d4de72654549152854e2648416105035b2f883582f743562f642d4076899d075c99126347601d782d20aec5440b04404154c54314e853906b432c103441b101c10e04343250c7831d0b202c70424106040c10206901a1067819d else 0xa4228fba39e8d239dd3e437f53954e7156c38553a55655697383156ba4d692aa46cbac484cbed48ecbe8a4d2929a46a8e5255496e26ad0ca26887a746ad180a4a2919a4168f8a39055a430455ea462904a3dd064107922a48c836948b836748b036648ae8e241810bb07a41e843181e7) else (if page < 3 then 0x6a38e3a6945b15349cd1a6691acd6674d256c4599f2dfcb6c6514b776b259412de5aeba5668ac6a447eb1f6993e1f7599a64d87e168dd93b665295168d052b14d056d15b056a68f58f5a54199710a4428633c42763319560b9d8bda55d8ed63b015705518ce6302946a502936a4ae91c else 0xa552943a4ee931a48690e569d5a956d15a856cd5b6a632953a52693aa4c29206a5da986f3d3ba4edd3ce4ee53d06999be1a3212f14bb92f04c019ae4bcdba54bbd2fe66b52fd6f7e970a59a95da31d1f447cd20147e91f96e891fd47f2974a54a948a4be8ea3dfcf7c3df4f803df9a8d)) else (if page < 6 then (if page < 5 then 0x833603e80f5dc980b602c771ddc57df9f7d7dedf787cc1f227c91f1f7c79dbe76f5dba76e5e617981e5d79718366129b806e09b83a66a999a65e98fa5f2956a532945a4f6933a48db3a6ff2998a65a98ea55694ba4f2932a48a90fa365b226fad6b35ad56c25ad16c15b1db1ba65698d else 0x625d8a1914e3ee8fda3ea8fe664a8fd25c499526b599263245b556ce891553657015c356f55bf89c21a594621be96121cb97021ca95e65788352554954254c9221f3292164be7a824b77a7a4b284d61528a4e33e8cfdfa58ce9fa47e8e3378cd9fa2896225d7a25e88896a2597a1e027) else (if page < 7 then 0x94c252f9ed252d94da7b09ebe4109fc640e9fce40f9fd63b68efe3b39f5e3c68ed63c28c3e30e8c2e7a68c523178c327a88c5a1f187d279e87da7eb9e861f29f2a79c82c5a1b67c99f67f1dfc69eee7b77cf1f3b9db9f399d91ea89e29ea59e0a781639d8e66391e1e9db676a62818a9 else (if page < 8 then 0x6f2dbb16e19b406ca1b1c6c25af56b59a9e65a59515e514cb4f613024909203435d0743e48e4034a8bf42e109b324a47f315c042d0dd42ee0576752a18a755a26289a9d628a29c9685e9b3e8499b3a6daa1226dda23665f999e65e999a66aa0ca893977e5af969a7e2a1d25ac96ae88a else 0x28bca2e2894885212466a199c666198c661196864d192c64a191c644190863e18e063418c463018606161850609181860017e85f917dc5f417985e517885ce17345cb16dc5b216b85a2168459f167059a1660597165457d603275f62e9c8271fdc797191c607119c4270b9c006fb9bd9)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x641d9045e9d7a15e6579558f163658bd517542d5064d5d3434d0533a4a692944a4d2914a2d24f4561152453d14044890ec3fd0fee36fcdb436b0da33688da03654d863524d443298c97323cc8a3224c8831bcc6d3134c483114c4430b8c062a3ca8229e8a662968a522918a3a28e0a33 else 0x249d8d36b29ad203bd2e8341d71134492e759f8b6147795692d5d1d6559c92841cc91d58594e153790650511061050d05f3ec4fb0246891404b88270cc03210c701b1068c1a00670130044010b042010503fc1a604300f4a7629d5a7369c76d69987661998365f196b6461914643590b) else (if page < 12 then 0x98b66269239e09782248788a9dea8899de9888dfaa7e05f7f7dd9ea37a3de8c79d9e647989e5a7829deb7735dcb7705dbf76e1e687709db46b51baa6b4dba970f923e49019676f899666f81bde63f50d463edbc46f0506e6369ba66365ba36e84ffe6e90bef6595b14658c9b063e4925 else 0x51591440ff830c88f9e53a07e81ea1da89ea23255ca22e88993164c8931e87c924e77f9dfa875925287fa1ce86f9f0234f8d3a8459ef6274a0ae232a07277a9de6816a0b2819a055daa62d63aa96363939ab239e961e6ab8bea2e49a5e6438bbe51b990a216925a22b9bf622e9246693)) else (if page < 15 then (if page < 14 then 0x59ddb766ab1ae86ba5a2e6f01b9d6c39b0d6b15ac46645c276f7005a05d9932715dc5d602a7285eb1a179aa567b98fd56071f9c74a7529cea71a9c5a7129c2a7069c0a6fe9bea6f69bca6e803d55ea28d5a3d3a3395e09b794829399c8bb195a67b13a7018f24f4f182855091513d74b else 0x13d19a92ebd77b6e369cb63a117932bca982a4184d8261cb13cb90a606b00377fd4eb905d644f714e71d5af22dc4f094425be520625b5a5b5c00b92a7213bc20089540009e7588d8eb43765e513ea4fa43e8cfa23e84f9b2048015004c8fd23d88fb23d48ff23e95574db12b345bd807) else (if page < 16 then 0x7c25f0d7b3debd7ace446912a6887b520ea9c62072819a0677219e54934e0fb83e6568802a00691d1cb295b25677b7e74c298284b71f53e57891b386a7408b1fb026d562568e4bf29d256c903e56ad923429412c40c95c779ca1fa4f0461f5c5809339a9a0f98ba22c5b61600135d2eb else (if page < 17 then 0x516145912384e9140c227080438109363dc0e7820f9626679060a6dc99fded67b5e21f8821fe17f825b2894644c094e0e37f99fdf78d1e3176d60f183d1ee87bcdf6d83ce0f063ac3097c1418e9a45b1d8cbe715a1526f39bde7968a11ece0a49af98d6635c9f1606a7ab680198143ef else 0x8b8e09f7e51ebe3b251f086b43eb99a263b98f9e4a7d89d849a9de42752a8139b50e965198aa351207b457e88c33c441ca0d9434a0ea60695d24164451534818f43ff57dd7045bed98113c4f166a0cf203c50287405d0340f6c3da0a282860f915f257f840008157465d2049012604b5))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x6d1d97365d026f1b7cde18e8e6d62e5daa46b79ab05bf66df846d3962f001ee789de9062b10280d781495bc908e41f907f6d053db462828d5b01013047d05741450502618bce2f2cbd22f549870664197260c1964bb16a37b6e52b968a69076ae6c57fc9f9757f56bd804685586b1ef5 else 0xe655486e2c74a8f9407802322a07dbc342424811a70dc1c3a74d73a7870e441d5a5096e1daa56ad267869225f7690c3fb6bf1a02998a2b713303d55adcefd2530b7d5ae174a8a5a20f78adbb46ac4e454ad11704db580864cda2f66499934ad517168c1b0f6025679556536e64d1aad) else (if page < 21 then 0x6e304fc66aa4af2fa82b5a73100d227c964259e2075ad893f6ef96f33c9a1932cfe5954b9029443350cc5b102b079f066e497c2b21f05ab36e502b17a152fb36522dd7fa25ca8b8991164497038aa499737b5a5a789a67a77b9dfe31060788db20025cd100ea741f9978140745aa408d else 0x16949fe32a49dd88f22b164c1330705a7e15b3406c4f8850009044d9145895041ec36446e107d40a434656384be48292c013495b937548de125a42e476c12740f55b5461462e29599f84efda4a05362f177f090504721f95d01027134d3c72e9d1a16ca895c5631c235aacafa42556ee)) else (if page < 24 then (if page < 23 then 0xf5cbe404f119022dd2cb258053d338d20b46bd3f64824bb825651b21c499771c783444841021408033b515c971384034e56b96c3578dee41a456af5ac44ae04de1416699dfb864a2e18fde65a38b0b0077112084211af04624ab388e02967a480c10311efa71c5c1c19945bd18e45d6 else 0x90aa7933d65adb2569bb2a1ec15f598de2957cceb83af9a396b6555a886124387f93c6901490313b49068808161a08667768794d05a083ec945542b3bdcef42cb91ce473d07c0521b9369640d59339b91468139f4060e971174ea92ee8cd8466c2f824b82784dc40732b290a745d04c7) else (if page < 25 then 0x76bc44d0b40cde60943a703a53b5052c3264c907f6390cf2118a8e9124d4f108ffdaaf9c9d11527653b66974f1e9bfd76c662066f44fca996a8d9903730cb031e4fae3ebcd2d9799c9491fe1fb7a060fe39a52b64699c399a302548fed1cd84088cd6b888500785a7412cd6eaa08ce73 else (if page < 26 then 0x9c5c4f50fc02254f8e81468c9a253b9474947f8b04422107513b1a1966c232652a9a1f7f94e8f413846b4bd86fe8c9e215562d5aa090e0803a6c3f490983cb01167514054a9e6279c25981d94e7e6c5351b21f039d124296e2248601fccf9386876a9ba007b9745539125e879887a06d else 0x37c814772e51ba9401ee96a59fb13e21e957a097eb3da896999c60577290f5a88053979a2965b965e2fb75f1d56a081c99703280f7d1099674d00587c44ea574c61b781821792778a004cbdcfd2991e3773f88257401cf88179c893ade23d7b720177e318ad929da3a5cfdab6126e70f)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x9ce67092eecabc568903775b11c71f59d5437c4c9d4e742c47fdc9680cf9eaa422e7ab7e799a26908e904bb6363840566c4be5e4f627607c7a6a2b60cf4ad75ab91b43e195a6716e74a52b62488a69c1037123e636f8ca2a1b47f93b980825cd84b28265ebf7505f713cdd3ab1c4c16b else 0x704dc55085c5831f3e25568b015b3bca761716509628c0b7494ce0100964b53a72686e7f3dd6b07ac06e15d446503487281434deb393c4ad3c651a84fe447d7549a1c03407251f4477e0a6c5112b98dd341e04f724e82884814e0a55de43314891b337913817360dee06d91ee233cb8b) else (if page < 30 then 0x94493af00065994391d6293b5f9c962a3b1943a2a68aae239887231a756619f8a72504a25e1208c362a28ded0939aa917f2c2976b7a194cc72e1ddb18161737246834626c61d58499b166c9510525c3c915cde7f7b113f58d99faf89e21a77089d5724d140226ee2919b9e21d766d119 else (if page < 31 then 0xa20a6258e11da5a04a5e297860817681d619fba59c9fe9c3070be86c9fbe4129fee825976e40ca03a86b4110bc555941265e1a6608ca2242539a9d6a19126495d1dda6aaa5a07e58b7b9288c179994f4865216eb77c54062e18df43eedc5a4869d9e0c1db1957a05da52c9b9049801a8 else 0x663db966e5e1ce1c5d5e287091031f4cf873d6e12a62ce81b75ce8a3a27666c97f67579bb61247689d9170464eb7239da396024f71fd67073c962af8a6e2ce8b00dd11fd19f775b65ce96a689916aa5d69fd23e18065ff985423c086e22b4852cf295a42203a26d8e18de63188dde294))) else (if page < 34 then (if page < 33 then 0x1e7516543e52b76f3a0e6a6e510416b05fc43e29b83c889c3497835434452fa6438f39419d19738fc49138514419ce9c1f0021237037918c0d1dad039215ec87adaba7fb9f509ccd4201c40f7a88405074f5a11c13e007a75c5ce002485129889662759466c1958564695a3234b5d2ba else 0x47418af5099e807861d5c14ec49988dddef6b8e1a2528586879b1fea9914e2a057a56475e66b20bd42fd6a4a778674e58e61c1863684da1861c5ca67b4e6751879a0841ddc4f5db54245dc1042684806a97a54b4524ddb168ad4b04e24e2d4b1671983a05961620c046e044ff1d72759) else (if page < 35 then 0x829102a70089525d7e5d38a083f16cf99704e8541910dd81b5d5404e8cae60b5a2572656de66d8d5814f43a4b1a43aa5ef02a4ae4134119257acbf56dfce3513382b475989e004653928d967471a588e9436d1186851a16376cba640c55ac516c3e56ae45915ac866d4755c5271bd0be else (if page < 36 then 0x31dde6d0a546e26415fa16c0993a5c8541f9490e1f6d819b301dd7693a90a96142da0d2ed46a807341871c759c72021c4e7808ea662a1d5f46940e30a859c450856107062795712d1f678a11dc4775fe45db975d5d71728697a6e674093155d31c387fbc6762eac7f8700d2b83cc63a1 else 0x29d91cd07308b04ba460a55af0bbe32e8a84f6b6189d7e566d85576cd929613d8509ea5b5202c00766429852398ccdb1d18cb61d1c5d83db85a6527c2fe1bca51f5280dc31c0d0761a754148d2d3fb8ba80c51fe9b85434125871c0aab57c0c364768c24308cc76))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4bc2a138c0aa1317bea1314d04dc012aa136bec4d31df19a06508a0e668813e386dd0103b122d9ac67e709a538b0ea1405170661123bc66f2b40f450000de81de5ac06afdabe1e04780480476424f871b8c0c66e09a080c2340e0617b8a272c5475501e8a043c30f240a8063206b4ed1 else 0xa84ea13a84ea133c5ea133cb4f2c982c59a59fa3561d0c5165906a13a84d0f215faa1375dcb2516e1d087a094c59ac8f5214719033d386ca1665a20760d1ce693273307a8e6874d217e69287568464f851af45ec854a1c10472a130bf53157609f144e5c0026985e2000b53982ae47d4) else (if page < 3 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84dc73a84ea13a84ea13a84e2cfa84ea13a84ea13a84ea13a84ea13a84ea13a84ea1301caa1333fa264a84ea13a84d8de9588eb73ae545360d8eb61d9c5f1140c76314067e89c6ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea133846a13a84ea13a84ea13a84ea13a84de05a84ea13483aa137bcea13a84ea13a84ea138b52a13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13)) else (if page < 6 then (if page < 5 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84dba2a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13) else (if page < 7 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else (if page < 8 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84c5a4a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13508ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13165ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13) else (if page < 12 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13)) else (if page < 15 then (if page < 14 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13) else (if page < 16 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else (if page < 17 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84c9fba84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea136e92a13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13) else (if page < 21 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13)) else (if page < 24 then (if page < 23 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13) else (if page < 25 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else (if page < 26 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13) else (if page < 30 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else (if page < 31 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13))) else (if page < 34 then (if page < 33 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13) else (if page < 35 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else (if page < 36 then 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13 else 0xa84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13a84ea13))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3380dc052027dc052027003ee02f014809f08104042011c20410108066080840320118202100e80470810404201fc202100f80460808403e011c202100f80670808403e01d8f84770817c04201fbe01f00d805fe01b00b803e100f805c01f0807c03600f8403e01b00bdd00e805401bd00d805401b6c07601b005db01d807c037d807c03600bb603b00e806fb00e806c017d807c03a01bc805c02a009ae03700b801eb80dc03e017dc03e017003d701b806402fb807c032017c20510108046080c4042011a203100880268804401a009a2031008803e8804401e009a20110078036780bc03e00f9e02f008803e7807c02200fbc03e011007fc02200f003fc02200f005e202d0088036680b403a00db403a011006da0110068017a0110068016680b401a00bb402200d005f402200d005c900c804401348064022009920290048016900c802400b48044012005c804401200592029004801e900c802400f48044012007c8044012007,0xb420b140ae70aba0a8c0a5e0a300a0209d409a60978094a091c090608d808aa087e0851082407f707c9079d076f0741071406e606b9068c06600632060405d705a9057c054e052004f204c404960468043a040c03de03b003830357032b02fe02d002a30276024a021c01ef01c301950168013a010d00e000b400860059002c0000) else (0x28211fa0847682119a084468008002080f80780380180082800c0040010407c03c01c00c3f80fc05e01ffe03f01b80bff80fc07602ffe03f01d80dff810407e01ffe04101f80bff810407e037fe04101f80ee080fc07601f8203f01d80de7612f9d84b6761299d02e807c03c01d80c805401a9d02e80f403e01e00ec06402abb03d80ec0377607b01d80aeec07602b00dcdc25f37096cdc2533708ccd80ec03e01c00dc06402600b4d816c07601f00e006e03200b5b81dc06e017b703b80dc04f6e037013805e080c405a0118203101780a7101780b40532f096cbc2532f08fcbc23b2f08cef017809c01fbc05e02b013ef01880bc01f2d094cb423f2d08eed01880b404b880b404a00dc405e02d015eb01d80bc057d80bc05600bd603b01680afb01680ac017ac05e02d015de02d015802fb01780b40572908ce901880a404ba4062029013e701b809c00f9c05e027003e701b80bc04fb80bc04e007,0xae20acc0ab60aa00a8a0a2609c2099409660938090a08dc08ae08800852082407f607e007ca07b4075006ec06bd068e065f06490633061d060705a3053f051004e104b2048404560429041303fd03e703d103bb038d035f0331031b030502ef02c1029402670239020c01de01b1018301560129011300e500b70089005b002d0000)) else (if page < 3 then (0xc205f02e8147f81840be01ffe06102f813ff81840be05bfa06102e80770817409a01dfa06102e8137e81840ba055c205d02a8137081740b601dfa06102e816f081740b604df206102c806708164092019f206102c8127081640aa019f206102c8157081640aa049c205902b8067c81840b2057a88516a21098103881840a3c40c2051008e10288124023c40c2051024e10288134023c40c2051026e10288134093840a204f008f1030814409f840a204f024e1028813c09b4f0a0e102f814409f4e03701780a004f025011801d4e06701b80bc050027812801d9e06f027803f3c0be04f007e7814409e00fcf037814409f9e051027811e9a141c205d02881376813408a00dba04d02280376817409a045a204d02280376814409a045b604f026812ec812408a009d204902381168e145ce04f024811eb813c092047c5032811400b9409a045002e2815409a045aa04d02481168213ba084de8212fa084b682129,0xb040ad60aa80a7a0a4c0a1e09f009c2099409660938090a08dc08ae08800852082407f607c8079a076c07560740071106e306b506870659062b05fd05cf05a105730545052f0501049d0439040a03db03ac037d034e0338030a02dc02ae02800252022401f601c8019a01840156012800f900cb009c006e00580042002c00160000) else (0x1790a0de426f79097de425b79094de423fdc0ce05701bff03b815c06ffc0ee06701bf903b815c06fe40ee06701bff03c81dc06f710b0dc42837109ddc425f71096dc4253c40da069028f103781a40a3c40de06d034ff037813c05fbc0ce04f017ff03781ac05fc40de04f017ff03881bc05ffc0e206f027ff03881bc0d76d087fd036813405bb40ca04d016f1036813405bf40e206d016fd03881b409bc40da065016fd03881b40cbb40d604d016fd03681ac05bf40da06b026f103681ac05bf40e206d035da4297690a3da428b69087f90348124053c40d2049014f903881a4053e40d2065014f10348194053e40e2069032f9034819c053c40d2067014d8429b610a0d8427761096d84233020610288087081640a2021c205d0288087081740b2021c205f02880870817c0b2051,0x971095b0945092f0919090308ed08bf089108630835080707d907c307ad07970781076b0755072706f906cb069d066f0641061305e505b7058905730545051704e904bb048d045f0431040303d503a70379034b0335031f030902f302c502970269023b020d01df01b10183016d01570141012b011500e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x33c15e09f047ee833413a08dcd056827411b5a09d04682173413a091046d6827412208dcd048823410b3a09104682173413a08d045d6827411a08bcd04882341173a091046822f64192099044d882a4122089c90548244113920990488226a4132091044e48264112085a904c822410b52091044821664122089042e48264112087a904c822410f52091044821e64122089043c081f40c20418103e81e40830207d03c8186040fe079030c081fc0fa061bf85f6fe179bf85c6fe161bf853efe141bf84eefe137bf84befe12dbf84a7f81ec0de05ffe07b03b81befa179be85c6fa161be8506fa13bbe84befa12dbe84a6fa11fbe8447e81d40da05dfa07b03a81b7d81ac0b603bfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f605bbc85c6f2161,0x9760947091808e908ba088b085c082d07fe07cf07a007710742071306e406b506860657062805f905ca059b056c053d050e04df04b004810452042303f403de03c803b2039c03860370035a0344032e0318030202d402a60290027a0264024e02380222020c01f601e001ca019c016e0140011200e400b60088005a002c00160000) else (0x1820bf05081070417e0b1020e082fc1620a1ff05f82bc13ffe0bf05b827efc16e0af04fff82fc17609fff05f82ec16f7e0bb05b827efc1760b7057ff830417e0b7ff06082fc177820bf05d82dfe817c0bc05d82c815409afb05d82ac077760ab04d80efd817c0b805b82c814c096f605c02dc1640a604b00dbdc16e09701bfb82dc14e037b7053825c06f7e0b704b80dfdc17e0b704bf882c4152091f106082c4153e20b10568247c41820b1056f882c415e091f106082c415f820b10578247c41620af056e082c415e0adb105782ac11fd60bb05782afac1760ad055dd82bc15a0abe905882a414b620a90528227a41520a7052f382dc15e0a7b7057829c10fce0b7054829edc1520a7043db82bc1520a7e10508264123c20a104e82468413e09d04cdf82ec13e09bdb05d827c1377609f04d822f6c17609d04ded827413608bbb04e826c117b609f04e826eec13e09d04dcf827413608ba104f826412fae0b704c825f5c132097043db826412e087d704f826412f6e09f04c825e7c132097043d8824411e08d,0xc350c060bd70ba80b790b4a0b1b0aec0abd0a8e0a5f0a300a0109d2097c094d091e08c808720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x1f20e906482a7c41d20c9054fc83c41d20c9e90728324153f20e907282a7e41d20e5064f883a41ca0c9ff06f833c13ffe0df06b833f7c1b60cf04fff837c1b60cfe106f833c13ffe0e106f833ff41ba0cd04efe83741aa09ddd06a833413bfa0dd06a8337f41c20dd04ef0837419a09dfd06e836c13bf20d90648267841b20c904cec8354192099f906c8354193c20d906a8267e41b20d704cec835c192099f906c835c193c20d906b8267c41a20c9048f8834419a091f10688334193e20d10678247c41c20d1067f8834419e0c9d10678334123c20d106783374419e0cd064f703781a00cf065031811ddc0de068033c1940c602777034019e0ca063023809ddc0de068033c18c08e02775833c19608bdb067832c117d60db067832f6c19e0cd065f4832418a089d90648314113d20d906483172418e0c5044ec832418e0c5d7067831c10fce0d7067831f3c1920c7043f3833c1920c7d7067832418fca0d506281175419a0c5022ea832418a045d5064831410bca0d506483179419a0c9062e082f416204180830417e041,0xc5d0c2e0bff0bd00ba10b720b430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08e008b108820853082407f507c6079707680739070a06db06ac067d064e061f05f005c105920563050d04b70461040b03dc03ad037e034f032002f102c2029302640235020601d701a80179014a011b00ec00bd008e005f00300000) else (if page < 8 then (0xe7033f28197840c3be05fdd02eed816f640b3ae057d502ae881472c09792049bf01fd880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c680362c0171200985002c041f20f1060c041fa0f1070c041fa0f9060c041fa0f9078c041fe0f9078c041fe0fd060c041fe0fd07cc041fe0f705fc041fe0fb06fff83ec1b60bbff07d83ac1b7fa0fb06d82eff41f60eb05dfe83ec1d60dbff07e83ec177fe0fd07d83affc1ee0d705bff83dc1ce0b7f907b835c16ff20f707382dffc1f20f705bff83e41ee0d78083fc1e20efff077833c15ffa0f107682b7c41da0e5056f883b41ca0cdfd07883b41cbfa0ed07582b7c41da0eb056fe83c41da0eb,0x870085b08460831081c080707f207dd07c807b3079e07890774075f074a07350720070b06f606e106cc06b706a2068d06780663064e06390624060f05fa05e505d005bb058b055b052b04fb04cb049b046b043b040b03dc03ad037e034f032002f102c2029302640235020601d701a801780149011a00eb00bc008d005e002f0000) else (0x1fc0ac04c01f8058018fc05602600f802c00c6002b013004001600633019004c024004fe013c07800f004ff81f009003f01e0021f809003e01cc021f009003c01cc021f80f004801f00e0010f004801cc0e0010f807002400f00600087e033012007c0260043301200730260043c019809003801300219c0cc0480138098010f806402400f00480087803201200700240043301900900260120021fc0c004801f8080010f006002400e004000866030012004c0200043201800900240100021fc0ae04801f805c010f805702400f002e0087802b81200700170043f015809003e00b0021e00ac04801c0058010c0056024008002c0087e02a012007c0140043e015009003c00a0021e00a804801c0050010cc05402400980280087e02400f80230087c02400f002300866024009802300867027812004e00f00433013c09002600780218009e048010003c010f004e02400e001c00860027012004000e0042b01380900160070021f809804801f0030010f804c02400f001800878026012007000c0043301300900260060021800980480100030010ae04c024005c01800856026012002c00c0042a0130090014006002198090026004c0219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd2069,0xf1d0ed40e8b0e420e060dca0d810d450d090cc00c840c3b0bf20bb60b6d0b240adb0a920a490a0009b7096e092508dc0893084a080107b8076f072606dd0694064b060f05d30597054e050504bc0473042a03e10398034f030602bd0274022b01e20199015d011400fe00e800d200bd00a80093007e00690054003f002a00150000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xcc06401cc098048f006603200e004c0247803381800700270103c01980c00380130081e00c806001c0090040cc06403000980480207c038017407803000ebf819c0ba03f0138075e00cc05d01c009803af807002d80f006001b78033016c07002600db301900b6026012006df00e005701e00c002efc06602b80f804c01778033015c07002600bbc01900ae038012005dfc0ce05601f809c02cfe06602b00fc04c0167e033015807c02600b3c01980ac0380130059f80c805601f009002ccc05702b009802e0167f033815007e02700a3f01980a803e0130051e00cc05401c0098028cc06402a00980480146602d815004c01b00a3301580a802600b0051e00cc0380130047980c80260120047f009e03c01cc03df00e004f01e00c001efe06702780fc04e00f7e033013c07c026007be019809e03c013003de00cc04f01c009801ecc064027809804800f7c02e813c07801d007be015009e03c00a003d980a804f013005001efe07c02700fc07800e7c03801380780300073f819c09c03f0138039fc0cc04e01f809801cf806602700f004c00e78033013807002600733818009c0270100039900c004e012008001cf005702700e002e00e6002b81380400170073f815809c03f00b0039f80ac04e01f005801cce054027009c02800e7c027813807800f0073f81f009803f01e0031f00e004c01e00c0018fe06702600fc04e00c67032013004e0240063381800980270100031f00ba04c01e0074018f805b02600f003600c7c02b81300780170063c015c09803800b8031800ae04c010005c018,0x120c11d01187113e10f510ac1063101a0fd10f880f3f0ef60ead0e640e1b0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09e109a50969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xba05500add02a8117a81640abcc0ab4403201500980480228013e80f405be80b403bf408203d8203d00ec101e80b6080f40770407201982039014f901c80df901b8067901b80a6080e406fd402bd404b28057a80e7d019f6037019e50168096d0128017280a404b4809400b680a404b3808e5011d500e8056a806402b900a8016e013d803c017b006802fc01a00bb803c00f3802400f7004801fc0120078a015002d401a0058a009002ca009002d4012005d0048016c00f6005e005ed4757e8072ddd86d9d846aff807001e00e6060fe07803300fc0700267e03c019807c0380133c01980730380133c01c00cc0380180099e00ce06601c009c04cfe06703200fc04e0247803381900700270123f81980c803f0130091f80cc06401f0098048,0x8fc08db08ba08990885082e080d07ed07cc07ab078a076907480727070606e606c606a50691067d066a065606430623060205e205c105a10581056e055b053a051904fa04e804c904aa048c046d044d042e041003ef03d003af038f03700352034103300320030802f002d802c00284023b01f201b6016d012400db009200490000)) else (if page < 12 then (0x3d4167760b7059f282b414b5a0a5042d4829410b5a0a9052ea827412b3a095042ea826412b32095042ce826412b9609b045e582341175608d045c782341178e0a7043e3825c10f4e097043d3823c10f8e089043d3822410f1e089043e2829410b8a095042e2823410b4a08d042e2822410b4a089042c6822410b160878b042c38217e81d40abf40ea065f207502af903a8197e81e40ebac09602bde06b015ef035812fd81bc0d7b40d604bf606d035ef03681afb819c08fbc0ce027d2067023f7034819f781a40cf9408a025da065022f503681974819408bd40d2065da069032e5011eb032db025806fd816c097ec0ba05bba05b025d902b805ec815c08f5408a015,0x81207fd07db07b90797077507530731070f06ed06cb06a9068706650643062105ff05dd05bb0599057705550533051104ef04cd04ab0489046704450430041b040603e503c403a3038203610340031f02fe02dd02bc029b027a02590238021701f601d501b40193017201510130010f00fb00e700c600a500840063004200210000) else (0x17004001c40d806802800c2d007003481980c80480145300d8050026812808800ca501bc0b404e025802b7817c0a004f826812dcc0d6067031c10dfa0f506afc83d41abf20f5072fe83e41ebf60ef075f683ac157f60ed075f783b41d7ce0c7053fb839c14fde0e7053f783a41cfca0c5052fa839418bda0e5062fa83b41cbd20e5052f5839fac1cbce0e5fb06d832f7c1b609bdd06d826fec1ba0dbdd06d832f641ae097f706c835f5418a095f506e8357741aa0c5d906a8317741b20d5db06bed83575c1abc80d4066032018a084e4066032018a0840227e82f413bfa0bd056de82b413bfa0bd05dde82ec13b7a0bb056e082f4177f20b904cdc82a4133f20c105cfc82e416f720b704cdc82dc153820b905bfa02f01700b20520253d414b4a095f505edc8256e414b7a0b9,0x961090a08b3085c081207c9078d076b07490727070506e306c1069f067d065b0639061705f505d305b1058f056d054b05360521050c04ea04c804a6048404620440041e03fc03da03b803960374035f034a033502ec02a30281025f023d021b01f901d701b501930171014f012d010b00e900c7007e00690054003f002a00150000))) else (if page < 15 then (if page < 14 then (0x32f18d417403ae046ed07001836d1abc1ac0d402b01536d1ac41ac056db06c306b015b581a1c19c04ee58717073019b8b1bb41c8064e046d906d016b761b0c1b405adb46b106a01536c1abc1a8054d606870660133ab1d041e0070e8071707501aaaa022810800a0025540450218014006d1065d0640123b483f01f007c03c76b07c01e38a0ce02071419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce7c717e046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa808604200180097e04001fc0fa06e02f00ec06fb80c104e82681337e04001fc0fa06e02f00f80777e03f81f40f407102f00f805f40038818408203e01e00a4041dc0bb05802bc14c08ee606b032018e08694019409203801480980110007c83941b00c505c4e80f403e01e00ec05401afc076839c1980ace2839419340060020008203e01800828c06602b012008e0068f017807c02000f806802d6004001840bc05c0280082e416e04001400625c06e01f00c005e02a0135c00fa07503881b80ba0500185f810007f03d01d80bc03e,0xd060cd40ca20c560c240bf20bc00b8e0b5c0b2a0af80ac60a940a620a3009fe09bf0980094e090f08ea08c708a40881085e08480832081c080607e107bc07a4078c0774075c0744072c071406fc06e406cc06b4069c0684064505e105a5054104dd0479043003f4039d035302fc02c0029d024601fc01a5014e011200bb00570000) else (0x12e01f00dc06002f01500a401dc50328136740ba01f00ec07202a00d71008203fe806ed03501980c9c08d63c406281165c06e01f00dc06002f01500a6d30270039698130018e283e01980c804c01e0031fc0f807002040fa041ee05f02bc1540a604766027012008d0450213801bc0c005f027c13809a04c0258041c409b017c0ae0410134b807c03701800bc05400e003d540050018009b80bc050027413408ca003000e204101f00f0070020aa8085005001bc41c20de06e0360141dac2020c103e01e3880c105fdf010007d03d01c40ca03bfd06a82f01700b20520267ab1c0c0e206f03200bee008003881b80d004d0185f010007d03a01b00b803c9601c40ca03c01800b405536037819c07c03801b80c802dd58e06071037819009f7c04001f40f407103280f38813608f015c070026010007c035bb0d5fd00e2e06f02780bff81e40e407103701a00c805e02a014007c03b01800880250007f03d01d80dc03e01c00dc06402600b420090018008002400c004b805802a414808f043ec02e013e09d04c825a800c004001fc08203c01b8082800c00400104078037010007f9819c0c8063821ad207203501980c8022a581c80d4066032008a8e07203501980c8022a281c80d4066032008a5607203501980c80228481c80d4066032008a2e07202d01580a801287808802400a003001212022009002800c004bc81d007803801900900292d03a00f00700320120052c207401e00e006402400a4a40e803c01c00c8048014bf81d007803801900900294103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040,0x12e1127d125a120311e011a111891166110210dd10b8106110180fcf0f860f090ebf0e5b0e290de00d7c0d4a0d010cc20c9f0c480bf20ba60b4f0af80aa10a3d09f1099a0929091108d20815078b073406eb06a2063e05da059e0554050a04c00476042c03e20398034e030402ad025601ff01a8015100fa00c80096006400320000)) else (if page < 16 then (0x1d00d80680324188088e806c03401920c60446c02e013209604a0223401600a00488238111a00b00500244118088e106f03701b00d00504001c20de06c03401410007c83d01d00d805c6c02e014009904a0223801800a104f02701210007f83e81dc0de05f6f02f814009f04b023af814009f04d025811dbc0a004f826812c08ec8054024011208604263029812c08e044021fc01d20e60720320151e00e00688338198090f007003441980c80487e03b41d40e406602b3b01780b00568290119d80bc05682a814808cec05e02c015a0aa0526602b012008d0450213f01e00ed0750390159e00ed07503901980acd80608274132088fd07d03e41b80c1b905b81e00800188003f41f40ec06e76b08003e81ec0ee06f01fb2f18d42800c004000f8078038018714192085d620d503f81840bfc507803801aa090028d5400f804401e004f006603200c2051008c600c205701b8080032008bf02000fe07a030815c07c037bf02000fe076030816c07c03beac70303e81b40cc02de80703bc02000f2074038819c06f0007d03a01ac0760300168092f008003c81c40ce05801bda00f007003481980c8048e204d80b2057020809a8207d03280f007003200a00165804d01e00c005a02a01271416e037b8050027413208f043ec02e014009904b0253a01bb40e206f03200bed81200360085fa2e8838419a09d04c810407b55005e01f00780128007f030810407803801800bc041c5058828409dc4059f141f40be05d82a812bc505d80eef008003e81e40ec06801c60010407c03c01c00c005e02a013008001dd58e06071036819808a02d,0x1281123811ef11a6115d111410cb108110370fee0fa50f5b0f120ec90e800e370dee0da50d5c0d130cca0c810c380bef0ba60b5d0b140ad80a9c0a600a2309ca0957093408f508ab086c082307cc0768070406b806a0064905e6058f053804ee048a0433041003c7037e03320303029d025e01ed01bd01a7015d013a00e300590000) else (if page < 17 then (0xb802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044400a0030010004401c00c8c016007002000c8050011c20dc06b83401920a004fc7007802000e806802800c88014006002000880300110007e83d01d60bb056fc83d81ca0d806482e22c05600f006002e0068003f41f40f407602ee000f907b03d01920b8b705002741320960445c028013a09904b0223d01b80d806a8310129b80bc0500274134094dc05e02741340940466e028013a09a04a0233f81800bf05d02d815dec0de06c035c18c0968003841bc0dc068028230058010006402c008e006002841380980486e02f014009d04a0232f014009d04d02501199c0ae04f023c114086ae04f024011e08a04362029012808c0440217c01620ae05602a0121e00c005882b8150090e805c02a414c0a40447402e01600a905202232815409a0470230117e00c005882b0150090c005882b81580a80485180cc056027012008f4a035013809804b0056c03401920c606202228c066027012008e0068003e41ec0f407402e2f808003e81e80d805cfa06f03701b60ca04d7f83e81ec0ee06f02fa000ff07d03d81dc0defd07d03d01d80dc05e4001fa0fa07a03b0179f00e006c83581a80c8e006c83581a80c804c5c028013209604a02225006801800a404c008bc02000f20760340163801ba0da06a0330139f80e006e836819809cfc07003741b40d40666f02f813e09a04b023b4016009104702301110007883b81d80e80687883b81d80e806802c25806c01800b405400c,0x12f812a1124a11f3119c114510ee109710400fe90f930f3c0ee50e9b0e520e080dbe0d740d2b0ce20c990c500c070bbe0b750b2c0ae20a980a4f0a0609bd0974092b08e208990850080707be0775072c06e30699064f060605bc0572052804df0496044c040303b90370032702de0294024a020101b8016f012600dd0093004a0000) else (0xe203e41920b00548267b817c0af05502a411d760a004e825012208bf106682b412208e04450017608002080ec0417803e81e40c2049014f883941780ad05502465803b01780b405200cff07e83e41d00b7fe07b83981ac0b6fe07c03dc1cc0b6e605702a014e086ea05702b015608ae405602a014a084fe07e03ec1d40bad605b026012e086d404e026012a084fc07c03d41c80d48003fc1fa0f406e02ef0010006102f01700a004101f00c00410007883b81d00d006002b81500900184780bc03e01b808003e01a00cdc019e08003881b00be04f0185000fe06102080f006e030008de010007903b01c40ca0388c01840ae03701000640296004001840b805702800825c04101b80bc054011003cb80dc03e01800bc04c00b8e017007802000e80500171c03e818404001d00a0033fc19e0be04f826812c08ebf01fc0f4076038817807d0e027007802000f005001ad007803481980c80480145b80e006f035019809c02ea801c00a204e02601200214c036017009a04a0220032f008003c81d80e805801c5f010007d03d01d00d803cbe02000fa07a03a01700796c03e01c00da06a03201325c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600a16004001840bc05c02c0082c008003081700b00500104a00d003801480980480089401a007003001480980492c03600f006002d01500925806c01e00b40540240064b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d022003220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e,0x14ac1462141913d01387133d12f312aa1260122411e811ac1170113410f810bc1080104410080fbe0f410ec30e5f0dfb0d970d400ce90c920c3b0be40b8d0b360ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x1c581c80e0032018343833819804e0266b0067033009c04ce046af08c01840b40370100064011c409404600b00410148064023c40bf047810007f02b808003f0007e83d01b60bb04eff83f41f20dc05dc780c205701f00dc04001f00d70235781680ac054e046c306a81680adc08d5e0d702d0152f808003e81e80f205c01e7f03f41f40f807a03801b80c005e6c032418209d04c8246fc08003f81d80bc04f01b80bf8a13a03d00f807803b01b806a6c0b603b00f8070037019001f8a0cd042f703781a00cf065025c10fc406081065007103380dc060029012504076030016808003a00b9401a009203801800a400b7c04001f40d806102a80f25c04f01f00c005e02a0134a00d006501c00c00520269401c40ca03801800a404df00e003c01a80cc06403050018008002080ec06e0309601f40e203b01780b40532801b80c005a0290130022f808003e81d00e206b01dca009203801800a404c0248e00f004001d00d004400b7903a01b00d006502200925a07403601a00ca0440124a40e806c0340194088024bc81d80bc05802b811802d3b03d01780b805b025006a5207a02f01700b604a00d5c40f405e02e016c09401abf81e80bc05c02d81280357f03b01780b0057023005afa046013005801c008003d8408c02600b0038010007a081d80bc05802b811802d41023009802c00e004001ef808003e81d00c204d016df80fe07d03b017808203bd806082801320960444001f20f406c03241530007883b81d00d0056fe83e41ec0f107402e3880d4066032018a084fd07a03c41c20cd05df0833417809d04c8232ec1600ad05202441177804001e40e606801c5f00fe07d0388194077ca0cd05e02b415408ce203fc1f40f9077037bc419a0bc05682a8123ce0c905b82a4148088,0x1455141613d71398132512c1125d121311d71173113410f510b6105f0fef0fa60f420ede0e7a0e570e010dde0d870d300cd90c820c2b0bd40b7d0b270ad00a790a2209cb0974091d08c6086f081807c1076a071306bc0665060e05b70560050904b2045b040403bb0371032702de0294024b020201b9016f012500dc009200490000) else (0xaa8110028013c08a0300100044019ec0bb05c02dc14c09f01b76a35781a80cc064aa814104001840bc04f0268114060020008f101dc0cf05802bc15409feac7032aa04b80dc06401f00c005e02d0070012aa00bc02200f0026d83341760a004e8266ec14009d04a023011710028013c06002d01000440172e02780f807603001780b404d1002800c00400110070017811abc0e710028013c060029010004400fda8e077e04001fc0e604f01f7c83701b00d506202168208003081780aa03c01c00c8048020b002000fe06102b8124040011f907883b81a00b705782a7b51abc0e406a03301935881680ac054d6207f030817c0a9f20f607403541920b8e046af03f817c0a804fff07c83c41dc0d006482c3811abc0c205f02a013efd17442580ac05401f409a03c0180033811abc0f206102d0167fc1bc0d0067832815e0910277f83f41f20d805bf101fe0f106082741331e030816c07c03b010007c01dc40a082000fa06101000740197c04001f40e206b02e00eec008003e81840aa05002480823c06102d80f807602000f805b811abc0f205a02c8066f808003f81f40d805c01ddf810007f039817807db00b704f8274133c20db05d828013a094d5c1c5042eae0e2819758835c0b4054c680c005702b00d804101d80e0048020ba60ac0165d305400a2fd82b805d8dc180040cbe0c8024689067013b448330099ab819804cbf00ac0165f805400a357033809db6c1b405acb80c002065c05d00eb1a02d806d8d015c02ed0c0c80246b106b03500ac054,0x1194112110cb108c0fff0fa80f0e0ecf0e860e3d0dd90d750d1e0cf90c950c7d0c330bea0b6c0b080ab20a660a3409f509ac0960090a08be083e07f2078f0753070906a5064105ea0586052204d6047f043503f903b0038b0366033402b4028f026a0245022001fb01d601b1018c01670142011d00f800d300ae00890064003f0000)) else (if page < 21 then (0x1ac40d40660324b80e206e01f00dc05e0290076b103e81b40cc04dc705702a014fc404001f40ca030016806eaa00a403200a004f57358eb1011eb1009f1026c12e03380e006002f015005b88136033815c07002f00b7101f20c90548264129d58e0617c04001f40e206602e00ef58871023c06102a008003e01a00b75638181f40e206d0335f010007d03d01840aa03ce201fc0fa020f107582ec15a0a4048fd03d01b00aa04d01e00e006402400cf101f20f106082b6f807f03e818409a03b016dfa2e884a01580a801b80c004c008c680ae05400dc04f8d8ba20ae05400dc04fd58e0617c03f81f40e206f01dd540138034014009d805b8280132091043d7e04800431a030416202e0165540148044014009b802000fe071036013c060011e046af03f81840be054eac70303f81c40de064aa80190088028013f20e705f02dc164096043f4037681f40da066016f141e009e038013009001ee203e41ae0be05302676c19a0bb04e8250119f20e7067832416e0afe203e41920af054826758197438a04c0246ae0e281300917c04001f40e606c01e7101f20c90548274133c08d5e16007002000fa05a02a008003a0179b019c0ae03e01c00dc06402600ff6a35781c40de064027fc83701b00d50668216000f907283601920b8d806482e0132096042fa03141780b8059026410be00bd05d81c005801cde05d82dc13e09a04c823b8419e0bb057827c13bd80e1067833419409d0465f810007f03e81b80b604f01f740376808f9f1bb6ec15a0a004e8250117760ad050027c13a085eac7032aa04b80dc06401f00c005e0290070012f807f03e81b00c204d01dd54027804401e004,0x131112df127b123c120d11b61177115f1147112f10be1067101d0faa0f370eeb0e940e640e1b0d9f0d620d0b0c980c590c0d0ba70b680b1f0afa0abb0a7c0a1809cc0980094108eb089f084807fe07b5076c072206e306b10667061d0590051f04d3048a044003f703a10358030202b9026301ff01da01c2017901300096003f0000) else (0x174813009000c0042e9027813001e00c57f07e02700f801cba409c04c0070031f20d5050026412dc20db05d827413369c1f80c803e0122d3830015c04001773f07e03c00f8070fd07d03c41c20cd80030417609101deb12aa04781a805e02a00f804001f00e80380098008003f81d80dc05e02080f80780380186002000dc04101f00f007003001780a801d550220084028013c08a030010004401180080037010407c030017809804000e8003e81d00e206b01f00ec06002f0077603400f806e03201800a404c02400b4001f40f407103280f0070030014809a7412c03d00f807603001680900177809402dc10007903280dc0600298003881940a004d01c00c00520268003e81e40ce03701800a40492e01f00ec06002f01300440177e03f81e40e206e02f00f806f1e02f00f807602000f807401d7f04001f40f406c01800b40550007903881b80ca03b01780b65c06e01b80c005e02900f803ba016e0b0054828013208801bd0010007102080dc05a02000fc700c205b01d808003a0148f017807602000f805801d0007083781b00cd0628282f008003e81e40ce037014ca007003001480980220059601c40d603b01800b40497804001fc0f207403400df701b007603701780b4053fc0ae04f024008203f0087f033813c098027010407e018e706f034019e0ca047013ba003800fe06f032018005fbb00fe05f02a013e5806c02280f006002d002fc83d01ce0c905b8267d01780b805902b4132085a081a40ca03c01c00c80291801c00800320160088017880f9048f0235787102fc08003f81b80bc05401f71010007f038819c05e02901271010007f037017806002f015007c01dd00dda07f037819005fe80e206b01f00ec06002d012006ba01bb438808003f81c40c805e01680a7ab1c0c38817e04001fc0e206402f71026c07f03380f807002900b5f810007f038819c0bc03e01beb107801c3b51abc0f606603201580a803baa81c402080bc05a01f00ccb80e206b01f00ec06002f0135f00fa07a032817009a03c,0x173916fa16bb167c163d160115c515861547150814cc148f13f5136b12e1126111e4116710eb106e0ffd0f8c0f1c0eb90e550df10d8d0d290cc60c620bff0b9b0b440aed0a960a3f09e80991093a08e5088f082c07d6077d073e06e7069e064805f1059a057704f70493041503c9035a02da02670203019f017a011400bb00570000))) else (if page < 24 then (if page < 23 then (0x10004101d80e005e02d0120080019ac438817e04001fc0a801f00df1025811c01800b404001d002f4037687100fa07101780b40530006102b814006e01f00c8052f812c04001f40d603b01800b78808003c81d00ce03e014805aaa044009e045018008002200fbe047010007d02d80ec04001dbe04b00fa07a038810405a02abb03f81e40e203b01b80bc053f40e8071037018409a03c0184bc10007d03d01b006002d0154e80fe06b01f00ec05a01a9b02d808203b01b809802d7004001c40ce05001780a65806c01800b404801d008f803300e005a02b01500996004001840aa04900e80465803c01780b4048011005cb80fe06701b80c005e02a9401a006e03001780a40492802480dc06002f01480923803b0100074028011005dc00fa07103701a00a0030e284d80ec04101d80dc02d7e03f81d80e205b01d807e3804d01d808003a019005de010007f03c81d00b0037be02000fe07d03a01b00777803c81d00e206102480e3e41ea0a905302801320888f018409e03e00f80580237c04001f40d806102d80eef808003e81d00c205b01dc780bc04101b807c03200ec005a02a0100074034005fd066828013a09a048df00fa07a038818409be80bc05902a4132085f106682ec15a0a4048f101f20c905682a4133f20d7067832416e09ff907a039c1b00c905bf0235781840be05400fc600c205501b807c033760a004f82741180859601f40ca03001680aa5007903280c0052026bc01fc0f2068030815e5006801b80bc05a0298c016006e01f00e80672418a0c104e826412d2801b80bc05a0290045b82a414009d04c821e1205400e006002a004b7815003801800a8013e41ca0a905302239f83f81f807e03e73f07f03c00fc070e820f004801c002174813809000e00432f03001200400085d204f024003c010,0x14bd144d13e71383131d12ba125611f2118c112810c410610fff0f9b0f440eed0e960e3f0de90d920d3b0ce40c8d0c360bdf0b880b310ada0a830a2c09d5097e092808d1087a082307cc0778072f06e5069c0653060905c00577052b04e10498044e040403ba0370032602dd0293024a020001b6017a013b00fc00bd007e003f0000) else (0x1c40800304141ac0cba1c50660322e9026012006102080875707140ab3605b01d807c037013005b58197438a065d5c1c5072eb032e871400bf40be05d82a813403ad6065d0e28216f008003e81e40d005801c6002000fe076037017808203e01e00e00417e02800f106082c410004101f00e0041ac0cba1c5030814409fac0cba1c502ac001f20e806b82f81700b701b7a02f016e0b205682a41299701740ae05600afe41ae0b8050027c132094d6207f037819005fac41fe0f907883901a80c104fdb82000f206501e00dc06403001480525c03e01d80c005e02d013003a8206d03280f007003200a6b83241700b70500264129ab838a005d6065d0e28356000f907a039c18e0b8ee07303781ac0d0067832819004e9b02d80de06701f00e006e0328003f81f40e806e02f013407c03b9601b007803001680a40190007c83d81920c505c02c01537004001c40ca05002280c2c008003081780aa04501058010006102a814008a020e046af0b002000fa061028013c040019ed46af0b802000fa0710370140060029eac7030b802000fa071037014006002994019408a03801800a404d2802280e00600290130017b51abc0fe07103781935783f80e206f032013eaa04b80dc03e01780b405201f0024001f20f407803601900c505c02a3ab1c0c1cc0e40330193ab1c0caa81c404001f40e205c01680a7ab1c0c2fc08003f81d80c805e01d80bf0010006802080f807803001480980498007f038819c0bc05002080f8060020aa81100420140092030010007402200ea082000e206e030817809a0450180082dc10007f03580f007603701800bc035c40be047010007d030809404001daa808003881940a003c01c00b405355025003801800a404c024008802b811abc23006102d00dc03a01900b7102f011804001e40c202000c8022dc10007f035810407603701800beaa04b80dc03e01780b405200e0026001d008203e01900c004801d00cc001e40ec06e034019c0b00460136e03600f807803701780b4054029b702f010406e030017808003e00e,0x17891759171a16ce16a91652162015fb15c91580154e14f7146d13ed13a1136f130b12b51276122011e1117b10fe109a10430fed0fc80f960f4c0edc0e780e080db10d4d0cf60c9f0c480bc80b480ac80a710a1a09ce0982090f089e085207d2075206d5065805d8055a04dd046c03f90386031302a2023201bf014f00df00700000)) else (if page < 25 then (0x7101c80d40660314109100308124060019008803b43035c16e09904a00a4022009e20504100079030815407803801000770017e06102a81063805c020808003a01400676a357955025c072032013c07c03b01800bc009da8d5e06f032013c05f4103a015407803801900a400b3a05d00f807803b019003401797017e09f01d00bbf81f20f506000468208003081540a003c01c00c8048020d1065d0b003e41b209904001c40c205c0105d208e02781380900308154076010c004001840aa050022810407c0300104600b005501c0080032016b002000c205e02a8140041c405f827f5883e00c205a02c8153880ff05fe362e883b819e0be055027c05c028ba00de05f02ec13e09600e0063ab1c0c0de06402780bfab1abc1e007f037819009f97438a16007002000bc0550107f83f01f40f807b03801bc0cf06002fb1a02b813c04101fd5507803300e004cba009000855506002a0080028ba009800c76a2d381680ac054aaa0fe06601f809974013c01eba009c00e555060027008001cba05a70115d22d4808ae9169c13c02200f4001f20f107403601a00b80585d827c1360860426c83541780b80590293601820a004c8258129b00b8050027c132094043ec02e01520a004c8250123a1c19c07f03e817808a04101d80e006002f0104001f40f406501d80c005e02d9701fc0d603b01b80c005e029d620738003f41f20f606c02e23007903080800320160047e83781b80db06502ec13f7004001e40e206e02800c0053fa0cd05002741280918003081780b805001e008003a01a00a6ec0e281680ad1e02f00f804001f009cb80dc03e01800bc05201f003c001c20d5067831414004f8f018409e03e010007c03400ebe02000fa06502e0114079ab838a0d5a0030008203e01e00dc060020,0x1467141d13c6136012e212a6124f11b51169110510a1106210260fa80f1b0ea80e2b0dd40d7d0d5a0d0e0ceb0c780c120bc60b6d0b070a8a0a4b0a0c09e709a809830944090508e008bb087c0857083207f3078f0753070a06c1066b0615057b051804b4049c045203fb03a5034102f8027b024901ff019b014400e0008900640000) else (if page < 26 then (0x3fc1f40f9077037817d2e03700f805e02a014803bab1c0c2580e405c02c0152088033019009a03c01680a801980080028010407c030010004401c008a003000c204101f00f0070030d841c506a7141fe0f902774839c1bc0d0067832809dc40a002000fe0410107f03f01f20f002080c0040011e806ed03881a80d2029e204780c205b00f8066e208003c81d80d0030014809afd17441580a8012cb80e203e01780a804c00eff07c830409de00e006703201200510277141f40be05e02ec15409ac6c5d105702a0082031cba1c5067033019004edb05e028013a09404671028004101e00c0041970c6812c05d02b815806c02080f0049100280124082029010004401dda8d5e07203881b40cc02de046af2aa047823806101f00ec03e01d008f101f40af056826bf41f20bb05c02c8148094bf01fc0f4079030817807c037bc01f40f2076030816006f2801b80bc05202400880237816e0a004f826811d8008003f81d80dc05e02080f80600208003e81d00e206b01d80c005a00ce203f81f80f807003041411c030816c07602000e8032aa04400a0030010005c0220080027e83e41ec0e8060c001c40dc06802800e006002901300923804d01d808003a01a00cf141f20f107603901a00cf05801078183c00e1fa0f107703a01a00b0d6207903501a4093c406d82f814009d04a022f58853819c06e03201780a8050027813401d550388178096046010007903080c005a02000c8047c41ca0b805802a4111c407e83e41ca0d5060f101e20c105070303901a80cc064e406282b01500a5ed46af2aa04b80e406e03200f80760300178038009748130090030808403bc401f807e5806c01e00b4054024008c001fa0f4075832c179d58e0655409701b80c803e01b80c005e00e00271017e0aff605f02dc14c09601b6af08f03801a805402780f804001f00b003b58197438a0e5fd07683941780b80590253880de04f826812c08e,0x160a15c1156a14a9142c13c813a31373131d12d31270122411da1176113710e010b1105b10040fb80f6c0f230ed90e590df50d9c0d0f0cd20c7c0c180bc10b6a0b210aa40a3409dd0986091308d7085a08030792076d072406e5068e0601055a051104c704970458041c03750329030602af026501cb01a8015f00d200a0004a0000) else (0x27406b02d80f807803b015007efc15503880910128017a01b00d0067832415208a0425e025008003c819c06e030014f101e20ad054f882e01520a6052022358197438a0c00308147880fa05e02bc13a08bba009e0480184043d00d8068033c192099043f0832414009904b021e000f106082e015a0a00207c8270120041010f1418008003b0104076037018005be41ec0e506c0314171e20cd05802801320910477203301900c505c02801320880425d204e02400c2041010ec03241520a004c8252fc08003f81e40bc04f01b80bfe41ec0f40788360171d60db05f02ec11603afd07c83c41dc0d006482b7f41f60f906c82ec133c407702c015e09f0426e02ec16e0a90500274132084ed45550e283573c19a0a00488230110084d621c403e01e00e1f60df06b0353601700a004c825011a08aba00c1050827806e01c00bf7034017c0b00578280122084ba009801b808802e00a002648244114089fc07c83c018204101800833c1920b00568280122084e203c415e0ad048e803241600ad050024411dc4078833c15e0a0048dd00608284038018ba00c105080780315541800ae02000babc13e08f0425550600260080018ad048823410d9e09f0478212bf15540259e0af0478212bc12208f0426803341600a9050024411d1408604250018008003f81040760380107b03781ae0cf064826412db00a004c8258111fa0fa07603701600ad0465e028013a094047822f2f8304083c507b02f81700b7059029b2f87140c2051027eb10bf02000fe07d03701900bc05401f6b10e283e40c205f02a4780c205e02080f803e0160074001fe0f607703581a80be,0x12c2125e121211af114b111b10d21086103c0ffd0fa70f5e0f070ecb0e5a0e110dbb0d4b0cff0cb60c520c090bc00b6a0b210ad70a740a4209ec09ad097e092808cf086c081307e4078e073806fb06a5065b061c05dd059e056f0530050104d204ad047e044f03f903d70373031d02e1028b0242021d01c60187010700bb00570000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x2000fd07c83bc1c80c9060c001fe0fd072035019e0be9d01fc0d603c01d80bc0351c030813405a02000e8066f008003f81e40c205501bcb00fa06b01800bc05a024de06782ec16e0a004f82138808003c8194082030014d800f206102f0124082011e2035418209d04d02641092e038813c06e02f014807fc013807003501980c801cbf01fc0fa06102780ec05f55038811e00f8064022009e203f41d80dc056826c119c409b01fc0ce038017805b8811e00f806402200bcf066828012208b0444a00e206502080a404dfe0fd07c839c1b00c9db066828013a099045df010007d035816c09babc1fc06102f815009fc40a001040780300105f00fa079030813405baa0c505d828013e09ddc056828013a094048ff836c1760aa04f80eb5783f00e206d03300b7c419a0bb05802b410df40c105d82dc154041db06082dc13e0990477101ec0b8054827c10fc406e036018209d04cc7007601d00c80440171c030816c07601d00cdf00fe07d0308154077c409701c40d602f014e002781300900308086f007d03c81840ae037e7e0fe07c01f80f1fa0f907583701838d03880a802080c7880f605782a412dfa0db04f8274133cfc1f00f003c01c3a083e013c07800f7101fa0db055027eaa83c013c07000f55507802700e001cfb07b83bc1c90107c83c40234005f82c4100041010756381955025c07103200f80760300178038009c0c2fc0e404001fc0fa066032017809e03e8f017806e02000f806801de20be05782a814c08ec005b827813809904b0250120088e203fc1e20af04882130417609d04c8230117dac3880fe07e00838803f017e3409602b815803b018009003a011ba002d0128048014006,0x135a130312ac125511fe11a7115010fa10a3104c0ff50f9e0f480ef10e980e410dea0da00d570d0d0cc40c7b0c310be50b9b0b510b080abf0a760a2a09e10998094f090508bb0871082707dd0793074a070006c106850646060905cd058e054f051204d304940465043503eb035102c4026d022401b4016a012100e200bf004c0000) else (0x35887100fc07c03876b0e203c40f8078a003e018008003e01a00b004401c008ba409c04c024002a010c6c5d105b02b815007f03b013c07c03801b80c8023ac0b6053826012f97438a0e5067013b2e871419c04e002eaf0b003f810006102c014009e0450104001f20f4073838019e0c80638317b584001dc0e406f035017c07e03c4b819e05102780f806002f01378030015c09802000c405a018cba1c506b03500c20590260067e41ec0f40740360153d80b005682a811974023009c04c00e004001600450010006102080f807803000cf6a3a09abf8b1ac0cba1c50727583841bc0d0067833418c09d04702335019e0bb05b828013e0849701b809e03e01800bc052007aa811e02f00ec06e02000f80380096a0aaa09000900423c110060827413205e01f00c004001f008803b58955023c08402a013c07c037010007c0094104001840a004f026811406002000f8047ab1c0c25c07103200f807603701800bc01d80080037018409e04101800bc04c01f80030817809a04502080f805a0290106e030817806e03001780a403e019007702357858010007b03b81840bc0500107102fc12e04001fc0dc05e01800bc0538007f03e81e80dc05e02e010407c03088030413a09a04c8258060020008803b901ae0d006783281920af04b8213b81ce0de06b834019e0cc063013aaa071028203c01800bc04001f00271025c11e03b80c005e02000f8046ec0fa07903b016008203e01d8046000e206802680f006002d01480470010006802080ec06e02f0148023c819c09e04901f00dc06002f00750416c07602c00f806e02000f80678817e08f01fc0e205e013808003ff40f206501c00c005a02a014809ab80d003b01b80c005e02d014803a300f907b03a0170075010006402d0007903b01d00d002901300900110007903881940a003c01800b40557e04001fc0f206e03080dc03f7e04001fc0f205e02d80ec06ffa0e106b83501a00cf0648282aa071025c08503700c005e00ee202000fe071035817805e029e205f823c08003f816c04001fe205f825c08003f819c06002fde06d833413e09d04c8238109c409b01e40ae038013007e5003701800a404800f003dd307883000fe07d02080a63807d030808003a01a00a4700c205501e008003a01a,0x19ea19ab196c18f018a417fd17c11782174316c3165215df157b151814b21469142d13c71363133e12ff1282122c11c811551116107e0ff10f660ed90e5c0ddf0d630ce30c650be80b6a0afa0a8a0a1709a6093608c6085607e7077607050696062605b5054504d50471040d03aa034402e0027c021801b5015e010700ae00570000)) else (if page < 30 then (0x7101e20af054f1018008003f81c40bc041017f1007bc407e83ec1f20d806482b71a071005c02c0147101f40f605e02b415209f04e8213880af05682a7701780bb056827412808be204001fa0f907b83041780ade204001fa0f907b830413bc406082bc153c407e83041780a904e8267880fd06082f015a09d04cec030413a09904b7c83941780b805902b4129c408003fc1f20ee04cf6b0e203f41800bc05782b413a09904271015a0a9048f101fa0bc05782b414009d04cf101600af054eb10e203f81f80f807871013a099048ed0364192099e203341920a004e82675819a0bb056828013bc409701b806002f016809bfc1fa0f407603701780bbe201b80d003001780b4053c406002000f2058020809c040019cbc63605d02b813c04101ffc03841a80d0064027c13a09804b821ffc1de0cf018ef033c17c0b704f8268114084e203941600ad04c824410bc407802b00f007001600434019e0cd05802a4140091d006782c014009d04882181090007c83d81d00d8c105682a40839781740b604800cc021f00b604c0104073e00e00670330120051027687078038019c0cc028813b8a0fe07003381980b602f813806d8d815c0ac0480104063c402e010406002d01000740195541800900200048021700b705802a4148091043f8833c1600a004e82441110007d03a01c40d006102680f0061c4066030414009f04eeb03341760a004e822f880e0060828413c09c04c7101820a9048f6a35783c00e1c405782b414009d04c8212000c205e02a814007002000c805a000fe07a03881b80d805e02800f8061978afe0a10200088038018d6065d06d03501980a004f82741330007e83e81ca0c505e7283141780b805902539019e0be05b82c015e084c6c0f106082c405c028,0x142f13ff139b1385132e12ef127e124e11f81194113d110d10b6105f10230fcd0f830f030ed30e6f0e3f0df30dc30d940d4a0d010caa0c540bfd0b8c0b330ab60a870a2409cd0976092008bd08800851080507c90773071a06a9065d05f905ad055705010491044703fe03a70377034502ee027e020101a8013500eb00a2004c0000) else (if page < 31 then (0x3e41e20ea074dd02d81670007083781a80d0064828013b0007883a01a80cf06282c0109fe0e106f8353fc1de0e4057f883bc1c80afd406782f814009f04d023b901bc0d0067832818c0af0426a033c17c0a004f8274109c20df06a033fb41cc0cd056f883bc1c80cfeae072ed47410397f83c41de0e4ff06f835019ffe0df06a027ffc1de0e4067fe83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea0730392580f0066027012007003600f006002d01271027406d03580f80357804001f40f206f03380e006f2801b80c00520260088017880f806002b80f003fff07c83d01d00d805bf101fe0eb05e02bc135c407f83e41bc0b1057827c12dc4019f6839ff101fe0fd07b03878807101880b3880fd06782c015e0adcd0648290132091042eb10e203fc1fa0ee067833415a05602a7101fe0fd07a833c15b760b0056828013a091045f6a2d381840b405900cf702f81760b005782b414d7403880cc0608078039fa0f907883b41d00e405be002701300900308100043ac438810106081f40f206c0308178093ac410007d03a01980c205e02c013409203cbc05b829414009d04c82171a0710250118070830417c0ad05081000611e030815c07c03700f80740353a03e816c07c03b015007f880ff06082c40fa079014808fb5871018207e03c71027405d02d80f8055c4077033c1600af0425d02bf155023009e04c02400b00370056b10e201ec0e005beac6b10e205f02f013a04001e40e807002c0150071ac4ba41c405f02400820210085d30e203c415c041018eb10e201ec0e00660326362e887101e202e01644006002000b8044018007,0x12ae127f125d11f9119511661137110810b2104f0ff90fca0f9b0f6c0f540f2f0f000ed10ea20e730e440e150de60dc40da20d170ccd0c690c120bc80b7f0b350ad10abb0aa30a660a3609ec09a3092308d90883083707e10795073f06e9066905dc058604f90495043e03da039b035103070287024801a1013b00ef00a300570000) else (0x2e815541f80cc03e0132fc83f815c07103781935883f80e206f0327101820af048c700c205b01d80b403a011e806ed0bc02000f20760350184092038e2030415a091bf01c406080b00518d0aa81c408003c418203e008dd204f0270120061010dd204f02400c2041010f883341600af0500264123fa0f907a03b41c80d806282dc15a0840227e83e41da0dd06af703501a00cf05f028013e084e203fc1fa0f9e203fc1fa0f18003f41f20df06a02f01710007f83c41d00d006682c3880ff07c8306000fd07a037c1b20d405e71018009f04c8246000f9078835019e0c906282c01090007883901a80cf0628304152084e7e1c407f03e418007e03e01c3f41f20e405782b4153b40d4067827c13a0990470218109fa0f907883501a00cf06282c0109c407882bc15be20e405d82dc15a0a9e203e41e20c0008ff83e81ec0e406a033c17ddac38810106081e0041c407082e013a099e2027c13a099e2038413e099c005f02dc14009f04cdd007f837c1a801ee203e41c20c0008f703901bc0d4068033c19208e0276a033c17c0b7050027c1090007f83e41a80cf05d82bff41da0e6056f101fa0f9078dd00e20078038010ff07c83901bc0d406082bf880ff07c83981c80de067f2033c17c0af055029813fc407e83981600ad0466b03341760a004e82335819a0bb0500274123c20dd06b0277880af0568247880f9066830413a099e2027c13a091e203f81f207d0107030bf05f00fe07d038817807c03bf906d035016e0a004c8253880ff07c83c7841bc0d6067832418a09d04c8117880e104f8277e41b40d904cf083701b00d4068027c13bf20bb05b827c13a099,0x12de12921246120711d71180110010d01091102b0fdf0f930f3d0eb30e770e140de40db40d5d0d060cd60c7f0c420bd10b600afa0ab10a4109d109a10958091b08c50879083c080c07dc07930754071706a7065105fa05cb059b055c050604af0459040f03c6037d034e031e02d402a4026701f4019e016e00fe00ce009f00490000)))) else (if page < 34 then (if page < 33 then (0x1d00dda5540e204b825803001780b40237443880c104881c00517443880c10578280058028eac7030b802000e2066032014006002f016eb103c81c40d4069e203f41820a004e8264121ac4ba0555bf45d10e203c4058028e2030413809001700a0038010bf01c406080a00217443880c104880b0051da8d5e5d02aaeaf0e203c018209f0380180041da8cba57f0e2027409804802000700318d8ba20c105880b8059c409d01f40d603e00d002ef807d03d01e40c203c00ef02357840418207e03e81b40cc02dd6065d0e2028013a09902601237687101c00c105402400e002e01280871b17441820b105400b804bd58e065540e205e40e203001680a7ab1c0c38817e03f81c40c806100fc780c203e00f806802c00ebf02000fe07303080f803f7004001c40d00650308134061fa0f907603a01920c1e826af0e2030415a0709003501980c8022008002800c004b802000e206b03400c00575502f206e03400f806002f0148098009c4096013405e02d014cb007603001680a402200bd621c40be02000fa07003481980c2055e203301500780380130050020bc02000f20760308154071c40788304123ac438817c0bc01f40f206102a7101fe0c105882a014009d04c8233880dd06a830414009d04c822be41e20e706a8314183f20d506082a40820309601ac082030016809003a011c102080877c1b60bc05002741298d8ba20ae05401b80d003e01b80c005a00ecba1c507f03380de02fda064830413a099048eb109701b80c803e01800bc05a029007756381955010007f037019c0c805e01f00dc06002f00700135019e0c105d828013e084de06b82f814009f04e82381096a012004f017804801e004ed463509702e80dc03e01b80c005e00ef407203501980c806282f01700b2cbc63507d02f01640aa04d00ea000ff07203841bc0cf064031414009d0426b12e91554120010e283801aa090028813c021c5028810001ff00e003f81e00de064030013f880de06b833c15e09f04d6b10b802000f207103701900a0030016eb10e205c410007f03880c005e02d,0x17b1173116e5168c15ff15c01569154414f814941455140913d7137112f112a5124e11f71184111e109e10450fd20f5f0f080eb10e4d0e040db80d480cf10c710c270bd00b500aec0a950a6509ff098e092a08e108980834081207c9073c06f006a706270566051004ad045403d4036402fe0273023401dd01ad014a00f300730000) else (0x6362e887102520c105881c40d6030014e362e887102800f107001077687102800fe0780380082030d806482e013209604a021fd01aa0bc05c02c815a085e203e41c80ad05582641098d0aa81c407d027410c01f008803f811abc38817c08f02000fa061010007c02c00ee203fc1f20e606482e013a09904b7c832417009904b0217811abc0fa06102e815b880af05482472e071015c09102080c77687101f00e004081073c1920a604c825811c087dc05d82741340990467f839c1c80db06a033c17c0bb05bd8010006102e01600a001fd601c5066032000b0007e83d01e00e406e03301780acee07202f81760b0057827c1090007f83f41dc0de05f02eeaa050416c05002080ec06e030010004401c00aaa812808c00dc060029013008003200acc06402400e2061028c001e20ee072834018bc5040813a000f107703901a00c9062830415bdac1f80f804081077683f81e00e00408106000fd07c83a01c80d406783301900c506082dc09d0007f03f41f20e406a033c1980c9062830409ddac1fc0f80408107201500900478224109f00e006a03201700a004c82501110007c83d01ae0c705c7b02f81760b804b024006c010e283e419c0cc064026409da009a03c01c00c005a02a014809bb583bc1c80c906081f00f19781fc0ba05b027808203ff907803b01d00c9060810406197017409e02080fe5806f03580f006002d0127142000f9072838016c04ed6255406a02000fe0610228104070030010007c03a00e0027c83c41dc0d00648304161c502700c6fd02b015009002080c7901c20d4068833c18a084cba1c506a833809d7441820ae02080c78807101880bf5881840be05400feb10e202000fe06402080bc05bfe0fa07b03c41bc0bee203e41e00c906002b815209904871018009802000b80580180087101800ae02000b80380180087101820a00380078039a20ba21c4060828013a09904b01f40f20618003f81e40c204f01f00dc06002f015003b880c105001c00c0020008f102f20c1,0x16ef166f161615b0155a150414ad143a13a0132f12e6129a126a121e11d2117c113310c3106c102d0fbc0f590f020e680de80d9f0d550d320cc10c820c360b910af90aba0a710a0109b7095408fd088e083507dc0779073a06e3068c05cb05750552050604b004710432040203c3035d031402a3023f01db01910104007a00230000)) else (if page < 35 then (0x1c407f83e41dc0de05782a411d2803c819c06e0300148093a087100f807803901c38814103380f8060029012005b781a80cf057028013e08e042010407f0007e83e41e20d0062830415f0007c83941c00d406403141820989601b007603001780b4019abc38a0fe070033019009e02fe7033018204e0266b10bf035010007f03c81900bc05401f00be000f907b03601a80cc062830417008402080c358955023c11003f81840a804501f00c004001f00c804401d0007f03e41e00cf064830409c041c103f813808203fd6265d2e815502820c104c013808203e00f804401c00a0027141f40c105d82dc1350007e83e41e20ee06802c2fc08003f81ac0bc04f01f00ef3807bdac1920c105c01fc0f807701bfe83e41d40d80628304171c508003f41ca0e006a02f013997438a17e07f02000dc05e01f00dc00b7e8ba20c102080b005140040010407c03c01800800337e018204101600a3880c10585d00e204b823c030017809804001f0088012f00bb04001fc0f206102f00f8076037010007c033c08d5e1c408f01840a802000f803bb51abc2f012c09402dc10007903880ec06e03001680a6f008003c81a00c205501c5d22bf830414202200f0073a01c08d5e1c40be05e010007d03c8187811abc1c005f02a007f8a11e07e03901b40c105d82e016e05e01f008003e00eaa804500b80280130007203841a80cf064831414009d0425d22bf835019e0c105f021004401e00c44008a030010004401c005d6265d0e285f81fc0ce04001900c205401f00dc05fac0cba1c506782f814009f04ec001fa0f907383601835503881410100074034019008dd00e2047018009904881700b602000a6340e202b012202b0146362e8871016002e0147c82e409dfa0bd0274001f40e806102d814007602000fc001c40d606801f00ec06002d012006b8817809402000f207102c00a4049dac2f010106081e40d005801beb10e202000fa07903881b80a0030e201fc0f206b030817806002d0120033811abc38817c0bc02000fa0790308152e9030414209000f00600217c04001f40f206102d80efb51554120010e201c4062029ed21c408083fc18207c03c76b08083040fc07ce061c40bc02000f207203881a8052027,0x1969190518ae186217fe1781171d16ac165515ef15b31526148e13cd135c1320125f121511be115a114510df108910250fa50f590ef50eb60e930e060d610cee0c3a0be30b8a0b0a0abe0a0c09cd094f08cf087807d1076b072106bb063b05ef05a30581055f04ef04720401039b032802aa022a01d1017a0148011800bf00800000) else (if page < 36 then (0x1c407c83c418009c02000733c1920b7053026411c087bf45d109402b015003801800980117e02300c102c010407a019008f141e00d50380130091c507d03ac17c0bc05d82681177401b80cd06082e014009d03c81840b3c50270127b598d4ba210007c83c419e0c5060810407bf20f106783141820a902080c2000f9078835019e0c506082a7811abc38a16007e83e40c2050027007ee815541f00e003c01838019c09e03f817c0a804eed46af2aa04b80dc06401f00c005e02d00700131b02d815c09e02080fe000f9078037c1a80c105c0104060020ed46af2e91554130018c6c5f90e284b81a80c105f02ec16406e01f00d806002f00771413e04e9d02e807c03c01d80dc05e02d00d76a32e87141e00e002700b403a019008cb823003e01c00c005e02a0100064028007aa814101d80c005a02a010007400dc5030813809a03e00e80478a170067032015208503881b809d9702fc0c104202000fe07d03701900bc0540208088025dac1be0d406082e00f8078c5060828013a09a042c041f20c102080c0041e20e506783141820bf020ea033c18e09f04e826c10955026c12e09402d80dc04501f00e006e03001780a6aa04d825c12805b01b807c03801b80c005e0290024a00ca04501c00c0052008cba1c5067019409dfc0f906a83141820b805b01040617e815009802080e79f83bc19e0af03f01c35707141980c8ed60fe07603a81820b705202500f8078bc01e40ec0710308160053c506a8216f007903b01d00e206101c00a6f008003e81e40ec07101c00a7f01c00d406603041780a004e82501199781740b604f010407f8207f02080ff0415c07f02080ff8a0c8060826012007f03e818409a04101f6b103f81bc0c804f8003f41e80e606e0314179b00c805b82a014009904a02401098d01e20e406783041080360177102fc07f03e81e40bc03eeac6af039fc83501780b7050027413208ce200b40260118003e81e40d603e01e00ec05a02a00d76b0e204001f20e1008f030e203040f0072038756381871025a08003881900a003001780b7b587101c20c104e8083fc1fa0f4073033417609d,0x183517de1788171516af166516011581155e14d1146e140a138a133e12e8124e120211841138107710540fe30f630ed80e650e0e0d9d0ce90c900c470bfd0ba70b510aaa0a0309ac096d08fd08be0872084007c00769074606e2067e060105b50586054a04bf0480042903b9035302fc02d70274024401c7017b012f00a200560000) else (0x1c0838817806082c410007d03d01e40e807103601840b4050016007c023c083880c104001f40f207103080b403e011e041c4070030410007d03c81c40c202c015007c023c4060828013e099d5e1c409d01fc0ac05401f008c0357e038812808c02a013009002c0107b585e01fc0f804001d00b0037bf00a804c0240013c407e83b41d60be04d7101f20d9060828013a099ba41c404e0240082021dda0fc0780380102041e283fc1dc0de068032818c0bf04f82138a0ff07e83e41800bb05b02b810206102080df7687101c00910408106000ff07e83e41e20e406c035018a084ba055507803200e00488103f81064010207f020c001f20e706b83278a0f8078034419e0780380182aa03c01980c806001fc0e004f02080e006002d0100044009d00aa812e07001b80c806001f00c005e02d01580380090007e03e41e20d0062830415e07c02601238808103f81078806c032810405e02d0106342aa050415c0ac03700f8076037018008003b740aa81c408f0470230110070827407c03801800800238d8ba25540e205041e203801800b004001f00edd02aa071023c11c088038413c09c04c80f8060020008e362aa07101f00f104e026012007802080f8040010ba41c40708240082021c6c5d12aa07101f80f104801f008203e018008003a0190086362e887101e209002080c6aa071025011801c00c005202000c802aaa0710282030016808003e01d008c001f20f407382dc1538d038809002080c6e9169c1f009e03c007b8805c02080c005a02000e80471b174438812e078813c07c030014009aaa03000b004101f00ec06002000e80640237e42800c005d02d81000410186e835818a09ba083c01980b904f82640e204101f00c3c01980b90570267e81c80c205d02b006002a004e205a028c14409502000fa07a03a01c80e006a03481980c805f02e01600aa05102700f8070026010007c02c01400976b3ab1d04388081030e5c0e20244080027c681c404880b8059dac3880f407081f80f9c403f81e40b202900f8074033ac438817804001e40e006802c00e38817f07f030013808003f81e40d00400148072f008003f81e40ca037014f101e20c004e024410007f02000a404e01ce203c418009c03f81bc08002f0148098039c4078830016209c04881fc08001c,0x1a2d194518b8181117d4176116ee1688164915ff15a8155c1510149213fa13ae133012e412c21293125611f21131107d0ff20fc20f6b0ed10e1d0d830ccf0c280bdc0b1b0ac20a4209cf0985094608fa089608160789072306f40676063a05d80463041703d80399034d02e9027601de018700fc00710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2363 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10713 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000010000000000000000000000000000000000000000000002000200000000000126121002040100000000100080020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10714 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10714 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10714 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10714 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10714 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10714 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10714 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10714 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10714 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10714 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10714 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10714 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10714 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10714 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10714 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10714 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10714 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10714 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10714 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10714 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10714 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10714 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10714 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10714 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10714 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10714 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10714 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10714 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10714 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10714 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10714 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10714 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10714 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10714 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10714 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10714 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 59, refAt (2304+i.val)<10714 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2363) : refAt i<10714 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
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
          · by_cases he7_8 : i<512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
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
      · by_cases he13_15 : i<960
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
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
          · by_cases he25_26 : i<1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_32 : i<2048
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases he30_31 : i<1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10714, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2363) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10714, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2363
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x421860a810860e4a042180e5820b2076703d701d9c2ffc076703b30210c058c084301890210c0fcc084301d10210c01ac084300690210c1b3c084306cd0210c1b24084304210217c3fe4085f0ff30217c20f4085f07050217c1acc085f099f0217c1adc085f0b6b0217c266c085f049b0217c258c08fd042181eb8108617fe042181d98108603a2042180d081086082a042188a48108607ca04218364810860ac2042180328108600d6042180348108600de042186498108607aa0421838e810860ab6042182cc81086089a04218160810860842042f883a810ba089b0c450226c1ab4089b01a10226c1584089b0ffd0226c32cc089b087f0226c01ec089b023f0226c2b3c08a5042d8622810b60d5a042d8358810b60d6a042d835c810b60d7a042d8524810b60d96042d8307810b62292042d865d810b615f6042d8216811361b8e044d822681cd62066073582f581cd604da0d42838ec31140e3b06ad038ec1ac40e3b06b5038ec1ae40e3b06bd038ec29240e3b06ab038ec0f5c0e3b0bff038ec10540e3b1081038ec44fc0e3b090b038ec1b3c0e3b061d038ec0fec0e3b06c9038ec2ad40e3b088f038ec22440e3b07ab038ec2d0c0e3b1103038ec07b40e3b03f3038ec278c0e3b0ccf038ec30fc0e3b0775038ec0fd40e3b06bf038ec1aec0e3b06dd038ec1adc0e3b06b3038ec1abc0e3b0705038ec3fb40e3b0aff038ec3b9c0e3b05eb038ec36f40e3b0ed1038ec28240e3b103104054127e2102049f83648127e0ac2049f81eb8127e17fe049f820a8127e03a2049f80d08127e1216049f87b28127e227e049f82068127e2292049f81f28127e00d6049f80378127e1926049f81fd8127e1df6049f83668127e0d96049f82088127e0b6e049f855d8127e1b62049f847a8127e0f0a049f85f58127e1976049f80608127e0186049f80c48127e030a049f878b8127e0896049f80d78127e14c6049f80dc8127e221e049f84b68127e0e3a049f810c8127e0436049f80298127e113e049f84098127e20a2049f82a58127e0a5e07328225c19fc0897022703a340746081a01d188a48074607ca01d181eb80746193a01d188408074607ba01d180358074600d201d180378074607aa01d181fd807461df601d18544807460d7e01d1835d807460d6e01d18359807460d5e01d180e88112e0896049f86228127e1fda049f857f8127e08da049f83568127e20ea049f81f18127e0582049f83588127e1976049f82378127e20c6049f835a8127e2066049f847a8127e078a049f882d8127e1392049f810e8373a089703d70225c327408970a890225c1afc089706bb0225c1adc089706b30225c32b4089711490225c0f9408970bff0225c1b24089705610225c0f7408970c930225c3cfc08970efb0225c1b3408970ff90225c3fcc0897083d0225c120c089706ad0225c2944089707050225c3394089706b10225c388408970b1b0225c3b240897008f0225c1ad40897005f0225c029c089700cb0225c1d0c089706b90225c2b740897089d0225c1af4089701e90225c3a4c0897105d08814074607ae01d1864e80746195a01d185ff80746082a01d188a48074607ca01d18364807460ac201d181ee8074600d601d180348074600de01d186498074607aa01d1879f807461df601d18366807460d9601d180cc80746089601d182418074600f601d18236807461fe601d1841e807460d5a01d1824f807460d6201d1835a807460d7201d1835e807461d2601d184f380746220601d187b28074603d201d186a080746172e01d180e881cd6041a0735802d81cd2107b0c39041ec3b541881049f82db8127e0332049f81eb8127e193a049f85448127e0d7e049f835d8127e0d6e049f83598127e195a049f85ff8127e082a049f88a48127e07ca049f81ee8127e0d9a049f83568127e0e0a049f86728127e0d62049f83d48127e0d6a049f86a08127e0d72049f87b28127e13ce06bc8236c0f5c08db0c9d0236c2a2408db06bf0236c1aec08db06b70236c1acc08db06af0236c103408db06cf0236c187408db11490236c0fec08db06cb0236c20f408db0c450236c3fb408db0aff0236c3b9c08db05eb0236c32ec08db046f0236c282408db10330236c421c08db02790236c0a241a31044b80cc8112e07ae044b864e8112e1512044b835f8112e0d76044b835b8112e0d66044b83578112e17fe044b820a8112e2292044b81f28112e07ba044b83668112e07c6044b81608112e058a044b86228112e1fda044b857f8112e0896046d82368127e20ae049f883a8127e1eca049f82378127e1a82049f82db81ea20907049f0241c120c1bd30ed502274350603420d4180cf835060dca0d4186f4835060eee0d41839d835060d7a0d41835c835060d6a0d418358835060d5a0d4186b7835061daa0c408124c09241a8306c906a0c15941a83103506a0c40f4227d096781248259e2292096788408259e0596096788248259e195a113a8008c01bc002302490008c0fec002305b70008c1b24002305650008c1b2c0023060f0008c4524002310810008c3bec002306cf0008c1b34002301510008c49cc002312710008c034c002300d10008c49d4002301bd0008c38c400230a610008c259c0023105f0008c443c002303f70008c1af4002309950008c1ae4002306b50008c1ac400230a470008c1ab400230ff10008c00a400230c390008c06840023001106a0c47cc1121001186498004607aa001188a48004607ca00118364800461a5e001186a08004600220e7a8718c01bc1c6306cd0718c09241c6305b70718c05441c63111b0718c49cc1c6310810718c1b241c630db10718c08941c630e31093bc1ad424ef06b9093bc1af424ef10eb093bc271c11450e31810f838c604320e318037838c60d920e3182b2838c622920e3181f2838c621020e318358838c6148e0e3187f8838c61c6211a8893ac1b3c24eb06cd093ac092424eb03fb093ac49cc24eb1271093ac034c24eb006f093ac16dc24eb0151093ac446c24eb1149093ac420424e9) (ReplayFast.packedGroup 3 0x1b18840806c603a201b180d0806c6227e01b18206806c607ba01b181ea806c600d201b18035806c6084201b18356806c60d6201b1835a806c60d7201b1835e806c600ca01b18037806c607f601b181f9806c6031201b180c2806c602c601b180ac806c6036203b381d9810b60d8a042d8216810be13c6042f87f9810be12da042f826b810be08fa042f824c810be07ea10208210c20f41add01b18840806c60d9201b182b0806c6082a01b180d0806c6121601b180dd806c603620421864d810860382042182a4810862292042181f28108619260421836681086199e042188818108612da042180f481086041e042185a58108600a60421811881086046e0421811f810861256042189368108615b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6900d8c01ac0363042100d8c1ab4036306b100d8c1ad4036306b900d8c1af403630c9300d8c3bec036306cd00d8c1b2c036301b101d9c46b40767089101d9c4454076700c101d9c07b40767055b01d9c1664076709e301d9c227c076709fb01d9c25b4076701dd01d9c036c0767104506bf406c607ae01b185ff806c6082a01b18364806c60ac2) (ReplayFast.packedGroup 1 0x36303d700d8c2ffc0363041500d8c1b240363056100d8c4204036301d100d8c06840363113f00d8c4524036303e500d8c0f540363))))
def a0 : List (Nat × Nat) := [(8,0x7020e203040fa079038818403e011), (216,0x3880c103e01e40da06603080a404201f), (232,0xe203040f207003080a404201f), (292,0x6b10e205f02f007d03c81c00cc061), (528,0x174038809e0308084038018), (549,0x10007d03a01c40d806802e0140078030), (566,0xe2030415c0a804f02400f20700308084030010), (577,0xe203c015c0700170070030010), (591,0x6af0e203040fa07903080a404201f), (1054,0x5d00e20244038018), (1203,0x6af0e205f01820ad03e81e40e0061)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d80c3830120197006f0065c0f54019700690065c01ac019704210065c0f5c01970bff0065c1054019701d10065c0ecc019709e30065c1dd4019706bf0065c1aec019706b70065c1acc019706af0065c4524019703e50065c1b24019705610065c1ab4019706b10065c1ad4019706b90065c1af4019700710065c324c01970f3f0065c3bec019706cd0065c0534019710630065c1c1c019701bf0065c0b1401970fed0065c2bfc019703b90065c032c085b021b0216c43fc085b094f0216c2cf4085b09fb0216c25b4085b007f051140ee6229203b984f180ee60eea03b9835f80ee60d7603b9835b80ee620c603b981ee80ee620ae03b9835680ee60d6203b9835a80ee60d7203b9835e80ee60a3603b988c880ee607ca03b9836680ee60d9203b981dc810b612aa042d810e810b613ae042d8104810b61376042d8549810b607ee042d81e881a92029b09e300a6c1dd4029b06bf00a6c1aec029b06b700a6c1acc029b06af00a6c1084029b06ad00a6c1ac4029b06b500a6c1ae4029b06bd00a6c396c029b03d700a6c2ffc029b041500a6c4524029b03e500a6c1cec029b0b7900a6c1e5c029b070500a6c2ed4029b0ff300a6c0524029b014d0216c2924085b106507f640ece13c603b383ba80ece0d7e03b3835d80ece0d6e03b3835980ece0d5a03b3835880ece0d6a03b3835c80ece0d7a03b3872d80ece229203b381f280ece0d9203b382b080ece0e7603b3864980ece0d9a03b380ee80ece03be03b380f080ece0766042d81dc810b61286042d803d810b60f2e042d8541810b6158e042d8382810b619d6042d87f9810b6113e042d8884810b60a96079081dcc278c0773077501dcc1afc077306bb01dcc1adc077306ad01dcc1ac4077306b501dcc1ae4077306bd01dcc146c0773119101dcc4524077303e501dcc0f74077306cd01dcc1b240773105701dcc418c0773095501dcc2adc13ad03b3811380ece03be03b380ee80ece229203b381f280ece1df603b3836780ece0d9a03b3836480ece033a03b382a680ece0e7e03b385aa80ece01a603b383a28418a03a300db00e8c452403a303e500e8c0f5c03a30bff00e8c1b2403a3056100e8c0f5403a3006900e8c01ac03a3042100e8c1ab403a306b100e8c1ad403a306b900e8c1af403a3073b00e8c282c03a30f3d00e8c019403a30c9300e8c3bec03a306cf00e8c1b3403a306cb00e8c1d4c03a3110500e8c278c03a3077500e8c1afc03a306bb00e8c1adc03a3015900e8c0ecc03a3019d00e8c153403a301d101dcc08fc077301dd01dcc077c0773094901dcc2d54077300c101dcc418c077308bf01dcc06ec077300d3044e4074600ca01d181ea8074600d201d1803580746084201d1806d8074607ae01d185ff807460ea601d18356807460d6201d1835a807460d7201d1835e807460e7601d18505807461e7a01d188828074602b201d181d98074600e201d180378074603a201b081d9c278c0767077501d9c1afc076706bb01d9c1adc076706ad01d9c1ac4076706b501d9c1ae4076706bd01d9c396c076703d701d9c2ffc0767041501d9c4524076706c901d9c15840767073b01d9c324c07670f3f01d9c2a4407670bad01d9c0ecc0773106301dcc01fc07730a8b01dcc07bc0773023301dcc08d4077300c701dcc017c14f901b180ce806c2076709e301d9c1dd4076706bf01d9c1aec076706b701d9c1ab4076706b101d9c1ad4076706b901d9c1af40767051b01d9c464407670e5b01d9c45240767073b01d9c275c07670a9101d9c384420c501b188a4806c607ca01b18364806c60ac201b184a5806c600f601b080e8c0f5403a3006900e8c01ac03a3042100e8c1ab403a306b100e8c1ad403a306b900e8c1af403a3073b00e8c282c03a303d700e8c2ffc03a300db00e8c3cf403a3110500e8c056403a3075300e8c278c03a3077500e8c1afc03a306bb00e8c1adc03a30e5b00e8c105403a3114900e8c0f9403a3007100e8c019403a3006f00e8c324c03a306c900e8c08bc03a300b500e8c43fc03a30ceb00e8c2a2c03a309fb00e8c06c403a301cd071e406c6229201b181f2806c607ae01b185ff806c6082a01b18826806c613c601b183ba806c60d7e01b1835d806c60d6e01b18359806c60d5e01b18210806c60d5a01b18358806c60d6a01b18831806c60e0e01b180dd806c6058a01b1833f806c6149201b187f6806c6029a106480acc2c2c02b303b906d74036e07ae00db85ff8036e082a00db88a48036e07ca00db88408036e0d9200db82b08036e07aa00db80348036e00d600db82108036e0d5a00db83588036e0d6a00db835c8036e0d7a00db80328036e192600db877d8036e0d9a00db80e88036e034200db889f8036e093e00db80d88036e02b200db88d68036e112200db888a8036e0f4e00db80f68036e0ab600db82dc8036e13c600db85438036e13f600db888b8036e12da00db80ee8036e01b603b3802980ece208a069480acc420402b306c900acc158402b303d700acc2ffc02b3041500acc068402b3090b00acc3d9402b3113f00acc452402b303e500acc1b2c02b3018900acc05640767067f01d9c08fc076701dd01d9c077c076701e101d9c2b5c076703b30216c278c085b0a8f088140ece210203b388a480ece07ca03b3820a80ece0d9203b386bc80ece0d9603b3856b80ece0d5a03b3835880ece0d6a03b3835c80ece0d7a03b3836680ece0eea03b384b680ece0d7e03b3870b80ece0d7603b3888180ece0d6e03b384fd80ece228203b386da8418a036301d100d8c0f5c03630bff00d8c10540363114900d8c0f940363108100d8c0f540363006900d8c01ac0363042100d8c1ab4036306b100d8c1ad40363007100d8c01940363006f00d8c324c036306c900d8c06c407670d7901d9c1e9c0767022f01d9c07740767018901d9c058c07670a8b01d9c2d840767110301d9c278c0767077501d9c1afc076706bb01d9c1adc076706b301d9c418c0767070701d9c1abc076701c101d9c0b1407670a4901d9c41941fd9) (ReplayFast.packedGroup 3 0x1b181ee806c607aa01b18034806c600d601b18210806c60d5a01b18358806c60d6a01b1835c806c60d7a01b18365806c6048601b1810d806c6044a01b18827806c60d4e01b183d9806c60d0201b18350806c61eca01b1851f806c61ff601b18875806c6018201b1835f806c621ba01b1835d806c603b201b1835b806c620ae089e80a6c1b34029b020700a6c1b24029b056100a6c3bec029b06cb00a6c2424029b0adb00a6c090c029b00c103404032e03a200cb81eb8032e17fe00cb820a8032e229200cb81f28032e07aa00cb80348032e00d600cb82108032e00e200cb80378032e1df600cb81d98032e0196014d82de80536033a014d82a6805360372014d80d880536126a014d833f805360436))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b900dcc1af4037306c900dcc1a9c037307b300dcc1a8403730f8f00dcc3fec037310eb00dcc1afc0373082500dcc1aec037301bf00dcc1adc20c501b18649806c600ca01b188a4806c607ca01b181eb806c617fe01b1820a806c603a201b1806d806c6019601b1878a806c6029a01b18366806c6040e01b1836c806c61fb201b18364806c60ac2) (ReplayFast.packedGroup 0 0x37306cd00dcc081c0373114900dcc1ab4037306b100dcc1ad40373))))
def a1 : List (Nat × Nat) := [(101,0x3b5071018207103080a404201f), (109,0x71018207903080a404201f), (166,0x38808003f81f40e206502f00f8060029), (172,0x1cfc2020fe06081f80f8078), (216,0x1c40be83040e206102c00a404201f), (220,0xba21c40bf05f01fc0c104001fc0fa07103201840bc03e), (232,0xe203040f807103080a404201f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c700d8c183403630c2b00d8c1f5c03630655046e406be1da601af82f5806be0d9601af8309806be0d9e01af8310806be0eea01af84f1806be1f1601af836c806be18ae01af83c5806be0d9a01af8364806be05b201af831f806be05b601af87a9806be0df201af840a806be0c6a01af8615806be1c1201af842b806be1e3e01af8528806be05c201af885e8363a032f05eb00cbc1b2c032f061300cbc1b3c032f062100cbc3e2c032f0c5700cbc1b24032f063100cbc18cc032f102700cbc0eac032f01a300cbc4244032f081900cbc0b6c032f0267040a4036e00e200db81ea8036e00d200db80358036e084200db83568036e0d6200db80658036e0e0200db835d8036e0d7e00db85398036e0eea00db84f18036e0f5a00db890a8036e07ba00db80328036e00de00db81eb8036e192600db877d8036e0d9a00db83658036e0d9200db81038036e01b6019788c98065e0f66019783408065e0f8e0197836c8065e0816019780f78065e23fe0197854e8065e084a019782f58065e029a019784cb8065e032e01af81fa806be13aa01af82df806be034601af81f9806be06ae01af879081152034706cf00d1c1884034705eb00d1c335c034706cb00d1c1b240347079900d1c350c034702d506534065e1f1a019787c28065e0ce20d56806dc01c401b703d5006dc01a401b7006b006dc108401b706ad006dc1ac401b700cb006dc1c0401b706bb006dc1afc01b70775006dc278c01b706c9006dc158401b703dd006dc01bc01b703d7006dc324c01b70f3f006dc1b3401b706cb006dc08d401b70241006dc090c01b70db7006dc40d401b706d9006dc47fc01b70a9d006dc109401b705eb006dc053401b70997006dc036c032f007f00cbc288c032f0a8d00cbc2754032f03cd00cbc0fd4032f0af707c6405360bd6014d854e805360d9e014d8365805361da2014d84f8805361f1a014d87c28053606c2014d850f8465a01b70a7b05014032e0d9200cb82b08032e07aa00cb80348032e00d600cb82108032e0d5a00cb83588032e0d6a00cb835c8032e0d7a00cb839d8032e141600cb80328032e00de00cb81eb8032e192600cb877d8032e0d9a00cb85ff8032e193a00cb820a8032e01b600cb8065805361b4a014d874980536153a014d83a9805361e2a014d821480536160e014d821980536040e014d82f5805361f2a014d8931805361852014d8232805360f96014d81e68053602e6014d81e080536029a0197811a8065e0486019785468065e104a019785408065e0366077680a6c05cc029b06cd00a6c081c029b03d700a6c2ffc029b041500a6c4524029b03e500a6c1b24029b056100a6c0f74029b0efb00a6c1b2c029b06a700a6c1a04029b00c100a6c07bc029b014d00cbc1534032f0a8100cbc086c1129014d81eb80536193a014d8544805360d7e014d835d805360d6e014d88a48053607ca014d8356805360d62014d835a805360d72014d835e805360e76014d81fd805361df6014d836680536152a014d83bb8053620b2014d8831805362152014d810e8295a019700db0065c0f5c01970bff0065c1054019711490065c0f94019703dd0065c0f54019700690065c01ac019704210065c1ab4019700650065c01bc01970c930065c1b34019706cb0065c1b24019701d10065c032c029b06d900a6c3c54029b0fd900a6c2a74029b020700a6c0534032f019700d1c0fcc0347018500d1c068c035f06a700d7c1a04035f01b900d7c3fec035f0ffd00d7c0304035f021b00d7c1afc035f02c100d7c1aec035f06b700d7c1acc035f06af00d7c2954035f0fed00d7c2bfc035f03c103e54068e07ae01a385ff8068e082a01a388a48068e07ca01a383568068e0d6201a3835a8068e1df601a383668068e0d9201a381178068e048601a385998068e104a01a384dd8068e115e01a380df8068e0ab601a384aa8068e14fe01a3835f8068e0d7601a3835b8068e0d6601a388318068e0d5e01a385a98068e1fda01a3882d82bfa032f0c9300cbc0194032f114900cbc0f94032f03d700cbc2ffc032f041500cbc0744032f00db00cbc032c032f0f1500cbc0534032f06d900cbc3f64032f03d500cbc01a4032f006b00cbc1084032f06ad00cbc1ac4032f06b500cbc1ae4032f06bd00cbc1b2c032f06c900cbc06c4032f01b900cbc065c0347054700d1c0304034700bf00d1c01fc0347007b00d1c01f4034701a300d7c06bc039301bf00e4c29fc0393106300e4c1afc039306bb035b4068e047e01a383668068e040e01a381eb8068e17fe01a3820a8068e229201a381f28068e1df601a385148068e136601a384588068e1eca01a380c38068e0d0601a385278068e0cfe01a380e58068e039201a388758068e034601d783918075e1052092880cbc324c032f006500cbc0f54032f006900cbc01ac032f042100cbc0f5c032f0bff00cbc1054032f01d100cbc036c032f00cb00cbc3c54032f06d900cbc3f64032f114900cbc0f94032f014d00cbc06c4032f01b900cbc08fc032f023d00cbc08d4032f022f00cbc1b34032f0db700cbc081c032f0a9d00cbc1b24032f056100cbc1ab4032f06b100cbc1ad4032f06b900cbc1af4032f006f00cbc3cfc032f0efb00cbc076c032f018700cbc065c03af0a2900ebc21f403af0f6500ebc293c03af10eb00ebc07c403af004500634065e047e019781198065e2292019781f28065e1926019780d78065e037e0197810a8065e058a019780cb8075e10fe01d780e68075e1ff601d788318075e0d7e01d7835d81ada032f054b00cbc1514032f03e500cbc0f74032f019700ebc075c07670a7f01d9c1afc076706bb01d9c1adc0767105701d9c302c076708c7082340b16046602c5811780b16229202c581f280b160d9202c582b080b16192602c5879f80b161df602c584aa80b16113e02c5849e80b16112a02c5838680b1614fe02c580eb80b160a4a02c5835f80b16162202c5835d80b160e6602c5835b80b161816106280edc209403b708af00edc437403b7055b00edc076c113d) (ReplayFast.packedGroup 3 0x19780cb806be0bd601af8365806be0c2601af8367806be0c4201af87c5806be0db201af82db806be18ae01af8208806be14e601af83d6806be242a01af84ce806be0d6601af8364806be0ac201af81ee806be00ca01af8649806be1df601af83c5806be0d9a01af81f9806be1da601af822a806be11ea01af80d2806be03ee01af80fe806be045201af8885806be131a01af80d7806c6036201b381e6806ce051a01b38144806ce16e601b387a9806ce1e4201b38615806ce132e01b3878f806ce1d320d1880d8c1b2c0363061300d8c1b240363056100d8c0f740363078b00d8c2054036302df00d8c0f04036303db00d8c175c036308a100d8c204c036307e300d8c0f6403630ce500d8c0f940363))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77500d7c278c035f07ad00d7c4854035f0efb00d7c1b3c035f045500d7c465c035f016300d7c3c84035f05c700d7c3e74132d019781fd8065e07ae019780388065e07aa019780348065e00d6019782108065e0d5a019783588065e0196019783808065e0d760197835f8065e0eea019784f18065e01b6019783638065e00de019782188065e084a) (ReplayFast.packedGroup 1 0xd7c1b2c035f061300d7c17ac035f079900d7c0a34035f07ef00d7c16dc035f06bf00d7c29cc035f))))
def a2 : List (Nat × Nat) := [(101,0x3880c103080a404201f), (109,0xe203c40fe07d03080a404201f), (166,0x7101f20cd054028013a099), (203,0x1c4078836412007d03080a404201f), (209,0x7101b60d805c028013a099), (215,0x6890e203601900c0054028013a09904801f40f20660308178080010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99d00cbc1acc032f06af00cbc01ac032f006900cbc2be4032f061300cbc0f54032f042100cbc1ab4032f06b100cbc1c04032f06bb00cbc1afc032f0a8900cbc036c032f0e7f00cbc3fb4032f120100cbc29cc032f077500cbc278c032f07ad00cbc4854032f120500cbc1b3c032f06c500cbc188c032f06c900cbc39f4032f01e900cbc1584032f006500cbc0f5c032f078b00cbc0d14032f026100cbc1fdc032f07f900cbc178c032f019700d8c37dc0363120700d8c06c4036707ef00d9c2054036703f300d9c0a24036708b300d9c34640367040900d9c17340c1901b18649806c60d9601b182f7806c60bda01b1868e806c61a3201b1824e806c6149601b188b5806c6069601b1811a806c61c12098080cbc01c4032f00cb00cbc2674032f06b300cbc1abc032f03d500cbc3fb4032f006b00cbc01a4032f0af900cbc0984032f042100cbc1ab4032f06b100cbc1c04032f06bb00cbc1afc032f0a8900cbc0d14032f06cb00cbc184c032f00db00cbc39fc032f120100cbc29cc032f077500cbc278c032f07ad00cbc4854032f120500cbc1b24032f0e7d00cbc07a4032f056100cbc01bc032f03d700cbc324c032f0f3f00cbc0904032f01fd00cbc3864032f00c700cbc1014032f120300cbc0f34032f108b00cbc2054032f0c8b00cbc17b41a7d00db80388036e07aa00db80348036e00d600db82108036e0d5a00db83588036e019600db83808036e0d7600db835f8036e14e600db83ba8036e13c600db83d68036e242a00db84ce8036e0d6600db83578036e07ba00db80328036e07ae00db86498036e0f1600db83678036e0d9600db83648036e01b6019783638065e18ae019787c58065e0db2019780cb806c6036601b1857c806c60c2601b180d8807261a6a01c981668072614a201c980e4807460c1201d182f680746165e01d1848680746132e01d1868c8074602e601d1852580746051201d181f980746039601d184cd80746068a01d18699807461a6e01d182ed80746094601d1816f80746027e01d182058074621ba01d18100833120397017300e5c23d40397014700e5c080421b901c98166807260d7e01c983ba8072613c601c9836c80726082201c98364807260ac201c9836780726037201c980e48072e078201cb81278072e04c201cb868c8072e094201cb84868072e11ea01cb80d28072e07b201cb80fb82282039302cd00e4c1b2c0393061300e4c16dc039306bf00e4c29cc0393077500e4c278c039307ad00e4c485403930efb00e4c1b3c039307ef00e4c2054039303f300e4c0f340393028900e4c2dcc03930d2500e4c3714039307f700e4c265c0393034500e4c3c84094101b98367806e60c3e01b98365806e60c2601b983c5806e604ae01b982fc806e61d7a01b98551806e60fde01b9861582372036306cb00d8c184c0363076f00d8c1ab4036306b100d8c1c04036306bb00d8c1afc0363077500d8c278c03630f8b00d8c1b6403630a7300d8c1eb40363121500d8c2674036306b300d8c0f740363070500d8c3394036301b100dcc34c4037302c900dcc362c037304a300dcc3fa40373025700dcc17b40373099700dcc1fbc0373017300dcc373c0373013f00dcc0fcc037302250453406ce0d5a01b38358806ce0e0201b3835d806ce0d7e01b383ba806ce13c601b387c5806ce0db201b38539806ce0f5a01b3890a806ce133a01b38359806ce07ba01b3876a806ce0eda01b380dc806ce0be201b386c5806ce036601c9823d8072619ca01b080d9c06e40367060900d9c1b3c0367062100d9c1ab4036706b100d9c1c04036706bb00d9c1afc0367077500d9c278c03670f8b00d9c1b64036705b700d9c29cc036707ad00d9c485403670efb00d9c0b340367027500d9c297403670b2f00d9c3cbc036707d700d9c265c036701b300e4c0e2c0393099b00e4c3d440393016300e4c0ffc1e4101b98367806e60c4201b98356806e60d6201b98380806e60d7601b9835f806e60eea01b984f1806e61f1601b9836c806e60b6e01b98539806e60f5a01b9890a806e61df601b98366806e611f601b980d9806e6133601b9847a806e6045201b980dc80726059a01c9813a807261b9601c984228072607ee01c98170807260e8e01c9820183982037306ad00dcc1ac40373070100dcc1aec037306bf00dcc1dd4037309e300dcc3e2c037306d900dcc23d40373022900dcc08040373016300dcc3b540373076d00dcc16dc03730a7300dcc1eb40373121500dcc30740373099d00dcc1acc037306c900dcc1584037303dd00dcc3cfc03730efb00dcc1b3c0373047b00dcc33940373091f00dcc06c40373071500dcc265c03730d3100dcc362c03730f9b00dcc122c037303bf00dcc0fc40373014100dcc4864114d01b3876a806ce0eda01b38356806ce0d6201b38380806ce0d7601b3835f806ce0eea01b384f1806ce1f1601b3836c806ce133a01b38359806ce07ba01b381a2806ce1a7601b380d7806ce08f601b38672806ce036201b38164806ce1b1601b3813881fda036305b700d8c1ab4036306b100d8c1c04036306bb00d8c1afc03630c1d00d8c1dd40363099d00d8c1b240363056100d8c0f74036306cd00d8c2bc403630a5100d8c023c036300b900d8c2b4c03630e2300d8c1ea4193501af8166806be04ea07f680cbc01c4032f03d500cbc01a4032f006b00cbc1084032f06ad00cbc1ac4032f00cb00cbc1c04032f06bb00cbc1afc032f077500cbc278c032f00db00cbc1b1c032f0f8b00cbc1b64032f05b700cbc315c032f0a7300cbc1eb4032f121500cbc0f74032f006500cbc01bc032f03d700cbc324c032f0efb00cbc1b3c032f06cb00cbc1b24032f0a4900cbc10c4032f042500cbc1aac032f062100cbc184c032f05eb00cbc065c035f07ef00d7c1e64035f03cd00d7c0b5c035f028900d7c2dcc035f01af00d8c3b440363025d00d8c265c03630d1900d8c05cc03630a7b00d8c343c036309ef00d8c2824036305e500d8c1d1c0363044900d8c363c0363021d00d8c410415e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8a700d8c051c132d019780388065e07aa019780348065e00d6019782108065e0d5a019783588065e0196019783808065e0d760197835f8065e15120197806d8065e1cfe019782098065e0d92019783ba8065e13c60197873e8065e03d2019785398065e0f5a0197890a8065e133a019783598065e0d5e019782b08065e00ca019780378065e07ae019783668065e1fda0197857c8065e240a019789008065e032e01b18250806c602c601b180d2806c6102201b18904806c603fa01b1870c806c61c2e01b18704806c6240601b184ea806c6211601b18781806c60b7601b18698806c61fd201b182a4806c6094601b184cb806c6233601b18085806c60386093880cbc1b2c032f007100cbc032c032f) (ReplayFast.packedGroup 2 0x1b18100806c602c601b1835f806c614e601b183ba806c613c601b183d6806c6242a01b1879f806c61df601b182dd806c60362071480e4c324c039306cf00e4c1b240393004500e4c38240393105100e4c0f6c03930a5100e4c0f1c0d3901b38366806ce0a9201b382a6806ce1742108c80d8c0f2c0363057f00d8c304c0363))))
def a3 : List (Nat × Nat) := [(109,0x7101e207d03080a404201f), (203,0x71013807003080a404201f), (215,0x3c41a00ad0500274122088), (216,0xd121c40bc83f414009d04881e40c205e02a8124070024), (217,0x1d58e061c40bf030013008003f81d80bc0400148094030010), (220,0x3880fc07c02c015a0a004c8250122085), (228,0xc6c5d10e204d823c0ee05802a00f206102b80e003e01a), (229,0x8003e81e40c2058026812405201f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34500e4c34740ff101b38364806ce14e601b383ba806ce13c601b383d6806ce242a01b38903806ce1bee01b38366806ce198e01b3870b806ce1e0a01b384ea806ce03320b1c80d8c01bc0363006b00d8c01940363007100d8c0f540363006900d8c1084036300cb00d8c1ab4036306b100d8c1c04036306bb00d8c1afc03630a7300d8c1dd4036309e300d8c1eb40363121500d8c2a24036300db00d8c39f403630e7f00d8c1b140363019700d8c1b240363019f00d8c481c0363099d00d8c022c036301a500d8c37dc036303d700d8c324c03630efb00d8c1b3c036306cd00d8c08bc0363023100d8c08dc03630d7900d8c29fc0363111100d8c025c036303c500d8c35fc0363079f00d8c269c03630f9d04cb402e614e600b983ba802e60d9a00b98364802e600f600b985d0802e617b200b9805c806c604660ecc80d2c1b3c034b062300d2c1b24034b01e900d2c1ab4034b06b100d2c1c04034b06bb00d2c1afc034b0c1d00d2c29cc034b077500d2c2674034b06b300d2c1584034b03d700d2c324c034b0f3f00d2c3bec034b06cd00d2c3c0c034b070500d2c01ec034b0ba100d2c2f64034b038d00d2c08bc034b023300d2c08d4034b023700d2c031c034b03cd00d2c016c034b005f00d2c37ec034b08ab00d2c33f4034b0c9b00d2c0f94034b03df00d2c0664034b07d300d2c3984034b08a100d2c180c034b060900d2c09d4034b03c100d2c20540849008b83648022e240e008b80f48022e14e6008b83ba8022e0d9a008b82ad8022e0a92008b855a8022e1e06008b80cc8022e011601a585d08069614fe01a581198307a033f007100cfc0f54033f006900cfc01ac033f042100cfc1ab4033f06b100cfc032c033f070100cfc1aec033f06bf00cfc2a24033f00db00cfc39fc033f06c900cfc1dd4033f09e300cfc39f4033f01e900cfc29cc033f07ad00cfc4854033f099d00cfc0194033f0c9300cfc1b34033f024100cfc07dc033f0cc700cfc0694033f03e500cfc067c03630ba100d8c3c1403630f0300d8c152422f9019f80d28067e07ca019f83668067e0d9e019f80328067e0d92019f80388067e07aa019f80348067e00d6019f82108067e0d5a019f83588067e0196019f83808067e0d76019f835f8067e1512019f83ba8067e13c6019f806d8067e1cfa019f873f8067e1926019f81208067e198e019f806a8067e01a6019f80fc8067e03ee019f80fa8067e0226019f81f48067e14e6019f83d68067e242a019f85388067e14de019f84ce8067e00de019f879f8067e1df6019f83658067e033e01b1858f806c60a9a01b185ea806c6036601b1805f806c600f601b1803e806c60a4a01b18828806c61e0601b18399806c6113201b1829b81c5a034b06cd00d2c1b3c034b006500d2c1b24034b007100d2c0f54034b006900d2c01ac034b042100d2c1ab4034b06b100d2c032c034b070100d2c1aec034b06bf00d2c2a24034b077500d2c278c034b00db00d2c39f4034b0e7f00d2c324c034b024100d2c331c034b00d500d2c29cc034b07ad00d2c4854034b0e1900d2c1014034b0e1700d2c07f4034b020100d2c07d4034b011300d2c065c034b01e900d2c1b14034b099d00d2c1584034b03dd00d2c01bc034b03d700d2c3cfc034b0efb00d2c1b2c034b01c900d2c0744034b09d500d2c031c034b05bb00d2c057c034b03cd00d2c06940363054d00d8c1c54036303cb00d8c15fc0363058100d8c229c036303ed00d8c067c0363054d00d8c2674036306b300d8c1abc03630e1d00d8c0f040363093900d8c217403630aff00d8c06bc03630c1300d8c11ec036301c304cb40696080a01a5835f8069614e601a583ba806960d9a01a5836580696174201a588cd80696211601a584cc806961a6201a5878880696084a01a5812e806960c26085a8089c065c022700710089c0f54022700690089c01ac022704210089c1ab4022706b10089c032c022707010089c1aec022706bf0089c2a24022700db0089c39fc022706c90089c1dd4022709e30089c39f4022701e90089c103402270a730089c1eb4022712150089c2674022705610089c0f74022700650089c01bc022703d70089c324c022703fb0089c1b3c022706cd0089c1b2c0227099b0089c058c022701a50089c2044022701f50089c0904022701f70089c386402270cc70089c1014022700d50089c06c4022704250089c184c022705eb0089c044c03af03ef00ebc42ec03af03c100ebc06cc03af03e500ebc074403af08a100ebc1a6403af054900ebc2e841e0501d18649807460d9e01d18365807460d9201d181ed80746017e01d18528807460d3a01d181e384142036706c900d9c15840367081300d9c225c0367007f00d9c15341e09011383668044e00e2011381ea8044e00d2011380358044e0842011383568044e0d62011380658044e0e020113835d8044e0d7e011385448044e01b60113873f8044e00ca011383648044e0eea011384f18044e1cfa011386498044e02c6011385398044e0f5a0113890a8044e03d2011380d28044e1022011381208044e198e011381068044e0d9e0113806a8044e1c32011382028044e1c2e011380fe8044e03ee011380fa8044e133a011382b08044e07ba0113879f8044e1df6011383658044e13aa011380228044e1c12011384998044e0392011385468044e00f601138089806ce07ca01b38782806ce117201b384a8806ce161e0bd480d8c1b34036306cf00d8c0194036306c900d8c01c4036303d500d8c01a40363006b00d8c1084036306ad00d8c1ac4036300cb00d8c1c04036306bb00d8c1afc03630a8900d8c1dd4036309e300d8c036c03630e7d00d8c39fc03630c9300d8c058c03630a7300d8c1eb40363121500d8c07a4036301a500d8c20440363024100d8c331c036300d500d8c38640363040500d8c385c036301fd00d8c07d40363019700d8c1b140363099d00d8c1584036303dd00d8c01bc036303d700d8c3b54036301b300d8c06c403a309d500e8c382403a301c900e8c0b2414a1) (ReplayFast.packedGroup 3 0x5b86498016e1e7e005b877d8016e0d9a005b85448016e01b6005b873e8016e1cfe005b83628016e03d2005b80cb8016e0226005b80cf8016e1bee005b89038016e0116005b80d28016e0172005b88458016e0366005b81178016e046a005b811b8016e0362005b81f28016e00fe005b853f8016e012e005b85b28016e1afe005b802d8022613aa008980638022601120b1c803fc2a2400ff099d003fc1acc00ff06af003fc1b2400ff0561003fc0f5c00ff0c93003fc3cfc00ff0efb003fc1b3400ff06cb003fc066400ff007f004ac288c012b0a8d004ac2284012b09d5004ac0f34012b005b004ac010c012b03c1004ac3c34012b0695004ac2174012b009500e4c349c03930aff00e4c1d5c0393))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1215003fc1b2400ff0561003fc068400ff113f003fc441c00ff06cd003fc07a400ff0a3f003fc46b400ff0189039b4016e00e2005b81ea8016e00d2005b80358016e0842005b83568016e0d62005b80658016e0e02005b835d8016e0d7e005b85398016e0eea005b84f18016e0f5a005b890a8016e133a005b83648016e0ac2005b80328016e00de) (ReplayFast.packedGroup 0 0xff09e3003fc1eb400ff))))
def a4 : List (Nat × Nat) := [(45,0x38807003080a404201f), (63,0x3ab1c0c38817803f81e40e407103201840bc03e0148088042012), (217,0x1ac438817e0bc01fc0f2070030817807c029)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b83588016e00e2005b80378016e07ae005b86498016e0d92005b80658016e0e02005b835d8016e0d7e005b83ba8016e14de005b85398016e00b6007f8883801fe0112007f8206801fe0342007f803f8022e0406008b80fb8022e012a008b84cb8022e01b6008b882a8022e01160113803d8044e16aa0113805c8044e0a961042806dc3a8c01b70c37006dc3b541a4d00b9803d802e6163e074a8045c1b3c0117099d0045c1acc011707050045c187c0117078b0045c1b2c0117108b0045c42340117008b005cc3e5c017302b9005cc184c01730431005cc3b3c0173027b005cc3a440173062f005cc241c017308dd0551402560d5a00958358802560e020095835d802560d7e00958539802560eea009584f1802560f5a0095890a80256029200958826802560e920095833f802560e96009580de8025603820095804581b120113005b0044c441c011300710044c0f54011300690044c01ac011304210044c1ab4011306b10044c032c011307010044c1aec011306bf0044c29cc011307750044c278c011307ad0044c485401130c1d0044c0f74011300650044c01bc011303d70044c1e2c011306cf0044c1b2c011306c90044c1f1c011306d90044c2a74011304310044c1094011305eb0044c0534011309970044c052401130089004ac0254017300b9006dc1b1401b70fe1006dc332401b7045b006dc0f6401b71053006dc08bc01b7023f006dc036c022709550089c21f40227008b0089c06dc14fd00db87088036e15320c9a805cc052401731107005cc278c017307ad005cc485401730efb005cc1b34017306c9005cc2ecc01730b69005cc05cc017301dd005cc089c0173055b005cc255414cd00958356802560d6200958380802560d760095835f802560eea009584f1802560db2009580448025607ba0095854e8025608620095821280256029a009584cb802560d9e009583108025614de00958751802560d96009583e38025614e6009583d680256242a009584ce802560d66009583c5802561ff6009583a5802561fc200958845802560d8a009580b980256174600958382802561d220095813c802561546009583388463a011306ad0044c1ac4011307010044c1aec011303dd0044c2a74011304310044c10940113014d0044c265c011301490044c1afc01130a6f0044c3a8c011311070044c29cc011307750044c278c011307ad0044c4854011306c90044c158401130efb0044c067401130ad50044c2e4c0113007b0044c022c011306c50044c16f41d39007f802d801fe220e007f8038801fe07aa007f8034801fe00d6007f8210801fe0d5a007f8358801fe0196007f8380801fe0d76007f835f801fe14e6007f83ba801fe13c6007f83d6801fe242a007f860e801fe133a007f8359801fe0d92007f82b0801fe00de007f81eb801fe0d96007f80d0801fe227e007f803f802260b1e008989038022615ae008982a680226119e008982dc802262202008983638022603ba0089805a802260436008980f68022611220089882680226206a008980c480226132e008983628022619660089833f80226080a008980dd802260e0a00898045802261e66008986f58266200ff0071003fc0f5400ff0069003fc01ac00ff0421003fc1ab400ff06b1003fc032c00ff0701003fc1aec00ff06bf003fc29cc00ff0775003fc278c00ff07ad003fc485400ff06c9003fc158400ff005b003fc068400ff113f003fc441c00ff006f003fc0f5c00ff0c93003fc1b3400ff06cb003fc01fc011300c10044c07ac011301ed0044c29fc011309d50044c0844011300530044c0224012b0095005cc062401730cb3005cc444c0173087f005cc1524017306c5005cc078401730a83004540256034200958883802560d5a00958358802560e020095835d802560d7e009583ba8025613c600958364802560ac2009583668025617d600958448802560d8a009582ad80256222e009585498025603ba0095805a8025601160095882281dc2011306cd0044c014c011302110044c016c011311070044c01c4011303d50044c01a40113006b0044c1084011306ad0044c1ac4011300cb0044c1c04011306bb0044c1afc01130a730044c1dd4011309e30044c1eb4011312150044c019401130c930044c3bec011305a90044c16cc011305b10044c35fc011301e30044c24c401130187033f401fe00e2007f81ea801fe00d2007f8035801fe0842007f8356801fe0d62007f8065801fe0e02007f835d801fe0d7e007f83ba801fe13c6007f8649801fe00ca007f8537801fe14e2007f8539801fe183a007f802d801fe00fe00898363802260f5a0089890a802260d92008982b08022603420089889f80226081a0089888380226133a00898359802260d5e008980378022607ae0089879f802261df600898367802260d9a008988d680226234e008988d48022607e6008980c480226030a008980b18022618b200898362802260ab60089820480226133600898029802260112009583a58025621160095804580256012a00b9888c802e6193600b98880802e607fe00b9856e802e6216600b981e6802e6132e00b988c0802e61fda00b9857c802e604c20d12804ac1afc012b0775004ac29cc012b0741004ac2664012b06cf004ac278c012b07ad004ac4854012b06c9004ac1584012b11a7004ac1b14012b03a1004ac188c012b11a9004ac1024012b040d004ac0684012b113f004ac46b4012b0c59004ac0614012b0189004ac441c012b0c1d004ac1b34012b00d3004ac16cc012b0c9b004ac4404012b03ff004ac35e4012b0ce7004ac24bc012b067f004ac0fac012b0403004ac2074012b01c1004ac265c012b035f004ac4604012b0335004ac3d7c012b09c507f64022e2116008b83678022e0c46008b84ce8022e0d66008b83828022e211a008b87cb8022e1db604308044c1b34011300530044c0684011311070044c1b24011305610044c324c01130efb0044c21fc01130cb30044c078c011311010044c084401130d7f0044c16d41259) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6b3004ac1c0c012b06cb004ac1b3c012b03fb004ac1a1c012b0089004ac3534012b05eb004ac2c4c012b0d19004ac27bc012b027d004ac265c012b03c5004ac1794012b0297004ac0fdc012b0ed5004ac1884012b007f004ac1c14012b06bf004ac29cc012b0775004ac278c012b07ad004ac4854012b0efb004ac1e2c012b01c5004ac0254013b0ca7004ec0b94013b0f53004ec103c013b0635004ec2094013b07ef004ec0874013b02b5004ec224c013b089b004ec02742241009580e2802561df6009583668025618ae009586458025608b6009588458025614060095804780256043a089a8045c1b3c011709ef0045c0f1401170a730045c1dd4011709e30045c1eb4011712150045c3bec011706cd0045c10240117063b0045c3d4c01170ca70045c0d6401170c570045c322c011706c50045c116c0117108b0045c07140117091f0045c2f0c0117008f0045c087401170bd90045c15441135008982f5802260d9e00898310802260f1600898365802260d9200898598802260bee0089812d8022610ba008983f780226051a0089816b8022618560089841c802261682008987a9802261032008981bc8022605360089846e8022606b20856803fc1b3c00ff06cb003fc3b7400ff05f5003fc187c00ff0431003fc109400ff05eb003fc282400ff0b13003fc346400ff025b003fc09e400ff085d003fc20fc00ff0845003fc211c00ff028d090f4016e07aa005b80348016e00d6005b82108016e0d5a) (ReplayFast.packedGroup 0 0x12b03d9004ac1ab4012b06b1004ac1c04012b06bb004ac2674012b))))
def a5 : List (Nat × Nat) := [(45,0x1c403080a404201f), (63,0x1c406002b41520a00200070030010), (68,0xe203801700a90500274132085), (69,0x35887101ea0dd06b030014009d04a024011606102f013408003e0168070030010), (74,0x17443880d6060029414009d04c81f40c20400140070030010), (92,0xeac70309401e40e206f01b80c005e029), (109,0x2aa871018004000e0060024010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1847d8028602c600a180a080286166a00a183ad80286079600a183628028607ee00a182db80286114e00a18112802860e2200a1805081d1a013f0071004fc2674013f06b3004fc0f54013f0069004fc01ac013f0421004fc0f5c013f006f004fc016c013f0703004fc01fc013f0705004fc1b34013f008b004fc1abc013f0aff004fc43a4013f0481004fc023c013f06ad004fc1ac4013f0701004fc1aec013f06bf004fc1dd4013f09e3004fc2a74013f06d9004fc29cc013f07ad004fc4854013f0065004fc324c013f009f0052c0294019b03e50066c425c019b0e670066c02b4019b09990066c00bc019b013f0066c033401bb0173006ec373c01bb0225006ec088401bb10dd006ec3c6401bb015f062c40336027e00cd83ba8033613c600cd836c8033614e600cd83d680336242a00cd8364803360d8a00cd873f803361fbe00cd86ac8033603aa00cd811d80336048200cd809b803361bee00cd808e8033618b200cd8652803360b7212688056c3a7c015b033f0056c0944015b0259075b4029600e200a584ce802960d6600a581ea8029600d200a5803580296084200a581eb8029600de00a5802d802960e0600a5803f802960e0a00a58366802960d5e00a5857f8029621d200a5824080296011e00a58364802960d5a00a58358802960e0200a5835d802960d7e00a583ba8029613c600a5854e802960db200a582b28029614de00a5806d80296183a00a5803280296192600a5879f802961df600a583cf80296014a00ad8118802b603be00ad805b802b6019a00ad806e802b603f200ad810e802b61b9e00ad8065802b6021600ad802e802b600be00ad834a802b614da00ad8089802b6015a010f82d78043e018e010f864d8043e03d2010f82dc8043e0386010f8087804561cfe011580cd824da02270a730089c1dd4022709e30089c1eb4022712150089c1b2402270e190089c39fc022701490089c070410f9010b83668042e011e010b83648042e0eea010b84f18042e0db2010b82b28042e14e6010b83d68042e242a010b86498042e0d96010b85e98042e10ee010b80608042e017e010b881c8042e110a010b80298042e16fa010b862c8042e1cfe010b84088042e0336074a8065c1b340197008f0065c324c019706cb0065c1b24019707910065c2f4c0197075f0065c02fc0197075d0065c01441109009f80388027e133a009f83598027e07aa009f80348027e00d6009f82108027e07ae009f80378027e00b6009f83818027e00fe009f83828027e0d9a009f80458027e0d5e009f857f8027e21d2009f82408027e011e009f83568027e0d62009f83808027e0d76009f835f8027e0eea009f84f18027e153a009f836c8027e14e6009f83d68027e242a009f85378027e01b6009f80328027e0a9e009f82a88027e0f22009f800c8027e013e00cb80658042e038a010b80e08042e0142010b873f8042e17b20a96804fc153c013f0791004fc1544013f055b004fc1b34013f008f004fc29cc013f0775004fc278c013f07ad004fc4854013f0c93004fc1b24013f0231004fc02dc013f021d004fc247c013f009f0085c425c02170e7f0085c2f641c31009f85398027e0eea009f83668027e10ee009f86ca8027e17b20e7e800cc153c00330791000cc15440033055b000cc1b340033008f000cc1b2400330565000cc29cc00330775000cc278c003307ad000cc485400330c93000cc3cfc00330019004fc027c0217075d0085c010c021700810085c1d7c021701e10085c033c0217021f0085c031c0217091f0085c07ac021701e90085c39fc02170149083c4032e00de00cb80348032e00d600cb80388032e07aa00cb82108032e0d5a00cb83588032e0e0200cb835d8032e0d7e00cb85378032e01b600cb80458032e00b600cb84ce8032e0d6600cb83818032e0d5e00cb857f8032e21d200cb82408032e07ae00cb803f8032e0e0a00cb82a78032e0f2200cb82ad8032e07b200cb83648032e0eea00cb84f18032e153a00cb836c8032e0aca00cb83678032e0c4200cb85398032e0f5a00cb890a8032e0d9600cb83438032e0d9a00cb88b88032e07ca00cb87338032e1d4200cb804e8032e133600cb80a38032e02c600cb80658042e0782010b812c8042e1a32010b83548042e04d2010b814b8042e0086010b80408042e0eb6010b81fb8042e21ba010b80ca8042e0402010b84928042e111a010b808c82242019705510065c0f64019706cd0065c023c019706bf0065c1dd4019709e30065c2a74019706d90065c29cc01970efb0065c1b2401970e9f0065c35d4019708370065c3284019709990065c0f6c019704010065c33ec01970c510065c0454019701eb05c24027604c6009d81be820da011700710045c2674011706b30045c0f54011700690045c01ac011704210045c0f5c0117006f0045c016c011707030045c01fc011707050045c1ab4011706b10045c1c04011706bb0045c1afc01170a730045c1dd4011709e30045c1eb4011712150045c1b2c011706870045c019401170c930045c0fec01170efb0045c1b3c011706cd0045c1b2401170b130045c17ac011700890045c353401170d190045c0fdc011709ef0045c0f140117027d0045c265c0117008b004ec18bc013b0633004ec2f3c013b028d004ec3e34013b099b004ec1e64013b06d9004ec051c013b03f3004ec18fc013b0565004ec4374013b0da9004ec063c013b0191004ec0654013b0201004ec0894013b108b004ec023c013b0095004ec226c013b088d004ec45c4013b055b004ec042c013b10970785402560d92009582b2802560382009580db802561952120a8045c1ab4011706b10045c1c04011706bb0045c2674011706b30045c1c0c011706cb0045c1b3c011703fb0045c1a1c011700890045c3534011705eb0045c2c4c01170d190045c27bc0117027d0045c265c01170ed50045c18840117007f0045c1c14011706bf0045c1dd4011709e30045c1e2c0117008b004ac1834012b0095004ec1b14013b0359004ec0d8c1ea5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7750052c278c014b0a9d0052c1b64014b06cf0052c1884014b0a730052c1eb4014b12150052c324c014b0efb0052c1b24014b04070052c02b4014b03430052c2664014b07f70052c346c014b002f0052c098c014b02510052c210c014b10850052c266c014b02970052c39fc014b01630052c0504014b0e290052c1d6c014b05b70052c1ebc014b03f70052c1d1c014b022504534028604ee00a18364802860d7600a1835f802860eea00a184f180286153a00a1836c802860aca00a18874802860d9e00a183108028614e600a183d680286242a00a1879f802861df600a181f2802861cce00a1805680286068600a184cc802860fee00a1868d8028604c600a1812880286108600a184cd80286052e) (ReplayFast.packedGroup 2 0x14b03d50052c0f5c014b006b0052c0194014b00710052c01a4014b04210052c1ab4014b06b10052c1c04014b005b0052c2674014b06b30052c1c0c014b006f0052c01fc014b07050052c022c014b06af0052c2bfc014b06bb0052c027c014b09970052c0284014b02770052c1b34014b10e90052c1204014b008f0052c1afc014b))))
def a6 : List (Nat × Nat) := [(12,0x1ac4aa81c403c818409a02f016809403e00d), (69,0x71018009d04c818404201f), (74,0xd621c40bc02000f206d02c013409202d), (78,0x3c41920b805802a4148091), (79,0x71018009d030813404201f), (80,0x32f871019a0c0054828013c09d04c02440c205e02000c405a018), (82,0xe203c41800b004e818404201f), (86,0x3c419e0b0054828013a091), (101,0xaa81c409704780bc03001780b403e004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed1002fc0f1400bf0997002fc32f400bf1077074e401760eea005d84f18017607ae005d800c80176193a005d854480176183a005d85398017617fe005d820a801762292005d81f2801762102005d8649801761df6005d8366801760d92005d8050801760aca005d8052801762206005d80f480176039a005d870c80176119e005d811980176046a005d811b801761c8e005d802e8017e00be00a986fd802a61bc20c9a8052c1dd4014b09e30052c0f5c014b0c9d0052c2a24014b0a730052c2ffc014b04150052c4524014b03e50052c4204014b06cd0052c1b2c014b06c90052c16dc014b07ab0052c0294015301890054c061c015311150054c331401530a670054c41dc015300c10054c087c150500a583ba8029614e600a581eb80296193a00a58544802960d9200a588408029617fe00a5820a802960b6e00a583d58029614c600a584f180296229200a581f2802961df600a58889802960e9600a580cd80296222a00a580c28112a014307750050c278c014303d70050c006401430c9d0050c2a2401430c1d0050c29cc01430bff0050c1054014311490050c0f94014300650050c324c01430efb0050c1b34014306c90050c1d4c01430f150050c081c014301cd0050c221c014302330050c08d4014302370050c08fc014302430050c36dc014309090050c391c0143005d0050c017c01430dfb0050c326c014301ef0050c3784014305570050c22bc01430b3b0050c061c014301850050c275401430b4f0050c168c1251008b81eb8022e0032008b85ff8022e082a008b88a48022e07ca008b88408022e00b6008b81ea8022e00d2008b80358022e0842008b80328022e1926008b877d8022e0d9a008b83648022e153a008b87fc8022e1d2a008b883e8022e20d6008b83818022e0d66008b84cf8022e0d6e008b80478022e0d76008b835f8022e0eea008b84f18022e0db2008b803f8022e0312008b888a8022e20ee008b80ec8022e011600a18881802860b6e00a1856f8028600ba118a8045c3bec011706cd0045c1b2c011706c90045c2a5c0117005d05cb401fe0eea007f84f1801fe14e6007f8366801fe011e007f820a801fe2292007f81f2801fe1df6007f870d801fe0e96007f8889801fe2006007f88008440a0033006b000cc1b2c00330071000cc016c00330687000cc0f5400330069000cc1084003306ad000cc1ac40033006f000cc0f5c00330c93000cc0fec003306c9000cc267400330701000cc1acc003306bb000cc1abc00330703000cc1afc00330775000cc29cc003307ad000cc278c00331215000cc01fc00330705000cc022c00330fed000cc2be400330a9d000cc097c003310e9000cc1b640033108b000cc1594003300190050c0f94014310970050c2b1401430a890050c10040143037d0050c1284014301630050c482c014301f50050c0904014302010050c08a40143009f0050c265c014301470050c373c014310dd0050c39fc0143016f0050c05a401430e190050c2df4014309d50050c02a40143004508284027e04be009f804f80286068600a186b0802860fee00a1813580286108600a18144802860e6200a183048205200330071000cc2674003306b3000cc0f5400330069000cc01ac00330421000cc0f5c0033006f000cc016c00330703000cc01fc00330705000cc1b34003306af000cc022c00330fed000cc43a40033108b000cc023c003306c9000cc1ab4003306b1000cc1c04003306bb000cc1afc00330775000cc278c00330a9d000cc1b6400330565000cc2be40033025f000cc29cc003307ad000cc485400330a6f000cc036c00330065000cc3bec003306cb000cc006401430a890050c0b4401430ac50050c10040143037d0050c1284014301630050c482c014301f50050c07e4014301fb0050c032c0143054f0050c1e7c014308990050c265c014303c50050c0d0c0fed0019803880066133a001983598006607aa001980348006600d6001982108006607ae001980378006600b6001983818006600fe00198382800660d9a00198357800660116001987f68006621d20019884580066011e00198356800660d6200198380800660d760019835f800660eea001984f180066153a0019836c8006615f200198539800660f5a0019890a8006614de0019806d800660d9600198343800661926001981fd800661df6001980668006613320019804f80066132e001980a48006603820019870d80066230a001988b8800660032079e804fc097c013f0339004fc3774013f0eb9004fc027c014302810050c09cc01430d190050c292c014302ab0050c0a24014307e10050c47f4014308150050c0c64014305ef040c4027e04be009f86a48027e0bda009f82fb8027e1e6a009f86128027e107e009f831b842ea011700710045c2674011706b30045c0f54011700690045c01ac011704210045c0f5c0117006f0045c016c011707030045c01fc011707050045c1ab4011706b10045c1c04011706bb0045c1afc01170a730045c1dd4011709e30045c1eb4011712150045c1abc011706cb0045c1a1c011700650045c324c0117078b0045c1b3c011706cd0045c18840117008b004fc2bfc013f0a9d004fc43a4013f06d9004fc1204013f009f0050c265c01430f9b0050c09dc0143062f0050c0284014b00a5006ec0b4401bb0265006ec2a2401bb00cd006ec266401bb0d49006ec17c401bb05f7006ec304c01bb060d006ec20fc01bb0659046e4029607aa00a581eb8029600d600a580328029600e200a5803480296084200a58356802960d6200a583808029600b600a584ce802960d6600a583818029600de00a5803f802960e0a00a58045802960d5e00a5857f802960d7600a5804f80296132e00a580508029621d200a58240802960d7e00a583ba8029613c600a5854e802960db200a58539802960f5a00a5890a80296192600a5836680296014a00dd854480376019a00dd84cc8037606720eb88066c023c019b01cf0066c050c019b002f0066c21dc019b0ac90066c07842005) (ReplayFast.packedGroup 3 0x5f84f18017e193a005f85448017e17fe005f820a8017e2292005f81f28017e0d9e005f830e8017e0ea2005f83668017e0d96005f83648017e0d66005f835b8017e0d76005f84cf8017e1dd6005f883d8017e083e005f883a8017e0bd6005f83628017e037e005f802f802860db200a1878a802861f2a00a1893180286040e00a184cb802861b7a00a1877280286034600a180a480286051a00a1816b802861ea600a1874680286206200a18202802861b1200a182f2802861a1e0766802fc327400bf0a89002fc1dd400bf09e3002fc1b1400bf01bf002fc1aec00bf0bff002fc105400bf1149002fc0f9400bf0efb002fc1b3400bf040d002fc16dc00bf0f23002fc3b5c00bf099b002fc40cc00bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x751002ec01ac00bb06cb002ec01c400bb005b002ec1a1c00bb03d5002ec01a400bb0421002ec019400bb006f002ec0f5c00bb0c93002ec0fec00bb005d002fc41bc00bf005f0050c1abc014307030050c2bfc01430ee90050c2c4c014305eb0050c022401430d4d0050c3464014302970050c362401430ca70050c37b40143027d04054017e0eea) (ReplayFast.packedGroup 0 0xbb008b002ec1b3c00bb0019002ec187400bb))))
def a7 : List (Nat × Nat) := [(12,0x1c4060018404201f), (46,0x6b10e2018404201f), (63,0x6b10e20404182079038814005e02d), (69,0x1c4048818404201f), (79,0xf8078838019a0b805b82c015c0a90500278132091)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8366800760d9e001d87ec800760046001d847b8007601fa001d81a680076153a001d830a800760d8a001d81fd8007607aa001d800e800e60fda0039861c800e60f3200398025800e607960e02800ec1b14003b06cb000ec0a34003b003d000ec361c003b0c57000ec28d4003b06cd000ec1b3c003b0145000ec0544003b014f000ec0e64003b0fd9000ec3e2c003b0023000ec23dc003b0a89000ec018c003b06b5000ec2a74003b122b000ec00e4003b06b1000ec32b4003b034d000ec1854003b0efb000ec1e2c003b0621000ec17ac003b001d0021c1fec008709930021c175c00870ee30021c010c00df098f0037c141400df11430037c43b400df0a610037c346400df10f50037c103c00df029701724010e0d96004381cc8010e0c5e004387af8010e1f460043818b8213a007306b1001cc1ab400730101001cc0f6c00730f8b001cc053c00730151001cc00f4007306cb001cc1854007306c9001cc00a400730031001cc2614007309bd001cc0aa4007302b1001cc30e400730991001cc43bc00730f49001cc49540f71001d81f0800761b0e001d8362800760072001d8649800760d96001d81468007618ae001d8309800760f16001d81ce8007605be001d81ed80076029e001d80a880076028a001d81e48007607f6001d877d800760d9e001d8366800760d92001d800e8010e0086006f80378022e0e56008b805e8022e01fe008b80828022e0446008b85e98022e10f6008b86c88022e115e008b80618022e07f2008b80c08022e081e008b87178022e2122008b84108022e0db2008b832f8022e21de008b866f8022e071e04e08037c324c00df06cb0037c361c00df039d0037c315c00df06c50037c053c00df01510037c051400df028d0037c0fc400df0efb0037c1b3400df06c90037c262c00df00230037c018c00df0fc30037c1b6400df05650037c01a400df09d50037c057c00df006b0037c21ec00df0d910037c030c00df03f90037c22cc00df10910037c08a400df040f0530401ae0d92006b82b2801ae03ea006b810c801ae2072006b80f58092200d3110b0034c0864137d004383658010e073a004381468010e0c66004383178010e0d9e004383668010e0d92004380b58010e02fe004380b88010e131a004386c88010e0dd60043807f8010e00c60043847b8262a003b06cb000ec0064003b0d87000ec0e74003b06c5000ec053c003b0145000ec0a34003b0633000ec18bc003b118d000ec0f24003b0efb000ec1b3c003b06cd000ec1b24003b03d1000ec0344003b0053000ec0144003b098d000ec0074008703f70021c05fc008701710021c1a94008710e10021c1bac008703c50021c018c008706b50021c262c008706b10021c1cac0087122b0021c1ab4008700ff0021c040c008708990021c2afc0087004306c0400760d9a001d83678007601aa001d81e88007607c2001d8362800760032001d86c3800760072001d836580076051a001d877d80076115e001d810b80076003a006988a4801a607ca0e38800ec0064003b06cd000ec1b3c003b06c5000ec0354003b03e1000ec361c003b0039000ec3bec003b08af000ec088c003b08f7000ec0894003b0053000ec1b2c003b039d000ec053c003b0151000ec0514003b014b000ec0a34003b03f1000ec262c003b06b9000ec008c003b0fc3000ec1b64003b0063000ec2754003b015f000ec007400d308a50034c25f400d304f50034c0fe41a290063835c8018e0c5e0063835f8018e0dea0063836e8018e1ebe0d148011c18bc004704fb0011c3d7c004500398365800e6051a0039862b800e60c26003983c5800e6073a0039816f800e60c66003982f5800e60d9e00398310800e60812003982db800e60c1a0039836c800e61f0a003987a2800e60ff600398329800e60566003982e482392003b06cd000ec1b3c003b00d5000ec1b2c003b028d000ec0064003b0d87000ec315c003b0613000ec1e2c003b039d000ec0b7c003b03db000ec1b14003b014f000ec0544003b0145000ec17ac003b0621000ec3bec003b06c9000ec22bc003b0223000ec0894003b072b000ec2294003b098b000ec0fe4003b06b9000ec008c003b001d001cc4254007306bf001cc1bd400730d15036e4008e09ee0023868a813ea003b0579000ec0064003b06c5000ec1b34003b06cf000ec0354003b0efb000ec22bc003b0225000ec2294003b0063000ec08a4003b021d000ec0344003b0d87000ec053c003b0151000ec0514003b03ed000ec4634003b0c93000ec1b24003b0fc3000ec1b64003b0565000ec3314003b0beb000ec07ac003b001d0011c00dc004700390011c29dc004708010011c2264004701b50011c1564004705450011c1c8c0047071f0011c1c8400470727090b400760802001d87e1800760d92001d877d800760446001d839580076133a001d835980076043e001d810d800760d9a001d83678007601a2001d81f8800760c5e001d86498007600d2001d801180076003a006b85e9801ae1282006b8356801ae0e06006b877f81c1a00d3021d0034c085c00d30efb0034c1e2c00d308730034c0f9400d30fdb0034c0e4400d308030034c100c00d303890034c226c00d308dd0034c0f640c19001d8364800761df6001d8111800760e56001d810f800760436001d810c800760d9a001d802880076003a00698011801a6228e0069853b801a612820069833e801a6035600698417801a6124e006983ae801a61a560069877f8310a00cb0f530032c1be400cb036103734017e0eea005f83778017e146606e6802ec012c166d005b80e683862003303d5000cc0fec003306cf000cc1b2c003303d7000cc01bc00330069000cc01ac00330071000cc10840033005b000cc1a1c00330019002ec1d4400bb061d002ec022c00bb005d002fc1afc00bf06bb002fc1adc00bf06b3002fc1abc00bf0703002fc3fb400bf0aff002fc3ba400bf0b13002fc17ac00bf0089002fc353400bf0d19002fc0a5c00bf0d89002fc329c00bf0ded002fc09f41015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6cf000ec1b34003b06c9000ec00f4003b0145000ec0544003b014f000ec361c003b0c57000ec3f64003b0f8b000ec28d4003b0a89000ec008c003b03db000ec018c003b0779000ec157c003b08f7000ec1ad4003b00fd000ec0404003b0105000ec1ac4003b122b000ec1ab4003b001d001cc30ec00730fb5001cc314c0073084f001cc05dc00730b95001cc26f400730663001cc489c007303c5001cc00c400730037001cc264c00730895001cc187c00730991001cc3bdc007305f5001cc2cb400730879001cc1edc007303df001cc3da40fa9001d836580076051a001d80a280076029e001d801e800761b0e001d81cc8007602a2001d87c5800761512001d8031800760d6a001d8358800760d5a) (ReplayFast.packedGroup 2 0x8e0d96002381cc8008e109e002382f08008e0cc6002383678008e0d9a002387d18008e0cde002387a28008e06ee002384748008e200a002387a08008e071e00238170827da003b06cb000ec0e64003b034d000ec0a34003b062f000ec0f3c003b0a9d000ec1b14003b))))
def a8 : List (Nat × Nat) := [(12,0xe2018404201f), (14,0x3b587102f811e07e03e41ae09904001840a2011), (17,0x3880ff07c83781b00d7067829c13e096), (45,0x17e04001fc0f207103080dc05e01f), (46,0x1d80c005a02a010007c03a005), (47,0x70236c9a1c17609d04a02300b404c), (49,0x6b032e83fc1ec0d704c825809c048), (50,0x36d1a1c1ba0da06b02740ac04c), (52,0x10007d03c81840b603e01d808003e00e), (53,0x6b10e2047c10007d03c81c00c2055)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c90052c0fec014b07ef0052c1fec014b07ed0052c0f34014b06210052c26dc014b068b0052c25ac014b03d10052c1e8c014b0f430528400ce07f600338679800ce1f1600338756800ce00a200338656800ce151200338365800ce072a003387f0800ce0f1600338367800ce0d9a00338364800ce19c20033888f800ce132a00338263800ce188e00338232800ce09f200338287800ce0dce00338749800ce007a003383db800ce0ef2003382af800ce049a0033835c800ce11ee0033835a800ce01fa0033807d800ce01fe00338080800ce044600338358800ce245600338356800ce186a00338355800ce014a0033825c800ce199a0033861c800ce0c4200338054800ce10ca00338060800ce1882003382f5800ce144e0033800e800ce099e00338065800ce1ebe003381f7800ce0ce2003384e8800ce228600338306800ce0802003381ec800ce006608968065c315c019706cf0065c1b2c019700530065c3e8c019710df07a9403060d9200c186f28030619d209788054c1b24015303f30054c0d5c01530c410054c377c1e1d00a580288029619e600a587c580296151200a58373802960d7200a5835a802960d6200a583568029619c200a5827c80296245600a587f0802960a1e00a58126802960d9a00a583678029608ca00a5801e8029611ee00a5808280296020600a580808029601f600a58286802961eca00a58372802960ef200a583db80296132a00a5839d80296188e00a581fd802961d5a00a58656802960d9600a581ca8029618ae00a5836480296223e00a581b880296165600a58029802961ea600a581fa80296075600a587e08029619fe00a5843280296080a00a581c78029607e600a581ab8029609c600a586208029624d600a5883f80296244600a584bc80296132600a5850b80296187200a58019802961c260ef48028c0fb400a303fb0028c052400a301510028c054c00a310cf0028c050c00a309970028c311400a304630028c119c00a3111f0028c33cc00a30ce10028c1aec00a306ad0028c3d9400a306c90028c1b2c00a306cd0028c1b3c00a30efb0028c315c00a300510052c115c014b06b70052c1ac4014b03950052c0dc4014b0b2b0052c1de4014b055f0052c1acc014b06b50052c1abc014b06b90052c1b9c014b07750052c3c24014b07590052c0414014b00530052c3d4c014b03ab0052c33fc014b0ec10052c0e3c014b07070052c029401530fc10054c0f1c015303fd07234029619e600a58367802960d9600a5823180296165600a5888f8029606e200a58029802961ea600a5814f80296132e00a5835d802960d6e00a58622802960d5a00a5862b80296075600a5867f80296071e00a58383802961d8200a583648029619c200a5822b802960abe00a583bc802961df600a58359802960d5e00a58358802960d6a00a5835c802960dce00a58784802960eb200a5811180296020e00a580828029601f600a587f08029608d200a581ca80296017a00a581fe8029610ca00a581ba80296014a00a981ab802a610920cc08052c3114014b06ad0052c1ac4014b06b50052c1ae4014b06e70052c1e2c014b06cf0052c1b34014b0fbb0052c1884014b02930052c109c014b08090052c0f34014b02e50052c387c014b03df0052c24fc014b0a6d053f4014e0d96005381ca8014e06a2005383388014e10ca0053859483e8a00a306c90028c265c00a306bb0028c3f6400a30a9d0028c2c0c00a3055f0028c1de400a30f8b0028c119400a30efb0028c315c00a306b70028c1acc00a306af0028c311400a306ad0028c1ac400a306b50028c1ae400a306e70028c3c2400a307590028c088c00a301030028c03fc00a300fb0028c03f400a3041d0028c10ec00a30c330028c393c00a30fe10028c11a400a3024d0028c1b3c00a306cd0028c2c0400a300a10028c02a400a310950028c029400a300d50028c034400a300530028c01440183074f0060c2db4018309d50060c3ce4018300450060c2afc018303c70060c0304019704270065c1ed4019708cd0065c14bc0197053f03ae403060d9e00c18310803060d9200c184cb803060d7600c187ec80306153a00c18581803060abe00c183bc803061f1600c18232803061df600c1862b803060d6e00c18359803060d5e00c18622803060d5a00c18358803060d6a00c1835c803060dce00c18784803060eb200c183ba8030608ce00c187b2803060d9600c181ca803060c2a00c183c58030606ae00c182f580306144e00c1843280306088200c1805e803060ce200c18594803060c1a00c185d28030607b21178805ec3d6c017b0f5f07d8402a60d9200a9835d802a61fb200a9854e802a6160600a982af802a60ef200a9877d802a60eb200a98111802a6032600a9807d802a6188a00a98356802a60d6200a9835a802a6049a00a9835b802a60d6600a98357802a60d9600a981ca802a618ae00a9830a802a607de00a98592802a602e200a98530802a615fe00a98632802a6081e00a9843283f02014b06c90052c25bc014b0a9d0052c1b2c014b06150052c1b34014b10950052c2754014b0a650052c2354014b03f50052c2cec014b03cd0052c2bfc014b0f850052c1024014b0b29087740286160200a18366802860d9200a185828028618c600a18025802861e3600a185b7827520117013f0045c050c011701450232401be06ae006f87a9801be101a006f82f7801be0ce2006f84e8801be064608588021c05dc18210023862b8008e146a002387c58008e1fb2002383658008e0732002381a68008e051a002383178008e153a0023830a8008e0d9e002387ae8008e109e002380118010e0cc6004382f08010e0e52004388768010e185a004384048010e1a5200438847829e200730c57001cc28d400730f8b001cc3f64007306cb001cc0e640073034d001cc0a340073062f001cc2a7400730615001cc1b3c00730c3b001cc3ed40073084f001cc198c007305e1001cc008c00730729001cc43b400730c2d001cc202400730d29001cc423c14f1) (ReplayFast.packedGroup 3 0x6f87ad801be1dc2006f87c5801be1fc2006f8237801be08b2006f8126801be188a006f8356801be1512006f835f801be0d76006f835b801be0d66006f8357801be195a006f877d801be0d9e006f8366801be0d92006f81fd801be07f2006f81b8801be075a006f81b5801be1ebe006f81b7801be1602006f87f5801be0bde006f8338801be13a2006f8395801be14d2006f8594801be0802006f8083801be0326006f8221801be1ea2006f8452801be014a006f81e0801be04aa006f812e801be00de00cd8715803361a3200cd8310803361ae207068052c17bc014b06b30052c1abc014b0feb0052c1ab4014b06b10052c1ad4014b06b90052c1af4014b05150052c1de4014b06cf0052c1b34014b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f822c801be049a006f8544801be0d7e006f835d801be0d6e006f8359801be0d5e006f8365801be072a006f877d801be0d92006f888f801be06ae006f8432801be014a006f81b8801be00de00cd8580803361fd600cd807f81caa014b0f5b0052c33cc014b111f0052c3e8c014b00cb0052c0c4c1c69006f8365801be072a006f81ab801be10ca) (ReplayFast.packedGroup 0 0x1be19e6006f87c5801be1fc2006f8237801be19c2))))
def a9 : List (Nat × Nat) := [(17,0x3880ff07c835c13e099), (25,0x7f83e4198090030814409c04c), (28,0x17403880ff07c835c13201e), (33,0x10007d03081780a003c0100074034014), (40,0x3fc1f20cc04801c40c2051), (41,0xe203fc1f20de06a833c1920b8), (55,0xff07c834019e0cc0648264120070030817009c010), (69,0x1e00cc04801840a204f), (80,0x1ac4ba41c40be047823809e04e024010007d03080f8040010), (82,0xff07c83901bc0d0067833019204e), (84,0x5d02bf155038811e08c03e41b20c904f024003e011), (94,0x7f83901a80d0067832411c04e), (96,0x1c08d5e5540e20478230061010007c032011), (101,0x1c407f83e41c80de06b033c1920b8)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3835b8034e0d6600d382b58034e205200d3817e8034e060200d381f38034e083200d385248034e0d5600d386228034e23d600d388e18034e195e00d383818034e1ece00d382018034e0ace00d388518034e22ba00d3807b8034e15e600d3822e8034e04460a028020c0f9c008307950020c1854008306c90020c3114008306ad0020c1ac4008303ed0020c04ec0083013f0020c05040083008b0020c34240083012f0020c04c40083045d0020c1adc0083037b0020c1efc008306910020c010401a704150069c0edc01a703bd0069c11a401a704570069c034c021706ff0085c081c021706a30085c0294021702390085c100c02170caf0085c0f9402170d970085c061c1c7500d3863b8034e0d6600d383578034e07ce00d383ca8034e188a00d383568034e0d6200d3835a8034e0d7200d3835e8034e07f600d382fe8034e05de00d381768034e160200d387f58034e0e0e00d380668034e0d1e00d3865f8034e15c200d3807f8034e081600d381ed8034e190e00d381e680b72019b0ea70066c3f1419b500a5835180296047200a5812180296168a00a584d9802960aae00a580c38345a00830f670020c1adc008306b30020c0f9c008307950020c1854008306c90020c106400830c450020c1ab4008306b10020c3de4008309170020c2014008303e50020c1c14008304030020c3c9c008304690020c1f64008302450020c19a4008306670020c0294008300410066c0bbc019b02f50066c1bfc019b07070066c023c019b02070066c2d9c10ed00a581f2802960d6e00a581f3802960d6200a5817380296058e00a5837f802960e0e00a5804780296040e00a585b3821da008306b70020c1acc008306af0020c2c04008302450020c3114008306ad0020c1ac4008304570020c3fac00830cbf0020c1a3c0083040b0020c03fc008302390020c209c00830c070020c1a8c008306070020c17fc008303d10808400ce07da003381fd800ce08260033801980106027e004180a28010602820041804580106188a0041822e801061f16004181da801060d5a004181bd801060d2200418805801060d62004187b0801060d6a0041848b80106100a004185f2801060eea004184f18010600a2004187a980106008200a583ca80296072a00a58477802961a0200a583ec8029605d600a581d4802960daa00a587af81f0a008300330020c0fec008301450020c022c00830f8b0020c402c0083013f0020c05040083045d0020c0ed40083037b0020c014400830f530020c3114008306ad0020c1ac4008306b50020c2f94008307750020c278c008309970020c1aec008306b70020c1acc008303ed0020c1a4400830f610020c245c008307050020c2734008303e50020c1abc008308050020c104c0083040d0020c1e74008300410052c4564014b06d70052c1b54014b055f0052c0c0c014b10290052c185c014b02cf0052c2f5c014b02c70052c0bf4014b0a510052c2c04014b11e10052c1c1c014b0e6b0052c00bc014b0fdd0052c1924014b11c90052c3514014b07d90052c0934014b06690052c03dc014b0cdd0052c0414014b0bd3037f40106006600418045801061f16004180a280106188a00418356801060d620041835a8010617ca004183ba8010613c60041809f8010602820041822e8010606f6004181da8010607da00418348801061ec200418402801060806004184cb801060d760041835b801060d660041848b801060e0a004184e68010607f6004188058010602760041820980106081a0041809780106026200418096801061ebe0041873580106008200a58380802961f4a00a5817480296059e00a58383802960dfe00a5855981102008303b50020c1dd4008309e30020c3e2c008306910020c3d840083040d0020c104c00830f5f0020c39ac008303e70020c0dec008300510020c3d4c008309970020c1aec008306b70020c1acc008306af0020c403400830c450020c245c008307050020c2734008303e50020c1efc008304190020c105c0083055f0020c106c0083056d0020c31dc00830cf70020c03fc008309810020c0294008303f30020c0d5c0083031b0020c109c00830b390020c0104019b04370066c248c019b125d0066c102c019b064b03e140296132e00a5835d802960d6e00a5835980296188a00a581da8029606f600a587c5802960d2200a587b080296122e00a5838280296082e00a582b680296139a00a581f280296100a00a58201802960abe00a5867b80296020600a5855380296020e00a5807f802961ebe00a583ce8029600a200a587a9802960f7e00a5820c802961d6a00a5892b80296081600a583ec80296064e00a5833480296014a00cd8354803360b8a00cd818a803361af600cd87b7820c2014b055f0052c265c014b06bb0052c2574014b00470052c154c014b0eb10052c340c014b0dc9021b401be0782006f83fe801be062a006f8354801be0a62006f829982fda00a303930028c0d241d6900338028800ce07da003381fd800ce223e00338679800ce19c200338364800ce0d9600338366800ce0d9e0033877d800ce18ae003387c5800ce1fc2003381ca800ce151200338656800ce1d5a0033835f800ce0d820033835d800ce0d6e00338359800ce0d5e00338019801be0296006f8094801be028e006f8622801be08b2006f8237801be08be006f8356801be0ef2006f8126801be0d62006f835a801be0d72006f835e801be00de00a5857f8029617f600a5847b8029601f600a5807f80296020a00a5808380296032600a5811180296019a00a5802980296014a00d384328034e07e600d381a48034e114a00d387a98034e07ea00d381d58034e12f200d3867f8034e078200d382028034e1d8200d381c78034e089e00d3806e8034e0ec200d383428034e0df600d380698298201bb03db006ec2c3414a100d5859282c9a019b0c450066c1ab4019b06b10066c1ad4019b06b90066c1af4019b03f90066c0dc4019b0f5f0066c2294019b0b010066c0fbc019b015b0066c33a412d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x10b83578042e1602010b80be8042e2142010b88148042e238a010b88d08042e2196010b88f88042e0f2a010b830a8042e0832010b820b8042e188a010b83568042e0d62010b835a8042e07da010b81fd8042e080e010b88f78042e23da010b83818042e0ace010b807b8042e0202010b80818042e020a010b80c98042e189a010b80698042e116e010b822e8042e02ae010b81bd8042e0f7e010b83488042e0616010b87e98042e1ece010b81638042e0596010b84028042e0e0e010b83828042e19ca010b82018042e154e010b844e8042e0aee010b85d48042e01560bb08069c343401a706b70069c1acc01a710290069c106401a704170069c0fb401a701290069c390c01a708a50069c1c1401a703f30069c0b2c01a706970069c32bc01a70c2f0069c0e0c1efd004183ca801060c2a004183648010608320041820b801060066004183ba8010613c6004183638010607da004181fd8010607ce004180208034e0f7600d388058034e0c6e00d383388034e061e00d381858034e0c7a00d383688034e0da600d388f88034e1aae00d387b38034e08ba00d3817f8034e060200d3817e8034e05a600d388ae8034e185200d388ce81b12008307950020c1b24008300330020c1dd4008309e30020c1b1c00830c450020c1ab4008306b10020c0fb4008300410069c1b4401a706d30069c47c401a710a10069c432c01a702e70069c0c0401a70d0d0069c1bfc01a700d30085c2a240217116508674034e1a1a) (ReplayFast.packedGroup 1 0x42e0066010b83638042e0d92010b88ec8042e0da2010b83698042e1a1a010b835b8042e0d66))))
def a10 : List (Nat × Nat) := [(25,0x1fe0f906602400c2051), (32,0xd620f9067833017e090030814406c010), (40,0x2000ff07c83a01ae0c9), (55,0xaa813607403601a00cf06482d810807601f00dc012004), (82,0x6002000fe07d03701b00c205e028810407c03b), (102,0xc6c5d107883901760b70570240082031), (105,0x5d10e285802000f9078833c1820b804001840bc051026810407c029), (106,0x3811abc23006102f80dc03e019), (110,0x31b17441f20e5057022006e027), (133,0x3b595501f20f10678330120061028813806c010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf70085c4324021708050085c0404021701050085c041c021706930085c339402170b550085c2ebc02170bb10085c46f40217059f05d24034e1a1a00d3835b8034e0d6600d388148034e238a00d3820c8034e0eea00d384f18034e0d5a00d383588034e029200d385448034e23da00d388f78034e0e0600d3807b8034e032600d28074c010401d30c450074c1ab401d306b10074c1ad401d306b90074c00cc01d303ed0074c0fec01d304630074c3aac01d309990074c052401d301470074c1aec01d306dd0074c1adc01d300f30074c1b4401d30e730074c03a4021700ef0383403ce0d6e00f38359803ce0d5e00f383ba803ce13c600f3860e803ce081a00f387d4803ce230e00f386c3803ce160600f387f5803ce18b60f088074c1dd401d309e30074c1b1c01d300f10074c266401d306bb0074c1adc01d306b30074c1abc01d3100d0074c29cc01d30c450074c1ab401d306b10074c1ad401d304170074c106401d311d90074c428401d310cb0074c46e401d30e710074c408c01d3010d0074c10e401d307910074c44b401d302330646401060066004183ba8010613c6004183638010614e600418622801060d5a00418358801060d6a0041835c8010607da004181fd801060d92004183ca80106082e0041820c801060c2a00418020803a622b200e9836b803a60daa00e98686803a6234200e9835b803a60d6600e98357803a6201a00e98074803ce08c600f38755803ce23b200f38850803ce213600f38739803ce237200f38738803ce19b200f38086803ce077a00f3821c803ce01de00f383df803ce212a00f38383803ce204600f383c8803ce014a00f38502803ce13ea114e8074c1b2401d300410074c1b5401d306d70074c343401d306b70074c40a401d307950074c185401d304170074c00cc01d307750074c278c01d306c70074c311401d306ad0074c1ac401d306b50074c1ae401d303ed0074c103401d3013b0074c04fc01d301410074c022c01d3045d0074c0ef401d3037b0074c1a4401d300ef0074c426401d307070074c03a401e702fd0079c0b9c01e710a30079c30bc01e706ff0079c42c401e703570079c308c01e705690213403be058e00ef87b98428a01d306c90074c0fec01d3100b0074c010401d306d50074c022c01d303bd0074c1e5401d306150074c050401d3013f0074c117401d3037b0074c2f8401d30f530074c1efc01d3013b0074c29c401d306d70074c343401d306b70074c1acc01d306af0074c30cc01d300330074c1dd401d309e30074c1b1c01d311a10074c40a401d312510074c456401d304190074c105c01d30a6f0074c311401d306ad0074c1ac401d306b50074c0fb401d3040d0074c426401d307070074c408c01d300a50074c03a401df03c70077c00bc01df10170077c10dc01df05290077c14b401df0dc10077c109c01df05690077c399401df0e5d0077c03ec10dd00e98364803a60d2200e9836a803a60dae00e98686803a60d6e00e98359803a6234200e98814803a6083200e9820b803a60d5a00e98358803a60d6a00e9835c803a610ee00e98072803a60dfe00e98047803a6229e00e98382803a60ace00e98864803a6184610b08072c1b2401cb05fd08ed402961a1a00a5835b802960d6600a5835780296234200a5892880296020a00a58119802961cba00a584448029615fe00a582058029606ae11688020c1e54008306c90020c00cc008307750020c278c008306c70020c3114008306ad0020c1ac4008303ed0020c0fec008300410052c042c014b013b0052c04fc014b01410052c022c014b0d090052c402c014b012f0052c04c4014b045d0052c1adc014b037b0052c1efc014b06910052c3d9c014b00ef0052c115c014b12510052c0394014b00e90052c0f94014b0caf0052c32ac014b0e830052c100c014b04690052c0334014b00a5037f403a60f2a00e98364803a60f7e00e98348803a608ae00e98072803a624a200e987b3803a606f600e9835b803a60c2a00e98622803a60d5a00e98358803a601d200f38383803ce00e200f3821b803ce1fc600f381eb803ce0d1e00f3865f803ce15c200f3811c803ce081600f381ed803ce122a00f38362803ce13fa00f386f381bfa00e300710079c391401e7068f0079c32fc01e703db0079c03fc01e7040b0079c322401e703cd0441403ae1eaa00eb8595803ae1ea600eb814f803ae1aaa0ebe8074c115c01d312510074c1b2401d306910074c3d9c01d306b70074c1acc01d307bf0074c0dec01d307950074c185401d30c450074c1ab401d306b10074c28c401d309d90074c3a0c01d302c30074c3d4401d307030074c1c1401d305670074c15b401d30cf70074c2b9c01d300ff0074c08e401d3040b0074c221c01d309150074c103c01d304690074c1a8c01d306ff0074c17f401d302bd0074c42dc01d30d0b0074c2fbc01d303cd0074c177401d30d030074c30b4086d00e5835b80396188a00e58356803960d6200e580758039601d200e58072803ce086e00f38383803ce0dfe00f387aa803ce165600f38518803ce1ea600f387a8803ce053e00f386aa83afa01df06b70077c1acc01df06af0077c403401df06c90077c1a4401df0f670077c1efc01df037b0077c1e5401df06150077c106401df04170077c311401df06ad0077c1ac401df03bd0077c3f4401df10a30077c2f8401df10c90077c201401df07030077c0f9401df02c70077c3d4c01df07050077c339401df04030077c3c9c01df07070077c11a401df07d90077c199c01df01150077c044c01df00f30077c03bc02330437008cc1bfc0233029f08af404560aea0115811980456016e011586f380456154e0115844e804560dfe011586aa80456012206e08089c1064022704170089c2e2402270111080f4043e0206010f80828043e154e0b888085c1b24021707750085c278c021700330085c1b44021706d30085c428402170d0d0085c40a4021706b70085c4714021706b30085c1abc0217100d0085c042c021f0a890087c4594219d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc83008ac3a5c022b08df008ac0a7c022b0da1008ac2024022b05c3008ac0afc11cd010b83368042e0d9e010b87a88042e21b2010b81d28042e10c2010b89328042e1fca010b832383d4a01a700e90069c447c01a700410069c00cc01a707750069c278c01a706c70069c29cc01a70c450069c1ab401a706b10069c0fb401a703fb0069c105c01a704190069c1e7401a711d90069c1b4c01a711f10069c428401a710cb0069c157c01a700e70069c343401a711b70069c40a401a711c50069c1adc01a710a70069c1acc01a706af0069c403401a70b010069c05f401a700d30085c1174021711650085c4304021700ef0085c47b4021711ef0085c3d9c0217037b0085c1c1c02170a510085c1c0c0217) (ReplayFast.packedGroup 2 0x85c1b3c0217061d0085c1d44021711490085c1e2c021706cb0085c103402170f910085c361c02170fbf0085c19b402170bff0085c217c021703990085c0b6c021703970085c3bbc02170eed0085c042c022b064f008ac0dd4022b0c9f008ac2874022b104b008ac4724022b0f53008ac0d5c022b))))
def a11 : List (Nat × Nat) := [(32,0x35883e4198090030814406c010), (56,0x6002f816e08003f81b80c205e027810407c03601800bc03e00e), (82,0x4bc2000f906a03301920c506082e012008403f81b80c205e02080f0060010), (105,0xd621c507c8330182090030814409c010), (114,0xc6c5f909703501820be05d82dc0dc03e01b00c005e00e), (116,0x6b107c8338198090030814409c010), (117,0x3e41d60d4067832417c0bb05b827c10803a), (119,0x3e41e20e406803241820af), (121,0xd6265e0e203f81f20f104801c00c2010), (133,0x3b587101fc0f907803801980c906082e006e020), (135,0x2aa05040dc06c02280f807803001780b405200e), (137,0x1ac4aa81c509701b807c03001780b405200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1010058c041c016302390058c46fc016309610058c11040163040b0058c0b3c177d00af8019802be188a00af83ba802be14e600af8020802be01a600af8045802be028200af809f802be08ba00af84cb802be0d7600af835b802be028600af8079802be07f600af8805802be0d6600af8357802be201a00af8073802be01d200af84f1802be0d8e00af8356802be07da00af8348802be01de00af8383802be03aa00af8078802be077a00af83df802be083200af820b802be06f600af809d802be14e200af8358802be149200af836b802be201200af87b3802be23d600af87bc802be100a00af8864802be0e0600af8528802be07ca00af8201802be0e0a00af82b0802be1cd200af8559802be016200af8057802ce016600b5805a804660dfe0119858a80466175e011981e0804660232011d817d80476023a012d8898804b6227a012d8868804b60ae6012d804882e0a023b0a71008ec3904023b0883008ec392c023b0e8b008ec44d4023b0581008ec15f4023b057304624046620360119821b804661c820119844180466084e011981e68046606ae091a8074c278c01d306c70074c1ab401d303ed0074c1a4401d300ef0074c1c1c01d301d50074c03c401d303bd0074c185c01d307bf0074c106401d304170074c1acc01d3037b0074c04ec01d306b10074c1ad401d303d70074c062c01d310290074c1b5c01d310090074c35a401d311eb0074c3de401d307050074c294401d303e50074c39a401d310250074c08cc01d305970074c258401d311510074c407401d30d9308ab4039e01a600e7809f8039e132e00e7835d8039e0d6e00e783598039e0d5e00e780a08039e08ba00e780198039e011600e780a18039e01e600e783488039e0f7e00e781fd8039e201600e7820c8039e06f600e7809d8039e008200e783ba8039e13c600e783638039e07da00e7836a8039e08ae00e780978039e1ece00e78073803a607ae00e986ae803a617f600e987f5803a60bd600e981ab803a60c3600e986b6803a61eaa00e98691803a60fde00e987e5803a61a3200e9818e803a6065203328073c115c01cf00e70074c494401d3055f0074c265c01d306bb0074c1adc01d306b30074c311401d306ad0074c1ac401d306b50074c0fec01d300e9008cc11a402330571008cc1cb402330be9008cc064c02330239008cc07c402330c4d008cc283c13a900e98073803a60abe00e98348803a60daa00e987b3803a60f7e00e9820c803a606f600e98356803a60d6200e9835a803a607f600e986a9803a6076e00e987e4803a60e0a00e98402803a607ca00e982b6803a6070200e9867b803a6197e00e987a8803a6032600e980f8803a6249e00e986268260201a700410069c00cc01a707750069c278c01a706c70069c1eb401a70a730069c311401a706ad0069c103401a7111f0069c03a401a700d3008cc1b44023306cb008cc1b3c02331215008cc0464023b0f91008ec361c023b0d47008ec39f4023b066d008ec0524023b10cf008ec265c023b0457008ec1aec023b055f008ec33bc023b06b7008ec03ec023b0101008ec0414023b0239008ec0474025b0c5b0096c2cac025b012d0098c109c02630131009bc3bf4026f0a8f009bc1c1c026f03fd009bc28c4026f0f57009bc3d44026f02bd009bc3154026f0fa1009bc0f6c1bb501318366804c601da01318367804c60d96013181fc804c60302013183de804c613a6013187a9804c618be0131814f804c61b42013181e6804c6017e01318640804c607be013181e3804c604fe0131867181c1a025b0c5b0096c1acc025b06af0096c29cc025b07750096c1eb4025b09e30096c4854025b0cef0096c08e4025b01010096c03f4025b0efb0096c1b2c025b0c450096c0d5c025b0fbb0096c2a94025b02850096c2c14025b0a1b0096c348c025b012d0098c0fe4026309d30098c2024026303d10700404b618b6012d8359804b60d9e012d8356804b61dfa012d8547804b60e0e012d81fe804b61eae012d886b804b6145e012d87a8804b60e06012d8419804b60576012d86ed804b607b60fa0808ec265c023b06bb008ec1adc023b06b3008ec1abc023b0a73008ec1dd4023b07ad008ec278c023b1215008ec33bc023b0239008ec0404023b00ff008ec03ec023b00fd008ec1b34023b0437008ec05f4023b1053008ec25d4023b0e0f008ec3894023b09d5008ec376c023b0b25008ec318c023b0441008ec289c084d01198069804660da20119807480466223e01198020804660066011983ba8046613c60119836380466081a0119800c8046603060119808a804660292011980a3804661512011986a38046601e6011984cd804660232011d8580804761b66011d821a804761c0a011d86b380476144e09a0808cc0dec023303d7008cc29cc02330775008cc1eb4023309e3008cc485402330f3f008cc3bec023306cf008cc1b34023306cb008cc311402330c5b008cc3edc02330077008cc267402330425008cc3c94023306b3008cc0a4c02330119008ec281c023b0e55008ec348c023b09d1008ec0b6c0fcd01198149804660ac6011985958046606f6011981038046601da011983828046614ae011980e280466048601198340804660f66011982058046613a2011987d7804661eaa011984c08046616460119833b8046614b6011982e3804660b9a0119816b804661aea0ce4803bc0f5c00ef0c5b003bc1b2c00ef0fb7003bc1b3400ef0207003bc29cc00ef0775003bc1eb400ef09e3003bc485400ef0077008cc3c2402330e05008cc268402330eff008cc35dc02330423008cc3c1c023309a3008cc308421250115800c8045607ae011583658045608ae0115821b8045600ee0115862d804561f6e04268069c447c01a700410069c1dd401a709e30069c307401a700330069c103401a703fb0069c034c022b1187008ac101c022b0149008ac433c022b0997008ac1aec022b06b7008ac1acc022b06af008ac042c022b03d7008ac0064022b0437008ac3a6c022b126f008ac32541609) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6bd0051c1cec01470a0b0051c29240147040d0051c3ea401470e7d0051c296401470c9d0051c0b1c014702cf0051c111c0147043f0051c2c2c014711090051c396c014707050051c3394014707070051c2944014710410051c1584014700ed0051c023c014700a30053c029c015f00b70057c42cc015f0b570057c1dfc015f0b150057c307c015f052f0057c1ddc015f05950057c1c4c015f05250057c1e44015f075d0057c4434015f0b49089e402960d7e00a5835d802960d6e00a58359802960d5e00a58622802960d5a00a58358802960d6a00a580a3802960dba00a5835c80296027e00a5837a8029607da00a5820b80296083200a586428029617da00a588ec802960da600a5885080296219600a585e580296024200a5808f802961fd600a588e28029622ca00a587e8802961fa600a58077802960e0600a5816580296156200a582b3802960e0a00a582b680296178200a58081803da00830c450020c1ab4008300330020c0fb4008303fb0020c1dd400830a730020c278c008306c70020c0104014b00d30052c04ec014b013f0052c050c014b01410052c022c014b09970052c1174014b06bb0052c1adc014b00f30052c1acc014b04170052c1064014b079d0052c402c014b07bf0052c1a44014b06af0052c4034014b00e70052c185c014b03bd0052c03bc014b07070052c03c4014b01d50052c03a4014b00af0052c157c014b12510052c4264014b041b0052c4564014b078f0052c02940163) (ReplayFast.packedGroup 1 0x1470f910051c4524014703e50051c3cfc01470efb0051c1b34014706c90051c1acc014706af0051c3114014706ad0051c1ac4014706b50051c1ae40147))))
def a12 : List (Nat × Nat) := [(32,0x1ac41f20cc04801840a2010), (59,0x35887101e20c004f82400fe07d0308104042010), (81,0xc6c1c407f03e41e20c10480134040010), (82,0xd601c507f03e4182090030814409a010), (138,0xe203301800900308130042010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35835a800d619260035805b800d6028a0035888f800d6029e003584c1800d6132a00358749800d60216003584c5800d60e7600358505800d61612003580be800d61df600358366800d6016600358033800d601fa00358566800d6006a0c00805bc1ac4016f06ad005bc3f0c016f0d99005bc3ea4016f0fff07f7402ce192600b38010802ce029600b38206802ce02a200b3801e802ce006600b387c8802ce1a8e00b38373802ce0d7200b3835a802ce029e00b384c1802ce0d9a00b38364802ce132a00b3839d802ce028a00b3888f802ce07f600b38656802ce1d2600b38623802ce021600b38666802ce131600b3807f802ce245610fa8051c00840147014b0051c1034014701510051c00f4014700330051c3e4401470d470051c1b9c014706b90051c1ad4014706b10051c1ab401470c410051c053c014709830051c3cfc01470efb0051c1e2c014706cf0051c1b24014709950051c1cec01470a0b0051c05140147111f0051c0fec014703d30051c17ac01470a270051c40ec014705610051c028c01670b090059c3a4c0167050f0059c05f40167010b0059c33240167098b0059c0f640167122b0059c43ec016710c50059c2774016700ff0059c08e4016709750059c383c16b900a387e18028e1a5e0c9c8010c00cc004303ed0010c103400430c450010c1ab4004306b10010c1ad4004306b90010c1af40043073b0010c282c004300410010c1afc004306e70010c1aec004301490010c04a40043013f0010c051c004306b70010c447c004306f50010c1b74004306b30010c1abc004300a30010c35cc00430b030010c1b24004306cd0010c1b3c0043078b0010c3bec00430f3f0010c1de40043055f0010c029400430f910010c3f3c004312450010c1cb4004300fd0010c03fc004301930010c08e4004300210059c2c04016709750059c383c0167017d0059c413c01670c0d0059c22940167117b0059c1eb401670a0d0059c25b401670c330059c318c016701610059c27740167057b0059c393c01670aff0059c0f64016705eb0059c289c01670cc90059c1c0c0167046f0059c152401670c6f0059c48cc01670e330781400861df600218922800860d9200218359800860d5e00218052800860e5a0021807d8008601fa00218367800860d9a0021836580086223e002181fd8008618b60021859580086004200b3857f802ce016600b78656802de08de00b7888e802de016e00e786918039e01a600e78073803c601d200f187aa803c61ea600f1875f803c6065200f181ac8305a01d3066d0074c1b3c01d306cb0074c0d4401d303630074c17cc01d30b290074c216401d303070074c3d4401d303a50074c4994103900e7857f8039e188a00e783568039e0d6200e7835a8039e0d7200e7835e8039e0a2a00e781fd8039e160a00e784248039e1cf200e786dc8039e1ee200e78466825aa01a703d10069c0a4c01a70cb10582402de195a00b7857f802de0d9600b78595802de18b600b783c5802de0d9e00b78364802de01a600b787a9802de053e00b68069c19b401a7078b0069c103401a703090069c43dc01a703510069c277c01a70ebb0069c0d8c01a70df90582402de15fe00b78622802de0d5a00b78358802de0d6a00b7835c802de0d7a00b781fd802de1eaa00b787a9802de07ea00b7805a802de160a00b783b1802de079a0b8e805ac17c4016b0359005ac3324016b05cd042a402ce0d9600b38595802ce18b600b3877d802ce248a00b38364802ce0d6600b38357802ce014a00b38396802ce047200b380c9802ce020a00b38080802ce01f600b382af802ce0ef200b383c5802ce0d9e00b38366802ce188a00b38356802ce0d6200b3835a802ce0d7200b3835e802ce149200b38355802ce081a00b381bd802ce1f5200b3873e802ce246600b38239802ce13c600b38884802ce246a00b38582802ce052600b38310802ce016200b38918802ce078600b38059802d61d7e00b582f8802d6016a00b787a9802de07ea00b78796802de114a00b78520802de18be00b781e6802de017e00b78640802de078e00b7813f802de0e0e00b7804c81e0a016b0671005ac0c24016b0351005ac1834016b05c903ff402ce07f200b387aa802ce114a00b384e8802ce1e5a00b3820581ec2016312450058c1b34016306cb0058c1b24016306b30058c1ab4016306b10058c1ad4016306b90058c1af4016307030058c41c401630eff0058c1c1c01630b8b0058c3834016309d70058c070c24850021877d80086248a00218364800860e5a0021811c800860ef200218367800860d960021888f80086188a00218356800860d620021835a800860d720021835e80086081a002181ab800861f76002181428008614360021869180086004200b181bd802c61f5200b1873e802c61ada00b184f1802c61a3200b18616802c6142a00b181fc802c61eaa00b181b6802c607de00b18338802c60bde00b18406802c6153600b18552802c60ff600b1842c802c6080a00b1818e802c6060e00b18197802c606560f508010c1abc00430fbb0010c2c140043111f0010c1b2c004302850010c0d5c00430a1b0010c316c0043078b0010c1b3c0043040d0010c11bc0043111d0010c19b400430aa50010c02bc004308ff0010c008401630f9f0058c3be4016307650058c17940163029d0172400861d760021884f8008600420ea48057c348c015f03570057c316c015f078b0057c1b3c015f06cb0057c029c015f0a2f0057c20cc015f02b90057c3be4015f02e50057c30b4015f02af08fe4029e211e083a8052c3574014b0bfb0052c3eec1fd500a380208028e0d7e00a3835d8028e0d6e00a383598028e0d5e00a386228028e0d5a00a383588028e0d6a00a3835c8028e0dce00a380a38028e0dba00a3809f8028e223e00a380a48028e006600a381fd8028e014a00a380518029e07ae00a7800c8029e160200a788448029e24de0c948051c1b2401470c450051c1ab4014706b10051c1ad4014706b90051c1af4014700a30053c042c1d25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6785958019e18b6006783c58019e0d9e006783648019e1f76006781498019e1882006780748019e1eaa006787a98019e07ea0067805a8019e12f20067875f8019e07860a3c801ac0084006b014b001ac1034006b0151001ac00f4006b0033001ac3e44006b0d47001ac1b9c006b06b9001ac1ad4006b06b1001ac1ab4006b014f001ac260c006b06c9001ac2654006b073b001ac0514006b111f001ac0fec006b0c93001ac02dc006b0cad001ac3a4c006b0c47001ac042c006b098b001ac00d400cf122b0033c43ec00cf0c390033c03ec00cf00ff0033c0304014500358010800d6029600358206800d602a20035801e800d60066003587c8800d61a8e00358373800d60d72003581fd800d60d92) (ReplayFast.packedGroup 2 0x1670d230059c3bec016706cf0059c1b2c01670a450059c02cc016b0a15005ac0f44016b029d005ac24ec0dc100b38366802ce0d9200b38076802ce0f1600b381fc802ce1eaa00b381f7802ce0e9a00b3854d802ce07b200b38202802ce198600b386a782612014706cd0051c1b2401470db90051c36ec01470a3d04bc4019e0d96))))
def a13 : List (Nat × Nat) := [(16,0x1f20cc04801840a2010), (26,0x7101f20cc04801840a201f), (51,0x7023579740aa81c408c03f41f20cf06482f017009f04e8184040011), (81,0x1c08d5e5540e204702300610100074032011), (82,0xba41c40480184082021), (83,0x1c407c83c01920c005882b8132090), (87,0x1c407e83e41e00cf06483001780b104f8264120084), (88,0xed46362e887102fc12e07881fc0e404d02080c0050020), (89,0x1c08d5e6342aa07102fc12808e03f419e0bc05c02c013e09904202000fe029010007402200a), (91,0x6340e203e41e20cc03e013007c011), (105,0x17482380bb04f826c12004d01d8080032010), (116,0x1c407e83e41aa0c905f02f013a09a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a9001ec25cc007b018d001ec3e14007b11f90620400de130600378373800de0eea003784cb800de0dba0037835a800de0d620037827f800de1eca00378281800de0cda003788e2800de08320037820b800de1322003788a5800de158600378274800de245a003788cc800de07ee00378344800de047a003780f3800de177a003787fd800de10fa0037843f800de1112003782d081e0200670033001bc0084006f014b001bc0514006f0151001bc053c006f003d001bc00d4006f06d1001bc1b4c006f10a1001bc45b4006f11c5001bc00c4006f1165027e400c60042003180a2800c6006a00318368800c6007a00318369800c62142003188e2800c60296003188b6800c62196003188ec800c608320031820b800c6132e0031835d800c60d6e00318359800c6029e00318019800c607da003181fd800c623da0031805a800c60822003182b8800c601e2003183df800c60d2200318185800c606f6003187b3800c601de003187e9800c6100a0031848b800c60f1a00318201800c60fb200318333800c60cd200318079800c6145a003183ba800c613c600318363800c622c600318018800de11a20037807b800de0ace003788da800de132200378258800de1d0200378264800de0996003781ab800de0d62003780be800de1b860037875a800de0dfe00378205800de011e00378103800de1596091c8018c0514006306d30018c1b44006311630018c053c0063014b0018c0fec0063003d0018c4764006310a10018c432c0063116d0018c1064006311ed0018c1044006305710018c105c0063030b0018c0fb4006306910018c03bc006307bf0018c471400630fd30018c3d9c0063037b0018c245c0063078d0018c2014006304030018c1f64006306670018c19a4006300f30018c28b4006309970018c1aec006306b70018c1acc006301010018c040c006302230018c08e40063094f0018c341400630031001bc1ab4006f0703001bc1c14006f0ce5001bc1c1c006f0567001bc2f04006f0c91001bc00dc015711fb0055c46ec015700ab0683400c602060031807f800c601f2003180a2800c622c600318185800c60296003184cb800c60d760031835b800c6007a0031861d800c620e6003180188042e1d02010b82648042e0052010b85538042e1a06010b88b38042e15d2010b81e68042e1882010b858b830e2006310730018c03fc006300f90018c0514006311630018c0c2c0063003d0018c052c006305670018c00c4021704d50085c00a40217112f0085c340c021711670085c4294021703cd0085c310402170b17061c400c620e600318081800c601fe0031807c800c60a9200318449800c6154e003185af800c6002e003180188042e1872010b87268458201e703030079c0bf401e706b50079c1ac401e70c490079c1ab401e709910079c264c01e705670079c152401e70be70079c040c01e70bc10079c334c01e70b5f0079c0f1401e707890079c4694187100f18369803c60ae200f18368803c622da00f1820c803c6214200f188f6803c6238a00f18865803c623b200f1820b803c6223e00f184ca803c6132e00f181fd803c622de00f18281803c60dba00f1825b803c6098a00f18266803c6130600f1823c803c622c600f1835a803c60ace00f18373803c601ee00f18358803c601f200f1807f803c6032600f1811c803c60d5a00f185dd803c601ce00f18078803ce0c5a00f381fe803ce219a00f382028472a01e310730078c0efc01e307b90078c429401e308810078c459c01e30c390078c34bc01e303d108e34039e0d6a00e782088039e083200e7820b8039e0c6200e788d58039e0ce200e788db8039e061e00e7831b8039e0f3a00e786ab8039e232a00e782058039e005200e7848e8039e226e0988805ac0084016b0145005ac00d4016b06d1005ac00f4016b06d3005ac4284016b11c5005ac052c016b116d005ac4764016b0419005ac053c016b0033005ac0fb4016b03fb005ac02d401cf111d0073c19b401cf00b70073c260c01cf06e70073c1dd401cf09e30073c039c01e3102f0078c18e4233100e7805b8039e083200e783688039e22ea00e783368039e223a00e788ec8039e223e00e782068039e239200e78073803c60c9e00f181c3803c622a600f188b9803c6214e00f1832d803c60bd611ae8073c447c01cf0f670073c18b401cf05c10073c170c01cf08410073c0cb401cf0bc90073c42e40d3500b78368802de083200b7820b802de0d2200b7818584302016b0419005ac47b4016b11c5005ac105c016b0995005ac1cec016b0a0b005ac491c016b0501005ac1b14016b0b0b005ac12f4016b04d1005ac1394016b119f005ac1efc016b0691005ac0c2c016b037b005ac278c016b017d005ac159c016b0029005ac3d9c016b0fd3005ac1dd4016b0805005ac4324016b02fd005ac0c0c016b0a2d005ac100c016b07d9005ac136c016b06b5005ac199c016b056d005ac1524016b06b1005ac1e3c016b06ad005ac03e4016b00ff005ac040c016b0fff005ac44bc016b0881005ac2d64016b0cd3005ac1b84016b03d108fa400d60042003580a5800d6132a0035839d800d614160035801e800d602a200358019800d6081a00358364800d60d9a003587c8800d61a8e00358373800d60d720035835a800d6006a00b587d4802d6016e00b5807682c2a006b0021001ac052c006b040d001ac0544006b003d001ac00cc006b0f91001ac351c006b06e7001ac1ae4006b06b5001ac1ac4006b06ad001ac00d4016b0c3b005ac053c016b0983005ac0514016b097b005ac1b34016b06cb005ac1b24016b0995005ac1cec016b0a0b005ac447c016b03fb005ac2c24016b0cad005ac3a4c016b050f005ac311c016b010b005ac4474016b098b005ac48ac016b10fb005ac4314016b00fd005ac03ec016b0101005ac08e4016b0067005ac30e4016b00a3005ac3104016b0357005ac0a14016b10ed005ac02bc016b08ff005ac40ec016b00b3005ac1484016b051f005ac2d44016b06a9005ac0f2c21f1) (ReplayFast.packedGroup 3 0x8a9001ec1a24007b03f3001ec0fdc007b0dad08aa400de0da200378369800de2142003788e2800de1a7200378865800de23b200378679800de223e0037820c800de07f6003784ca800de22da0037805b800de22de0037801b800f60326003d8454800f60d12003d81f9800f607ee003d86d684552006f11f1001bc265c006f0cf3001bc1b4c006f10a1001bc1b44006f0d39001bc4714006f116d001bc02dc006f06dd001bc1ad4006f06b1001bc1ab4006f0503001bc458c006f04fd001bc4764006f04b7001bc0fec006f0995001bc45bc006f066d001bc4474006f10cb001bc447c006f0419001bc00dc007b03dd001ec1a7c007b0ba7001ec15bc007b056b001ec0fcc007b0c39001ec2624007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf184c1803c60da600f18850803c60da200f1869c803c60cda00f1888e803c6238a00f18679803c6223e00f1820c803c60d2e00f18894803c622aa00f1860d803c6174e00f18647803c6205a00f188ef803c60c5a00f1805a803c6015600f1837a803c60a0a00f187fd84732016b0665005ac366c103500ab888f802ae178e00ab885c80cc2007b) (ReplayFast.packedGroup 0 0x3c623e2))))
def a14 : List (Nat × Nat) := [(24,0x1f20f106602400c2051), (25,0xf906602400c2051), (26,0x3880f906602400c2051), (27,0x38a0f907803300c20500270130040011), (30,0x5801fa0f9062830417008003081780a0020), (85,0x4001f20f407703981bc0d0067832819004e), (90,0x8003f41ee0f407783ac1c80bc), (91,0x1c508003f81fa0f9067833019204e), (115,0x32e07142fc11e07f03e41e20d5067830417007f03e817808203e018008003e011), (120,0x7142e00f907803601a00cc064019009c020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a90092c0fcc024b06890092c2a24024b06e70092c1ae4024b06b50092c1ac4024b06ad0092c0fec024b0bb70092c05dc024b10eb0092c3104024b04a50092c1614024b061b0092c17ac024b0c870092c1fbc024b02a3051b4045e03ca0117807c8045e022e012580998049611a601258093821c2022f0193008bc03e4022f0689008bc2e64022f0125008bc04d410e1011183478044603ca011180c98044601f20111836a8044608320111820b80446061601118348804460f7e011181f480446006e01118019804460826011180bd8044619da01118634804461152011183448044607e60111808b80446148601118656804460222012d8090804b60d7a012d8515804b60d72012d8724804b602ea012d8092804b613f2012d835a804b610e2012d8434804b61b3e012d86ce804b60d62012d809a804b6197e012d8205804b60246012d8933804b60c36012d86d3804b60546012d82f5804b617b60f528091c0dfc1cc501218347804860472012184f0804861eca012180bd80486189e011e8088c1a3c022301e50088c00dc022300330088c105c022307bf0088c1a44022304190088c0c2c022304130088c33b4022301930088c05ec022306890088c22a4022303f30088c045c02230a430088c32b402230a890088c31a4022302390088c040c022301010088c03fc022300f90088c3184022306d50088c1df4022309a90088c2fd4022301110090c165c0243059d0090c311c024306e90090c047c024306b50090c2b8c024309ff0090c0754024306b10090c0f14024304e30090c347c024301210091c0dfc02470e630091c3f340247040b0091c1364024706810091c15b4024709ed0091c324402470f4f0091c1624024706e10091c0f7c024706ef0091c0ca402470299041a404860d5a012185008048624ce012184c8804860ace012184f280486148a0121844f804860d520121829c8048607b60121887180486180e01218141830ea023f068f008fc08e4023f0193008fc221c023f0e3f065f404760e76011d8505804760d8e011d85848047610fa011d85de82882022f03f7008bc19b4022f068f008bc08e4022f01e5008bc064c022f013d008bc03e4022f0c61008bc0fa4022f040d008bc100c022f059b008bc048c022f0995008bc1ba4022f010d008bc39bc022f0dd3008bc045c023b081d008ec18a4023b0627008ec0464023b0c3d008ec12a4023b04dd008ec007c13fd01198347804660472011980c9804661362011987b280466189e0119844380466197e011982d5804661c7e0119865680466173a0c9a808bc048c022f0995008bc1cec022f0a0b008bc166c022f040f008bc045c02330b09008cc143402330887008cc3d94189d011782078045e0b36011780918045e132a0117839d8045e0de2011785d58045e110e0117843f8045e0d8e0117861e8045e13c60117872d8045e15c6011785b88045e0a32011782948045e0aee0117808b8046603520119808c804761ea2011d83718047607fe011d82d6804761176011d809c8047613ca011d82c181a3202330651008cc0e8c023306f3008cc1bbc023305a3008cc161c0271010d86ec804360762010d87a880436073e07c4807bc2ee401ef0dd303444038e0abe00e382b38038e0e120990801bc1064006f0417001bc00cc006f03fb001bc447c006f0cf3001bc4764006f06d1001bc1b4c006f10a1001bc432c006f0d39001bc4714006f111d001bc19b4006f00370071c1df401c7010d0071c03c401c711650071c456401c7098f0071c046401c707f10071c44a401c711550071c246401c704010071c0c8c01c711990071c0fdc01c700e3007bc473c01ef011d007bc03dc023f0193008fc1a24023f11e5008fc1b1c023f04bf008fc278c23d1011d8686804760d6e011d8359804760ace011d88da804760f9604968071c263c01c7073b0071c282c01c711590071c468401c70b090071c12fc01c704d30071c038c023b0e2d008ec13c4023b0867026f404660da201198369804662142011988e28046619e6011988b28046622b20119869c804660d22011986ff804660cda0119888f8046610be0119820c80466082e0119818580466006e01198086804662196011988ec8046607f6011981f9804660692011981ab80466063e011987a980466215a0119808c804760ca2011d86d6804760746011d81c2804760cd2011d84768047607ee011d81ac804761b86011d8451804760326011d808e8047e2342011f85578047e2156011f83638047e0956011f88ea8137a023b06d1008ec1b4c023b0d0d008ec1adc023b06b3008ec1abc023b10cb008ec4284023b11cf008ec453415f1011982058046622b201198368804660da601198686804660d6e01198359804662196011988508046623b2011986798046607f6011987a8804660f9a011981cb804660cc20119875980466236a0119808c8047601ee011d80c9804761152011d88f2804761d52011d825f804761c4e048e808cc3434023306b7008cc0f9c023311e1008cc42bc023302c10795403c60da600f18850803c60da200f1869c803c60cda00f1888e803c6238a00f18865803c623b200f18679803c6223e00f1820c803c6006600f181fd803c60fb600f188d8803c622de00f1801e803c6032600f180f3803c601e20119831b804661fae0119807980466015601198085804660c9a01198736804660c5a011982e0804660b860119808e80466102e011987a9804660232011f83e48047e0c86011f85568047e0662011f87ab82102023b063f008ec38d4023b065d065a404660cda0119888f80466223a0119831b804660c9a01198809804661fae011987c2804661aa201198325804661efa011986788430a021706370085c19b4021711990085c3d44021711730085c3a1c0217064507c2402ae0cda00ab888e802ae0ca200ab8647802ae0156010b83328042e0cd6081a8079c432c01e710a10079c47c401e706d30079c1b4401e70cf30079c456401e705070079c42d401e7048d0079c458c2299) (ReplayFast.packedGroup 3 0x12581d280496057a0125840e8049611fa012587f38326202370995008dc1cec023703fb008dc497c0237066d008dc431402370415008dc1b5402370419008dc188c023708db008dc0e8402370639008dc3a1c02370dfd008dc3eb4023702f1008dc496c09d5011184ca804461d260111862380446195a0111801b80446082e01118019804460d1e011186308044601f20111807f804460212011180c9804461396011184ff8044616e201118454804460d120111867c8044607e60111808d8044607ee011181e08044609fa01118088804960d8e012580928049e0a1e012784e18049e12e2012782758049e09de012782b58049e0aa6012786368434a024b11f70092c2654024b0cad0092c272c024b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6230093c19b4024f01930093c03fc024f0c470093c2654024f0cad0093c05ec024f01210093c047c024f08d90093c22a4024f0e510093c0ff4024f04050093c0754024f03f70093c0fcc024f04b90093c138c024f0c5b0093c0494024f060d0093c18f4024f05d1063f404960c4601258336804960ba601258315804961a5201258594804961ea2) (ReplayFast.packedGroup 0 0x93c1dcc024f06cb0093c1854024f09570093c1e2c024f06cd0093c1b24024f))))
def a15 : List (Nat × Nat) := [(27,0x1c507c83c01980900308138040011), (85,0x10007e83e41d60de068033c19004e), (113,0x63605b02a0082039), (120,0x38a0f90780330190090032018409c020), (121,0xe285001f20ce066032009c020), (123,0xd5e16007f02000c205c028013c08a020), (133,0x4001fa0f907503981c00d906403141820bc), (134,0x7f83f41f20ec07203701b00c9), (136,0x7141f20f00660300120080038018409804101f00c0040011), (139,0xa0833c100071030814009e04d02280c0040011), (140,0x1abc1e00c004001fc0da06403081780a004f02080f8060020), (141,0x7141f20f006603001760810380184098041), (142,0x1abc2e00fe07802000fc06c028013c08a030), (143,0x702357830010007f03701840bc05002080f8060020), (144,0xe046af078030010007f03201840a004f02080f8060020), (145,0x1f20f607a03601920a9), (146,0x3f41f20ee07203701b00cc06282f81760b7057829413e044), (147,0x1c40a083f41f20f0066031417608003f81c00c2050027813008203e018008001c004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17835c8005e0d6a001783588005e0d5a001784ca8005e0e76001785058005e1d26001782328005e188e001786568005e0066001781fd8005e15de0017892f8005e1b0e001780978005e094a0017800b80096187600258060800961882002582f580096004a0027843a8009e2286002788788009e0782002784dc8009e079a0027827e8009e06ae07fa8012c17ac004b06cf0012c1884004b0c570012c1b2c004b06150012c1e2c004b0a890012c1b9c004b06b90012c1ad4004b0c470012c0f1c004b00290012c00ac004b00250013c009c024f07b90093c138c024f05090093c1d5c024f038f0093c3c44024f0ee10093c049c0263036b0098c3d7c026303ad0098c3e14026306710098c43cc02630f450098c1834026302890098c28ec026306530098c0adc026310ef03ef4049e18ae012783678049e0d9a012782068049e120a012788bf8049e05c60127881d8049e0ece012781ed82ae2002f0033000bc32b4002f0995000bc1b24002f055f000bc1cec002f0a0b000bc2bbc002f03fb000bc497c002f012f000bc1294002f0e93000bc361c002f0c57000bc064c002f00fb000bc1b3c002f06cd000bc1b2c002f0a89000bc1b9c002f06b9000bc1ad4002f06b1000bc1ab4002f0465000bc311c002f0001000bc3eec002f0293000bc0f1c002f0c41000bc2edc002f0509000bc0dc4002f08c1000bc0f34002f02d7000bc2a7c002f09f3000bc138c002f038f000bc2414002f02e303b3400061df6000186e88000603260001807c800060d960001830a800060d92000182af800060f160001836780006151200018373800060d720001835a800060d620001835680006132a0001839d8000614160001874980006188e00018656800060066000181fd8000610e2000184f48000610ea000181e080006024e000185778000624be000186c380006072a0001809780006094a000187dd800060c4200018933800061882000186df8000618fa000185db80006147a000180008005e0d520017827e8005e0a120017800b804c60be2013182fb804c606e20131826c804c61dc60131848083e8a025f02230097c064c025f00fd0097c3cfc025f0efb0097c1b34025f0b950097c05dc025f0b6f0097c319c025f08cb04b64049e00660127877d8049e1ba20127807c8049e10ea012781e08049e10e2012781e28049e13d2012780c98049e0d92012782af8049e12ae012783bc8049e0d9e012785448049e0dce0127835c8049e0d6a012784ca8049e0e76012786238049e195a012781fd8049e0cda012787f08049e0c46012782888049e218a012780978049e024e01318098804d60fba013584bd804d602f601358090804d6023e01358454804d607fa01358202804d603aa013581f9804d609c60135809a804de1a9e0137809b804ee09fa013b8925804ee19a20ef6809bc19b4026f06cf009bc1b2c026f07ff009bc2ca4026f037f009bc3d44026f0833009bc0e94026f0fab009bc378c1995013581fd804d60fba013583c5804d60d9601358019804d610ea013581e0804d6151201358373804d60d720135835a804d60d6201358206804d60b820135809a804de09fa013783ff804de105601378594804de06fe0137833a804de207601378933804de0bda0c7a8098c1b2c026306150098c255c0263078b0098c188c026300f90098c00cc026308710098c19b4026300fb0098c03f402630a890098c1b9c026306b90098c1ad4026306b10098c1ab402630c470098c265402630cad0098c04c4026f0135009bc13f4026f0067009bc1294026f00a3009bc007c026f0c41009bc2a8c09b101358356804d618fa01358668804d618820135859882642026306cb0098c188c026300f90098c00cc026308710098c2a24026306e70098c1ae4026306b50098c1ac4026306ad0098c311c02630131009ac13f4026b0c7d009ac2e6c026b0c41009ac3e040949013380be83942026306cb0098c1854026303c50098c19b4026300fb0098c03f402630a890098c1b9c026306b90098c1ad4026306b10098c1ab402630c470098c265402630cad0098c019c026304a50098c028c0263001f0098c3104026304d90098c0d5c02630aa50098c02bc02630ef90098c3eac1a21012f8365804be0c2a012f879f804be1df6012f83c5804be0cda012f80c9804be01f6012f8544804be0dce012f835c804be0d6a012f8358804be0d5a012f84ca804be0a2a012f8623804be195a012f81fd804be07ee012f8344804be1146012f8465804be07f2012f80bd804be02f2012f80be804be1482012f80ae804be0a12012f84b5804be0972012f8633804be02c2012f827e804be00ce012f81ec804be1882012f8407804be0c1a012f8142804be0bda012f8323804be1a460c808093c1b2c024f06150093c1b24024f055f0093c1e2c024f06230093c03e4024f09e90093c19b4024f01930093c2a24024f06e70093c1ae4024f06b50093c1ac4024f06ad0093c2654024f0cad0093c049c025f05090097c04bc026303f70098c1a24026308a30098c0fe40263017d0098c29040263015d0098c12e4026301610098c13f402630b2b0098c31040263121f0098c286402630d23050a404be0d96012f830a804be0f16012f8311804be0cda012f8097804c60cae01318742804c6103a0131831e804c60ba2013181d3804c61226013187a9804c60692013181cc8358a025f07730097c1b2c025f06150097c3cfc025f0efb0097c1e2c025f06cd0097c188c025f066d0097c040c025f00ff0097c03ec025f0a890097c1b9c025f06b90097c1ad4025f06b10097c1ab4025f0c470097c2654025f0cad0097c04b4025f0cc90097c0f64025f05d30097c319c025f062b0097c31fc025f11430097c0d44025f0b290097c12e4025f012f0098c3d44026300670098c0e94026304a50098c207402630fe706c1404be0d96012f830a804be0f16012f8096804be1992012f82e9804be18fe012f83b9804be0c56012f81a8804be1916012f87ab80492025b063d0096c174418fd) (ReplayFast.packedGroup 4 0x180008004e132a0013839d8004e153a001382328004e12ae001387d98004e0a160013800b8004e1fc2001388628004e0a22001383678004e0c46001380198004e0ef2001383658004e0c2a001382068004e0472001380c98004e0206001380808004e01f60013807e8004e0d9a001385448004e0dce0013835c8004e0d6a001383588004e0d5a001386238004e195a001385008004e13e6001382848004e09c6001380098009e094a002780518009e1882002781428009e004a0027827e8009e145e002788768009e2076002780578009e1e6e002780598009e207e04d88012c2654004b0cad0012c276c004b0b5b0012c2d74004b0a410012c05b411b1001380008004e153a001382328004e188e001385008004e0a12001383678004e12ae001387d98004e0a160013800b8004e0c46001380198004e0d960013830a8004e01f60013807c8004e1512001383738004e0d720013835a8004e0d62001383568004e132a001386568004e1f76001380338004e18820013827e8004e0026002580b280096196e084a8000c2a74000304650000c255c00030fb30000c142c000300170000c3f84000305110000c00cc000300ff0000c03e4000306cd0000c1b2400030a890000c1b9c000306b90000c1ad4000306b10000c1ab400030c470000c27a4000300010012c04cc1875001783648005e0abe001781118005e0326001780808005e01fe0017807d8005e01f2001783658005e0c2a001785448005e0dce))
def a16 : List (Nat × Nat) := [(0,0xe205041f20f0066027c0e004c02080c0040004), (11,0x1c40a083f01f20f006602400e00610260104060020), (18,0x160078033018008003f81c00c2050026012408203e018008003a011), (150,0x1c4072033018a095), (151,0x1c08d5e1c40a082000fa06102800e004001d), (153,0xaa811e03f8184076037010007c01c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782af8005e1e7e0017877d8005e0d9e0017839d8005e188e0017800b8009607fa002582dc800960aa20025838580096004a009780138025e09c6009786458025e21d2009782678025e1be20097820a8025e248a0097892c8025e217e009781258025e218e009789078025e0742009787ba8025e0ce6009787bb81faa004f01030013c3bec004f06cd0013c023c004f0e330013c14ac113100258544800960dce0025835c800960d6a00258358800960d5a002586228009612ae002583bc800961e7e0025825c800961f4e002587ea80096170e0c40800bc2a24002f06e7000bc1ae4002f06b5000bc1ac4002f06ad000bc3114002f0a9d000bc002c002f06cf000bc1434002f0f65000bc1b94002f0995000bc3a4c002f073b000bc311c002f0097000bc2644002f10e9000bc2614002f0027000bc2a54002f0405000bc005c004b00250059c1b1c016707770059c1054016712590059c431c01670c570059c074c016710d50059c0d9c0a11009784ca8025e1d260097854e8025e0db2009780808025e0d92009782868025e1eca009783728025e0e76009782a48025e012e00b388be81dda012f0549004bc1b24012f000b004bc157c012f0957004bc1de4012f0109004bc040c012f0101004bc03ec012f0efb004bc1b34012f0a89004bc1b9c012f06b9004bc1ad4012f06b1004bc1ab4012f0c47004bc025c016708990059c227401670f4d0059c14e4016712310059c20f401670c410059c012c01670fd5025c4009e07c2002783588009e0d5a002786228009e0ef2002783668009e0d92002784c28009e2482002787d38009e150a083c8012c0f84004b09950012c3a4c004b0a890012c1b9c004b06b90012c1ad4004b06b10012c1ab4004b0c450012c2a74004b06d90012c1b24004b000b0012c157c004b09570012c1de4004b01ff0012c0424004b01070012c0414004b01030012c0404004b00ff0012c03f4004b0f3f0012c3bec004b06cd0012c1434004b0f650012c1b94004b073b0012c32b4004b00170012c1ddc004b0f4b0012c35e4004b059f0012c07ac004b07430012c1694004b09910012c448c004b08110012c223c004b05850012c43a4004b055d0012c156c004b04090012c15ec004b096d0012c2614004b08990012c2694004b0f130012c2f4c004b09eb0012c2a54004b08ad0012c4494004b05370012c14d4004b120f0012c071c004b0c410012c142c004b0ce9045e4005e0d92001780058005e0abe001784ab8005e0ef2001780848005e020a001780818005e01f60017877d8005e0d9a001785448005e0dce0017835c8005e0d6a001783588005e0d5a001786238005e0b52001782d98005e2152001782d78005e1002001782ac8005e1afa001782a48005e0d2a001784c88005e0a72001788748005e0eba001784c28005e23a6001787198005e1882001787ea812e2001701ff0005c0414001701030005c040400170efb0005c1b3c001706cd0005c1b2400170a890005c1b9c001706b90005c1ad4001706b10005c1ab40017050d0005c3d94001706e50005c265400170e930005c1cec0017098b0005c4524001703e50005c0004001706d90005c002c002f0c45000bc41b4002f0ff9000bc3fcc002f0aeb000bc484c002f0b1f000bc2614002f04d9000bc1054002f0ecd000bc1524002f10a9000bc35e40eed000b85448002e0dce000b835c8002e1316000b88a48002e07ca000b83a88002e0202000b807d8002e0d6a000b83588002e0d5a000b84ca8002e1d26000b839d8002e188e000b86568002e00160017837e8005e20ce001788418005e23060017861d8005e1e3a001782528005e245e04d88005c265400170e930005c4524001703e50005c0004001706d90005c2a24001706e70005c1ae4001706b50005c1ac4001706ad0005c143400170f650005c1b9400170c470005c32b4001700130005c009400170bff0005c002c002f0c93000b400960446002580ff80096082a0025889d8440a002f00ff000bc03ec002f00fd000bc1b34002f000b000bc3334002f00c106974004e0d92001382b28004e0472001380ff8004e0d9a001382868004e1eca001383728004e132a0013839d8004e195a001380f48004e048e001380768004e2072001383d88004e1482001385ae8004e138e001386638004e11120013858e8004e168e001382d78004e0b3e001382dc81dda000300ff0000c03ec000300fd0000c1b34000306c90000c2a24000306e70000c1ae4000306b50000c1ac4000306ad0000c265400030e930000c311c00030cad0000c103400030a9d0000c1194000300010009c262c00270fbf0009c3c54002711890009c2ffc002700ed0009c142c0027000b0009c3334002700c106974002e01f6000b807e8002e1e52000b8051834b200030a9d0000c1194000302390000c064c000300ff0000c2a24000306e70000c1ae4000306b50000c1ac4000306ad0000c26540003073b0000c255c00030fb30000c142c000300330000c005c00030fe10000c1444000310c50000c000400170c3b0005c05f4001709750005c383c00170c5d05ae4000600160001825280006132a0001839d80006153a000182328000612ae000187d9800060a160001800b800061fc200018862800060a2200018364800060abe000183bc8000604720001807d800060d9a0001836580006151200018373800060d720001835a800060d620001835680006195a000180008004e1f76001386208004e153e001380048004e0186001383d8825e2001709950005c1cec00170a9d0005c1194001709570005c3ecc0017050b0005c005c00170fe10005c4314001705110005c00cc001707790005c1034001701930005c040c001700ff0005c03ec001700f90005c03f4001706cd0005c2a24001706e70005c1ae4001706b50005c1ac4001706ad0005c311c00170cad0005c028c00170ccd0005c009400170c410005c12e4001704fd0005c000400170b7b0005c006c001704d90005c21a400170b2d0005c002c2075) (ReplayFast.packedGroup 3 0x17800b8009609b200258908800961dba002587cb80096099e0025852980096163e002580128025e0eee009781ff8025e1af20097820a8025e24b20097885f8025e218e0097879d8025e0742009787d58025e073a009787ac81f12004b06c90012c002c004b055f0012c255c004b07790012c0424004b01050012c0404004b00fb0012c3bec004b06cd0012c2a24004b06e70012c1ae4004b06b50012c1ac4004b06ad0012c311c004b009b0012c1dc4004b077f0012c16bc004b06950012c14ec004b12310012c20f4004b0c410012c012c004b0fd5025c4005e132a001787498005e1512001783738005e0d720017835a8005e0d62001783568005e188a0017854e8005e0db2001783648005e0016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa89000bc1b9c002f06b9000bc1ad4002f06b1000bc1ab4002f0c45000bc005c004b03e50012c439c004b0ed906d54005e132a001787498005e1512001783738005e0d720017835a8005e0d62001783568005e188a0017854e8005e0db2001780058005e03fe001780808005e0d9e001783658005e0d92001782868005e1eca001783728005e0e76) (ReplayFast.packedGroup 0 0xbc002c002f))))
def a17 : List (Nat × Nat) := [(0,0x1c40a083e41e00cc0380130060020), (5,0xe205041e00cc0380130080020), (9,0x1c40a083c019807f03c81c00c204c), (11,0xe205041e00cc0380130040010), (19,0xaa81c40a080c005e02d012008003e015)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29877d800a60052002b83c1800ae129a002b81e3800ae13e6002b8284800ae1276002b81e882302005309950014c3a4c0053000b0014c2a24005306e70014c1ae4005306b50014c005c005303c90014c48ac005300010014c1b64005300130014c1b1c005306cf0014c07fc005302230014c143400530f650014c1b9400530cad0014c44ec0053050f0014c0e8400530c570014c1b34005300ff0014c311c005300090014c1294005300fd0014c1de400530ccd0014c12e4005306cb0014c184c0053001b0014c1b24005300c30014c0f340053001f0014c13640053061f0014c157c00530efb0014c1e2c0053073b0014c0f7c0053009b0014c0344005302e50014c368400530ff50014c24ec0053029d0014c13f4005306e10014c3b4c14350009800d800260d9200098365800260186000984ca800261d260009800580026151200098373800260d720009835a80026002e000981e480026245600098000800260db2000982af800260ef2000980ff8002601fe0009807d8002601f20009807e800260d6200098356800260e760009862380026098e0009865680026247e000982858002621ca0009881c800260012002987dd800a600560029861d800a6130a002980148450a001306c90004c310400130d3d0004c00241719001b83658006e0d92001b805f8006e0186001b800f8006e09b2001b84ca8006e1d26001b80058006e1512001b83738006e0d72001b835a8006e002e001b81e48006e2456001b80008006e0db2001b82af8006e0ef2001b80ff8006e020a001b807f8006e01f6001b807c8006e01fa001b83668006e0d62001b83568006e0e76001b86238006e15a2001b82718006e1de6001b800d80136247e004d82858013621ca004d881c801360056004d86208013624ce0b8c800dc1b2c003706c9000dc02fc00370995000dc3a4c0037000b000dc2a24003706e7000dc1ae4003706b5000dc005c003703c9000dc48ac00370001000dc1b6400370101000dc007c00370779000dc1b3400370105000dc2b4400370ef7000dc2c7c003704d9000dc1b3c003704e3000dc0ae4003703cd000dc157c00370957000dc0424003700fd000dc1ac4003706ad000dc143400370f65000dc1b940037073b000dc129400370dbb000dc2d440037004d000dc310400370559000dc0f2c00370613000dc45f400370895000dc24f400370777000dc0f04003704fd000dc4184003707fb000dc36340037050f000dc36841da5001580ff80056132a0015874980056001600158544800560dce0015835c800560d6a0015800b800560792001589158005600020015836c80056044600158286800561eca0015837280056195a0015889d800560a1e00158364800560abe0015877d8005618f20015800f8005609b20015808380056020a001580808005601fa0015862380056010e001581e28005600360015800a803b60d9e00ed830f803b6079200ed8915803b60d9200ed82af803b60ef200ed879f803b60f1600ed8366803b60d9600ed8358803b60eba00ed8059803b6018e00ed8205803b603da00ed816f803b612da00ed8560803b60ab200ed85c8803b6132200ed877b803b60bea00ed8156803b6119200ed87d5803b607be07d48059c1b24016700810059c01f41ded008780ff8021e132a008787498021e0016008785448021e0dce0087835c8021e0d6a0087800b8021e0792008789158021e00020087836c8021e0446008782868021e1eca008783728021e195a0087889d8021e0a1e008780098021e0d8e008783648021e0abe0087877d8021e18f2008783678021e003e0087826c8021e0c3e008783bc8021e020e0087807e8021e1e7e008783c58021e0d9a008783658021e1972008785ae8021e138e008780f68021e1166008780638021e0aba008782048021e07b60087863a8021e05be008781fb8021e0736008787d583b2a003f0995000fc3a4c003f000b000fc2a24003f06e7000fc1ae4003f06b5000fc005c003f03c9000fc48ac003f0001000fc1b64003f06c9000fc157c003f0779000fc07fc003f0103000fc03ec003f00f9000fc03f4003f0efb000fc1b34003f06b1000fc1ab4003f050d000fc3d94003f06e5000fc1cec003f0c47000fc32b4003f0087000fc1294003f122f000fc007c016709530059c2dec016704b90059c1d7401670f010059c025c01670fb90059c142c016710e50059c31e401670ff70059c2d74016709c70059c07b4016708b30059c00940167055b0059c16e40167102b03bb4025e18820097851e8397a010f00170043c002c010f0a890043c1b9c010f06b90043c1ad4010f03c90043c48ac010f0c470043c2654010f073b0043c0414010f050d0043c3d94010f06e50043c040c010f107f0043c138c010f0c8b0043c3a4c010f00010043c1b64010f06c90043c157c010f07790043c088c010f01ff0043c03fc010f00fb0043c03e4010f00fd0043c1b3c010f06cb0043c1ac4010f06ad0043c282c010f0cad0043c48fc010f050b0043c4394010f00130043c44ec010f0ca30043c1b1c010f050f0043c3104010f03a10043c3eec010f0c3b0043c00ac010f03ef0043c40e4010f040b0043c030c010f0b3f0043c1424010f11b30043c3d7c1041002b8544800ae0dce002b835c800ae0d6a002b8358800ae0d5a002b87dd800ae1876002b84ca800ae1d26002b8005800ae002e002b81e4800ae2456002b8000800ae0db2002b83bc800ae01fe002b807d800ae188e002b807e800ae01f2002b8364800ae0abe002b891f800ae0a16002b8009800ae0d8e002b8367800ae0e76002b8872800ae03fe002b8111800ae0a1a002b87b2800ae0dca002b8656800ae2276002b8287800ae0742002b80c9800ae0d96002b8593800ae2286002b86f7800ae078e002b80158021e21e60087827e8021e0a12008781448021e055e10e28012c041c004b01030012c03e4004b00fd0012c3cfc004b06cd0012c1b24004b001f0012c254c004b0b7b0012c1d74004b0f010012c021c018d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6cb0014c1b24005300bf0014c007c005309950014c3a4c0053000b0014c2a24005306e70014c1ae4005306b50014c005c005303c90014c48ac005300010014c1b640053055f0014c0404005300fd0014c3bec005306cd0014c311c00530cad0014c31e4005300290015c3bdc00570ab90015c2e440057075d0015c1564005700470015c2b0412d9002984ca800a61d2600298005800a6151200298373800a60d720029835a800a6002e002981e4800a6245600298000800a60db200298009800a60d8e0029862b800a60d9a0029807f800a6188e00298004800a6094a00298656800a601fa002983bc800a6199a0029825c800a60d9600298364800a6017e002981e6800a60abe002984ab800a6020a) (ReplayFast.packedGroup 2 0xdc00240037000b000dc2a24003706e7000dc1ae4003706b5000dc005c003703c9000dc48ac00370001000dc1de4003700ff000dc03e4003700fd000dc1ac4003706ad000dc26540037073b000dc311c00370029000dc142c003710e5000d400a61f72123a800dc0024003704a5000dc006c0053))))
def a18 : List (Nat × Nat) := [(4,0x1c40a083c019809d0380130040017), (10,0x388141078033017c0b804b02000e0061026008003a016), (13,0x1c40a083c01980990380130040017), (15,0xe205041e00cc038013005a020), (18,0x2aa071028207603380f8070030016808003a011), (20,0x5d02aa071023c11c088038413809901f00c0040011), (75,0xba055408c0270130038010005802200a), (89,0x6340e200b004e007)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82918003e0a4a000f82948003e001e002f8215800be11e2002f8017802ee247a00bb8461802ee186200bb87dc81bf201370c45004dc1adc01370efb004dc114401370f03004dc011401370b03004dc48cc01370dd1004dc03f40137010305bd40116058e11488017c152c005f051f0017c1474005f03bf0017c1044005f00c30017c278c005f07750017c1afc005f06bb0017c1adc005f06b30017c1abc005f00c90017c297c005f06c90017c1584005f0f3f0017c3bec005f078b0017c1b3c005f06cb0017c0f74005f00ed0017c0114005f0c450017c4424005f0b050017c2bfc005f04610017c1ab4005f06210017c3eec005f06130017c17ac005f0fbd0017c2704005f06b10017c2c04005f046b0017c2c0c005f06b50017c0934005f12330017c43f4005f06b90017c03fc005f01030017c064c005f070b0017c1af4005f04090017c16fc005f0b270017c450c005f060d0017c00bc01370451004dc3c0c01370fc7004dc2f04013701c5004dc239401370215004dc1b9c01370305004dc0dcc013708a5004dc0d04013703f303ff400be078e002f835f800be0d76002f835b800be0d96002f8309800be1f7a002f887e800be0202002f8356800be0d62002f835a800be0d72002f82f5800be0d9e002f8310800be0d66002f8364800be0ac2002f8366800be16fe002f85aa800be005e009b83828026e0802009b837a8026e0bf6009b819d8026e017a009b81a98026e0ffe009b86b68026e0c72009b877881b7a008b054b0022c147c008b03bf0022c1044008b00c30022c278c008b07750022c1afc008b06bb0022c1adc008b06b30022c1abc008b00c90022c1b24008b05610022c3cfc008b0efb0022c1b34008b06cb0022c0f74008b083d0022c40dc008b0d8b0022c1ab4008b0a510022c3d1c008b00bf0022c1ac4008b07070022c02ec008b06b50022c3744008b06b90022c1b74008b01030022c1c2c008b07a10022c1af4008b03450022c23c4008b05bf0022c1c14008b02cd0022c011401370af9004dc3e4c01370275004dc06bc01370afd004dc201c013702a5004dc0f1c0137113905c040116059a004582088011601860045872d801160e76004583648011601760045877d801161ba2004580808011616aa004581a28011602560045808380116020a0045807f80116206e004584f180116019200458203801160ac20045879f801160d9e00458366801161daa004587ea801160ede0045824a8011601360045861f80116008a012785118049e0e7a012783b08049e1106012783d28049e0eee012780688049e078e012780178049e035a012783b88049e1a660127847c8049e0cf2012782d48049e054e012782538049e0cf60127845a8049e025206fc804dc1b2c01370613004dc1b3c0137061f004dc1b2401370101004dc2d5401370401004dc0d1401370109004dc1b34013703f5004dc3c6401370ed3004dc0f7c0137009b0093c1ffc024f09030093c23cc024f09fb0093c04b4024f11790093c0f340ff500ed8257803b608ea00ed876a8124a01930f8b07c84030e0db200c387c58361a00970efb0025c1b340097004b0435402fe0e0200bf8581802fe0d6200bf8356820f2011b071703994021e034e0087838c8021e0b2207a4801fc1b24007f01e9001fc01ec007f0d85001fc1584007f0f3f001fc00fc010f120d0043c031c010f00c9058c4013e011a004f879f8013e1df6004f82a08013e0e1e004f82bd821ba009b03e10026c0b2c009b0a470026c3a4c009b06b50026c1af40d71004783578011e1872004785828011e1fe607048015c15840057040d0015c44fc00570c590015c2754005701ed08d64007e164a001f83da827520037003f000dc2ddc00370e8f04b64005618820015861d800561a5a126e8009c324c002706cf0009c1b34002706c90009c05f42289000b877d8002e24560dd08004c1b34001306cb0004c2a24001306e70004c1ae4001306b50004c1ac4001306ad0004c265400130e930004c1cec00130c470004c32b4001300fd0004c03e4001300ff0004c002c001307790004c255c001300170004c0f240013122b0004c0004001306d90004c00240027001b0009c184c0027001f0009c1294002700290009c142c002710e50009c004c002b0ccd000ac1b1c002b04b9000ac315c002b0fb7000ac0a3c0029001f83658007e0036001f83098007e0012001f83678007e003e002b826c800ae0c3e002b84ca800ae1d26002b8005800ae1512002b8373800ae0d72002b835a800ae002e002b81e4800ae2456002b8000800ae0db2002b8364800ae0abe002b84ab800ae0ef2002b8111800ae03fe002b8082800ae0202002b807f800ae01f6002b807c800ae01fa002b83c5800ae0d9a002b8358800ae0d5a002b8286800ae1eca002b8372800ae0e76002b8623800ae195a002b891f800ae1f76002b82f5800ae0a16002b8872800ae1876002b8009800ae2276002b859f800ae0d8e002b8287800ae0a12002b8798800ae1546002b8306800ae17be002b876f800ae07b2002b8267800ae130a002b8529800ae15a20b90800dc00240037001f000dc265400370e93000dc002c00370a89000dc1b9c003706b9000dc1ad400370017000dc0f240037122b000dc0004003706d9000dc1b240037055f000dc255c00370779000dc041400370101000dc03fc003700fb000dc03e4003700fd000dc1b34003706b1000dc1ab40037073b000dc311c00370c41000dc006c0057123f0015c142c005710e50015c059c00570c190015c25dc00570ec70015c28f400570ad1077b4006e1512001b83738006e0d72001b835a8006e0d62001b83568006e1882001b86238006e094a001b86dd8025a001309950004c3a4c0013000b0004c2a24001306e70004c1ae4001306b50004c005c001303c90004c48ac001300010004c1b64001309570004c1de4001306cd0004c1ac4001306ad0004c311c00130cad0004c0024003704a5000dc006c00570c410015c488c005709b50015c013c224d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf83588003e0d6a000f835c8003e0d7a000f839d8003e0abe000f84ab8003e1b0a000f83668003e07a6000f891c8003e1f72000f82358003e21ca000f80bb8003e172a000f85b78003e173e000f8007800be0aba002f82a1800be115e002f83a3800be187e002f8512800be0412002f82c9800be14d609fa8007c05dc001f0d850007c3bec001f06cf0007c1b34001f06c90007c380c001f08c50007c0344001f075d0007c381c0efd000d81e0800360206000d807e80036188a000d8356800360d62000d835a800360d72000d835e800360e76000d8524800360d56000d821e800360db2000d88848003613c6000d83ba800360d7e000d835d800360d6e000d8359800360d5e000d836680036001a) (ReplayFast.packedGroup 2 0x3e0db2000f84f18003e0eea000f835f8003e0d76000f835b8003e0d66000f83578003e1492000f83558003e087a000f88848003e188a000f89198003e1df6000f866a8003e1c66000f86188003e0d92000f803d8003e0446000f80c98003e020e000f80828003e0202000f807e8003e0d5a))))
def a19 : List (Nat × Nat) := [(4,0x7102820f006601c0098020), (5,0xc681c40a00240082020), (6,0x7102820f807882400fa07801c00c005e0290100040012005), (7,0x1c407c03c412007d03c010405e0290100074020004), (9,0x1c40bc02000fe079030808003e019), (10,0x5d00e2030403c018), (13,0x70235782000c205e02d0140070037010007c032014), (15,0x6b108c01840b4037010007c032008), (21,0xd6217804001e40e2068030816806e029), (31,0xe201fc0f202f014807c03a019), (34,0xe203c41820af), (35,0x17e83880c104e00b0038010), (37,0x71023802000f807402800c), (38,0xed40c105882b40e002e), (39,0xe204a40aa0380120080032008), (67,0x21e07803801a40cc048009002800c004), (70,0x480110060024010005002400c004), (77,0x19783880f807882400f002e0100074020005), (95,0x19783880c00200070030010), (97,0xed61c407e03c40f0020), (100,0x1c407c83c40fa020), (118,0xe203f81f007e03c0070030010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43d0002c4424000b055f0002c255c000b06b30002c1abc000b0f3f0002c38cc000b0c310002c316c000b000f0002c0f7c000b00990002c023c000b0da10002c1d74000b10710002c0014000f00810003c001c005f094b0017c10ac005f04610017c2a84005f06130017c3edc005f028f0017c3b4c005f03cb03fd4003e0db2000f82388003e1ec6000f83668003e0d92000f83658003e188a000f83568003e0d62000f835a8003e0d72000f835e8003e0e76000f85058003e1e7a000f80068003e0db6000f87ef8003e1b5e000f84f18003e0eea000f835f8003e0d76000f835b8003e2466000f89228003e1716000f877d8003e19aa000f811c8003e020a000f87068003e0eee000f80c98003e0212000f80838003e0202000f85248003e0d56000f88848003e0abe000f84ab8003e1b0a000f81f18003e0d66000f82038003e1e7e000f8007800be20e2002f81ee800be00f6002f82a6800be1296002f83bf800be0ee2002f85a9800be129a002f8200800be1542002f8703800be080a002f8230800be0dea002f83ae800be0676002f829d800be11ae002f834a800be0776002f8107800be0456002f8116800be08d6002f8063800be13ba002f8024800be187e002f8399800be0f46002f80aa800be1622002f8452800be1152002f80ba822da001f06d90007c11c4001f0f630007c1b34001f06c90007c1b2c001f0c450007c1ab4001f06b10007c1ad4001f06b90007c1af4001f073b0007c282c001f0f3d0007c0034001f06db0007c3f7c001f0daf0007c278c001f07750007c1afc001f06bb0007c1adc001f12330007c4914001f0b8b0007c3bec001f0cd50007c08e4001f01050007c3834001f07770007c040c001f01010007c4424001f09570007c3614001f06b30007c1abc001f05510007c490c001f08990007c1e7c001f05930007c1b9c001f0b1b0007c1114001f000f0017c2f4c005f052f0017c14dc0eb9000f83658003e0c22000f80818003e1df6000f844c8003e0782000f83678003e0c46000f87ef8003e0212000f83668003e07b6000f82998003e149a000f86ba8003e23a2000f856c8003e0c16000f85828003e081e000f84888003e06ca09648006c1b64001b09e30006c1dd4001b06bf0006c1aec001b06b70006c3114001b12330006c3bec001b0cd50006c0414001b01030006c1ab4001b06b10006c1ad4001b06b90006c1af4001b073b0006c11c4001b0f630006c2924001b06ab0006c10f4001b11090006c1b24001b055f0006c3614001b06b30006c1abc001b06cd0006c1b2c001b0a5f0006c11d4001b000d0007c1114001f10710007c1844001f008f0007c2c84001f002f0007c38cc001f0c730007c003c00ab0c31002ac1bd400ab03c1002ac015400c311e30030c2f4c00c305a50030c0f6c00c307770030c35d400c303d906fa401560d9a00558047801560206005585908015618ae0055808480156020e0055808280156188a00558356801560d620055835a801560d720055835e801562212005586c28015613c6005583ba801560d7e0055835d801560d6e00558359801560d5e0055836780156078e00558297801560eba005588e8801560a76005585828015620c2005581498015613f60055846080156079a0a6c8017c1b34005f06bf0017c1aec005f06b70017c1acc005f10710017c023c005f0c570017c0424005f01070017c0414005f01030017c1ab4005f06b10017c1ad4005f06b90017c1af4005f073b0017c3614005f06af0017c3cfc005f0efb0017c1b24005f054f0017c2274005f08990017c28e4005f052b0017c020c005f0a6d0017c1c2c005f12250017c2f4c005f03cd0017c084c005f06f50017c0f1c005f06950017c0f44005f00610017c23041861000f836c8003e13c6000f83ba8003e0d7e000f835d8003e0d6e000f86228003e2466000f83668003e0d66000f80068003e20e2000f80478003e1df6000f866a8003e0206000f85908003e0446000f80838003e020a000f83568003e0d62000f835a8003e0d72000f835e8003e0e76000f85248003e0d56000f821e8003e2212000f83648003e0abe000f86c28003e0d5e000f879f8003e1c66000f86188003e001e002f8582800be2472002f88e8800be1f72002f8040800be0ebe002f8872800be1d9a002f829a800be16ea002f83a1827ea001f06d90007c278c001f07750007c1afc001f06bb0007c1adc001f06b30007c1abc001f0a490007c1aac001f043d0007c4424001f0efb0007c3354001f0e330007c30c4001f02230007c0424001f01050007c03ec001f0c450007c1ab4001f06b10007c1ad4001f06b90007c1af4001f073b0007c1b24001f055f0007c3614001f06cd0007c3eec001f0f870007c2bfc001f046b0007c4394001f09790007c082c001f0b3b0007c1a54001f055d0007c0154001f11d303ae400360db2000d84f1800360eea000d835f800360d76000d835b80036188a000d8919800361df6000d866a800360446000d80808003601f6000d8356800360d62000d835a800360d72000d835e800360e76000d8524800360d56000d821e800362212000d8364800360abe000d8359800360d5e000d83668003600f6000d80068003e112a000f82ad8003e0a96000f87198003e001e002f8618800be160a002f87dd800be1f0e002f857f800be08d6002f8872800be167609788006c1b24001b007b0006c297c001b04750006c315c001b04110006c1b64001b09e30006c1dd4001b06bf0006c1aec001b06b70006c3114001b12330006c3bec001b0cd50006c0424001b01050006c1ab4001b06b10006c1ad4001b06b90006c2924001b06ab0006c10f4001b11090006c157c001b09570006c3614001b06b30006c1abc001b06cf0006c1b34001b06cb0006c0034005f0e330017c30c4005f000f0017c2c14005f0fbb0017c3e1c005f02930017c2bfc005f0a750017c0264005f077f0017c2534005f03c70017c14ec005f06f50017c1a54005f03710017c2304005f040f0017c0b6c1895) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x586d78001613c6000583ba800160d7e0005835d800160d6e0005891980016248a000585c5800161df60005866a80016047200058082800161c1a000583bb800160202000582af800160d660005879f80016000a000782938001e0a46000782928001e16fe000785508001e16aa10708002c0f04000b06d90002c11c4000b0f630002c1b34000b06c90002c1b2c000b0c450002c1ab4000b06b10002c1ad4000b06b90002c1af4000b073b0002c282c000b0f3d0002c0034000b06db0002c3f7c000b0daf0002c278c000b07750002c1afc000b06bb0002c1adc000b12330002c4914000b0b8b0002c3bec000b0cd50002c08e4000b01050002c3834000b07770002c0404000b0a490002c1aac000b) (ReplayFast.packedGroup 2 0x3e0796000f81e28003e07a2000f802b8003e160a000f81b282152000f007b0003c153411290005836c8001608e2000587b1800160d9a00058364800160d9600058622800160d5a00058358800160d6a0005835c800160d7a0005839d8001614160005879e80016001a0005836d800161fbe))))
def a20 : List (Nat × Nat) := [(2,0x3880f807882400f00410178080020009), (3,0x94019407003701800bc052008), (6,0x3880f807882400fa07802080bc040010), (7,0x5d207e833417809000d805402000d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9381f38024e05f20093817a8024e0926009382438024e24a2009384e780122012303c90048c01e40123006d0048c01d40123000d0048c1e1c012310290048c1b540123002f0048c0da4012306d10048c1064012304170048c00ec012303d70048c1b64012309e30048c1dd4012305eb0048c021401230f990048c3e240123008f0048c0d3c01230bcb0048c30240123030f0048c0c34012309af0048c1fd4012307550048c1ad4012304150048c436c012303ed0048c4934012309870048c0384012309450048c03e40123121d0048c309c01230d5f0048c3464012303c10048c0a44012308530048c0f1401230d4b0048c28041115008f82f58023e1a46008f820c8023e1eda008f87a98023e1b4e008f814a8023e1c16008f802c8023e10a6008f85fe8023e0c5a008f83e88023e0bce008f835a8023e0c9e008f84118023e130a008f817c8238a010b0d230042c0da4010b062f0042c18cc010b02870042c4064010b03470042c3f2c010b09af0042c35ac010b03190042c213c010b00850047c0d6c011f033703fa402160832008585fe802160c5a0085835a802160c9a008584c28021605f208ea8041c348c010704190041c1af401070bf30041c300c010706b90041c4274010706b50041c1ac4010706ad0041c3104010700830042c18cc010b02870042c0d1c010b0fcb0042c3e0c010b0d6b0042c0d6c2361008386018020e1a46008381b48020e08320083820b8020e1ea6008387c48020e1c1611b0803dc0da400f70287003dc0d1c00f703170427401ce03e6007382d3801ce181e0073809c801ce0b16007382c68257a00c300c50030c257400c3053d0030c1c6c10c50049828c80126128a0049811c80126020e004982a9801260abe004982b58012622b600498371801260ca20049837980126178a004980f782b9a005f10290017c0f24005f00790017c01b4005f00750017c0034005f06d50017c1b44005f00730017c00ec005f03d70017c1b64005f09e30017c1244005f06fd0017c12b4005f04c10017c145c005f073b0017c1af4005f09a90017c2f34005f0bf30017c2fe4005f0c030017c26ac005f06b90017c25fc005f0cf50017c3db4005f0f550017c348c005f06b50017c1b0c005f06b10017c3cf4005f06ad0017c479c005f0a010017c0124005f0cc10017c1f94005f00590017c13b4005f03cd0017c0a0c005f02870017c264c005f0fcb0017c1bdc005f002f0030c369c00c30c6b0030c139c00c306db0030c0be400c307690030c36bc00c301f106b2401260db2004984f1801260dfa0049839d801260d7a0049835c801260d6a00498358801260d5a004988f38012607ce00498361801260a26004987b18012605420049814a80126052200498279801260dda0049837080126009200618030801ee09ce007b839c801ee013208768030c0f9c00c306d90030c278c00c306fd0030c0be400c302f50030c36bc00c304ed0030c494400c30aa90030c401c00c3020f0030c251400c30239044340126054200498279801260ad60049836c8012613c60049837e801260e760049835e801260d720049835a801260d62004983568012623ce004981f380126020a004981198012601be004980248018609da006184a2801860aa6006189298018600ae006186d78018605f204e6802cc189400b305eb002cc1f9400b30845002cc0a0c00b3026d068c4015e07a2005781488015e01b20057804c81b82009303e70024c1b64009305130024c3d8c009309e30024c1bf4009302f70024c3304009302f50024c36bc009302950024c139c009312510024c2aac00930aa90024c1bb40093020f0443400be0db2002f84f1800be0dfa002f839d800be17e6002f84d4800be12fe002f8289800be1ec6002f8368800be0e72002f835e800be0d72002f835a800be0d62002f8356800be23ce002f84d5800be0daa002f8601800be1eda002f81f3800be0d86002f8691800be1eaa002f85e6800be0ada002f8007800be020a002f8067800be01be002f8017801260092005782798015e00aa005782768015e05ee005786608015e1b5e005781e88015e24a2005783bd803d200ab056d002ac0f8c00ab03e7002ac1b5400ab079d002ac251400ab11d7002ac154c00ab0851002ac105400ab03d1002ac035c00ab0f5b002ac1f9400ab040f002ac0f3400ab081f002ac102c1699004981f38012605e6004986f9801261b5e004982768012624a2004982af803d2005f03e10017c1b64005f09e30017c1bf4005f073b0017c1af4005f06b90017c1ad4005f06b10017c1ab4005f11e70017c0f9c005f0d230017c0f8c005f00910017c024c005f0bdd0017c1d74005f09470017c0a4c005f02f30017c37cc005f00850017c1f94005f0daf0017c13b4005f03cd0017c07bc17ed000f8924821da001b06d90006c278c001b07750006c1afc001b06bb0006c1adc001b06b30006c1abc001b12370006c4984001b04910006c3eec09810005836c8001613c6000583ba800160d7e0005835d800160d6e00058359800160d5e0005800280036246e000d8052811aa000b0c450002c1ab4000b06b10002c1ad4000b06b90002c1af4000b073b0002c282c000b0f3d0002c1b64000b04710002c3d8c000b09e30002c1dd4000b06bf0002c1aec000b06b70002c48cc000b0a490002c1aac000b043d0002c4424000b06c90002c157c000b0d850002c1acc000b06af0002c3cfc000b0efb0002c1b3c000b06cd0002c1b2c000b0cd50002c03ec000b01010002c0414000b01070002c0424000b01930002c08e4000b000d0002c1b6c000b0fdf0002c188c000b0daf0002c4914000b0b8b0002c3834000b07770002c0014001f00070007c02c4001f10710007c1b9c001f008f0007c1544001f12430007c2dfc001f0bd10007c009c001f0c310007c003c005f06950017c103c005f020f0017c2bb4005f046b0017c25e4005f042b0017c3eec005f0b050017c4744005f00590017c150c005f00810017c2904005f0c3f0017c1e8c1149) (ReplayFast.packedGroup 3 0xdd705fe4024e1a46009381b48024e0526009386e68024e15ea009383f28024e05060fca8048c40a4012303c90048c01e40123006d0048c01d40123000d0048c1b540123002f0048c0da4012304190048c105c012303d70048c1b64012309e30048c1dd4012300910049c024c017705eb005dc021401770f99005dc3e24017700bb0062c1884018b0293042b402ee131200bb85e58023a012704850049c284c09110091836c8024607ae0091803a8024607920091803c8024600da009180068024620520091836a80246005e00918041802461cb600918368802460076009184f1802460eea009180488024e1882009382428024e0d5a009383588024e0d6a009386428024e1cb2009385f18024e2256))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc5814a803161ea600c5874480316068e00c581ad81fd201770bcb005dc348c01770369005dc106401770417005dc0a0c01770287005dc346401770fcb005dc3e240177) (ReplayFast.packedGroup 0 0xbb8691802ee06d200bb820c802ee190a00bb85e5802ee213a00bb805d803160fca))))
def a21 : List (Nat × Nat) := [(2,0xe203e01e209003c010405e010), (6,0x1c407c02400f0060020808403c018), (7,0x7402aa04b81c006e032018007c03001780b401c004), (23,0x1f00e003c0104042011), (36,0x74038b830016c08003f817809e04101f00ec06e030), (42,0x71428013a09b03901bc0c005f82e814009f047010407603701800bc05a02a), (43,0x55409d02e813e09d04d821007c03c01d80c805e004), (44,0xde056828013e09d04d026411c084), (48,0x13605b01d80e405a02b015007c03801b80c803c018), (57,0x1bb038a14e09d01dc0dc06702f014009e03e01e00ec06e00e), (61,0x3d81ce0e106b833c13e099), (65,0x6ae0e2838419e0a004f8274108018), (66,0x35807141f00e106b833c14009f04e826410802e), (71,0x35807141bc0dc06b035019e0c805d028013e09d04c824010802e), (72,0xf804f827410807802080b8042011), (73,0xe106783141760a004f8274132084), (93,0xd6065d0e2838419e0a004f8274132084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d0490400b6005e002d8814800b60792002d803c800b600da002d803a800b6001a002d836a800b60da2002d820c800b6082e002d801d800b607ae002d836c800b613c6002d83ba800b60d7e002d835d800b60d6e002d8359800b60d5e002d80168026618760099857e802662452009986d18026608ee00998356802660bd600998355802660d6200998690802660d6a0099835c8026617da00998642802661cb2009985fa8026617e2009985f18026617960099835e80266213a00998361802661ed60099879e80266013200d9825d8036617fa00d98899803661f1200d981aa80366062200d9870a80366082a00d984b4803661ab600d9836d80366096600d982b8803660ace00d9806b80366051a00d98145803661a3200d983548036601b200df871b8037e0e0e00df88f08037e18e200df87298037e020a07c0806cc0cac01b305e7006cc1b8c01b309ef006cc375401b3022309104035e06aa00d782f58035e1ad600d783cc8035e1a3200d783008035e1a1e00d780688035e0bd200d782f38211201a30f6f0068c0ccc01a30f67090d40266005e009988148026607920099803c8026600da0099803a80266001a0099836a802660db2009984f1802660eea0099801680266187600998356802660d620099835a802661796009987b5802660da20099823b802660d7e0099835d802660d6e00998359802660d5e00998914802660d56009986908026617e200998500802660832009985f680266190a0099884e8026617ea009982618026615fa0099801d8026607ae009983c98026606b6009983fa80266109a009981a380266082a009987a98026615ea009986eb80266064a0099825a802661a32009983708026601ae00998068802660bb2009982ea8026604a6009987b780266066600998259802660e0e0099876280266080a009982b38026601320ae4806bc1ac401af06b5006bc1ae401af06bd006bc278c01af0775006bc1afc01af06bb006bc1adc01af0289006bc177c01af0959006bc468c01af1221006bc3dbc01af0405006bc041401af0c970383403460db200d184f1803460eea00d1835f803460d7600d1835b803460d6600d1803680346005a00d1861d8034607ae00d1881480346079200d1803c8034600ea00d18006803460daa00d18017803460d5e00d1857e803460d5a00d18358803460d6a00d1864280346083200d185e58034617da00d1884e803461ed600d181ad803460fea00d181a3803461ea600d18192803461bae00d1868c80346019e00d1813d803460e0a00d185f88034608ee00d18914803460d5600d18690803460dc200d1857a80346096a00d1842680346082a00d1801d8034610b600d1842e803460c3200d1891080346096600d18081840fa019f05eb0067c2844019f090f0067c1804019f06290067c1894019f08150067c1e6c019f05df0067c2564019f0e570067c3d9c0f9d002d8017800b60792002d803c800b600da002d803a800b6001a002d820c800b607ae002d80168033e12b600cf83df8033e235600cf82f88033e0b9e00cf82e58033e0ed600cf80488033e1f3200cf87a98033e052a08528048c0a1c012303470689400b62052002d81e4800b600f2002d8036800b600ea002d8006800b60daa002d8017800b606d2002d8368800b60832002d801d800b607ae002d836c800b613c6002d83ba800b60d7e002d835d800b60d6e002d8359800b60d5e002d8691800b60106002d839d800b613ce002d872d800b61416002d8048800b607c6002d80168033e010200cf86208033e23ba00cf83568033e0d6200cf835a8033e190a00cf872c8033e17ea00cf85f88033e179600cf88958033e213a00cf839c8033e22ee00cf80678034607a200d1815080346052200d18244803460dc200d182b58034618e600d1804c8034601be00d183bd8034615ca00d1820a8034624a600d187bd80346201e0dae8067c0f24019f00790067c01b4019f00750067c0034019f04190067c1b64019f09e30067c1dd4019f03d70067c40a4019f002f0067c1b54019f00830067c0244019f00810067c3104019f06ad0067c1ac4019f06b50067c2f2c019f0c850067c4274019f0d230067c0da4019f0cc10067c1f94019f00cf0068c1dac01a30ec30068c0d6c01a308e10068c19041f0500cf836c8033e07ae00cf88148033e079200cf803c8033e00da00cf803a8033e001a00cf80178033e0daa00cf80418033e012200cf80408033e1a4600cf81b48033e198200cf82438033e1d5e00cf83f28033e07c600cf84f18033e0eea00cf86208033e0d5a00cf83588033e0d6a00cf85e58033e22ee00cf872d8033e0da200cf86428033e1cb200cf839c8033e083200cf884e8033e225600cf85f18033e005a00cf839d8033e141600cf879e8033e007600cf88998033e082a00cf80638033e05e600cf82498033e139e00cf80678034607ee00d181ae803461f3200d1836d8034612d200d18102838ea019f09cf0067c1dd4019f06bf0067c1aec019f06b70067c1b04019f086d0067c3e0c019f0e750067c3d4c019f06fb0067c0c7c019f03210067c26b4019f06090067c1814019f08390067c07c4019f0e770067c155415cd00c783588031e202a00c7808284882010303e30040c1b5401030d230040c0da4010304190040c105c010309e30040c1dd4010305eb0040c024c010300bb0040c1ad4010309890040c1ac4010306ad0040c41a4010300c50040c3304010307e50040c0164010309870040c0f34010302830040c0a1c01030bdd0040c346401030f990040c3e24010303c30040c214c0103026f0040c436c0103075d0040c0204018f08c90063c033c16c500c581b480316052200c5868c80316050600c580628031e069e00c781868031e0c7200c783978031e0eaa121a8062c348c018b03690062c0a44018b0d190062c0a0c018b07e90062c0a54018b00930062c4704018b0f530062c0d1c018b09af0062c1cbc018b084f0062c2144018b03af0062c1fcc018b0abd0062c0cf42435) (ReplayFast.packedGroup 1 0x3b836c800ee13c6003b83ba800ee0d7e003b835d800ee16c6003b85fb800ee0dfe003b80f8800ee05e60dae8001c000c0077))
def a22 : List (Nat × Nat) := [(1,0xa0811806e02900b004401c007), (22,0x1f009d03c0104042011), (29,0xe7e63509b03e017e0b604f81e00ae04101f00dc04c016), (64,0x76a35787141c20c0050027c13a099042010405e011), (72,0x1c20d7050027c132088), (98,0x70833c18a0c0057028013e09d04d8264108045), (99,0x76a2fc83001740b604001b808203e01b80c005e00e), (103,0xe407083781a00cf066832814009d04c8230110087), (104,0x3901bc0d006783301940c605c826411c084), (107,0xe407083781a00cf066032418c0a004e826412c084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2364 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2364 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2364 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2364 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2364 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2364 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2364 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2364 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2364 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2364 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2364 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2364 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2364 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2364 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2364 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2364 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2364 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2364 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2364 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2364 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2364 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2364 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2364 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2364 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2364 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2364 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2364 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2364 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2364 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2364 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2364 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2364 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2364 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2364 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2364 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2364 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2364 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2364 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2364 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2364 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2364 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2364 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2364 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2364 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2364 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2364 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2364 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2364 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2364 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2364 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2364 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2364 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2364 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2364 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2364 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2364 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2364 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2364 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2364 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2364 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2364 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2364 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2364 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2364 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2364 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2364 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2364 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2364 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2364 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2364 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2364 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2364 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2364 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2364 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2364 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2364 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2364 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2364 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2364 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2364 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2364 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2364 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2364 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2364 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2364 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2364 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2364 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2364 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2364 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2364 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2364 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2364 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2364 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2364 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2364 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2364 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2364 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2364 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2364 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2364 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2364 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2364 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2364 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2364 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2364 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2364 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2364 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2364 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2364 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2364 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2364 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2364 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2364 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2364 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2364 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2364 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2364 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2364 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2364 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2364 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2364 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2364 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2364 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2364 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2364 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2364 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2364 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2364 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2364 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2364 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2364 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2364 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2364 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2364 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2364 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2364 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2364 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2364 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2364 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2364 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2364 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2364 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2364 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2364 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2364 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2364 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2364 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2364 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2364 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2364 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2364 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2364 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2364 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2364 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2364 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2364 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2364 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2364 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2364 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2364 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2364 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2364 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2364 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2364 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2364 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2364 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2364 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2364 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 19, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2364 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10771) : outRef i%2≠0 → outRef i/2<2364 ∧ newAt (outRef i/2)=i := by
  by_cases he0_84 : i<5376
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
      · by_cases he63_73 : i<4672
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
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
        · by_cases he73_78 : i<4992
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
          · by_cases he78_81 : i<5184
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
  · by_cases he84_126 : i<8064
    · by_cases he84_105 : i<6720
      · by_cases he84_94 : i<6016
        · by_cases he84_89 : i<5696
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
        · by_cases he94_99 : i<6336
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
          · by_cases he99_102 : i<6528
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
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
      · by_cases he105_115 : i<7360
        · by_cases he105_110 : i<7040
          · by_cases he105_107 : i<6848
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
        · by_cases he115_120 : i<7680
          · by_cases he115_117 : i<7488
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
          · by_cases he120_123 : i<7872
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
    · by_cases he126_147 : i<9408
      · by_cases he126_136 : i<8704
        · by_cases he126_131 : i<8384
          · by_cases he126_128 : i<8192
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
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
          · by_cases he141_144 : i<9216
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
      · by_cases he147_158 : i<10112
        · by_cases he147_152 : i<9728
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
          · by_cases he152_155 : i<9920
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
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
        · by_cases he158_163 : i<10432
          · by_cases he158_160 : i<10240
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
          · by_cases he163_166 : i<10624
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10771 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10771 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10771 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10771 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10771 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10771 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10771 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10771 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10771 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10771 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10771 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10771 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10771 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10771 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10771 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10771 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10771 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10771 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10771 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10771 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10771 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10771 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10771 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10771 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10771 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10771 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10771 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10771 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10771 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10771 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10771 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10771 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10771 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10771 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<10771 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<10771 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 60, newAt (2304+i.val)<10771 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2364) : newAt i<10771 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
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
          · by_cases he7_8 : i<512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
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
      · by_cases he13_15 : i<960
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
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
          · by_cases he25_26 : i<1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_32 : i<2048
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases he30_31 : i<1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
