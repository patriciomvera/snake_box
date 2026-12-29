import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x590163f045411458a1622044161b5864e1837c8df40004dfc919a45c914644290b4ab04210abe916e450910488c3d088a1913e440127a43f0c290a20c2509e0c1d09c0c1909b3da81983d881963d801953d7c69e29286222f8c6532788ccc2ec4add0eac2fa06344a912642d712243af else (if page < 2 then 0x930e47291ae46291213974e653a24e613a15fc93a45fd58ae928a47191aa461915e4474819203485920448612054869215485d14f453915c5bd514d5bd11595bcd06a41a507341b907041bce2d38bd7625a3168b1c3d6dd91a245f11dc47d11ec478588d6a00a256160a2160e0689649 else 0x6edded66ed5ed37b49bb46d35e1d6ae1ab77851ab66ad5e117841ab46d19c3c6cddcab6cd1cb772a9ca57291a9d70f5c4570edc3570d1b946e4db8e6cfdb3e6a4da926a3a4c8931e4c592ee4a591d246d919245a912a4c6931247391b2463916644951f9480523581751fd48c52458c6)) else (if page < 4 then 0x713a2898af5b5f8a1db5d8a162846d7227e89f563158e162e7e215f957ed5f657dd5ff57e15fa57f1f6f8469f608631f668445f69845a18350e143d82cd3374cfdd9d75a60da760210d762e0698341bce6f2e0a86b39acd6b29cb87879cb172c1edc72d1cb37861e1772b9c437b6dbb8 else (if page < 5 then 0x89be26c89c226d89c627389d63678da636b87fa3628d8e3548d62196865619c8d2e12984c23998e9a10083f608d8b3231d8c7df307d01f2f8bd9f3c7cba2f47cedeb07ae5eaf7addeb68d0ddb576b9dad8af9db176c22ee76cddb28c0ddac76bd7255cb9cc97145c508a39c4f8a3228b else 0x4c4d1094370ffb3f18fba3ae4eb73a40c9c3220b992e60b932e34b5b2c689a825c07a71db876d132159e89e960d64f192d64a5917644d902638d8d2631d8bc62bd89860f1828606d8095fd97ad5bd96994ba922142c50743de8f203904d162bcc8de12e03c10c58291069011989aa26b))) else (if page < 9 then (if page < 7 then 0x3af98c53af58ad62a988f622caf22bbd6af2bc5815237164c5fad6261f407c760647c65fb8f1f4ba4f174b90f0e39787a31d8c7560b602d60b482c40afc167055c10603c80da033e507940d8556151850613d84d5c056ff5b1d6c359b9662596d658595541c506d41a504140b4c8131e else (if page < 8 then 0x8d163328cb99fd8895f2383921e18731e9f820617f773ddf17ff1de577adff877aa16f77a61697771bbc6ee5ba86e95ba26e5db956e49b8c6af1ab96a95a966a51a916a31a4c68c9a1f6849a99684d9104ba1909641990542b50b05ac90ae5ac18c23de56513de0f773c6962c58ad62a else 0x64d2506940650093e24f793d24f393ca4f193c24ef93ba4ec00e5e95724a1a72ad60c0724e3028bf62c984a8abf8ae4f3849c125a77ed4705a0a0b98e9e2da8e8e02c80ae39a8e5e3957fe62988a5e2968e6238d8e25eea7b9dee98d822d87ba235e8d71e2c78ae2a878aa3448d0a292)) else (if page < 10 then 0x616db4472680336ff525b73d1bde703196f68a591c44c96fc48396c149754b961e50775dbdbe43a298db2aad4ff4499bf762c515593e977048207336a91b766a0c00f00348284d451c74461009511d8665ee57472e7c9b8629588960397cf5f396d963f58bf62f805459f1925649993b else (if page < 11 then 0x7eca14e854a1506bee23e890224171c5c657199c7e6509a876c322b180e60378ab5cde8b81c1270399676599b066dfe2698d91f7645625044e6c04e4ecdf8f6a85dc176dc565798514701d220f52793e18749149473dc096ee904822e19437ea141f2adcb0841c96f061e24fd4b31012 else 0x4f6d50053f94c452ec44a3b48eec0dd423308bc37c4f5d4f753e527949c927311084587189a436885d737069fb56bf9dc469aa103782dfb46fcdbed841a21f6c39b1a6e1a1bf86f581c7b2e23d887a22078f62b06bdc23a5fe9eee7bbe2de72383877eddfb06b9dad86f7dad76b79fae)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3d053c50c3da6168d160183cdea63cd583d51cd48a08d8ecf3d490902b5c8b684f5b0205b9ac97af5d2668b54846fe9baa4f7de5a6f95a3a7619b156ea5d1887b5c797255af60e0e26585ee17a69f1a7e6e05a8085e5b756dca1db8d6a1d98761a7669d59bc8cb13d34999d8e0c10eef else (if page < 14 then 0x1f51df71cc54e53b2e5024db00625bc9c7b61d878201917ae7950ec91f5590b94154eb61cd7b35efd75e0e3d4837931dcb73bda64626d7bd5d7184045c17485b6911a402d749619580f5125353472567e5ee8f94611180a5ae96bb0c4172b5ef1fd952f61fb4e7235373e91e82b00457 else 0x56bddf508f538c64bd8f614709a963d1b074c852d93b3089f3b9806a221c42511a404f429c37f51851e2518d381417c2347e5d3a3510dd82482dd2c4d0599b6fe52124df98fa51ddce63ced8773828ee9114e4fe3b287d64dd54745f0823c3dccf726aad864539175d61fe00d5981661)) else (if page < 16 then 0x768daf44845897625811c85de33a4b5024d01e1d354d552ce7184384516cf96482904e3dec10974adc8573f1d3e6eb92417f4606648315e586bc0a380cd87c08e11f049d97f911690816e348a53d3500e0c9912e4201f64223d03e4209bfc229139d47a93944185d167db4b8f7c05a15 else (if page < 17 then 0x6178cb22e84e5b39721336539f757e29b142b11c9f6ab9ce421e9035666590c0de078d6dc08a95f99023790dadf6bbdb087af14a784d13d549a13638ab8e0f3d0df9622418995d5471b8e5125c046943b69894a54f61fe37f55b6c7f361da52b502b5d417df751038148415a17e250b2 else 0x47f8efa6b11abe45513793805c7c5e510656baa09a7221be74f20e9b537d847798da4e3b45e034dfe21174e58fc4df011611f98747fb21727b41ee566f9a52019d92e497a21c8be0aaa7f4a19a4744bee7e39dc20196392018c0b14804e14480844b0e1a1a5238c8fe2e785ba32789ba))) else (if page < 21 then (if page < 19 then 0x66cdb31472999371bd96169b5b30664199471659921d5199171799456c0db9b63457958cfdba158094f35f054e253d14ee5a6213949393c6496447a76112626d8e17353a0451680d74a41c4f303c8583f80b4e04380ce027b19a2f3870e285d00e056fc8dff5c25a2c3848e0610ecef9 else (if page < 20 then 0x1159b8a3d21b6b4111a2a6c3ce216abdbbd389948538a4df5070834a0d85c046f74e1e48e99313894e0c02c1af22fb4e1749a5956389dd0637dce20380197f71c17e737d8e0950c4e082278e1571680fe38a8f713840e1f8964e1b47a537865a1c004915ca86b7196966b5be68ca5b67 else 0x47814e30ca023711a9c631180ef008f8f314dbd37666919d5477d32e4068ac33d1e23b0c9c1be3cc816c06fd76c493d0628754abb4e490323b81c08478d981484d2143dd15f366a501151c95cb5d615b156c15f471e139e6149924793d8ef6894ca52e5d851615806801a50281cd1457)) else (if page < 23 then (if page < 22 then 0x6eca212766c46f775573247353b8495d74661260c45f799f258cc4475d1411850b97cd492592248e1b1b7061c6c7db9d1e089d5e6498104662a1d2248ee4fb4e35845721e388389118c067189c4299b716e61e7c6e65e4712f502901611d45c7913640420092b0523e412c45d1170ac2 else 0x7e023138cfa34e8495ea77dea3278e1650874a1c327445a23767dda750bc7d739b534a8624e13420d1e53e6ddf67cd515b7ab9486499408d49440af44c4e1d6ae994b386905e65b5a9a6a6d32f6aa15f01591c7f71b943679cdc7a7e1d2393d017e473b133e6699c1e516146263e62e1) else (if page < 24 then 0x6631c732ac406b66a9d1544dd881620999a3845d056775d4087921a266099db5c5972f863e0d667317367aa194c75bd98b663598a66213566765ea57e6e11d54062f27ce9c0676fdeb800be1687c29db98cae077708e12c71f5dc867d99d07dfe30678a622b6395904640d8e78e1a307 else 0x942c03c0e383740e35a3650dc69c388809d21e4ded895cece50e8b877c0db6a4cc196c5ca1a56)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x7f81ab36345aec4cb94643d99ed85dc657b95ece0295ee57b6340ef766792434998f1402f135a3c1136549200b57439a250000e0301c199f02b04347dd59b26790e0149300ba47d526f69d9a0138b806167059d466d560902b99be69adcd03888e4402b61d7387d9eb01f94c038e4e42 else (if page < 2 then 0x72adcaa95ee57b3da446c95ee57b0254747498a57b7c0a57b734515695ee57b95ee57b95edc2c4e7538595ed26b48b59e848fdf1095ee57b72c1eb622ce57b95ed60895ee57b79ee57b95ed06676d1a2201e59b966f257b691447d75953b010d405c2b14eec95ece30767657b6700066 else 0x95ee57b491657b95ee57b625257b95ee57b95ecadb95ee57b95ec0bf95ee57b738257b95ec390414257b66c4e4395ee1e072e257b95ee27d66cc46b95ee57b72b19ba95ee57b95ee57b38f657b499e57b95ee57b95ec8ba753d9e687959957339ffa7ba257b95ee57b6809cb269d503c)) else (if page < 4 then 0x95ee57b95ee57b496e57b95ee57b01a806d95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95edff695ee57b95ee57b95ee57b95ee57b95ee57b95edf7274d257b95ed61711b447495ed8c8703657b95ee57b else (if page < 5 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b112a57b95ee57b95ee57b95ee57b95ee57b95ed20e95ee57b95ee57b95ee57b else 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b))) else (if page < 9 then (if page < 7 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else (if page < 8 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b)) else (if page < 10 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else (if page < 11 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b22e257b95ee57b95ee57b95ee57b95ee57b95ee57b else (if page < 14 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b)) else (if page < 16 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else (if page < 17 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b))) else (if page < 21 then (if page < 19 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else (if page < 20 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b)) else (if page < 23 then (if page < 22 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b) else (if page < 24 then 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b else 0x95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b95ee57b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x33813c092047ae04f024811f140ca045002e2815408a005c5032815408b8a055026811714092045002e28194092045c502a812408b82081020808704082031010e08104072021c102080f40438204101f8086761379d84be7612d9d84a67611f9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9b84be6e12d9b84a66c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005a5e12d9784a6f015809c01f2d094eb01780ac017ac07602f015f602f015802f580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015e701b80bc04fb80bc04e007ce037014809f7014809c00f9c05e029013de029013801f701780a404f84082021008e1020808403304042019008e1020808403b0404201d008c101080740338408202100fc1010807c03b7404201d00dc201d00d8036d80ec03600bae03700b801f7813c05e00f9e02f00f803e780bc01e00b9e02f008803e680b403a00d,0xbbe0b900b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e0918090208ec08d608c0085c07f80794077e0768075206ee068a0626061005fa05cd05b70589055b052e050004d304a50478044b041d03f003c203950367033a030d02df02b102830255022701f901cb019d016f0142011400e600b8008a005c002e0000) else (if page < 2 then (0xbc85c6f213bbc84def212fbc84a7b819c0ae037fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067b8853ee213bb884dee212fb884b6e2129fe06f02780bf7819c09e02ffe06f03380bf781ac09e02ffe06f03580bf881bc09e02ffe07103780bf881bc0ce02fe206f03580bfe81b409a02de206d02680b7e81c40da02dfa0710368137681ac09a02dfa06d0358137881b40d602de206d0358137c81a4092029e206902480a7c81c40d2029f206903280a7c81a40ce029e206903380a7081640a2021c205f0288087f817c0ae04ff205902b8127081640ae049a204f02480478814409e04da784de9e12fa703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ea703380dc05e027812808c00eda05d0268116d813c09a04ba20490228026c81440920459204702280268812408e045ae04f023801f3815c09e047,0xb200b0a0af40ade0ac80ab20a840a560a2809fa09cc099e09700942091408fe08e808d208bc08a6089008620834080607d807aa077c074e072006f206c406960668063a060c05de05b005820554052604f804ca049c046e0440041203e403b60388035a032c03160300029c023801d401700142011400e600b8008a005c002e0000) else (0x5d827c13608bdb05d82741377609d04d822f6c13e09d04ddd827c13a09b9f04e826c117b209904b82275c16e09f04beb827c12e087b704f825c10fae0b704c825f5c132097043db826412e087d704f826412f6e09f04c825e7c132097043e882c4122089d1058824411ba2091046822744162091047c8823c11a089cf057827c11f9e0af048823f3c13e091047d7827c12208f9f048823c10fa20cd04882373415a09d046e682b412208dcd04e824411b5a09d04882373413a08d045d6827411a08b9d0488234117920990488226a4132091044e48264112087a904c822410f32091044821efe17dbf85e6fe171bf8586fe14fbf84eefe137bf84befe12dbf84a6fa179be85c6fa13bbe84defa12fbe84b6fa129f606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f606b,0xa0f09e009b109820953092408f508c6089708680839080a07db07ac077d074e071f06f006c1069206630634060505d605a705780549051a04eb04bc048d045e042f040003d103a203730344031502e602d002ba02a4028e02780262024c02360220020a01f401de01c801b2019c018601700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x66832c18a08ddd066832c18bc20d90688327a41920c5044f483641920c5d10648314113d20d10648317641a20c9062e4831c18a089d9064831c18ba20c906383179418a085022ea833418a045c9062821408b0006082f81780b80580282020c10588106020c105c8107041720b1020e082f416204180830417e041c105f82c4083820bf05c81070417e0bd020ff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15f820bf05d827f0417e0bb057e082fc1760b7be05e02ec1640aa04d00ebe817c0bc05d82c813403afb05d82cc1577c0b805b82c814c09601b7b02f81700b7059025806de20c10588247041620a9048f883041620adc105882b4123e20c105882bf041620af048e082c415e0a9c105882bc15b760af055822ebc15a0ab045dd82bc15a0abe7057829c10f6e0af053821ebc1520a7043ef82fc13e08fdf05f827c12fbe09f04b823efc13e097047ef82fc13e09bdf04f826c11f7e09f04d823f7c13e09b04bdf827c1360979f04d825c11fba09d04d82376c17609f04ded827c13608b,0xc870c580c290bfa0bcb0b9c0b6d0b3e0b0f0ae00ab10a820a530a2409f5099e096e093e090f08e008b008810852082307f407c5079607670738070906da06ab067c062605d005a1054b04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x2020f90788306020fd0708306020fd0788306020ff0708306020ff0788306020ff07c8306020ff07e8307f41ea0ed06ec041fa0ed06ec041fa0f506eff83ec1b60bbff07d83ac1b7fe0fd07d836fe41ea0e906cc041f20f506cff83dc1ae0b7f907b835c16ff20f707382dffc1f20f706bff83bc19e0afff07883bc15ffe0f1077839ffc1e20ef075fe83c41da0adfd07683ac15be20e906482a7e41e20e9064c041c20d9068c041c20dd068fe837419a09dfd070837413bc20dd0668277f41c20dd066fe83741b609ddd06d833413bfa0dd06d8337841ba0db04efc8364192099f90708364133c20d90648267e41b20d704cf083641ae099f907083641afe20e10688247c41a20c9048f08344192091f10708344193e20d10668247841a20cd048f883841a20cdf1068833c123c20d10678247c41c20d1067e8833c192091d10678334123bc0d0067832818c08e0277703781a00cf065023809dde0d1067823fb419a0c5046ee833418a08ded06e833418ba20cd0628237b41a20cd062ee834419a0c5,0xc1a0bea0bba0b8a0b5a0b2a0afa0aca0a9b0a6b0a3b0a0c09dd09ae097f094f092008f108c2089308640835080607d707a80779074a071b06eb06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f5019f0149011a00eb00bc008d005e002f0000) else (0x1c00ce05b018009c036fe07002b00fc0600167002e815806001d00b3f81c00a803f0180051c00ba0540180074028e005b02a00c00360147f03800fc060011fc03800f0060011f002d80c0036011fe038013c07c030007be019809e03c013003dfc09c03f01cc039f009c03c01cc039e009c03981c0039fc0e004e01f80c001ce005d02700c003a00e7c02700f002300e7f038013007e03000638017409803000e8031c00b603000d8027f009c03c0070027e009c0380070027c0090030004c0219e0c5060813c08a041e283138a044ff03ffd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065df02fee81776c0b7b2059d702be881473409b92049b3019d780beac05752029a7013d28096840433e01f9b00dcb805e3c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41c20c1,0x9c90980093708ee08a5085c081307d7079b075f071606cd06910655061905d00587054b050204b9047d0441040503c90380036a0354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b0019b01860171015c01470132011d010800f300de00c900b4009f008a0075006000300000)))) else (if page < 9 then (if page < 7 then (0x6b011f3035e7011f3033eb033eb032e7032fb02d806ed812c037ec0b604bbe05b00dfb02f816ef815c02f640ae047be05902bd902a81179804ed804f9816eb804ed815fa8097a80cf3012f6037019da029012ce023cc027b009dc0272c01e00bac01e00bd803c017b006802fc01a00bb803c00f7004801e2809400b1402a0058a00d002c50048017a01cb78b1c0ff81c007e0398183f01c007c0398183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307f038019c07e030013be01c00ce03c018009dfc0e006601f80c004cf007003300e00600267f038019007e03001238019c0c80300138091f00cc06401e0098048f006603200e004c0247003301900600260123e01c00ba03c0180075c00ba0398180075e00e005d01c00c003ae006702e80c004e01d70033017406002600ebf81c00b603f018006df00e005b01e00c0036,0xa430a2f0a1b0a0709f309df09cb09b70996097509540933091208f108d008af088e087a08660852083e082a0816080207ef07cf07af079c07890777076507440724070506e606c806a9068a066906480627060605ee05d6059a055e051504cc0483043a03f103a8035f031602cd0284023b01f201a9016d012400db009200490000) else (if page < 8 then (0x36c1afb60d5d706af203501980c80628213f41820bdc105e82770417a0adc105e82efe41820b9c105c8267041720a9c105c82dfd01780b80590290129ea095f5052d28256f412b7a0a5b904afa82cecc12b760b7059ce826412b9609b045d5826c1179608f045d5823c1173608f045e582341175608d045cd82341171e08d045e3825c10f4e097043d3823c10f8e089043d3822410f2e089043c7822410f8a0a5042e2825410b8a08d042e2822410b160878b042fd03c81d7980cfd81cfb81cfa81cf5812c057ec0d602bf606b025ed03580af681ac097ec0da06bee067013f7033811f7819c04fa40ce027ca045012f503281176819408ba40ca045,0x7de07c907b4079f07560734071206f006ce06ac068a0668064605fd05e805d305be05a90594057f056a05550533051104ef04cd04ab0489046704450423040103df03bd039b037903570335031302f102cf02ad028b02690254023f021e020a01f601e201ce01ad018c016b014a0129010800e700c600a500840063004200210000) else (0x76b07e01f39f1c5f8a1bb7811b6f581a27571a1f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060024001c20c105f02f0160099ee05d82c015e0a60474001f20e506c03141713a03d00f807803b015006bf01da0e706602b3b817c0b0057829811dfc0f007783a81cc0cee2839419bc50728326000f107603a01a00af9d03fc1f60eb01f00f007603200d71419a0c99701b807c03001780a804d7004001c40d806802800c2e008003881b80d804f02680c37817c0a004f826812d820bb02080ef8a04d024f783ac157f60ef075f683ac197de0ed075fb839c14fde0e7053fb83bc1cfee0e9073f783a41cfca0c5052fa839418bda0e5062f4839418bd60e7eb072f38397ec1b609bdb065826f7c1b609bfb06f836f7c1b60cbdd06d826fec1ba0dbdf06e836fdc1ae097df06b825f7c1ae0c7d906b825fdc1b20d7df06c835f641aa0c5,0xa730a4e0a360a1e0a0609ee09d609be09a6098e0976095e0946092e091608d70880083707ed0796075a071106c806a50682063805c705a4054d04f604920449041a03f703d503b30391036f034d032b030902e702c502a30281025f023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))) else (if page < 10 then (0x7141f80e006603200f8060e406a033018a0a90488227b817c0b005782a811d5500140060026e02f014009d04d0232e008003f81c40d804f02680c33417809d04d0264123920b0050024411c08cbc05802b41540a40466803201600a8050026012208c0426803141600a00488217b5840418207c03c5c0100071037013c09a030016f003380d4066032018009dd58e06071037819005fc00cc03501980c80600265c010007103701a009a030be02000fa0740360170079d58e0606a03301925807103280f006002d01575638181c40de064027ee02f013a09904882325c06e01f00c005e023eac71707281fc0e206ff406c01f00ec06002d01500900357e04001fc0e606e01f5c410007d03d01c407602f016e0827413409904675638183900f207103501a7ab1c0c1c8071036819805bbb0d5fd58e060e403f81bc0c804fe80717037813c05ffc0f207203881b80d006402f01500a003e01d80c0044012b805802a414808f043ed02e813c09b0456b03381900c70437203501980c8022009002800c004e405a02b015004401200500180093b03a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e58717073019b961c0c1c8064e046d906d016b6d1ac41a8054db06af06a0153581a1c19804ceac74107801c3ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41fc0f803f01e3b583e00f1dac1fc07e,0x11ab115410fe10b51083103a0fd60f8d0f440efb0e8b0e420e030d9f0d490cfd0ca70c500bf90bba0b630b170ace0a840a3809c9097f091b08df0886082d081507bc077d06c00677063b05ff0590052104ca049804660434040203d0039e0352032002ee02bc028a0258022601f401c20190015e012c00fa00bb0089004a00250000) else (if page < 11 then (0x4001c20de06c03401410007883b01d00d00584001e20ee07603401610007883b81d00d00586c02e014009904a0222000ff07b03b81bc0be8003fc1f40ee06f02fa000ff07d03d81bc0bede05f028013e0960475f028013e09a04b023b7814009f04d025811dbc0be050027c13408ec8054024011208604263029812c08e044021ee01600a90530290111f00f007483981c80c8f807803a41c80c80547803a41cc0e406402a3c01c00d10670330191e00d10670330190090fc07803b41d40e40667602f01600ad0520233b01780ad0550290119980ac04e0234114084cc056024011a08a0426c030413a0990447502e81580ab0457e83e81f20dc060c001fa0fa0760373fc1c20dc06c030413fd58e0607d036819805bd00e077804001e40e206702c00df901a80c8037014809c02400a00271416e037fd07083781b80d00608282e014009d04c823c10fae0c705c0280132094d805c028013209604a5b024006c01080030417c0b004e8267ab1c0c2e00e404001c40dc050024810405b55005e01f0078012000fd07d03d019a0c505e71417603bbc02000fa07903b01a0071fe0ee07383781ae0be05d75638181c40da06602280b7ab1c0c2e008003881b00a004501800bfd41b80a004e8233b817c0b0057826c117d58e0617004001c40c804f02680c00537c0b6050027c134098047022c02d900a804c022410c084ff07883841bc0dc0668283801980c805d01800753a05d01e807c03b015006b8a0cc064027813801e00e75638183900f206a03480a78a065026f4037681a80cc064e046b19b02d80ae04701f00e006e0329701b807c03701800bc054029,0x12cb1281123711ed11a3115a111010c6107c10330fea0fa10f580f0f0ec60e7d0e340deb0da20d590d100cc70c7e0c350bec0ba30b670b2b0aef0ab20a690a1d0a0509ae093f091c08c6087d083407eb07bc077206e506a6064f062c05d5057f052604a6046a042103a1033102e80292024901f2019b0142011f00e000c800640000) else (0x17804001e40ec07402c00e2fc08003f81e80ec06e01f5f810007f03d01a40ce03ebe02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e0260074a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2fc08003f81d80dc05e01f5f810007f03d01b80bc03eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b807c03001780a804c00e9701b807c03001780a801dda0cd06282c01400910476282f014009d04d02174018a0a0048823810be20cd06082b4154091f1066830415a0aa0464001f60e106d8360141700a004e826412c088dc05e028013a09a04a6702b812008f045021bc01de0ea073033815dec0de06c035c18c0968003841bc0dc0680283701780a004e8250119780a004e826812808cfe07803bc1d40e60574001fa0f40760370179d00b80548298148088e805c02c01520a60446502a813408e046022e000f907b03d01b00b88003e41ec0e806c02e2f808003e81e80d805cfa06f03701b60ca04d7f83e81ec0ee06f02fbf41f40f407603701790007e83e81e80dc05e7c03641ac0d40640263e01c00d906b0350191700a004c82581280889401a00600290130022f008003c81d80d0058e006e83681a80cc04e7e03741b40d40660273f01c00dd06d03501997c0b005782a814c08e9601b006002d0150032000e106f03701b00a08003841b80d80680283401600a00488238111a00a00488238118088d0058028012208e04658028012208e0460223401600a00488230111c20de06e03601a00a0,0x1371131a12c3126c121511be1167111010b91062100b0fb40f5d0f060eaf0e580e010daa0d530cfc0ca50c4f0c060bbd0b740b2b0ae10a980a4f0a0609bd0974092a08e10898084f080507bc0773072a06e00696064c060305ba0571052704de0495044c040203b8036f032602dd0294024a020001b6016d012400db009200490000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2d810007f03d01d80dc03e01c00dc064026bc02000f207602a81140713a05d01fc0d603e01e00ec06400be2833410b8a0b8050026412c085e20304083fe0fd07883b81d00d0056c001c20de068032418209997013c07c03001780a804df00e003c01a80cc0640305f010007d036016c09a03bbe02000fa07903601ac0772801b80c005a02901300225004901c00c00520260124a40ec06e034019c08c0269d81e80dc06c03581280557f03d01780b805b025006afe07602f01600ae04600b4001e20e50678314161b00c1050026412c0889401a0060029007801fa01700b0054829010faa0c505e028013a09aec05782b414809d048f8838418a0c10488216f807f03e81e40b803be106682f013a0990466802c014009b048822ef008003c81cc0d0038d8064830415209d04ce8030415209904882336018a0b8050026410b0007883b819a0ad048f382e01600a90520222ec14009d04a0244117b80cd0608274134091ff07e83b81bc0c105def030416e09f04c823b0416e0af05502a411d8209f04c82581280889600ec05e02d0148033f41f20e806c0307f81f00f706b02dbf81ee0e606b02dad815c0a8053821b9816c0a8053821ba81740ae055822b9816c0ae053821be01ee0e606b02db6817409c04d822ae813c09c04d822bf81f80fb06d02ebf81f80fb075036bf81f60ea06d02ebf01f60ea06d02eb5816c09e04b821b5816c09804b821b5013809804a8213f01f00f50720352f008003c81d00be05701c5c010007103601a009e030ff07083041780b805782465c06e01f00c005e026005cb00e206c01d80bc05a024,0x127211e81191112010fd10b41091103b0fe40f8d0f370ee00e890e320ddb0d840d2d0cd60c7f0c350bec0ba20b590b100ac70a7e0a3409eb09a20958090f08c6087d083307ea07a10758070f06c6067d063405ea05ae0572053604fa04be04820446040a03ce03920356031a02de02a20266022a01ee01b2015b010400ae00570000) else (if page < 14 then (0x2aa004fe41c209d04c825b901800be05a02b015009c01e0095f810007f03e81b80b604f01f740376808f9f1bb6fc08003f81b80d605e01d80dfab1c0caa812e037019007c03001780a401c004eac70303e81b40cc04de106f02f813e09d04d023bb51abc0d40660324d816c03e01c00dc04c013eac7032aa04b80dc06401f00c005e02d00700135783800c005a02b01536c19a0bb0500274133da8d5e023e046af009f0235781cfb51c0efc08003f81cc09e03eed46af03901a80cc064d6205a02b01535881fc0c205f02a70235781fc0be054027dfa2e884b01580a803e81340780300065f010007f03e81b00b803bd805b827c13a099e106d82ec14009d04a70833c17c09f04b024757071410bab838a065d620d702d01535883500fe05f02a013fa003800d406603201831b02d815c036017689067013b4483300997e015802cbf00a80146ae067013b6d83800c1b6c1b405acb80ba01d63405b00db1a02b805da18190048d620d606a01580a97e81580a801600a38b03901c00640306d907003680c005ad0e0ce0660138099ac019c0cc02701327406b02d80f807803b005f703781b20cf065032411c04ee046af06b81680a9f80f007503901780b005682a81497c04001f40f407902e00f2000fd07a03841b60bbbc01e40ec074038816006ffc0f807b83981b3b00c90608274132091bf02000fe07602f013c06e02fe284e80f403e01e00ec06e01a9701fc0d603e01800bc05400e,0x10be10a6106a0ffb0f970f720f5a0ef60e5c0e100dba0d7b0d240c8a0c3e0bf50bd00bab0b860b6e0b240ad80aa60a670a1b099b0944090808bf08760851082c07fa07ae0762072306fe06d906b4068f066a0645062005fb05d605b1058c054d050e04cf04900451041203bb0358031902a90252020801b10175012c00c800640000) else (0x17803e81e40ec058020e4831418209d04c825a5003701780b4052008bc01fc0fa07902480df9f83f81f807e03e73f07f03c00fc070ba409e04800780215541c009803000639f83f01e007c0387c838413a0990447002d810a06001b5d02d8166032e06023b604001fc0ec06e02f00f8070037019005a5e08003881b809204501c00c0052024aa812e037019c07c03b01800bc01c004ec06801f00dc0640300148098048016f403e01e00ec06002f015009803400e8003f81c40ce05e02800f806002f00772035019006e02f01380480140048003f81c40d605e02800f806002bd003c01c00c005a02a01480980197e04001fc0ec06e03580f80777e04001fc0fa06701d80dc05f7e04001fc0fa07603700f80777e03f81e40e206e02f00f806f7004001c40dc05002481040532803c81240600290120022000e106f036019a0c50505e010007f03c81d00d0037db05f02f01760b205500ea000e106082f81700ad048f4007001fc0de06403000be000c105f02e016009d048e3407b02f81700b204b00db701980bc056028013a0940480213701780a004e8264119d00dda07f037819005f7e04001fc0e206702f00f806fac41e0070ed46af03d81980c805602a00ef7017809d04d02501232e03881ac07c03b01800bc04dac40d40660327f038013c09c03f01800820219401c40ce04101b80a40492e03881b807c03701780a401dd5cd63ac4047ac40277e03f81e80dc05702780f806f7c04001f40e205b02680ef811a1c19c07f02f8152fd17442500ac05400dc06002600463405702a006e027c6c5d105702a006e027d805b8280132091043eb10700182fc08003f819c0ae04f01f6af07001fc0be054027f5638181fc0e206f0327c83b81ce0cf06482dc14dac0cba1c50260123570714098048,0x147d143313ea13a01356131712d81299125a121b11df11a31174115c10d210540fd40f580edc0e5f0df00d800d110cad0c490be50b810b1d0ac60a6f0a1809c2096b091208bb086207f207a9075d06f906d4066e062505c1058f052c04d5047104590441042903c5036e032202af0270022401db01b6015f011300c7007100320000))) else (if page < 16 then (0x3f41e20e80668304123d00c10548290122088d6207f037819005f3e091047819758071410a065d5c1c5002c001fc0f907a03a01cc0e006b032018a0b6d6065d0e28356740ba03781ac07c03c01d80ca000e206e03401600a004902300c001155009e02f0078012000c105f02e015a09f048c001f20f6077839c17c0b805b80da6c0b6037819c07c03801b80cb641920c5058028012208e9601b007803001680a4019d00e046af0bf02000fe06e03201780a803e01ddfa2e883b01820aa01600a3a003800e206f032018005fd58e0617004001f40e206e02800c00538d016c0ae054009e5004501c00c0052026002c001820be05c02bc13a091d906b82f814009f0476d833418209d04c8246000c105f02e015a0a0048ed83341780a004e8250117f40e807103701700a004d02080c3a01cc0b805b02c015c0a90527c839418a0b805b02c015c0a9d5e0fe03881bc0c802ffc07c83841980c906082640830007f83e41ce0d806482e2aa04b80dc03e01780b405201f0024001f20f407803601900c505c02a3ab1c0c1cc0e403301926c12805b01d807c03701800a404c008eac7030bf02000fe076032017807602feac7030b803900fa07903881b80a0030eac7030bc03900fe07903881a80c80588003e81c40dc05001f00ec05e02d0074001fc0e206702f00dc06002f0156e03301780ac050025012008d045dc416c08003c81d80b003e01b805a000f207603701a00ce058023009b701b007c03c01b80bc05a02a014ee01f00ec06002f016809001c00cbe04b010007d03580ec06002d9701c40ce03e01b80c005e02aff07083041780b8058027e6c0b602080ec06e02600b5c0100071033814005e0299701fc0ce03701800bc055d80ad055028013a09a04671426c07602080ec06e016bc02000fe07903a016006f7e04001fc0f406701b80bef008003e81e40b005701bdc00f2071036013c082029fd066828013a09a048ff83701b60ca05d827ed415541c009c0300073fc1e20e1066827c13b760a004f8274118085,0x172616dd16941655162615f415cf1544151214ae143113f2139b132a12c612701219117f112610cd104d100e0fb70f600f170ece0e770e210db20d4f0cec0ca00c3d0be60b730b020ab60a3809b8093808b8083b07cb075b06ea067a060b059c053804d4047e042703d00379032302cc0275021e01c70170012700de009200490000) else (if page < 17 then (0xaaa0fe07001f80c174013c01eba009c00e5d02d3808ae916a40450007c83c41d00d806802e01617609f04d8218109c20d5060827fe41c20c105f02f01600a0f807803901900b805802a4148088ed61c507f03e010007d03700ec06e01afe07c03dc1ac0be05802bc11db00b8050027c132094043ec02e01520a004c8250123c503f81e80f204101d80dc0340169701fc0d603b01b80c005e029d806403041500a004c8250120084d620738003881b80a004d01e00c005a0240064e817403e01e00ec054013dd05d026c12a08acb80ba05b02000fe079037017807c016dd81c502d015a5807d03580bc05a029cd062830413a09a04cf883401820a00488230111a00cd06082c013a0910446b83241700a004f8264111a20cd06282f014009d04d5f010007d032817008a03cf907883b01a00c906082c2f008003e81e40d005701c6ae0e285c015808003e81c40dc04f01871426c05f02b8104076037d6065d0e2833019174813009003081040433605b01d807c03b01c00dc04d0007083781b80c906282826c0b603b00f806e02600b6b032e87140cbac0cba1c5038814409fac0cba1c5028813c023ab838a0e5eac7030b8039010007903881b809e04d0186b032e871400bf40be05d82a813403ad6065d0e28216f808003e81e80f204d02280f2f008003e81e40d005801c68833418a0bc05802b4149a20c906282e01600a90527703a41ce0b005782b011c08ac906282e01600a90530293f81f60ef06d02ebab1c0c2f80e404001fc0fa07403901980c804d01e4b00a204d02280f006002d014eb032e87140c2051027eb032e87140ab0007083701b00c90500247700f807803701780b405402900668706701fc0de064017e4030413e0910478130083fe0fd06082f81700b005065c05d02b815802b,0x14841445142013fb13d613b1134d131112e2128c121c119c113910e3108d101c0fb80f480f300eb30e5c0e200da00d6e0d240cdb0c850c2f0bd90b830b2c0ad60a7f09ff09a80969091d08b90862080b07d9078d0741071c068f065d061405e2057e052704d1047b041803c2038602df027b022f01fd01a6013700eb0095003f0000) else (0x1c0c2e00fe07801b00d0041017e3409402a00d004101b80bc049bc0be050027c134087c9062830413e09d04c821fb51abc0e4071036819805b7e04001fc0f407902780f806fc00cc04f0260098041010ef02dc14009f04d023b5885801ba0d604e82000bc0580286b103881a80d2045014e0829413209604882239418a0bc05802b4155dc0c105802bc15409f0476082b41540a40488232f008003c81d80ca04501c4e817407a01f00f0076023bf01fc0f407903b01b808203ee006602b00fa0710368183f41b60c105d82741338a0b805802a414c0858003881b80d005001c00c00520260127141ec0b805b82c814c0968003f81e40e806e034017807c0378003f41ca0dc06282f2000e106c033c13e091e060f00384001fc0f407903a01780b003e01bf1409a005d6214e06701b80c805e02a014009e04d00770303901a80cc064e406282b01500a58003f81f20f407403981700b6cb05d0270137fc0fc07d82e8137c80d4062830413a09a04c8258109820b605802b8152085ed46af2aa04b80e406e03200f80760300178038009cfc2020e106081f80f9d58e061c50b802000fe07103401340610007e83d01d60dc05e4001fa0fa075838419b3a05d00f807803b011806ba01820b705782a41490007f83e81dc0de05bdc0100079038813c092030017cb00fa04d01800b405401dff07083601a00cf0608283dc1ae0c10500264129d58e0655409701b80c803e01b80c005e00e0026b032e87141cbd58e0655409701b80c804101f00bc05200e00276a357955025c072032013c07c03b01800bc009da8d5e06f032013c05f74813c09c0308104043d58e0606f032013c05fd58e0614e06701b80c805e028013c0560270074001c40dc06c02800f005a0290064001f20e506b831417174816e09c04b8078038018ba00dc0608230038018aaa0fe04e01f8039740120010aaa0e004f018003d740130018,0x15c1155b14f514ac145613fd1399134312fa1287123b11f211a91153110a10b3105c0ff80fa20f590f100e930e3c0dcc0d820d380d130ca30c800bf30bb40b780b140ae50aa90a3909f0094908fd087d083307e90792074906ff069b064405ee05a5050b04d9043f03a50359030d02c1022701b7016d011400c80089006400250000)))) else (if page < 21 then (if page < 19 then (0xee06802f81600af05002441099209104502271a15f826c12e09402d815c0a804201b809e04501f00e006e030017d7827c11e084f7070035017c0a004f825811dbc0be050027c12c08904256824411a086c505482441140899f048823c1099e09f04782134019a0b0050026412208ecf048823c1095f8aaa012af048823c109a00cd05802a4140091047450218109b00a004c8258111bc0db05b828013e08e045eb107c83a41ce07d036c001f40f407103701b00d005c02876b08003fc1f40f807703981bc0d6bc050027412808f045e5f06081075887142fc10106081e00c806102a00fb5887141f206102f81535885f81c80d404001fc0f206402a013c07d7e04001fc0f406e02b80fb5885f81a808003f81e40dc06402f015007ddac1fa0f606081c40d2049f1076039c1c20d006082c3ab1c0c2e008003e81c40c804f02480c2f008003c81940b004501c5c0100071035813c09a030a703380dc05e027813408c00efd07083341820ad048c001e40ec07103601a00b004f0185e02e81600ae056829011808a8003fc1f40f806f035817c0b6bf02000fe07a035817809e03e97019c09e03e01800bc05200ef907883a41a80cc06282138a0ff07c813ba01bb40e206a03480a6e208003c81d80d0030014809afd17441580a8012eaf07001a80cc06403077039817c0b605802bc1540a8e0067027812004e02080878019c09c0480138082021e0067026012004e02080878a0fa05f02f01760aa04d6282f01740a004f0274128085ba409e04c0240082021e283941c009e04e010404397438a0ce066032009dc00ce04e026009c041010ed82f014009d04a0232e9038019009e04c0120082021e283c019c0cc06401c009d8a0c105d02b815a091042dd204e02600c2041010f0033813c09c02701040432e01f00c005e0230076362e884a016c0a803400c005e024,0x154414e114b213d713a8134512ef12c012841255122611d011a1117c114d10f710d5109910430ff70f870f140ecb0ea60e260dda0d4d0cf60c690c100bba0b3a0ae30a8c0a2809df096f090c08a8084407e0078a075a070e06aa066b061f05bc0566051004ba0463040003b4035d031102bb0272020c01b5015f011300bd00730000) else (if page < 20 then (0x4b80fe04f01f00c005e02a0076082ec13a099046022ed80fe07903701840bc03b01b809bb81d40b005782b014c08e0455e025008003c819c06e030014dd82bc15a0a40488217c41700a905302901117401380900208087841920a004c825810fb80cd05e028013e09d045dd004f0260082021ed617c07e03e00fe05c01ddd004f0270082021d6065d070037c19a0c105f027c11c06002080e80439701740b605702b015000c00465c05d02d815c0ac05400f807001600665e2e882e815c0ac05400f807803700d00335418a0bc0500274119fa0e006703301820be05e02e01600a004882381197401300900208087ab197438a0fe07002000fa071037018009e03e01876b07c830417c0b005001f2e80270130041010da82aa83801380980300104043d58e0655409702b810806e032013c07c03b01800bc009a00c5058028013e0910446403041740ae04f824411e07a037010407c03b01800bc05a02a00ee5d07c838018209c04c81b8082021eac703358197438a17004001f40e206e02780c3401980b0050027012e0910440213f41f209c04c8104043ac0cba1c506782c0140099048f002e813c09c0300104074021f904e0240082021e006602701200600260104043bc0db05f028013e09904702136c17c0a004f825811db6838a0d606a01940adc00ba04e02400c004101d0087f81c009c04801f80c0041010fa836c1820bb050027c11603afc070027012007c0300104043d58e066af072038016c08003f81900ae05402780f8070037019005be41380610208087c419a0b0050026412208ee2839413801c002ff83e418209f04e01040438d8ba20e406a033018a0c10570290122037013dd204e02400c2041010dd204f0270120041010ff83e41d00d70648306e902701300900208086fc08003f81e40bc04f01b80befc07f03c81c40bc04f01f00df781ae0a004f827011c08a0426d833414009f04e82338a0ff07c839019c0cc064030413a09002080c2dc15e0a9048823f501780b705202741320910460223a018a0b705802a412208a04272035019e0c505802a414009104268033c18a0b00500244119f60df06b0353601700a004c825011a08a,0x18d71873182a17ba175716f316aa1661162215d91583154414eb14ac1405139f131f1292124911a5116610bf106610270fc10f0d0eb70ddf0d6c0cd20c620c190bb30b500b140ab10a4e0a0509b9095608f30890082d0752071606c00683062d0593054704fb04b204660402039e033b02f2025a021e01ae014b00db008500560000) else (0x71410007903a01c40ce03b01c00dc05fc0c2fc0e404001fc0fa06402b813c07d7407a03700f807603001780b401c00cfa071027812406002f01480980110007b03881ac0a003e01800bc01d0007083781920c506082c012208ef2067027812407c03701800bc01d0007f03e81d00e203b01780b40490007d03881b80d003801680a40117809402000f207603880c0052026bf02000fe07d037019c076037bf02000fe07102b813c07c037cf066832c18a0a004c8244109dc0de05f02c015e0a004f82126c0b603f819c07003701900bf5016e0af050027c11c08701b6e026811407603701780b4053c503f81f40f206e01d80dc0353605b01fc0f203e01d80dc04d0007f83f41dc0e406f035017db807c03b01780b405200e0067d03881a007002d01480300117f04001e40ec07101800a404d2801b80c0052024007801fe81e40e202d0148030011c507f03c01c006f030013ee0080038819c09e0490185c00f20710370140082029fe07e83e41b80da06082ea7407f03580f007602f00d5e010007f03c81840aa037b801f40f207102780b40532803c819c06002f0148092000fd076037014009d04671427407d03580ec06e02fde05d82dc14009f04702138a83f81e00ce037819005fcfc1fc0f006701bc0c802fbc01f40f207103380e004fb60c105f02ec1640aa020e4830415e0ad04e82441092c03e81c407802d01500a6f808003f81f40ca04501dfe83341820ad04e81f0083abc1fc06102f815009f7c03e81e40d805c020df00fa079036016c083f40c105d82dc154041db06082dc13e0990475e00fe07d03c816006fd041e00e003801839f83f81f007e03c7e836c13e09d04cf3f07c03c00f0070b704f8264122085aaa0f004f01c003d5541e009c0380072aa83c01c00700306af07001cc0c1d58e0655409701b80c803e01d80c005e00e002756381955025c07103200f8076030017803800971068028012208e03601a007803801800b40537e04001fc0fa06e03201780a803e01b8088025d58e0617e04001fc0fa06402f013c07c03b,0x178717091689160c159d152d14bc144d13dd136d12fc1298123411d1116e110a10a710450fe10f7d0f190eb70e550df10d9a0d450cee0c970c400bea0b930b3c0ae50a8e0a3709e0098a093108d80881082b07d5077e072706d10685063b05f105a8055f051504d60497045b041c03e003a10362032302f1025701bd0125008d0000))) else (if page < 23 then (if page < 22 then (0x38a0fa05f02ec15e09a045c001fa0fa07283141790007883b81ce0c90580247ab1c0cd6065d0e283380f207102f013c08203e017803b9418a0bc05c02c8129ac0cba1c5058028013209102765e2e882e816c0ac05401e40e206e01f00c005f7c0bc04001fe0ee06f03301900be04001f40f206a033019008a03c01c5c00f20710370184092030d601c5072833809dc507803941c00ae0378183b01ca0bc05d02c015c0adcba1c507281579019e0be05b82c015e0848003fc1fa0f0072033c18a0be05e02b008b6c07603700f807003701900c005e02600765d0e2839419c04ecba1c5067013800bbc0d806082ec13e09a04c822c11003ad6217807083641a809904001fc0d0054b802000e20650278114061dac2000ee07203781a80be03f01e32e87141fc0fc07803800cc06002780f8061d00b00548298111d80b005682a81197c0ba055828013e09c04b023bc01de0ce06082fc13f9a09f04e82472f174438a0ba05b02b81580a803d00f807801a0047f03e41e80e8073030417e0b804f8106fd05c01f80c805602a0100071037019c0a004f0187142e00e004001c40dc06a03301800a004c02080c0053f00c805401c40d2067e283f41d60cd058828013a091eac65d0e283f81f80f007001b80c004f01f00c3b51d04d5fabccbc5d107e02e815c0ac05401c40cc04f01be5d0e283800d40660306082c015e0aa053027c11dc58d6065d0e28392e9027813809802080878a0ae042813009002e9701b809e03e01800bc052007cba1c507801c00d4066ed463505d019805e02bea07083781a80d0066032c1900a004c022b781ac0a004f827413008e045fe83841bc0d0064827c133c20de05f027c13a08e045f0836819a0c105d027813a099b505550480048021600a0048823810007d03881b80d003c01c00c005a029ae03901b80d006401f00dc05e02d014804801c004eac703358197438a17004001e40e206e02800c005fcc0de06b034019e0ca0580280132091047013bab1c0cd6065d0e285c0100071037013c06002db8834014009104701a007803801800b4054029fe07c03c01d00e706b033818c0b6057029a740ee07603ac1940ba01f00f007603700d63405b02a00fe07903881b80bc05001f00c3ab1c0cd6065d0e285c010007102780c0053d58e0612e038819007c03b01b80c005e00ee281f40dc06b01e00ec06e030017803b8a08003f81f40dc05e01e00ec06e01a,0x1b8e1b371aed1a9619e219991933189917b3175c171d16c61670163e15e8155d14d31494145513d813581301128e120111c51189112610dd10ae10070f8a0ee30e310de80d840cea0cc50c2b0bdf0b890b4a0afe0ab40a500a0409b8092e08cb0875081f07bc077d06cc0628058104ea045003b8032e02a30216018900fc007e0000) else (0xff06f835013ffe0ef072033ff41c20dd06b7c83841b40d9ef072033c15f00070835019e0cd06082677c1a80cf04fed03581a9d40e607276839ff083341780b005482741239a0b00578280132091046f0833c1600ad04c82473815c09e0478217c41c20d0066032018a0c1048f883b01d00e10608246f81780bb055028013a08c04580eb76004e5007903880e0060029011f141ae0be05c02dc1640a601b4001fe0fa070835c17c0b7ba409e04c0184082021bf45d109602b015004d01e00c00557e04001fc0f407903880f806e02fbf45d106082c4058028d806082741320968003f01ee0e106e83501a009dd0e0fc07803300e006d016ed0364192099e0607d03d81980c803bd6265d0b8033019008003c81c40dc06402780c2aa04b80e406e032013c07c03701800bc05a0120025c010007903881b809e0490186b12aa04b80dc06402780f806e0300178012e007903881b809e04d01800b6e907141ca0e004c0240082021e805802a412e087d006782c014009d04882181097482000fd07083781ae0d005f0238082021b802000e206e0278124082029e284041de0c105f02e81600aa054029c14009f04e025812208e0458212c014e0a0048823010fa20c5056027011a087d005f02e016e0b2058028012208701b6802c0140097048821f0415a0a9020e5e05d02d81200330087f83501820a004f826811d820bb04f827412c08ee406082ec1600af05682380750006082ec1700b004f8267841820b704f826411dfe0e106082f01760b805802832e87141fc0fc07803800d406002780f806197438a13608003e81f00f6077037816c05a01f00e006e03201370232e87140b4056e1064826412c091e705f02e016e0b204b00db8a0dd06682f01600a80500274122084e506282f01600ad0465f810007f03e81d809e03e01ddf810007f03b01c40d603e01df6a35783c00e1f80f007783b41c80cc,0x15b415851556152714f814c914721443142113ff13e71391133b12f212b61253120a119a1182112b10c7107010240fb10f400ef40eb80e540dfb0dcc0d800ce60c3f0bdb0b4e0aea0a840a4809e5095808f4080e07c5077c06ff06b60687063b05e5059c053904e20499043603a902db029c0260020a018c014300df007b00490000)) else (if page < 24 then (0x1e20e405f02dc1600af0470213841820b704f825811dc509d00f807803b01900a8035d00e2e5540a704b819c07f02f014009e03e01800bc01c004e406a033c18a0c10568274122084fd07083781ae0d004c82475885c010007903881b80c805001800b6fc83f815c07103781935883f80e206f03266032018a0c105e02c815a0a004c8250120084ba409e0480184082021f106682c015e0a004c8247b81a80d006782f814009f0426b032e87141e20be05782801230007f83d81c20d606a02f81770007e83e41be0d405e02e3781a80be05d828013e08e0426a033c17c0bb050027c109fe0e406a033c192091042013bb81c80de06a034019e0cd047013b8a0ff07c83901bc0d406082de000f107603901a00af056ea033c17c0a004f8264109ac0cba1c5078833c13e04ef9070834019a0c104ceb02e014009f04d826412c0860427303341780b005682a8123dc0e405f02dc1600af0470213b81c80be05d82c015e08e0427703901820be05782b411c084ee072030417c0af0548238109fe0f907203781a80c105b80db5019e0be05b828013e0848003841a80cf06483041330007083601a80cf0648283fc1f20e406f03501820afeae6870bf033810007f01f7083741ac0cde106e835813bbe0dc06b02f014009d0467c83681a80b70500264129f20da06c82675781c80d406603200880140060025d02d81670007083781a80d0064828013bbe0d405c028013609904a7f83841be0d48003c41dc0e406803341600a98003c41c80d0066830415a08cff077839015fa80cf05f028013e09a0477203581a80c806282f014009f04e8253901bc0d0067832818c0af0426a033c1820be04f8274109c20df06a027f841be0d4067ef83741a8097ff07c83901a80cf06082fba0840418207e03901c3ab81cbb51d040e5da8e7e0f003901c3fc1e20ef0727f837c1a80cf,0x154914e6149d14391378130812b2123211e611a7111010c4106e100b0fa50f410eea0e870e310dce0d5e0cfa0ca30c4d0bf40bab0b3b0ae50a820a1f09bc095908f608a0084907f2079c0743071406e5068f0639060a05970575051104bb048c042803c40395033f02c2025f020901da01ab017c012600da00c2009d005e002f0000) else (0xed66ed36c9abccba6362fd17e4ba20e406d030416c0ac05502a013a09a04c823810007903201800b804f026810406e03001680a404802100b003001400800265d0e283901c00b604001e40d406403000f806e03001680a402c01200500200097e8ba20ac05401f40f205c02681040780300066b107d83d81bc0dd06d03601a80cc06082f817609e048021008202d01080335897441f80e106f03601980c9060828013a09902080b40198a0b805b028013c09904b82178a0d406082ec16e0a004e82640757441fe0e006082e813c09d04c818009e041017808402374013c0900208087ab1c0c25c0e005d02b813c08403701900c004f01f00c005e01e0026af08f03801a805402780f805e01f00d005b8015c09e048018008202e010fe83e81e80f107303141839741f00e1068824409004101800bc05202601265e31a83e81780b20550268075c5066032013805500e4001f20f1070837819e09f04ee082e816e0b005782b014c08e0456803041760b7058028012208701b7e03741ae0cc06403141820bc05b026412808c0458213581a1c1bc0d0065031811c04ee283f01f00d405e02e0164085,0xd3c0b430a4109a708b207f1078e071d0669062a054f04c2045f0409036f030902bf025b01eb017b00ca00640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1558 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9483 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000002000020000000000800000000000000000002000000000400000000000000600000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010040000020040150026004001020000111000a0020081221200401510
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9484 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9484 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9484 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9484 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9484 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9484 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9484 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9484 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9484 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9484 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9484 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9484 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9484 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9484 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9484 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9484 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9484 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9484 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9484 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9484 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9484 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9484 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9484 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9484 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 22, refAt (1536+i.val)<9484 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1558) : refAt i<9484 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9484, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1558) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9484, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1558
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750087c130c021f04690087c245c021f03ed0087c2674021f03d30087c0fd4021f0beb0087c01ac021f006d0087c019c021f00650087c0a5c021f06750087c0b3c021f04a70087c2ea4021f034f0087c2bdc021f0bed0087c07dc021f02310087c07c4021f02350087c1c34021f06af0087c1294021f080d0087c128c021f06db0087c120c021f00ef0087c1e4c021f01250087c013c021f00630087c03ec021f078d0087c27dc021f059b0087c11fc021f0ab50087c02c4021f07ef0087c1d4c021f08cd0087c1204021f0b8303394016e12a6005b82388016e08da005b82348016e133a005b81fa8016e122e005b81e98016e052e005b805e8016e16e2005b84878016e051a005b81488016e1836005b82338016e08d6005b81f68016e00d6005b80338016e00ca005b833a8016e059e005b82258016e0292005b81048016e0dc6005b81028016e08a6005b80ff8016e109e005b83e58016e0956005b82538016e0526005b85d28016e12c2005b84c08016e0a6e005b80b38016e076a005b81df8016e095e005b85d48016e069e005b802d8043e0eda010f829c8043e0b82010f83058043e0506010f80f08043e07ce010f814c8043e1186010f859b8043e0ac2010f82168043e1032010f82568043e0062010f85fd8043e00be05ee802dc254c00b70c1b002dc119c00b7046b002dc129c00b70471002dc12bc00b7034f002dc11bc00b70473002dc11d400b704c3002dc11b400b70469002dc2fac00b70917002dc267400b7006d002dc01a400b70067002dc019400b70675002dc1c3400b706af002dc282c00b704a5002dc168400b7080d002dc20c400b70c03002dc128c00b70b89002dc1b6c00b709ab002dc120400b70bb9002dc305400b70031002dc307400b70bfb002dc1dcc00b7005b060b402f6052200bd860d802f608ce00bd8235802f608de00bd8239802f608ea00bd8261802f612a600bd8238802f608da00bd8234802f6122e00bd81f6802f6133a00bd81e9802f607ea00bd85f5802f600d600bd8036802f600d200bd8033802f600ca00bd814b802f60cea00bd8167802f607fe00bd80b5802f6081600bd8206802f60a6a00bd8203802f602d200bd8257802f612c200bd8145802f612aa00bd821d802f60e6e00bd82de802f613fa00bd8149802f607a200bd81e7802f6094e00bd85d4802f6069e00bd830b802f6101a00bd8249802f6017a010f82258043e0c96010f81228043e040e010f842f8043e094a010f834e8043e053a010f836d8043e0fba010f823f8043e020e010f802a8043e00be010f80318043e0232010f83d08043e0f36010f80248043e071e0ab4805ec119c017b046b005ec11bc017b0473005ec11d4017b0675005ec2034017b0493005ec20c4017b0827005ec0f4c017b03ed005ec0fd4017b02cf005ec2bdc017b0953005ec11c4017b04af005ec0d3c017b0297005ec16f4017b0293005ec1cdc017b054d005ec0a24017b04c3005ec01ac017b006d005ec01a4017b0067005ec0194017b046d005ec0fe4017b0491005ec1914017b01f5005ec07e4017b0c03005ec30b4017b0769005ec1294017b069d005ec1654017b06db005ec120c017b026d005ec02f4021f010f0128c0a6404a305530128c09c407cd010f81ae8043e08ce010f82358043e08de010f82398043e08ea010f85058043e1712010f82618043e094a010f82368043e0952010f81a78043e04a2010f83418043e021e026f855a809be0a7a026f8285809be01da075e8128c11b404a304a90128c038404a3005d0128c146404a305eb0128c233404a307110128c094417a900bd81ae802f6095200bd8233802f608d600bd8237802f6095600bd8493802f6185200bd805e809be0072026f80878133a04db06750136c0b3c04db0af70136c078404db026f0136c09b40ef70acf03bdc230c07cd076984a981da608e20769823681da60952076981fa81da60cea0769816781da615ee0769823381da6095e0769803581da600d20769803281da6052e0769812181da60afe0769830581da603b20769814181da603c2076981f381da605320769846181da6159e0769858081da609f60769838881da6009a07698027817aa0c2f03d3030bc0fd40c2f05bd030bc0a4c0c2f09fd030bc1cdc0c2f054d030bc0ffc0c2f0675030bc0b3c0c2f0505030bc1c340c2f06db030bc090c0c2f0a9d030bc11fc0c2f0c05030bc07d40c2f07c1030bc15fc0c2f0483030bc09e40c2f0481030bc040c10c5043b84a9810ee08e2043b8236810ee08d2043b84ce810ee122e043b81e9810ee07ea043b814b810ee12aa043b8145810ee1836043b81f6810ee17d6043b833a810ee059e043b8146810ee0282043b81e3810ee078a043b81e1810ee027e043b83d5810ee0956043b821d8185e0e1a061781218185e1846061781fc8185e10be0617820f8185e0856061782128185e15ee061781518185e0ed20617830b81dee03ae077b80e181f1a0c2f0953030bc11c40c2f046d030bc11a40c2f099d030bc0fd40c2f0675030bc30941235043b8158810ee12a6043b8238810ee08da043b8255810ee0a9a043b8144810ee08ce043b8235810ee08de043b8239810ee08ea043b8261810ee07da043b81e9810ee0cea043b8167810ee104e043b8406810ee1062043b844e810ee1076043b8248810ee0926043b8322810ee03ea043b80fc810ee1186043b8601810ee185a043b821d8185e094a0617836d8185e18560482821dc254c08770471021dc11b4087704a9021dc119c087704af021dc0fd408770069021dc019408770297021dc19d408770243021dc15fc0877060b021dc0764087701e1021dc09e4087703e7021dc0a8c08770769021dc246c08770617021dc10ec0ef7042303bdc248c0ef704ad03bdc1c440ef7077b0617c013c00990c2d8316830b60f8205948615c254c185704710615c11b4185709270615c12a4185704ab0615c119c185704af0615c11ac1857046f0615c11cc185704750615c130c1857006b0615c01b41855) (ReplayFast.packedGroup 4 0x87c016c021f09530087c11c4021f046d0087c11a4021f099d0087c0fd4021f09170087c0f4c021f02970087c02f4021f0b710087c243c021f028d0087c306c021f04670087c11ac021f046f0087c11cc021f04750087c130c021f0beb0087c01ac021f006d0087c019c021f06750087c043c02d3016700b4c258402d3095500b4c0f1402d3013f00b4c1eac02d304ab00b4c0ac402d30bb300b4c104402d3023d00b4c1c3402d304a500b4c288402d3083b00b4c124402d306db00b4c129c02d3023500b4c120c02d3047f00b4c031402d30c2700b4c0e9402d304dd00b4c18cc02d3011300b4c305402d3003102c84043e055a010f802d8043e12a6010f82388043e08da010f82348043e133a010f81fa8043e122e010f81e98043e052e010f805e8043e16e2010f84878043e0522010f860d8043e08ce010f82358043e08de010f82398043e08ea010f82618043e17d6010f80368043e00ca010f833a8043e095e010f83088043e0752010f82a78043e164a010f82548043e021e016980be805a60d920169846d805a60b9201698386805a60d5e01698505805a6094a01698158805a6101a0169841d805a6092201698251805a617120169836d805a6046a01698241805a608fe01698077805a60f1a0169807d805a6023a01698419805a6144a0169801581bba021f09530087c11c4021f046d0087c306c021f0b250087c12a4021f04670087c12bc021f02ad0087c11ac021f046f0087c11cc021f))
def a0 : List (Nat × Nat) := [(45,0xd4066830413c0970480210082021), (94,0xd706a030413c0970480210082021), (135,0xd906a030413c0970480210082021), (779,0xd620de06c035c1820b6050027813a099046022c10806002080ec06e016)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46f0020c11cc008304750020c130c008303d30020c0fd40083006b0020c01b4008300670020c254c008304710020c11b40083070d0020c1294008304770020c20340083089d0020c20ec008306db0020c121c008304930020c22ec008306e30020c1a740083017b0020c2eb4008309610020c120c008301350020c12a4008300b50020c044c0083047f0020c28a4008302450020c12ac008309270020c16fc008307490020c0a340083004100a0c03dc028305e900a0c17bc0283059b00a0c0e54028300ed055a4044e12a6011382388044e08da011382548044e07ea011380358044e00da011380348044e103e0113807b8044e023a011382f68044e0b3a011385118044e0532011384938044e0e220113815e8044e0292011380d381552021f0c1b0087c119c021f09530087c11c4021f00bb0087c12bc021f06750087c0b3c021f046d0087c11a4021f09170087c2674021f005b0087c1df4021f0b4d0087c0a5c021f03ed0087c19dc021f046b0087c11bc021f04730087c11d4021f04c30087c0f4c021f03f50087c2fac021f006d0087c019c021f00650087c129c021f0ba90087c2bdc021f03f90087c22ec021f02930087c043c022703ff0089c0aac0227022d0089c08bc022704b90089c1c34022704a50089c05040227080d0089c1b6c022707370089c1b94022704830089c0ac4022702450089c11fc022701070089c1a0c0227011903474043e12a6010f82388043e08da010f82348043e133a010f848b8043e07a6010f814b8043e07da010f833a8043e059e010f802d8043e0cee010f81fa8043e0176010f85d48043e15ee010f845d8043e174a010f81498043e0efa010f81fc8043e1836010f82338043e095e010f85a68043e0b96010f82358043e08de010f82398043e08ea010f85f58043e00d6010f80338043e00ca010f85b88043e121e010f83e58043e0476010f820d8043e083a010f81468043e0292010f81028043e0416010f84b08043e026a010f81dc8043e1186010f84ef8043e07ce010f85cb8043e018a010f81198043e0a92010f85dc8043e04c6010f81328043e1416010f84908043e089e010f85c4803ae149a0aba8062c1684018b05390305402ee0cea00bb8167802ee12a600bb8238802ee08da00bb8234802ee122e00bb84ce802ee00b600bb83be802ee169a00bb814b802ee07da00bb833b802ee183600bb8233802ee08d600bb8237802ee07a600bb81fa802ee17d600bb8036802ee00d200bb805e802ee094e00bb8062802ee021e00bb81fc802ee107600bb815a802ee085200bb8213802ee15ce00bb857b802ee0a0a00bb8386802ee054600bb836d802ee0dfa00bb8116802ee090600bb85b8802ee176600bb8351802ee0e7200bb82e4802ee164a00bb8149802ee174a00bb820e802ee095200bb82d3802ee08fe00bb8075802ee01fa00bb808c802ee108200bb805a802ee015a00bb8243802ee0e5200bb835b802ee017606688075c141401d706db0075c19d401d702cf0075c109c01d704290075c169c01d7047f0075c1c8401d702b50075c01ac01d7006d0075c01a401d700670075c019401d702970075c2fec01d700550075c0a7c01d70b450075c040c01d708e90075c02b401d700eb0089c1204022701b10089c0784022705250089c22a4022707310089c1704022700ff0089c0afc022702a903ec4043e051a010f84a98043e08ce010f82358043e0cea010f814b8043e017a010f82538043e07da010f82e58043e0512010f81678043e0efa010f85a68043e0cee010f82378043e07a6010f81fa8043e00d6010f80368043e00d2010f80338043e00ca010f82388043e08da010f80a48043e0412010f81028043e08a6010f80ff8043e109e010f80a08043e0956010f81498043e174a010f84b08043e0972010f829b8043e026a010f81db8043e0772010f81ff8043e083a010f82548043e1186010f84938043e021e0113837e8044e0a72011382e08044e0c16011380f08044e07ce011386048044e0546011382568044e0062011383178044e00be0bfa8087c11cc021f04750087c130c021f070d0087c1abc021f0a0b0087c1294021f05a10087c2034021f08310087c300c021f04a30087c2e24021f06db0087c2f5c021f05490087c11fc021f04810087c040c021f04c10087c252c021f011f0087c0484021f05ed0087c17ac021f07e10087c0e240a8500c584a980316183600c582338031608d600c5833a80316052e00c582388031608da00c5823480316133a00c5848b80316017a00c5825380316059e00c5802d803160efa00c585a68031607da00c5833b803160b9600c582378031608e600c5823a80316098600c581e98031607ea00c585f58031600da00c580338031600ca00c5839b803160b7a00c5848780316056200c581498031616e200c585d780316097200c5815580316045a00c581d48031612aa00c581e7803160e1a00c58252803160ace00c5840680316107600c5836d80316164a00c58319803160dca00c581228031608fe00c5824180316095600c5860a80316020e00c58018803160d1e00c5808c8143a017b0527060f4016e12a6005b82388016e08da005b82348016e122e005b81f68016e133a005b81e98016e07ea005b814b8016e0cea005b81678016e00b600bd848c802f6184200bd82938307a00b70c1b002dc119c00b7046b002dc11bc00b70473002dc11d400b704c3002dc254c00b70471002dc11b400b70469002dc245c00b703ed002dc267400b703d3002dc0fd400b70beb002dc01ac00b7006d002dc019c00b70297002dc19d400b700bd002dc2dc400b7090f002dc0a3400b7005b0062c043c018b054d0062c2604018b03b50062c0f14018b013f0062c1eac018b06110062c12ac018b02b10062c2e3c018b0bb30062c1044018b023d0062c1c34018b04a50062c2884018b089d0062c20ec018b04910062c1b6c018b04a70062c1914018b047f0062c1b3c018b00c50089c309c0227011300b4c1b3402d3048300b4c2f5c0901) (ReplayFast.packedGroup 3 0x2c5005dc18a4017702b7005dc016c01770021005dc221401770531005dc2c8c01770711005dc01240177004f038a4016e08e6005b83868016e15a60c028020c0a5c008309530020c11c40083046d0020c11a4008306750020c0b3c0083099d0020c245c008303f50020c0f4c008303ed0020c010400b70401002dc277400b70653002dc0f0c13010041860d8010608ce004184a98010608e2004182368010608d2004184ce80106122e004181e98010617d60041814b8010600b6004185a68010601760041825780106021e004180208044e0d920113811682dc200830b4d0020c0ab4008302970020c0fb4008305cb0020c0a24008306750020c0b3c0083077d0020c19dc008304670020c11ac0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x955005dc05d401770653005dc16f4017705c9005dc213c01770b71005dc2c840177028d005dc0f1c0177013f005dc2e3c0177023d005dc08dc017709b9005dc075c017701c5005dc0764017701cd005dc2ea401770af7005dc0fe401770645005dc07d4017701f9005dc07bc017708c3005dc278c017703e7005dc182c017705af005dc21d40177) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65005dc0a5c01770953005dc11c40177046d005dc19d4017702cf005dc2d340177054d005dc1904017706cb005dc219c01770291005dc059401770289005dc25840177) (ReplayFast.packedGroup 0 0x17703d3005dc0fd4017703ed005dc01040177006b005dc01a40177))))))
def a1 : List (Nat × Nat) := [(32,0xc104f0240082021), (45,0x197438a0fe07e03c01c00de068032818c08e033018007c030), (93,0x36018209d04c8240082021), (94,0xe283501820bb05b828013a099), (98,0x7c03d41c80de06e03641ac0d406803201820a0), (117,0x1d58cba1c507f03f01e00e0030013c07c030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f003fc031400ff0597003fc043c00ff070d003fc129400ff09b1003fc26b400ff083b003fc1b6c00ff086b003fc212400ff01f5003fc07e400ff01ef003fc0afc00ff00cf003fc15e400fd010f81168163a018b03fb0062c2bf4018b05a50062c0fe4018b05990062c2124018b01f505504027e07f6009f830a8027e0c32009f82108027e1162009f81fc8027e0b32009f84248027e03ea0aa08028c0a5c00a303ed0028c19d400a302cf0028c010400a301890028c19dc00a301910028c0a4c00a300210028c27c400a304670028c254c00a304710028c072400a304af0028c11ac00a301c50028c129c00a3034f0028c073400a304ad0028c076400a301d30028c075c00a301d10028c11bc00a309bd0028c11b400a304690028c267c00a3006d0028c019c00a300650028c0b3400a3044b0028c114c00a301e70028c0144013f009f0062c0ea4018b01810062c0f0c018b03cf0062c2f34018b00bb0062c14a4018b02c90062c1854018b00550062c0aec018b08b10062c049c018b023f0062c26c4018b078f055a402ee069e00bb84f8802ee08ce00bb8235802ee08de00bb8239802ee08ea00bb8261802ee137a00bb8234802ee133e00bb814b802ee07c600bb81f2802ee058600bb8277802ee0a6600bb8255802ee055a00bb8116802ee006200bb8252802ee136200bb802c802ee0db600bb807e802ee0f220482804fc0fb4013f0677004fc1874013f0993004fc08e4013f041d004fc1694013f0547004fc0f94013f0203004fc03140a650051833a80146059a005181678014603ce0051815380146052e005181f6801460082005180c4801460cee005180c8801460526005180108014613e2005182338014612a600518238801460392005182578014608d6005180e280146094e005181a780146039a005182568014603b2005180eb8014603a20051823780146137a005182368014608d2005184cf8014600d2005180338014600ca0051845e8014600a2009f83a38027e16ea009f81168027e179a009f85b88027e0c56009f85da8027e055e009f82e08027e043a009f81018027e040a009f85658027e00ba009f85898027e00c6009f85fd8027e053e009f80188027e159e04aa802ec0fb400bb029b002ec1c4400bb0135002ec158c00bb03e1031840146069e005184f88014608ce005182358014608de005182398014608ea0051826180146137a0051838680146094a005184d880146135a00518381801460db6005180818014609060051802a8014601fa07788010c0fb4004300410010c01ac004300690010c019c004300650010c0a5c004309530010c11c40043046d0010c19d4004302cf0010c0fd4004303d30010c02ec004304010010c0144004307370010c16f40043090f0010c0a4c00430ba50010c05dc004301750010c2dc400430bad0010c2d1c004301650010c14d40043022d0010c172c004306770010c25d4004302890010c2584004301d10010c0724004301d70010c0764004301cd0010c0634004301350010c2ea400430af70010c0fe4004302450010c081c004301fd0010c08040043060b0010c0f9c004302990010c230c00430acf0010c2e7c004306230010c0aec0043043d0010c027c0043007f0010c008400bb0885002ec14c400bb0467002ec12a400bb0711002ec11ac00bb05eb002ec129c00bb005d05454027e08de009f83558027e08d6009f83548027e0e26009f85458027e0d66009f802e817aa00ff070d003fc11cc00ff0b150601401460cea005181678014601760051820080146055a005181e98014607ea005181f6801460082005180358014600da005180338014600ca0051814b8014612a60051814680146075a00518028801fe0526007f85d2801fe02ee007f80bc801fe02ea007f80c2801fe16e2007f85d6801fe168e007f84b0801fe02ca007f829a801fe045a007f829b801fe0b96007f84ba801fe0c6a007f8144801fe026a007f80e8801fe03ae007f80ec801fe039a007f85d4801fe15ee007f81fc801fe054e007f80a4801fe040a007f80ff801fe0416007f84f1801fe1186007f8239801fe07ce007f823a801fe0c16007f8261801fe0a8e007f8164801fe102a007f830a801fe158e007f82bd801fe0576007f8442801fe0042007f8386801fe094a007f855a801fe0e06007f8601801fe119a007f803f8027e013e010f85268043e157e07ec8028c19d400a302cf0028c0eb400a303d30028c0fd400a303ed0028c010400a302970028c213c00a300510087c2584021f054f0087c0584021f05370087c23e4021f0bed0087c2c7c021f056d0087c072417510051833a80146059e0051842780146052e005181e98014607ea005182e480146075a00518146801460176005182008014607da005180208014600d6005180338014600ca005181d48014612aa005181e380146027e00518590801460226005185b880146142e0051850f80146081e00518087801460ad6005182b4801460042005181488014602e6005180eb80146038a005180ec80146039a005185d48014615ee005181fc8014603ee005180f880146046a005180f6801460c16005181f380146053200518461801460b6a0051814d801460c420051815b8014608b2005182be8014600a2014185d98016a00a3046f0028c200400a306ab0028c11ac00a306a90028c1e6c00a306b50028c01440bdd011380b28044e0806056a8087c2214021f04670087c11ac021f013f0087c254c021f04710087c11b4021f04ab0087c0f4c021f03f50087c0a5c021f09550087c19d4021f02cf0087c213c021f05c90087c0eb4021f028d0087c02ec021f04010087c0fb4021f00410087c01ac021f00670087c285c021f0a1f0087c103c021f05310087c15ac021f05690087c0a44021f01730087c075c021f01c50087c0734021f0ba90087c129c021f04ad0087c2bdc021f00310087c0fe4021f01f70087c08d4021f060b0087c0f9c021f02990087c230c021f05ef0087c16d4021f00510087c0a6c0f35) (ReplayFast.packedGroup 4 0x4fc0104013f01c5004fc0084013f0675004fc254c013f0471004fc11b4013f0065004fc019c013f006d004fc01ac013f03ed004fc0744013f01d7004fc074c013f01d9004fc27c4013f0467004fc0724013f04af004fc11ac013f04a7004fc0734013f04ad004fc0644013f0189004fc0144013f007f004fc0ea4013f061d004fc0ff4013f0297004fc0b3c013f0677004fc0a4c013f046f004fc26f4013f009f005dc27bc017703f9005dc20ec017702b5005dc1414017706db005dc120c01770481005dc11fc017707fb052e4027e0cea009f84a98027e08e2009f82368027e00ca009f80338027e00da009f80358027e0082009f81f68027e0042009f80e88027e03ae009f80e28027e03a6009f80ec8027e13e2009f82338027e0392009f82578027e08d6009f82538027e039a009f82568027e0322009f80c48027e00a2009f803f8027e117e009f81498027e08de009f82398027e08ea009f82618027e137a009f82348027e133e009f814b8027e1376009f83868027e094a009f84d88027e135a009f82848027e1076009f836d8027e10d6009f809b8027e057e009f806b8027e100e009f834a8196200ff0297003fc0b3c00ff0677003fc22fc00ff0293003fc27c400ff0467003fc11ac00ff046f003fc11cc00ff0475003fc130c00ff09bd003fc11a400ff099f003fc258400ff0bcd003fc060400ff03c3003fc0f3c00ff03fb003fc02ec00ff))
def a2 : List (Nat × Nat) := [(16,0x18209d04c8240082021), (40,0xcd06082fc1360990480238082021), (46,0x18d8ba20c105802b813e09904b021c06e027), (63,0x17e838a10007f03781980bc05d02e016009f04e026c132096048023810c08002080f807803b01b80c005e021), (79,0xfc06082fc1360990480238082021), (135,0x4001c20de06e035c140099), (137,0x3641ae0a004f826813208e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d00a4c1c44029301e100a4c16dc0293042d02ba4008e0cea0023829d8008e0c62002381f08008e052e0023832c8008e055a002382338008e12a6002382388008e095a002381f68008e00d6002380368008e00d2002380328008e08da002381668008e15c20023802e8008e0e22002380118052613e6014982db80526169e0149846680526057201498290824e20283067500a0c14ec0283046700a0c11ac0283046f00a0c11cc0283047500a0c130c028304a500a0c1b6c0283048300a0c1c340283080d00a0c254c0283047100a0c12b40283006b00a0c01a40283006500a0c0b3c0283044100a0c0d3c0283061d00a0c0abc028303ff00a0c1b94028305a100a0c03bc028301f700a0c2b84028305b70388404de08ce01378238804de095a01378235804de058a01378202804de0c3e013785b8804de085e013780c1804de0b6e01378253804de0e22013781a782b8200a301b90257400660042001984f88006608ce001982358006608de001984de8006612a6001982388006608da0019823480066133e001981f68006600820019814b800660cea0019800c8014600a201378386804de1046013783f8804de013e0137809b80506095e014180b1805060ada014184bb80506174a014181eb806da026f0675009bc0084026f09f1009bc119c026f046b009bc11bc026f0953009bc11c4026f046d009bc11a4026f099f009bc0104026f09bd009bc0064026f0051009bc1c34026f089d009bc20c4026f0473009bc11d4026f04c3009bc1294026f0a0b009bc2e24026f0297009bc1fc4026f0823009bc2f4c026f091f009bc1b6c026f009f009bc2dfc026f0481009bc1304026f02b3009bc120c026f080d009bc124c026f03ed009bc01b4026f0069009bc019c026f0065009bc14ec026f00e9009bc1794026f0125009bc02ec026f09e5009bc26cc026f083b009bc0fc4026f0135009bc0a44026f0165009bc062c026f0049009bc260c026f02a300de404d60ada013584db804d610e6013585b8804d6026e0848805dc179401770127005dc14ec0177034f005dc1d9401770291005dc15b4017709b7005dc0a4c0177069d005dc04340d05009f82b78027e1372009f80b282dc200a3046b0028c11bc00a303ed0028c0a5c00a309530028c11c400a306750028c0b3c00a308710028c2c6400a3007f0028c12bc00a305690028c15bc00a302930028c0a4400a301650028c2dc400a301830028c104c00a3041d0028c26e400a304a70028c190400a308230028c0ab400a305050028c1b6c00a304830028c0144013f0481004fc09e41269005181a78014600da005180348014600ca0051833a8014601d200518431801460092005180818014601f60051823f801460f22005181fb8014604fa005181618169200330021000cc27c400330467000cc11ac003309bd000cc254c00330471000cc11b400330469000cc267c00330041000cc01b400330069000cc019400330675000cc0b34003301d1000cc0724003301c5000cc074c003301d9000cc0734003304af000cc129c003304ad000cc0d3c00330051000cc027c00330291000cc059400330197000cc02ec00330871000cc0064026b0505009ac1c84026b06db009ac120c026b0481009ac03a4026b0049009ac0494026b00fb009ac19f4026b08e3009ac1a8c026b07fb009ac1ed4026b094b009ac1d3c026b0609009ac0b24026b047f009ac0b0c026b0b7b02d24006600820019833a8006600ca001980348006600da001980108006612a6001982388006608da0019823480066133e001984f88006608ce00198257800660176001984388006616e20019815780066069e001982358006608de001982398006608ea00198261800660dea001985b680066137a0019803580066104e001984068006610620019844e80066018a0019825080066026a0019824080066090a0019836d800660dc20019836e8006616220019836f8006610ee0019807780066009200198029800661132001984438006600320a9a809ac0abc026b034f009ac11cc026b0475009ac201c026b013500a0c1b6c02830b1100a0c1b44028300f303b2404d6100e013581a7804d6090601358074804d6009201358092804d6176e01358583804d6132e0135847a804d60ea60135823f804d60e2e01358164804d616f60135824c804d60a8e013582d5804d60872048c8062c2ef4018b0b75041d402ee069e00bb84f8802ee08ce00bb8235802ee08de00bb8239802ee08ea00bb8261802ee137a00bb8386802ee0d5e00bb8505802ee094a00bb84d8802ee0fe200bb8406802ee106200bb844e802ee171200bb836d802ee094600bb8241802ee01e600bb84d5802ee009200bb8250802ee024a00bb807d802ee17a200bb83da802ee119a00bb81b1802ee160a07b0804fc0144013f0021004fc27c4013f0467004fc254c013f0471004fc0104013f01c9004fc12bc013f046b004fc0714013f04a7004fc0d3c013f01cd004fc12b4013f01d1004fc11bc013f0473004fc11d4013f04c3004fc26f4013f046d004fc11a4013f099f004fc0fb4013f006b004fc01b4013f0069004fc0194013f0297004fc19d4013f02cf004fc19dc013f056b004fc0acc013f007f004fc1c34013f0a0b004fc1294013f09b1004fc1fc4013f0827004fc20c4013f0b89004fc1d9c013f06db004fc2dcc013f0877004fc120c013f091f004fc201c013f00e9004fc265c013f0765004fc048c013f0345004fc273c013f0a9b004fc00640f09007f843882e4a00a300210028c27c400a304670028c254c00a304710028c010400a301cd0028c12b400a3046b0028c071400a304a70028c072400a304af0028c076400a301d30028c075c00a301d10028c0fb400a3006b0028c01b400a300670028c019400a302970028c11b400a306750028c0b3c00a301910028c062400a306770028c014400ff007f004fc0ea4013f061d004fc0ff4013f0413004fc1074013f009f005dc2bf4017705a5005dc0fe4017703e5005dc04dc0c61) (ReplayFast.packedGroup 3 0x6b0011c01b4004700690011c01940047018f0011c0f24004709750011c2584004706590011c18c4004703bb0011c0ab4004703e10011c0f5c004700510011c14ec004701370011c0504004709b30011c060c0047069d0011c2d1c004704870011c29cc00470ab50011c1ee4004701490011c03a4004707090011c04240047002300b4c0d4c11950149814b8052607da0149833a80526059e0149833b8052612ea0149836d805260a82014982338052612a60149823880526095a014980358052600da01498032805260902014980a4805a60bea0169806e805a6114e01698466805a61716016985c1815d20293095300a4c11c4029303ed00a4c119c0293063100a4c0f5c0293005100a4c0f840293))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99f0011c27c4004704670011c11ac0047046f0011c11cc004704750011c130c004704a50011c1b6c004704830011c19d40047070d0011c2034004704930011c20c4004700190011c0104004702970011c0fb4004702cf0011c19dc004709790011c12b400470a0b0011c2e240047096d0011c247c004708930011c2274004704770011c0a3c0047) (ReplayFast.packedGroup 0 0x4700210011c26f4004709530011c11c40047046d0011c11a40047))))
def a3 : List (Nat × Nat) := [(12,0x1820990480238082021), (17,0x1c00d406082f813609904b0240082021), (40,0x31b17e417c0b8059029812c036), (63,0x70837c18209f), (79,0x6f035017c0a004f826411c084), (93,0xdb21c507002f814009f04702000fe07603701800bc03e01e00ec070037), (98,0x6b032e87142000e106a033c182099), (154,0x3501920be05d82e014009f04c825811c084)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91e80c8c120c0323095300c8c19d40323027900c8c05240323057500c8c09ac0323026700c8c0b14032304a700c8c11fc0323079300c8c03ec0efd018980108062613e2018982338062612a601898238806260082018980118062602c601898257806260cea018982368062608d2018984cf8062608d6018982378062602e6018980b28062616e20189800c806260326018980c3806260522018981478062607da0189814a8062600da018980348062600ca0189814b80626059e0189816680626032e018984b6806260cf2018983208062603ca0189841180626055a018980d3806260312019183fd806460a1201918038806460d6e048680c4c0a840313046700c4c254c0313047100c4c12bc0313046b00c4c01ac0313006500c4c0624032305d900c8c0a7c032101a780748069e00a601a7807c8069e009201a781a981e42032f002100cbc27c4032f046700cbc254c032f047100cbc0104032f002300cbc058c032f04af00cbc03a4032f02a100cbc19d4032f046d00cbc11a4032f099f00cbc11ac032f046f00cbc05cc032f016500cbc2dc4032f001900cbc064c032f018700cbc0584032f029100cbc0a3c032f047300cbc0a54032f006b00cbc01b4032f006900cbc0194032f05c700cbc0f2c032f005d00cbc0644032f034f00cbc1e4c032f018900cbc063c032f076500cbc0494032f080d00cbc20c4032f04a100cbc1c5c032f06d900cbc1d4c1189019180748064600d2019180328064612a60191825380646104a01918518806460592019181518064611be019180928012200bb0473002ec0b3c00bb02cd002ec035c00bb0807002ec1ae400bb0509002ec01c400bb069b002ec112c090d0023833a8008e0082002384a98008e08e2002382368008e08d2002380108008e133e002384f88008e08ce002382358008e08de002380b98008e0032002381478008e08e6002384de8008e07da0023814a8008e052e002381678008e059a0023833b8008e12f2002384b68008e095a002380118017603a2005d80e48017603ae005d80e280176094e005d802e806460a0a0191836d806460906019182408064603120191806b80646100e0191835c806460a1201918038806460d36019182258121a0313046700c4c254c0313047100c4c12bc031300e900c4c21740313071d00c4c0d3c031304ad00c4c01ac0313006d00c4c01a40313006500c4c11b40313067500c4c0b3403130ae100c4c1c4403130b2500c4c12ac0313003100c4c17640313012300c4c014c031300f900c4c17f4031305e500c4c1e4c0313067d00c4c0434031306bf00c4c0d9c0df5005d82338017612a6005d823880176095e005d823580176094e005d81a780176095a005d82378017608e6005d823a801760986005d837a8017616da005d80358017600da005d80348017600ce005d8032801760cea005d841380176101a005d8418801760942005d802e8062602f6018980c480646090a019180c68064600a601918030806460132019180c780646154e019183758064600ae0191839780646072e0191841e806460a06009080c7c03b4031f002f0570406360bb2018d82fa80636005e0aa680c4c11bc0313047300c4c11d403130ab900c4c1b6c0313034f00c4c1b44031307df00c4c048c0313012500c4c27fc03130a6305534017608ce005d84a98017608e2005d82578017608d6005d825380176069e005d825680176052e005d81f6801760cea005d8167801760cee005d80358017600da005d80348017600ce005d80328017608da005d8241801760902005d80748017601ae005d8570801760e22005d802e80626164a018984b080626095601898145806260062018982ec80626024601898030806260db2018983a98062610b2075880b9c1fc402e7087103864008e0042002384f88008e08ce002384a98008e08e20023800c8008e00820023814b8008e07da0023833a8008e059e0023833b8008e12f2002382568008e12da002381478008e08d6002382378008e08e6002384de8008e00d6002380368008e00d2002380338008e00ca002381668008e00460173803f805ce12ea01738221805ce0cb201738318805ce0526017381e4805ce055a01738116805ce07be017381eb805ce07ca017384b0805ce16e2017381dd805ce055e017380c1805ce08260173820e805ce00a201738253805ce0a76017380a0805ce0292017380b98062602f6018982418062608fe0189824080626100e0189850e80626023a0a2a80bdc11cc02f7047500bdc1b6c02f7050500bdc20c402f708970250405ce069e0173829d805ce08de017380b4805ce0db601738588805ce01ea01738553805ce0bb20173803082fea01eb00f500b9c00bc15c101698435811fa02930279049a4050604fa05a48011c0084004709f10011c119c004709530011c11c4004700190011c0104004702970011c0fb4004706750011c0b3c004706770011c25e4004704ad0011c25b40047028f0011c11ac0047046f0011c11cc004704750011c130c004709bd0011c11b4004704690011c267c0047006b0011c01b4004700650011c1c3400470a0b0011c12940047091f0011c2034004708310011c2e24004707670011c1b6c004708930011c21dc004704830011c008c0283044300a0c0acc02830b7f00a0c12040283013700a0c0504029305e500a4c178c029300e700a4c0394029306e500a4c042415690141823880506095e014182368050608d2014182358050608de014182398050608ea0141826180506094a014183b38050610ee0141838680506106201418256805061416014185c480506112601418413805060246014180948050613fe014182fa8050611220141814d80506105a014180288050605a6014181ea805061536014184e78129a026f070d009bc20c4026f0473009bc11d4026f04c3009bc1294026f0a0b009bc2e24026f0893009bc209c026f00e9009bc1a14026f0123009bc04a4026f09ff009bc17d4026f089f009bc2244026f082d009bc0b4c1535) (ReplayFast.packedGroup 3 0x541004dc03bc013700a3004dc0d9401370363004dc1c0c01370af9004dc24f401370b8b004dc026c03cf093500f3c1e4c03cf026b04d9406c604f201b182e680522032f002100cbc26f4032f048300cbc0624032f048100cbc27c4032f046700cbc254c032f047100cbc0104032f002300cbc058c032f04af00cbc19d4032f046d00cbc11a4032f099f00cbc11ac032f046f00cbc05cc032f016500cbc2dc4032f001900cbc0654032f019300cbc0a44032f029700cbc0afc032f019700d8c09e40363014900d8c0644036302ad02e64065e13e2019782338065e08d6019782378065e08e60197823a8065e0986019783868065e1416019782528065e1046019784188065e1712019784b68065e1126))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x173004dc008c01370165004dc2dc4013702af004dc058c013704af004dc006401370195004dc064c01370291004dc0a3c01370473004dc11d4013704c3004dc26f4013703ed004dc019401370297004dc0b3c013702cd004dc0ab401370361004dc19040137096d004dc06c40137070d004dc282c013704a5004dc1b940137091f004dc2e240137) (ReplayFast.packedGroup 1 0x4dc062401370675004dc010401370953004dc11c40137046d004dc11a401370021004dc267c013709f1004dc119c0137046b004dc11bc0137))))
def a4 : List (Nat × Nat) := [(17,0x18209904b0240082021), (46,0xcba1c506701fc0de02f), (77,0x1fe0c104c82400f206e02c810405e021), (122,0x2d80dc06702b80f807003701900c005e00e), (155,0x65d2d407141c00ce04802000fe079030017809e03e01b80c005e00e), (160,0x3f41f40f407083701820bc), (164,0xff07d03e01c20de06b030417c0b6), (180,0xed61c507f03f01f008003700ec06e01a), (185,0xcba1c506a830413e060), (189,0xed465d0e283380de02f), (196,0x60826412007f03c810405e021), (198,0xed463509702e80dc03e01b80c005e00e), (199,0x2d80f206e03380f807003701900c005e00e), (200,0x3b598d41fe0f807703841bc0db06b030417c0b602c010406e016), (203,0x3b58304132090037810405e021), (211,0x25e0b604001fc0f205801f00e006e016), (216,0x3fc1f00e106f036c1b00d606082f816c0a0)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x918030802460132009180118024601ea0091841e802460a060091837580246154e009180488026e072e00568011c11bc0047017b0011c0634004700990011c01840047034f0011c14ec004704730011c1b6c004705050011c1284004708310011c203400470b110011c008c0137002f004dc2b840137038d004dc024c01370683004dc0db40137036900484024e06de009381b5802420047046f0011c11cc004704750011c2a9c0047072f002b4008607ea0021829380086038a002180bb8008611f6002184b0800860782002181e582d7a00330041000cc01ac0033006d000cc019c00330065000cc0a5c00330953000cc11c40033046d000cc11a400330675000cc00840033099f000cc26f4003309f1000cc119c0033046b000cc11bc00330473000cc11d4003304c3000cc1bd4003300190011c0a3c004701730011c008c012702910049c0594012701630049c0584012701870049c064c012701950049c2dc4012704af0049c0abc0127009b0049c1b6c012705050049c129401270b110049c11dc012708230049c25e40127096d0049c2584012704ad0049c1284012703cd0049c0f2c0127017b0049c03b4012701910049c20ec012704870049c028c01270bb50049c01f4012708b50049c1704012702a90049c024c03cf052700f3c1e1c03cf09af00f3c1a340eed009382378024e02f6009382398024e0db6009382828024e0942009382538024e031a009380298024e01320093841e8024a0323067500c8c11bc032302af00c8c1b6c03230b1100c8c11cc0323047500c8c130c032306f500c8c2db40323006b00c8c01940323029700c8c254c0323023100c8c06c40323048500c8c03bc0323019100f3c129c03cf018d00f3c014c0f250191811880646059e0191829380646104a0191856d806460822019180fa8160201db06750076c11bc01db02af0076c1b6c01db0b110076c01ac01db006d0076c01a401db00650076c029401db00f30076c1a1401db07650076c048c01db02a30076c28c4031900a382378028e02f600a382398028e0db600a382828028e094200a3844e8028e156200a384188028e08ee00a381578028e162200a3823a8028e157200a382618028e0dea00a381668028e107600a382438028e176a00a3803e8028e0b5600a381648028e032200a38051803b6143200ed838d803b6014a00ed808e803b6025200ed80448024a014700a300764064604d2019183c3806460916019185418129a023b071b008ec0294023b00f3032e403b6074a00ed8539803b60f1a00ed8375803b601f200ed808e803b60bb200ed81ca817e201370021004dc27c401370467004dc254c01370471004dc010401370023004dc058c013704af004dc19d40137046d004dc11a40137099f004dc11ac0137046f004dc05cc01370165004dc2dc401370019004dc065401370193004dc0a44013709bd004dc0fb401370297004dc0b3c013702cd004dc026c01db04ad0076c25e401db01550076c19e401db06410076c079401db01e90076c208c01db09130076c0ab401db05a10076c141401db07210076c062401db01970076c11fc01db00ed00c8c0afc032304c100c8c06440901019781fb8065e04fa019785bd8065e03c60197829c8065e035a05588076c1c8401db05050076c120c01db0b710076c11bc01db006b0076c01b401db00670076c019401db06750076c0b3c01db02cd0076c03b4032f037700cbc1ee4032f019700f3c1adc03cf048700f3c01bc03cf06a300f3c03bc03cf078d00f3c1ea403cf012f00f3c2d0c03cf094d00f3c1cc403cf048100f3c09540321019782418065e059e019781668065e00ea019783518065e0f1a019780978065e023a019784a68065e1042019782408065e0592014880c4c0b34031302cf00c4c07940313067900c4c14240313007100c4c1adc090d00ed8237803b607da00ed8035803b600da00ed8032803b612a600ed833a803b60e5200ed8076806260f52018983bf8062616860189807d806260e62018983c9806260506018980d680626163604a6804dc0084013709bd004dc120c01370675004dc010401370953004dc11c40137046d004dc11a40137099f004dc27c401370467004dc11ac0137046f004dc05cc01370023004dc059401370b71004dc0abc01370163004dc12bc01370019004dc065401370193004dc058401370291004dc0a3c01370473004dc01ac0137006d004dc01a401370067004dc019401370297004dc0b34013702a1004dc062401370481004dc065c0137009b00f3c079c03db027900f6c052403db019100f6c06c403db02c900f6c09ac03db041100f6c099c03db023100f6c129c03db05c100f6c11fc03db034f00f6c083403db0a8300f6c063c03db05c700f6c0a2c03db01ef00f6c1ca403db047700f6c227403db04a100f6c07b403ef048700fbc2e0c03ef0b8900fbc2aa403ef039f00fbc1ea4114d01ef81d2807be070601ef84a0807be023a05f880f6c063c03db047300f6c11d403db082700f6c20c403db04db00f6c1b7403db06df00f6c2c4403db075900f6c03bc15c101e7804d8079e031201e780108079e13e201e782338079e12a601e782388079e008201e780118079e02c601e782578079e0cea01e782368079e08d201e784cf8079e08d601e782378079e02e601e780b28079e16e201e7800c8079e032a01e780c98079e052201e781478079e08e601e7823a8079e098601e784de8079e00d601e780368079e00ce01e780328079e0e1a01e783578079e141601e782528079e104601e784068079e113a01e782518079e171201e782a08079e12da01e780778079e123e01e783d48079e03ce01ed849a807b604e601ed85c5807b6135a01ed841781eca03cf047100f3c11b403cf046900f3c267c03cf09f100f3c119c03cf046b00f3c11bc03cf047300f3c11d403cf04c300f3c129403cf070d00f3c227403cf083100f3c126403cf0a0b00f3c2e2403cf026b00f3c09a403cf026700f3c129c03cf048d00f3c2a0c1359) (ReplayFast.packedGroup 3 0x238011803b6094e00ed80e282f7a0047006b0011c01a4004700670011c0194004706750011c1104004500a380018028e153607ea804dc01fc01370505004dc0fd401370675004dc0b3c01370357004dc0aac01370497004dc2ecc01370179004dc1bb4013701d9004dc170401370835004dc211c10750091833a802460a760091800c8024613b2009182338024608d6009182378024602f600918239802460db600918282802460942009180208024612a6009182388024608da009182348024610720091823a802460986009182528024600fe00918418802461046009184cc8024600d6009180348024600ce0091803280246052e009181478024600420091825380246031a009181a78024600a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2384ec8008e08ce002382358008e08de002382398008e08ea0023836d8008e0dbe002384a98008e08e2002382368008e08d2002383708008e10ee0023833a8008e0a0a002384138008e0942002380518008e00820023841c8008e02e6002384068008e0926002382618008e094a0023803f8008e1046002384cc8008e052e002380488008e0136) (ReplayFast.packedGroup 0 0x8e0032))))
def a5 : List (Nat × Nat) := [(12,0xc104c8240082021), (16,0x1c506f03041760a004f827411e084), (17,0x3b5033818209002080dc05e021), (73,0xa703380dc05b027811803600e), (77,0x1c08db265d070830414009f04e82380ae041), (81,0x16a012004f017804801e004), (142,0xfe07a03701600ae04f02300f806e016), (196,0x32e871410a065), (203,0xfd07083781ac0ce06603201820be05c02bc140090)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d83b3800b61126002d8249800b610ee002d80cc800b60042002d8253800b603ce002d8240800b603a2002d8221800b6005a01ed834e807b60dca01ed80f6807be07fe01ef811e807be06b201ef8307807be08fe01ef8076807be0a7601ef85e0807be139e01ef8241807be01f201ef81d281822005b02910016c11b4005b04690016c1d9c005b08770016c224c005b02a10016c2764005b04670016c11ac005b046f0016c11cc005b04750016c0d74005b03570016c03b4005b04a30016c13e4005b09cf0016c05c4005b00530016c12bc005b002d03cd407b613b201ed8233807b608d601ed8237807b608e601ed823a807b6098601ed8252807b6141601ed85c4807b6123a01ed8449807b60e1a01ed8150807b6052e01ed834e807b60dca01ed84c8807b606b201ed8248807b601da01ed827c807b6139e01ed8041807b60132093c80f3c276403cf046700f3c11ac03cf046f00f3c11cc03cf047500f3c130c03cf04a500f3c282c03cf0b8900f3c224c03cf02a100f3c1c2403cf01e700f6c1a7403db06e500f6c08f403db035900f6c11fc03db00ed00f6c280403db012304e74066608e2019982368066608d20199841c8066613b2019982338066608d6019982378066608e60199823a80666098601998252806660ece0199843b806661416019985c48066612da0199848e806661126019984cc8066602ea0199814b8066607820199827b8066607960199815980666033201ed85bf807b6081e01ed8240807b60d3a01ed80f3807b616be04a680cac0104032b095300cac11c4032b046d00cac11a4032b001900cac2664032b017500cac0a2c032b02a100cac008c032b09d900cac119c032b046b00cac11bc032b047300cac11d4032b04c300cac19d4032b083900cac05cc032b03f500cac01ac032b006500cac0a5c032b0b2100cac1204032b011700cac1c34032b06af00cac282c032b04a500cac209c032b080d00cac20c4032b0b8900cac1d9c032b087700cac065403db02b300f6c2dcc03db04a100f6c017403db000b00f6c15b403db040b00f6c2e3c03db04a300f6c260c03db0bb100f6c27b403db05c900f6c0d6403db03c500f6c124403db03d700f6c03b403db00a300f6c303c03db04f900f6c273c03db008300f6c02641279000b84a98002e08e2000b82368002e08d2000b800c8002e1072000b84ec8002e08ce000b82358002e08de000b82398002e08ea000b82618002e094a000b83b38002e10ee000b85058002e1712000b833a8002e0e1a000b84188002e101a000b84138002e1672000b80208002e00d6000b80368002e00d2000b80328002e0392000b80e28002e095e000b82538002e069e000b80f38002e0dca000b81ac8002e1356000b80768002e001604f880f3c0a8403cf035d00f3c043403cf00ed00f3c178c03cf012304e74065612a6019582388065608da019582348065600320195841c8065613b2019582338065608d6019582378065608e60195823a80656098601958252806560ece0195843b806560cea019580208065602e60195838680656101a0195824980656104e01958011806561332019580ba80656052e01958590806560902019581458065600da019580348065600ce01958032806560ad201958551806560ad60195847880656038a019581ff8065605220195825780656094e0195834e80656069e019581ae80656021a019580768065609f20195801680656009a019580928065600c6019583c78065600ae0195801e82ad2022f0175008bc2c84022f0481008bc11ac022f0953008bc11c4022f0675008bc0b3c022f007f008bc1bb4022f0aa3008bc15ac022f08f1008bc0714022f01d5008bc0764022f0291008bc1034022f0407008bc12bc022f04a7008bc163c022f0747008bc15fc022f02b1008bc090c022f009b008bc120c022f09e9008bc03a4022f011703c94026e08ba009b82d78026e03e603f88011c0064004709d90011c119c0047046b0011c11bc004704730011c11d4004704c30011c19d4004700410011c254c004704710011c11b4004704690011c20e4004701730011c2664004702970011c0b3c004702cd0011c1b6c004706e10011c11e4004705050011c1b7c004704a50011c21dc004708230011c2034004708310011c01fc004704930011c03b4004701910011c12b400470023004dc0b4401370b95004dc25b401370bd1004dc0744013701c9004dc0714013701d9004dc026c032b0b0300cac12bc032b04a700cac128c032b0bf100cac065403cf017500f3c15ac03cf040700f3c2eec03cf0747041d40656069e0195833a8065608ce019582358065608de0195836d806561622019584a98065608e201958256806560a0a0195841880656101a01958413806561046019582398065608ea0195836e8065600d6019580338065600ca019582368065609120195801d80656001a019585fd8065601220195803080656068601958301806560f3e01958388806560dd60195839780656164a019583308065611ee04aa80c8c11cc0323047500c8c19d40323050500c8c20340323049300c8c01fc0323082300c8c11e4032301cd00c8c25e40323009b00c8c15bc03230a9f00c8c128c0323016f04b04008e0032002384ec8008e08ce002382358008e08de002382398008e0db6002382828008e09420023823a8008e0dbe002384a98008e08e2002382368008e08d2002383708008e10ee002380768008e00820023841c8008e0986002382528008e00fe0023833a8008e1062002384138008e1046002384cc8008e07ea002380358008e00ce002380328008e052e002380bd8008e01460023801180646095e019181f4806460392019180c38064612c2019180b68064611f6019182b7806460526019181dd8064600a2019181518064602ee019180488129a030f017500c3c2a7c030f044300c3c0f04030f017100c3c2ecc09ed00ed854d803b612ce00ed800e81272012306db0048c1b74012308b70048c1224012300610048c00ec17f5) (ReplayFast.packedGroup 3 0x1e780118079e008201e784a98079e08e201e782368079e08d201e7841c8079e02e601e780358079e00da01e780328079e138e01e7806e8079e023601e783668079e150a01e782408079e17ae04ae80ccc0a0c0333022305d3400b612a6002d8238800b608da002d8234800b60032002d84cc800b60082002d80ba800b607ea002d814b800b6032a002d81e0800b609ee002d84b6800b6051e002d81d4800b60516002d8150800b60046002d84ec800b608ce002d8235800b608de002d8239800b608ea002d8261800b60cea002d841c800b602e6002d8035800b600da002d8034800b600ca002d859c800b60e1a002d8357800b61416002d8252800b6123a002d8413800b6101a002d8418800b61712))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e780b98079e08e601e784cc8079e052e01e7841d8079e092201e780cc8079e119a01e780668079e017e01e7800c8079e13b201e782338079e08d601e782378079e0cea01e784178079e004601e780358079e0f9201e781ce8079e074a01e782418079e171201e7833a8079e003201e784ec8079e08ce01e782358079e08de01e7844e8079e1062) (ReplayFast.packedGroup 1 0x79e008201e7803f8079e0cea01e784a98079e08e201e782368079e08d201e7800c8079e107201e784ec8079e08ce01e782358079e08de))))
def a6 : List (Nat × Nat) := [(5,0xe006082fc12008403f81b80bc04f02080bc04200a), (17,0x76a0608240082021), (22,0x70030412008b042010405e021), (72,0x76a357955038a08a04201b80c803e01e00ec064030017806801c004), (77,0x2000f907b03601a80d10660314170084), (118,0x16a0aaa0980480104042012), (139,0x76b2fc83841a80c1050027c13a098047022c108041), (195,0xe106f02f81780b7050027c13a08b), (200,0xe0465d07083501820af050027c13a041), (202,0x60824011c08b042010405e021), (204,0x7883841bc0d4064830414009d), (243,0xe066b0070833018209003e817009e04101d80bc04200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd582368035608d200d580168035612c200d580ca8035610ee00d5822080356050e00d5801180356003200d584ec8035608ce00d582358035608de00d582398035608ea00d58261803560dea00d5833a80356008200d5841c8035602e600d584cc8035600d600d580368035600d200d580338035600ca00d5814b80356059a00d5823c803560a0a00d5836e803560dbe00d5825280356101a00d5841880356113a00d5855880356171200d5807680356092600d5827c80356007600d580f38035606ae00d5800680356094600d580f680356172a00d582508035601a200d582878035600b200d5816480356021a00d5808380356069e00d5824080356116a00d585ab812ba01a3007f0068c018401a300fd0068c046401a309ff0068c176401a304810068c0afc01a300d50068c034403f300cd00fcc12fc03f3027900fcc296403f3048f00fcc2b5403f3047f00fcc1e0c03f301990578407b6003201ed84ec807b608ce01ed8235807b608de01ed833a807b6106201ed8011807b608e601ed823a807b6098601ed8020807b600d601ed8033807b600ca01ed84a9807b608e201ed80e8807b6039201ed8240807b6095e01ed8086807b60d0601ed8030807b613fe01ed82ec807b6094201ed83e1807b60e6a01ed85e88123a03cf007f00f3c19d403cf050500f3c203403cf047300f3c11d403cf03f500f3c0b3c03cf069300f3c125c03cf0bb300f3c05e403cf08fb00f3c076403cf05c100f3c20d403cf0847041d40656088201958011806560032019584ec8065608ce019582358065608de019584a98065608e2019582368065608d20195841c806560082019580358065600d2019580338065600ca0195814b806560cea019581a58065606f6019581bf806560ece0195848180656156a019580298065600c20195803f80656115a01958470806560526019581b88065611f6019585888065603a2019580e4806560902019582578065601e608368016c008c005b00190016c2764005b04670016c11ac005b046f0016c254c005b04710016c11b4005b04690016c2664005b03f50016c0104005b006b0016c019c005b00650016c0a5c005b06750016c05d4005b01950016c0a3c005b096d0016c2554005b03c10016c0f2c005b03e10016c13dc005b002d00f3c01fc03cf0bb300f3c090c03cf002100f3c0aac03cf047f00f3c129c03cf01ed00f3c079c03f3087700fcc1d9c03f3090300fcc2c4403f3006100fcc041c11c101ed8011807b612a601ed8238807b608da01ed8234807b6003201ed84cc807b6008201ed80ba807b607ea01ed814b807b609ee01ed8121807b608fe01ed85d9807b6055601ed8120807b600fe01ed8158807b60cea01ed841c807b613b201ed8233807b608d601ed8237807b602e601ed8035807b600da01ed8032807b6059e01ed8166807b6104e01ed8464807b6066201ed8039807b6066a01ed803d807b600f201ed856e807b60a0a01ed8390807b60d6e01ed8449807b60daa01ed8243807b60f4601ed8083807b608a201ed80cc807b6095601ed8398807b6164a01ed83ca807b609de01ed8254807b6057a01ed82ab807b603ae01ed82d6807b6057601ed80c3807b6022201ed84768240203cf095300f3c006403cf09d900f3c119c03cf046b00f3c19d403cf029700f3c010403cf047100f3c11b403cf046900f3c266403cf019500f3c00b403cf007f00f3c008403cf04a700f3c008c03cf017500f3c0fd403cf03c100f3c13dc03cf024300f3c11fc03cf0bb300f3c0aac03cf024100f3c0f2c03cf096d00f3c0a3c03cf046f00f3c11cc03cf047500f3c130c03cf083900f3c05cc03cf006b00f3c01b403cf006500f3c079c03db050500f6c1b7403db06df00f6c2c4403db083100f6c227403db0ab100f6c128403db083b00f6c124403db0b8900f6c03b403db019900f6c07b403f3048f00fcc12fc03f301ef00fcc045403f3066b00fcc0af403f30b4900fcc1e54095501ef82ec807be0ec201ef801e8141a03db00cd00f6c20bc03db00bf00f6c1c6403db011b02ee4079e12a601e7800c8079e13b201e782338079e08d601e7833a8079e052e01e780208079e08e201e782368079e08d201e784cc8079e032a01e780168079e00fe01e780108079e094e01e780118079e02ea01e781fa8079e078201e7827b8079e048601e7823f8079e176601e781558079e048201e784b68079e051e01e7841c8079e08de01e780b98079e08e601e780358079e00da01e780328079e059e01e781668079e03ce01ed8250807b6122601ed834d807b60e3a01ed8390807b6033201ed8284807b600ea01ed8076807b60e6201ed8503807b60daa01ed808a81c6203cf095300f3c006403cf09d900f3c119c03cf046b00f3c19d403cf029700f3c010403cf047100f3c11b403cf046900f3c266403cf019500f3c00b403cf007f00f3c008403cf04a700f3c008c03cf017500f3c0fd403cf03c100f3c13dc03cf024300f3c11fc03cf0bb300f3c0aac03cf024100f3c0ac403cf095500f3c0f6c03cf03cb00f3c0a3c03cf02a100f3c20e403cf046f00f3c05cc03cf006b00f3c01b403cf006700f3c019403cf02cf00f3c079c03db071d00f6c1c8403db00ed00f6c07b403df073100f7c0a0c03df019900f7c0fe403df02b500f7c2b9c03df088d00f7c224c03df09cf00f7c1b5403df048300f7c045403df01070347407b612a601ed8238807b608da01ed8234807b6003201ed84cc807b607ea01ed814b807b609ee01ed8158807b613b201ed8035807b600da01ed8033807b600ca01ed833a807b6059a01ed80f6807be0d6e01ef80fb807be03de01f9815e807e6018201f983ca812aa03ef084500fbc046c15ad01ef8011807be003201ef84ec807be08ce01ef8235807be08de01ef8035807be00da01ef8032807be140e01ef806e807be022a01ef84a1807be0c0e01ef8366807be144a01ef8243807be057201ef8240807be1336048280f6c033403db050900f6c02fc03db0a0700f6c03740889) (ReplayFast.packedGroup 3 0x10780b98041e055e010785b88041e02de010781ad8041e1712010782208041e0542010780118041e1332010781fa8041e00d6010780368041e00d2010780338041e00ca0107814b8041e059e010781668041e172a010782218041e020e01e780308079e01fa01e782ec8079e0bb601e7815f8079e00ba01e781c58079e090201e7813c8079e0aea01e782918079e058a01e7812d8079e04c201e782028079e090601e782578079e175201e782a28079e11c601e783888079e10ae01e783dc8079e07d60af68083c11ac020f046f0083c11cc020f04750083c130c020f06f50083c143c020f00590083c0b24020f010d0083c041c03cf034f00f3c120403cf08b500f3c2d5c095d00d584a98035608e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2cd00f3c074403cf01c900f3c07b403cf048100f3c12bc03cf010d00f3c1a0c03cf075d00f3c018403cf071100f3c176403cf0b2500f3c1fec03cf04ab00f3c0e0c03cf038702674041e00820107803f8041e005a010784b08041e0cea010784a98041e08e2010782368041e08d20107800c8041e1072010784ec8041e08ce010782358041e08de) (ReplayFast.packedGroup 1 0xf3c0d6c03cf0b8900f3c0a8403cf002300f3c006403cf09d900f3c119c03cf004100f3c01ac03cf006700f3c019403cf095300f3c11c403cf046d00f3c19d403cf))))
def a7 : List (Nat × Nat) := [(22,0x30412008b042010405e021), (104,0x1daceac71709d83901c20d406082f814009f04e82000c804f02280f807803801800bc05400e), (106,0xe040c1048021008203b017808401c004), (131,0xe060e106082f812008402d810407602f015008403400e), (202,0xc1048021c08203b017808c04200e), (243,0x30417e09002d810407602f015008403400e), (247,0x3a01bb4aa812e037019007c03b01800bc01c004), (251,0x8003e81c40ca05c0278114078030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4710117c11b4045f00310117c00f4045f003b0117c12ac045f048d0117c12cc045f0b250117c0d24045f04a90117c1134045f0a870117c15cc045f025304664088e1712022384498088e00d6022380328088e12a6022382388088e08da022382ec8088e00620223801e8088e0956022384628088e164a02238498812a203ff002300ffc120403ff027900ffc010403ff01d100ffc01fc03ff044100ffc19d403ff095300ffc11c403ff046d00ffc11a403ff001900ffc20e403ff09d900ffc119c03ff046b00ffc11bc03ff017300ffc266403ff006b00ffc01b403ff006900ffc019c03ff006500ffc0a5c03ff02cd00ffc0d7c03ff037d00ffc0de403ff03a100ffc0e8c03ff00ed00ffc015403ff04f900ffc018403ff00fd00ffc046403ff003b00ffc176403ff02bf00ffc033403ff0a5900ffc2b5403ff08cd00ffc11fc03ff078300ffc066415e101f9814b807e6008201f984a9807e608e201f98236807e608d201f9800c807e6133201f984ec807e608ce01f98235807e608de01f9833a807e6107201f980b9807e6005a01f984b0807e6001a01f980f3807e603fa01f9806a807e6032a01f9843b807e6050e01f98035807e600da01f98032807e603f201ff8390807fe171201ff806b807fe06be01ff8266807fe01da01ff8091807fe09f201ff801d8176203fb007f00fec0fd403fb067500fec0b3c03fb02cd00fec0ad403fb083100fec01dc03fb049500fec1b0403fb06ad00fec2ecc03fb017900fec23ec03fb01d900fec170403fb083500fec211c07f101f98020807e603ce01f9803f807e601aa01f984a9807e608e201f98236807e608d201f98016807e612c201f980ca807e610ee01f98220807e6050e01f9800c807e613b201f98233807e600d201f98033807e600ca01f9814b807e60cea01f980fc807f600a601fd8030807f603fa01ff838e807fe01da01ff827c807fe007601ff80ff8088e0e52022381068088e0a76022381f48088e0392022380b68088e11f6022382b78088e0526022381dd8088e17f60223815180142041b04af0106c0d3c14c501ff8522807fe0cf601ff8149807fe069e01ff847d807fe039204ae80fec254c03fb047100fec11b403fb046900fec00b403fb096100fec065403fb087700fec035403fb01f900fec018403fb004100fec079c03fb007f00fec110403fb028700fec008c03fb001900fec276403fb046700fec11ac03fb046f00fec266403fb006700fec019403fb029700fec19d403fb089d00fec126403fb01fd00ffc03b403ff04f900ffc07fc041b0a450106c19ec041b02930106c0d3c041b08fb0106c0724095d01ff8016807fe12c201ff8143807fe003201ff84a9807fe08e201ff8236807fe08d201ff80ca807fe10ee01ff8032807fe00ce01ff84cc807fe13b201ff8011807fe088201ff80f3807fe01aa01ff80fc807fe00c201ff833a807fe08ce01ff8235807fe08de01ff844e807fe093201ff80fe807fe01da01ff827c807fe007601ff8091807fe00da01ff8020807fe01ae01ff8266807fe00fe01ff841c807fe02e601ff8035807fe052e01ff8167807fe118a01ff8246807fe03fe020d825580836041a022381648088e02060223823f8088e04fa022384578088e04860223841a80fe2041b003b0106c116c041b033d053d407fe00c201ff8022807fe024601ff8220807fe004601ff800c807fe13b201ff84a9807fe08e201ff8236807fe08d201ff84cc807fe00d601ff8036807fe00d201ff8033807fe00ca01ff8592807fe095201ff8013807fe03fe020d802b808360bf6020d81a8817ca03ff02c900ffc040c03ff047f00ffc09f403ff024300ffc093c0a8d01fd81a3807f6069201fd842c807f600aa01fd8522807f6006201fd8164807f6020601fd8246807f6095601fd823f807f604fa01fd8121807f6049e054680fcc006403f309d900fcc119c03f3046b00fcc11bc03f3004100fcc01ac03f3006500fcc254c03f3047100fcc11b403f3067500fcc07b403f300ed00fcc0d7c03f3071d00fcc035c03f305d900fcc17d403f3003100fcc00f403f304ab00fcc231403f30b2500fcc009c095100d7802e8035e019600d7806b807e617a208cc80f6c282403db0a0700f6c017403db07fb00f6c035c03db0bd104664079e001a01e7806a8079e12a601e782388079e08da01e782348079e005a01e784b08079e032a01e7843b8079e050e01e780118079e003201e784ec8079e08ce01e782358079e08de01e782398079e08ea01e7833a8079e008201e7841c8079e02e601e784cc8079e00d601e780368079e00ca01e783868079e141601e784068079e106201e785c48079e092601e783728079e0d3a01e781ac8079e02f201e780768079e09f201e7801d8079e03ce01ed80e8807b6039201ed8240807b6095e01ed80f6807e60f2e01f9834082ad203db00f300f6c048c03db005300f6c20f40f6901e7800c8079e13b201e782338079e08d601e782378079e08e601e7823a8079e12a601e782388079e08da01e782348079e107201e785058079e171201e7833a8079e0e1a01e784188079e005a01e784b08079e054201e780118079e008201e780b98079e133201e780358079e00da01e780328079e052e01e785ca8079e11f601e7848e8079e16fe01e784498079e090201e784e78079e024601e783858079e129601e7808582ad2001b00d50006c254c001b04710006c11b4001b04690006c00b4001b09610006c0654001b08770006c1104001b02870006c0a84001b00230006c19d4001b00410006c0064001b08390006c2764001b04670006c11ac001b046f0006c05cc001b09990006c01ac001b00670006c0194001b035d0006c0d6c001b02af0006c03b4001b0b890006c2dc4001b04f90006c05bc001b003b0006c003403cf01e700f6c2e5403db010700f6c1c3403db091d00f6c20c403db089300f6c273c03db006100f6c143c03db005900f6c043403db02a300f6c0d3c03db048100f6c12bc03db03e900f6c0984036d) (ReplayFast.packedGroup 3 0xd180768034600ea00d180378034615ce00d1827c80346007600d181178034601a20237835c808de0d36023782258121a045f045b0117c0164045f02c90117c0d3c045f0b570257407fe055601ff8011807fe090201ff813c807fe008201ff80e8807fe00fe01ff84a9807fe08e201ff8236807fe08d201ff843b807fe088201ff800c807fe13b201ff8233807fe08d601ff8237807fe08e601ff8033807fe00ca01ff833a807fe113a01ff8250807fe093201ff80ff808be0446022f806e808be00c2022f8117808de08b60237802c808de0592023781a7808de16ae04ae8117c2e24045f04670117c11ac045f046f0117c19d4045f080d0117c01ac045f006d0117c019c045f00650117c254c045f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd82358003608de000d80b98003608e6000d84cc8003600d6000d80368003600d2000d80338003600ca000d814b80036059e000d81668003601aa000d819580036001a00d180f38034600fe00d180fe8034603f200d182408034603a200d1813c80346172a00d1847d80346052600d180bc8034616e200d180ff803460e3a00d18390803460d82) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd82388003608da000d823480036005a000d84b080036032a000d843b800360882000d8143800360046000d833a800360082000d800c800361072000d84ec8003608ce) (ReplayFast.packedGroup 0 0x3612a6))))))
def a8 : List (Nat × Nat) := [(6,0xc1048021008203b017808401c004), (107,0x3819ac0cba1c504f81fc0de02f), (246,0x1d58e0665d2aa071425c09f03f819007c03b01800bc01c004), (262,0x6362fc84d816c07f03380ec07002f), (273,0x381974425c0c1039019009e04101d80bc04200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581f48001609060005809b812ba0007002d0001c2584000700230001c19d4000700410001c254c000704710001c11b4000704690001c0064000708390001c2764000704670001c11ac0007046f0001c05cc000709990001c0fd40007006d0001c01a4000700650001c0a5c000702cf0001c00340007028f0001c01cc000700030002c0744000b01c90002c075c000b01d90002c1204000b04af0002c00140013007f0004c0074001304890004c002401ab00d1006ac034c01ab083b006ac1c7401ab00ed006ac1c7c10ed00d381678034e048200d383a38034e0b8200d384238034e040600d381028034e052600d380bc8034e147a00d385bc805a201a3034f0068c20d401a30ba70068c2ecc01a302430068c07ec01a301eb0068c07d401a3016f0068c11fc01a305c30068c159401a301030068c0b1401a3029b033f401ee059e007b81fc801ee1076007b815a81ca200c702cf0031c066400c7003b0031c0fe400c7083b0031c0ad40e51003b8120800ee043a05c08004c0a3c001302cf0004c0afc00130009001dc0174007700cb001dc034c007700cf001dc2aa40077065b001dc085c00770199001dc2f6407f1001d802080076000a001d803f800760032001d84ec8007608ce001d84a98007608e2001d8001800760392001d825780076069e001d80118007603a2001d82408007603b2001d80ea8007603ae001d800680076051e001d80168007612c2001d81508007608d6001d82378007608da001d8234800761332001d80358007600ce001d8032800760cea001d801d80076067e001d819d8007617f6001d802f8007600c2001d80318007601fa001d83cb80076003a007b8301801ee14b6007b802e801ee0196007b8067801ee0906007b860582aa2003b0041000ec01fc003b0023000ec19d4003b0953000ec11c4003b046d000ec11a4003b0019000ec20e4003b09d9000ec119c003b046b000ec11bc003b0173000ec2664003b006b000ec01b4003b0067000ec0a5c003b02cf000ec0a6c003b0711000ec2c94003b04ab000ec17bc003b0299000ec0d54003b0563000ec205c003b0655000ec0ed4003b02b9000ec1094003b056b000ec1d14003b03f9000ec05e4003b0483000ec1d1c003b022b05b8400160032000584ec8001608ce000584a98001608e200058020800160006000580e480016095e000581a7800160046000580e8800160902000580168001612c20005800680016051e0005803980016050e000581508001608d6000582378001608e60005823a800160986000582368001608d20005841c8001600d6000580368001600ce00058032800160cea00058166800160e1a0005850580016094a000584068001601ae000585c4800160a82000583b38001610ee00058002800760942001d85e8800761436001d80058007609f2001d801d80076067e001d81a18007617f6001d80938007600c2001d803180076003a007b8301801ee0f3e007b841e801ee0e22007b855a801ee0dca007b8592801ee0212007b8330801ee0a4204aa800ec1eb4003b06f3055a4002e0ee2000b80768002e003a02d28002c19d4000b00410002c0064000b09d90002c119c000b046b0002c11bc000b09530002c11c4000b046d0002c11a4000b08390002c11cc000b04750002c130c000b04a50002c008c000b00030002c0744000b04810002c1c34000b00d70002c2034000b000d0002c00140017070900054000e005a000384b08000e001a000381478000e00e60003800c8000e13b2000382338000e08d6000382378000e08e60003823a8000e09860003833a8000e0082000384a98000e08e2000382368000e08d20003841c8000e02e6000384cc8000e052e000385ca8000e00f2000382528000e123a000383b38000e0006007b83f5801ee10ee007b816982a6a00f3007f003cc1bb400f3056f003cc05e400f3016f05b8401ce0cea00738020801ce12a600738238801ce08da00738234801ce00320073841c801ce13b200738233801ce08d600738237801ce02e6007384cc801ce052e00738413801ce0e1a0073803f801ce00e60079847d801e60ade007980bc801e602de0b708039c010400e709530039c11c400e7046d0039c11a400e700190039c20e400e709d90039c119c00e7046b0039c11bc00e706750039c209c00e7070d0039c01fc00e701730039c0b3400e702cf0039c01e400e704950039c01ec00e703350039c01cc01a303330068c232401a304410068c008c01a309990068c0fd401a3006d0068c01a401a300670068c019401a302970068c074401a301c90068c075401a301d90068c120401a304af0068c1fec01a300d50068c0d5c01a300d10083c1a8c020f02930083c05bc0ad500d58360803560d5a00d585d98035602f200d582e080356106a00d58423803560d6e04868068c0d3c01a303570068c043401a306a30068c015401a301270068c12c401a305fd0068c0b0c01a302c50068c03a401a304830068c08ac0b61000d8150800360046000d800c8003613b2000d82338003608d6000d8237800360082000d80358003600d2000d80328003612a6000d82388003608da000d833a80036059e000d816680036001a00d1841380346066200d1819a8034600f600d180688035603a200d580e480356090200d58257803560ff600d583d180356095600d5859280356095200d58388803560bea00d5802281f5201a300410068c254c01a304710068c11b401a304690068c006401a308390068c276401a304670068c11ac01a3046f0068c19d401a3000d0068c209c01a3070d0068c01fc01a301730068c0b3401a302cf0068c01e401a304950068c217401a307210068c141401a3007b0068c0cd401a3032f0068c0cc401a3002d0068c258401a309990068c01ac01a300690068c019401a302970068c2e5401a308fb0068c2b7401a302930068c05e401a308930068c088c01a306ad0068c1e8c01a300450068c041c01a304ab0068c00f401a30b250068c1ca401a304a90068c009c0bd5) (ReplayFast.packedGroup 4 0x1c008c000700190001c2764000704670001c11ac0007046f0001c11cc000704750001c130c000706750001c0104000709530001c11c40007046d0001c11a4000708390001c05cc000709990001c0fd40007006b0001c01b4000700650001c0a5c0007002d0001c2584000700030002c129c000b01c50002c2f74000b01770002c23ec000b02b30002c2dfc000b007f0002c1204000b070d0002c282c000b04a50002c2474000b005d0002c209c000b080d0002c20c4000b0b890002c1d9c000b08770002c002c000b06ff0002c1fac000b00050004c0034001301370004c227c00130009000ec048c003b0a03027440036038a000d82578003602da000d81ea80036163e000d81dd806e20013070d0004c209c001307eb0004c1bfc001304730004c11d4001304c30004c1294001307670004c282c00130b890004c20c40013080d0004c0174001302b30004c04dc0013089f0004c120c001301230004c2f8400130a03023f400160032000584ec8001608ce000582358001608de0005833a8001612a6000582388001608da000582348001610720005802080016005a000584b080016052e0005800180016094e000580e2800161332000580bb8001611f60005803f800160e1a000584138001602e6000585ee80016123a000582398001608ea0005826180016094a000583b38001610ee00058005800160fd6000580118001616fe00058240800160566000580358001600da000580328001607de))
def a9 : List (Nat × Nat) := [(1,0x182090042010405e021), (5,0x2d415541c00980480180082021), (29,0x4001e20e106f033414009d), (49,0x65d0e284001e20e106f03501820a004e82100d4066), (60,0xe106a030417c0a004f827411c087), (61,0x32e87141a80cc06402100d4066), (104,0x3b584001c20de06a032418a0b6050027c13a08e04382000fe06e01f00ec070037), (105,0x1dac38a10007f03841bc0cd05e028013e09d04001b8076037)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd582858195a01770019005dc276401770467005dc11ac0177046f005dc11cc01770475005dc0a5c01770041005dc254c01770471005dc11b401770469005dc266401770675005dc20e401770173005dc008c01770003005dc12b4017701cd005dc002401770979005dc00740177070d005dc203401770b95005dc247401770709005dc0b2c017704c3005dc129401770767005dc21dc0177000b005dc282c01770b89005dc20c40177006b005dc01b401770069005dc019c01770065005dc130401770073005dc0ea401770175005dc15a40177056d005dc102c01770b8f005dc183c01770983005dc1524017700eb005dc06b417fd00738235801ce08de00738239801ce08ea00738386801ce101a00738249801ce104e007384bc801ce12c200738244801ce00aa0073805d801ce01e600738078801ce0dca0073855a801ce0d2e0073809381bca00ab0a61025740076022e001d803c82582001300410004c0064001309d90004c119c001309530004c11c4001300030004c12b4001301cd0004c008c001306750004c11b4001304690004c20e40013046b0004c11bc001301730004c2664001303f50004c01b4001300650004c0a5c001302cf0004c0b34001306790004c0eb4001301e50004c07a4001303af0004c208c001307810004c06240013090f0004c2e64001305bf0004c1414001307210004c1c34001304a70004c0074001304810004c002400ab0b79002ac21bc00ab01ad002ac1cc400ab0707002ac0a0400ab03f5002ac073400ab086f002ac06b400ab0731002ac06a400ab03ef002ac01fc00ab0243002ac11fc00ab0005002ac0ac400ab00550039c16bc00e7057f0039c0ae400e702a90039c157400e7095b04ac4002600460009800e8002609020009800c8002613b2000982338002612a60009823880026000600098256800260082000980e6800260cea0009816680026059e000980f48002608da00098234800261072000982358002608de00098411800260e1a000984cc80026052e000981d6800260f02000982538002600fe000981fa80026075e000982df8002604860009823f80026000a00098158800260baa000981498002602e6000980338002600ca000982418002613d200098004801ce0232007381f4801ce0d0604ae802ac090c00ab047f002ac01fc00ab02b1002ac073400ab03f5002ac0b1400ab040d002ac2d2c00ab056f002ac055400ab0913002ac156400ab0b07002ac06b400ab0131002ac21bc13d1001d8011800760032001d84ec8007608ce001d84a98007608e2001d800180076095a001d802080076039a001d833a80076059a001d81678007603d2001d82368007608d2001d841c8007608d6001d8237800761046001d8386800761332001d814b80076075a001d83c080076094e001d803f8007607ea001d81d7800760b7e001d81218007608fe001d8002800760562001d82ea800760526001d80b98007603ca001d85cc8007600da001d80338007600ca001d85dc80076173a001d813c800760906001d82ba800760d1e001d8130800760232001d8341812ba000b02c90002c040c000b04810002c2e74000b027902b94000e00460003833a8000e0082000384a98000e08e2000382368000e08d20003800c8000e1072000384ec8000e08ce000382358000e08de000380b98000e1332000381fa8000e00da0003814b8000e059e000381668000e0006000581d3800160cf2000581d580016075a000580f28001603d2000581d780016076200058411800160f02000580c4800160b7e00058282800160e420005838680016094e000581218001609320005803f8001608fe0005800280076003a005582408015603a20055802a801ce059200738082801ce0ae6007382b8801ce091a00738129801ce16fa007382ac82d2a00ab0023002ac01ac00ab0953002ac11c400ab046d002ac11a400ab0019002ac266400ab0675002ac010400ab0839002ac276400ab0467002ac11ac00ab046f002ac05cc00ab0003002ac19e400ab02cd002ac0b3c00ab01e5002ac07a400ab001d002ac120400ab01d1002ac00b400ab0483002ac208c00ab070d002ac0a5c00ab03f5002ac0eb400ab03af002ac16fc00ab0243002ac11fc00ab02b1002ac1e0400ab04a7002ac175400ab0293002ac01b400ab0067002ac019400ab068f002ac046400ab0683002ac015400e704af0039c0a8c00e703e90600400b60cea002d85c68263a003b006d000ec0064003b09d9000ec254c003b0471000ec11b4003b0469000ec2664003b03f5000ec008c003b0003000ec0e9c003b0675000ec0b3c003b03ab000ec0eb4003b02cd000ec0794003b01e9000ec0ec4003b0467000ec11ac003b046f000ec208c003b0041000ec0a5c003b0781000ec20e4003b070d000ec0ebc003b05bf000ec090c003b047f000ec0014003b02b1000ec129c003b0173000ec2e64003b090f000ec019c003b0103000ec0074005b09e90016c17dc005b03ef0016c2de4005b02c30016c003407cd001d84a9800760032001d84ec8007608ce001d82358007608e2001d82368007608d2001d84cc800760082001d814b800760cea001d8167800760006001d81d6800760f02001d8253800760046001d841c8007608de001d8411800760e1a001d81fa80076075e001d82df800760486001d823f800760206001d838e800760e3e001d843b8007601da001d8390800760a0a001d82ea800760526001d80b980076059a001d80f28007603d2001d85cc800760312001d81428007600d6001d80338007600ca001d808a800760232001d80f6800760d06001d814780076095e001d80b882ff2001b03d90006c2ea4001b025f02d840026020600098163800260c9a000986008002602320009815180152000b09530002c119c000b046b0002c129c000b02a10002c11c4000b046d0002c0a0c000b01e10002c0a04000b01df0002c09e4000b07310002c24dc000b04830002c21b4000b04810002c12ac000b09270002c0e9414e1) (ReplayFast.packedGroup 3 0x398237800e602e600398011800e6000600398256800e6039a00398004800e612f20039800e800e6167200398239800e608ea00398261800e6094a003983b3800e610ee00398005800e61416003985c4800e60e1a00398418800e6101a00398413800e6172a0039848e800e60d5e003981fa800e600d600398036800e600d200398033800e600ca00398384800e609820039805d800e600e600398241800e60516003981d4800e602ea0039827c800e60ad2003982b6800e60816003985c7800e60c1e00398251800e61762003984f6800e6010600398073800e6078a0039809f800e60922003982f2800e60c6600398255800e6023e00398090800e6025200398254800e616a60039801c80356127a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398240800e6007200bb8253802ee02ee00bb858f802ee17be00bb8205802ee171e00bb84c1802ee0b9200bb81eb806f201070b7f0041c2c840107056f0041c05e4010701750041c2dc40107016f04b0400e60cea003984a9800e608e200398236800e608d20039800c800e6052e00398020800e61332003984ec800e608ce0039841c800e608d6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3800c8000e13320003841c8000e13b2000381fa8000e08ce000382358000e08de000380b98000e00460003800180026095a000980e6800260012003984bc800e60106) (ReplayFast.packedGroup 0 0xe052e000384a98000e08e2000382368000e08d20003833a8000e0082))))))
def a10 : List (Nat × Nat) := [(1,0x608240082021), (2,0xed60e407083781820be05781f40f603b), (6,0x4001f20d806b82e81700b3), (14,0x76b2fc83841a80c105f028013e09d04c0238108041), (22,0x7f83e41c80d406603201820be04e8240082030), (42,0x6362fc835015e0a004f823810e036), (57,0x6362fc955038a0e006a02f815e0a004f822810808003f81b80c005e01f00f0076038), (65,0xff06a030417c0a004f827411c084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4730056c2f94015b0a4d02504023e00fe008f83868023e0d56008f84f281442002301cd0008c000c0023014f0008c0a5c002300410008c15b40023040b0008c260c002306750008c0064002302b30008c01fc0023070d0008c1abc0023008d0008c258400230aff0008c2e3c00230b730008c2dfc002301ab0008c01ac002300650008c0b3c002309530008c0044011f04a70047c1aac011f03070047c0b84011f030b0047c2794011f0be50047c005c011f0b890047c20ec011f00eb0047c0c24011f02db0047c1f8c011f013b0047c1524011f082f0047c0fb4011f01630047c15dc011f09c50047c0c34011f03e10047c206c1511001185b880046055e00118148800460d5e001180e6800460006001180d58004600d6001180368004600d2001180338004600ca0011814b800460cea001180478004608de001182358004608ce0011843d8004613a6001180b18004610aa0011835480046069e001183b280046073e001180798004601e2001184da8004610a600118252800460db60011846280046090600118085800460de6001184ea80046024e001180988004615020011802b80046002200ad81ca81b32011f06af0047c1c34011f014f0047c0734011f01ab0047c11cc011f0be50047c2034011f08310047c2274011f04750047c1284011f04a30047c130c011f0a0b0047c0d64011f04a50047c2e24011f07670047c1b6c011f08cd0047c03ac011f082f0047c1524011f08690047c120c011f00e70047c12f4011f05e50047c251c011f04c70047c04b4011f093f0381402360522008d800180236029e008d80e6802360356008d80368023600d2008d803280236052e008d84a98023608e2008d833a80236059e008d85938023602c2008d80b680236076a008d81de8023613a6008d82c2802361566008d822b8023608ce008d859580236057e008d82358023600aa008d80d08023608de008d82538023608e6008d840680236069e008d823a802360946008d807981d920083007f0020c1c34008304770020c2dcc00830b7f0020c0acc008300190020c000c0083014f0020c0734008301ab0020c01ac0083006d0020c01a4008300670020c0194008302970020c254c008304710020c11b4008304690020c19d4008304190020c062c00830b710020c25dc008302ab0020c00dc008309d30020c2444008304670020c11ac0083046f0020c11cc00830be50020c2034008308310020c2274008304750020c2934008304c30020c282c008306e50020c129400830b890020c0d74008307670020c1b6c008308cd0020c03ac008308770020c1204008309d70020c20bc008309d10020c2754008304830020c00e4008309610020c1874008300730020c015400830b1d0020c1d34008304ab0020c04b4152100398237800e60786003980bf800e609e200398253800e6090e003984a3812f2006f014f001bc0734006f0419001bc2dc4006f07d1001bc062c006f01ab001bc0fb4006f0ba5001bc257c006f03df001bc04e4006f0133001bc078c006f0873001bc2584006f0acd001bc146c006f0b2f02c9400660006001980a780066039a001980d58006600da0019803380066052e0019833a80066059e0019856480066172a00198041800660012001980118006600fe001982058006608120019800c800de0652003782b6800de09020037818f800de0636003780ba800de087e00378284800de12c20037818b800de08a2003784be800de09e200378517800de0d3e003782b2800de139a00378146800de05fa0037823e800de033600378154800de044e003785c2800de05f200378526800de0186088e8011c15a40047056f0011c05d40047016f04b0400660cea0019814b8006600060019800480066039a001980a7800660106001985ca8006607ea00198564800660356001980358006600da001980348006600ce0019803280066059e001981598006600fe001982058006608120019858f800660ada001980ba8006612c20019800c8008e004600378278800de165a003781fc800de156600378210800de1612054a8011c073400470ac90011c2e540047014f0011c020c004700090011c0aac004702930011c008c006f046f001bc11ac006f0175001bc06ac006f028d001bc050c006f0185001bc1ad4006f0037001cc2acc00730457001cc10f40a95003780e6800de1592003785ca800de029e00378041800de001200378155800de004600378237800de08d6003784b0800de07fe003781fa800de035600378167800de0536003780cd800de076e003780ce800de033e003784e6800de0d5200378359800de069e003781a6800de006e0039815f800e609f60039814f800e617f60039802f817ba006f034d001bc0aa4006f02cd001bc2a04006f0039001bc156c006f0451001bc2dbc006f02bb001bc00dc0083088f0020c216c008308d70020c0e0c008300ab0270400de063200378464800de0a120036801cc0b3c00730227001cc0fe4007304ff001cc09ec11a100378191800de143600378506800de148e0037835e800de091200378190800de015a0037801b81d520047070d0011c0b34004704730011c2f940047080d0011c11d4004704a10011c124400470a4d0011c1b94004704c30011c04340047008d0011c1294004705e30011c23340047012d0011c197c0047008f027a400660006001980a780066039a0019814b800660ada001980ba8006612c20019858f800660e1a00198564800660356001980368006600ce001984a9800660cea00198253800660d560019818280066060e001982888006608d6001985f28006612fa0019827880066145e0019835a80066149a00198184800660aca00198146800660186001984178006603360019844780bda001303f50004c053c001301cd0004c06ac00130b710004c05e4001309b70004c15a400130b8f0004c260c0013072d0004c2ec4001303d70004c04f4001301430004c2584001303bd0004c2acc001304570004c10f40013054b0004c149c0379) (ReplayFast.packedGroup 4 0x8c0064002300030008c053c002301cd0008c06ac0023006b0008c01b4002300690008c0a5c002306750008c0b3c00230b7f0008c01fc00230b730008c01040023056d0008c102c00230b710008c105400230011000bc1204002f031f000bc21fc002f02e3000bc1b6c002f00170014c1294005302dd0014c130c005303ed0014c058c005301610014c1fd40053082b0014c0c0c005309610014c118c0053008d0014c00a4011f044b0047c1f8c011f04f10047c04ec011f05770047c0f14011f09c50047c0f84011f08e70047c164c011f081b0047c10cc0c490029818b800a607f2002985b4800a612d6002985f4800a60b66002982c2800a6055200298192800a603460029809c800a605fa0029817c800a60052008f81a68023e016608d68046c0b3c011b02bf0046c2934011b097f0046c089c011b09a701fc400460006001180a780046039a0011814b800460082001182b6800460816001184c18004605220011803f800460d5e001183868004616e6001185bf8004605660011800c80046035600118035800460cea001180468004612c20011857f800460022008f815f8023e09f6008f822b8023e078a008f80d18023e0536008f82788023e0b0a008f81448023e011e00ad8056802ee08de00bb8235802ee08ce00bb835a802ee13a600bb80b1802ee027200bb8354802ee0d6600bb83cd802ee009e06668056c1c34015b))
def a11 : List (Nat × Nat) := [(4,0x38a0d606a030415e0a004f8274122084), (8,0xdf06a030415e09f0420180082021), (12,0xd406082bc13e09d0420180082021), (17,0x6f035c17c0a004f827411c084), (27,0xe2837c1a80c1057828013e09c04d8264122084), (28,0x1dacd1065e31a83f41ec0c1058028013e09b048823811607f03c81c80e206e03201780a805001f00c0044012)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad8255802b6095200ad8257802b60cce00ad802781e6a014306750050c0b3c014302970050c000c014301ab0050c053c014300170050c00440143001f0050c006c014302950050c254c014304710050c11b4014304690050c14ec01430a610050c25840143007d0050c05c4014300090445401f60cea007d8167801f6052e007d8001801f60356007d80a7801f6002e007d8008801f6039a007d84a9801f608e2007d8236801f608d2007d82b6801f60ade007d80ba801f6006e0906802fc0afc00bf0059002fc19d400bf02cf002fc0a5c00bf0003002fc06ac00bf014f002fc005c00bf0011002fc073400bf0953002fc11c400bf046d002fc11a400bf005f003ec2acc00fb043d003ec01f4014300190050c15b4014303cf0050c2584014300a10056c04cc015b01770483400660cea0019816780066052e00198001800660356001980a780066002e0019800880066003e0019800d80066039a001984a980066003200ad84b0802b6079e00ad81e2802b6034a00ad82b4802b6094e00ad85c7802b608d600ad82338222200fb0059003ec19d400fb02cf003ec0a5c00fb0003003ec06ac00fb014f003ec005c00fb0011003ec007c00fb001b003ec073400fb0953003ec11c400fb0441003ec028400fb03cf003ec0f1400fb0569003ec15b400fb0b8f003ec222400fb0467003ec12bc00fb034f003e40286002e00a184b08028612fa00a182a580286076a00a181f980286159a00a1856480286028600a1858480fe200fb0059003ec0a2400fb0675003ec0b3c00fb0297003ec000c00fb01ab003ec053c00fb0017003ec004400fb001f003ec006c00fb01cd003ec01ac00fb006d003ec01a400fb0065003ec254c00fb0471003ec11b400fb03cf003ec0f1400fb0569003ec2e6c00fb056d003ec13c400fb0587003ec0acc00fb0291003ec2e3c00fb040b003ec0aa400fb0517003ec222400fb0b71003ec002400fb0139003ec119c00fb02af003ec26a400fb04a9003ec11ac00fb046f003ec11cc00fb0475003ec02b400fb02a7003ec2fa400fb00bb003ec1b6c00fb0b03003ec141400fb0b11003ec128400fb0703003ec028400fb007d006ac02cc0fd900bb8240802ee090600bb807481d92015b0c0d0056c20ec015b06d50056c1414015b06db0056c1204015b00f303b24017e00b2005f833a8017e059e005f814b8017e0006005f80d58017e029e005f800b8017e0022005f80e68017e12a6005f82388017e08da005f82348017e076e005f82198017e0c4a005f84b08017e0272005f84838017e0012005f80ba8017e0046005f8205815b200b30675002cc0b3c00b30297002cc000c00b301ab002cc053c00b30017002cc004400b3001f002cc006c00b301cd002cc0a5400b3006b002cc01b400b30953002cc11c400b3046d002cc11a400b30585002cc273400b3014b002cc016400bf0569002fc2e6c00bf0b21002fc15b400bf02b3002fc102c00bf0291002fc006400bf0009002fc260c00bf0961002fc25cc00bf09a9002fc21ec00bf088b002fc2bfc00bf03c5002fc12ac00bf0467002fc12bc00bf08e7002fc164c00bf046b002fc0afc00bf029b002fc11bc00bf04a7002fc01cc00bf0473002fc1e6c00bf06db002fc11d400bf00df002fc141400bf0be5002fc124400bf04a1002fc139c1605005980018016603560059814b801660cea0059816780166139a0059815480166029e005982c28016602960059814680166002e0059800880166003e005980e68016600d6005980368016600ce005980328016612a6005982388016608da00598234801660526005981e18016612c20059800c801660ade005984db801660566005985bf8016616e2005983e88016608120059832c801660aca005984838016611020059814d801660336005980ce801660286005980bb8016608ce0059849380166095e005982558016608d60059823780166094e005981a780166015a0059815f8016609f60059814f801660bde0059802f80162015b04730056c11d4015b04c30056c1bd4015b01ab0056c023c015b06db0056c1414015b06dd0056c2f94015b04910056c216c1709008f82408023e00e6008f854082752011b04c30046c2ae4011b0b030046c24ac11ad00738240801ce13f60482800cc19d4003302cf000cc0a5c00330003000cc06ac0033014f000cc005c00330011000cc254c00330471000cc11b400330469000cc05840033016f000cc0024120d001781d58005e075a05848008c000c0023014f0008c0734002301ab0008c01ac0023006d0008c0a5c002309530008c11c4002306750008c0b3c002300190008c0044002f009f000bc15a4002f0bdf000bc15bc002f0a65000bc274c002f0291000bc0afc002f0467000bc11ac002f046f000bc129c002f00170039c00e400e702250039c087c00e702290039c00a400e7083b0039c107c00e704210039c0ad400e705050039c1cc400e702190039c244c00e706db0039c115400e709a30039c120c00e70b430039c037c00e700410039c060400e703cf0039c2dc400e705930039c05c400e7029b0039c1e6c095d004182b7801060ad2004184b08010613260041830e8010602da0041820e805220073058b001cc2c9c00730649001cc25c40073097d028a400a6044a0029810f80fe2002f0019000bc0a5c002f0003000bc053c002f01cd000bc0044002f009f000bc274c002f0467000bc11ac002f046f000bc11cc002f0475000bc130c002f0953000bc2f7c002f04a7000bc06ac002f0a65000bc0afc002f056f000bc15a4002f006b000bc01b4002f0069000bc019c002f0065000bc11c4002f046d000bc11a4002f0675000bc1c34002f0a0b000bc1294002f0477000bc2f94002f080d000bc20c4002f089d000bc2e24002f0767000bc1b6c002f08cd000bc2e74002f0b77000bc21dc002f0481000bc2444002f09d1000bc1c24002f09d7000bc20bc002f00eb000bc1bfc002f0073000bc2754002f0181000bc120c002f0b71000bc10340071) (ReplayFast.packedGroup 3 0x198437800660906001981f5800660952001980588006615320019823f80066048608d08008c000c002301ab0008c0a5c002309530008c11c40023046d0008c11a4002306750008c0b3c002301cd0008c053c002300170008c0044003300a1000cc006400b3005f002cc2dfc00b30083002cc027c120d001980508006600b200198144800660cea0019816780066052e00198001800660356001980a780066002e0019800880066003e0019800d80066039a001980358006612a6001982388006608da001985328006609f6001984bf8006608ae001980ad800660536001981db8006612c20019828d8006600fa001980d1800660522001985c780066003200ad828b802b6111200ad809c802b608ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1982138006608560019812b80066057e001980e7800660006001980d58006600d6001980368006600d20019803380066052e001984a98006608e2001982368006608d2001985578006616aa001984f58006607ea001983288006608ce001982558006608d60019823780066113a00198282800660e1a00198398800660db60019813c800660c0a) (ReplayFast.packedGroup 0 0x660cea0019816780066173a))))
def a12 : List (Nat × Nat) := [(8,0x1a80c1057827c082021), (11,0x18a0b0050024411c085), (12,0xff077830415e09e04c0238082021), (20,0x3901c20d40688314122084), (28,0x1a00c5058028013609804b824411c084), (32,0xff07c03841bc0c105f02e814009f04e0238114084), (57,0xed60fe07c02d80dc06102f00ec06e026), (70,0x3b51abc1e008003701a80a003801800a404c024), (71,0x76b0e283f81820be05b02c014008003701840bc03c01d80dc04c01a), (93,0x3b583f81f00b604001b80bc03e01c00dc064016)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11581fa8045607da011581e98045602660115857b8045612c20115831d82ea2005702a90015c19d4005702cf0015c1094005704290015c1144005702b50015c107c005703f50015c000c0057006d0015c0194005702970015c254c005704710015c11b4005704690015c0a340057015b0015c04f40057002b008ac0054022b0b55008ac21f4022b03ed008ac0f4c022b0981008ac172c022b0467008ac2bdc022b02ad008ac101c022b046b008ac2ea4022b0b71008ac1684022b07f3008ac11bc022b017d008ac0b1c022b089d008ac2b9c022b05c9008ac2544022b094f008ac04ac11dd002b8001800ae0cea002b8167800ae0856002b8212800ae0ffa002b8415800ae0986002b81fa800ae00d6002b8036800ae00ce002b8032800ae052e002b8166800ae0e1a002b8505800ae094a002b844e800ae1712002b8195800ae0db6002b8466800ae08de002b8240800ae09a2002b8235800ae0d52002b8233800ae0d6a002b8359800ae13d6002b8447800ae069a002b81f6800ae07a6002b82e5800ae0a42002b857b800ae0522002b8078800ae0156002b8015804560546075e8081c19d4020702cf0081c0a5c020700030081c06ac020700170081c0414020701070081c00a40205010781138041e044203f88082c005c020b05870082c162c020b013d0082c0514020b097d01fc4040e07ea0103800c8040e0cea010381678040e052e010380018040e03560103800b8040e0022010380358040e00da010380348040e00ce010380328040e12a6010382388040e08da010382348040e05520103807e8040e16aa010384f58040e08ce010382578040e02060105859280416145e010580a18041607f20105858580416103a010581f0816fa020704670081c11ac0207046f0081c11cc020704750081c130c020704a50081c1b6c020704810081c233402070a0b0081c2e240207070d0081c2034020702cf0081c005c020704ab0081c02b4020709870081c128402070a4d0081c2a440207012d0081c1c24020707330081c29a4020705e30081c2ad4020701090372402b608ce00ad8255802b6095200ad8493802b608d600ad8237802b608e600ad823a802b6098600ad8252802b60db600ad8466802b6015a0480807ec0fd401fb0017007ec0fb401fb03d3007ec035401fb014b007ec056c01fb03f9007ec1f8c0aed00d5800b8035609e200d5826a80356040203f88056c11cc015b04750056c0b3c015b00170056c1c34015b0a0b0056c20c4015b0b890056c1c1c015b00590056c0a94015b074b0056c02cc015b03f90056c0364015b01450056c17b4015b028902c24016608ee00598243801660e060059827880166051a085a800cc19d4003302cf000cc0a5c00330003000cc06ac00330017000cc00440033006b000cc01b400330069000cc019400330953000cc11c40033046d000cc11a4003301cf000cc006400b3097f002cc115c00b302a9002cc0a6c00b300590056c2abc015b0b550056c27ac015b04670056c11ac015b04af0056c11bc015b04730056c11d4015b04c30056c02b401ab0029006ac2f1c01ab0bc3006ac2f1401ab070d006ac282c01ab04a5006ac129c01ab04a9006ac249c01ab04ab006ac2f9401ab0831006ac2e2401ab06db006ac0d3c01ab08cd006ac035401fb00b1007ec02cc01fb00ab007ec120c01fb090d007ec1ee401fb03ef007ec09d401fb07e303df403560be600d5846b8035601b200d5802780356088e00d583f281312015b04670056c11ac015b046f0056c0fd4015b02a90056c073c015b00030056c06ac015b006b0056c01b4015b00690056c0a5c015b09530056c11c4015b046d0056c19d4015b02cf0056c0ad4015b042b0056c109c015b089d0056c1944015b05050056c1c84015b070d0056c1504015b06db0056c1814015b086f0056c0864015b02290056c123c015b04830056c0fac015b0adf0056c135c015b04a90056c249c015b00b1046b4016600060059814b801660cea005981678016603560059800b80166039e00598008801660032005984bf8016609f6005981f68016610060059802c802b607ea00ad8297802b607a600ad8302802b604ee00ad813a802b6014200ad820f802b608a200ad8229802b615ee00ad82ad802b6175200ad80dd802b6170200ad82d4802b61142061e8050c2f1c01430bc30050c2f140143060b0050c2ea4014308c301f340166052e005980e7801660006005980d58016607da005984018016600220059800c8016609f60059814f801660cea0059816780166002e005984bf8016600d6005980368016600ce005984a98016608e2005982368016608d20059844a8016613ce005982338016608d6005982378016608e60059823a8016609860059802c80286005200a185e180286178a00a1838680286141600a1825280286095200a182558028617ca00a1857a80286171200a1836d80286119a00a1823f80286150e00a1806d828b200b30297002cc073c00b30003002cc06ac00b303ed002cc200c00b30011002cc19d400b3041f002cc108400b30915002cc2e8c00b30279002cc181400b30573002cc15d400b303df002cc0fc400b30613002cc228400b305cd002cc08cc0c3d001980e7800660cea0019816780066052e001980018006603560019800b8006600da001980348006612a6001982388006608da0019815f80066173a0019812c8006604ae001982288006608a600198214800660032005981f68016610060059802c80286122a00a184f38028604f200a18302802860e8200a1823380286095600a181ef8028608d600a1823780286113a00a18282802860e6200a1836d8028608fe00a1802f80286075200a1803e80286051200a1809c80286095200a1853780286016200a1824180286046607ba803ec15dc00fb059f003ec08b40c21005f84b08017e0aa2005f80998161200b303ed002cc06ac00b30017002cc0fd400b303d3002cc181400b30af7002cc156c00b30ba9002cc162c00b3063b002cc04cc12c1) (ReplayFast.packedGroup 3 0x650015c0a5c0057002b008cc086402330455008cc045c02330127008cc11bc0233046b008cc119c023309eb008cc0fb40231012782298049e08a20127815a8049e113a012785738049e15be012782828049e0e62012785f78049e0db6012782408049e09060127835f8049e12920127809682d0a023303f5008cc06ac02330017008cc0f4c02330115008cc2bdc0233007d008cc167c02330ba9008cc0ef408bd011781f78045e050208c08015c000c005706750015c0b3c005701030015c10ac005704270015c1944005704530015c1144005700190015c0a5c005701ab0015c005c005700110015c254c005704710015c11b4005704690015c00ac022f0585008bc0454022f090d008bc10fc11e5))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b8236800ae08d2002b8015804de045201378095804de07da0137808c804de04fe08c08095c114c025704510095c24340257043f04794046607da011981e980466022a011982cf804660aee0119820381682005706750015c0b3c005701030015c1094005704290015c10840057041f0015c0064005700110015c000c0057006b0015c01b40057) (ReplayFast.packedGroup 1 0xae0cea002b8167800ae0206002b8212800ae0852002b8228800ae083e002b800c800ae052e002b8001800ae0356002b800b800ae0022002b84a9800ae08e2))))
def a13 : List (Nat × Nat) := [(12,0x7f83501820b60578238082021), (21,0xd4068830416c0af04e8238082021), (44,0x358197438a0b0050024411c08003881b80a004801e00c005a024), (47,0x1980b005602801380990488238114084), (62,0xe105c02d814009e04c8250110086), (80,0x7e03e01dc0e406a03141820be05e02e016c0b0057825011c084), (86,0xbf45d10e283f81e00e407003501600ac054028013a09104702000c005002080f0070030), (106,0x7203501a20c505e02c014009d04c824411c08c), (126,0x3901a80d106283041600a004e826412208e), (129,0xe406a030416c0af04e8238082021), (130,0xe406a034018a0b0050027412208e), (131,0x3c41c80d40688314122084), (138,0x1ca0c506082d814009d04c8244112084), (139,0x7f03e41e80e807303841820b6), (140,0xf807283801a80c8062830416c0a004e8264122084), (147,0x197438a0fe07c03c01ca0d4067020007c030), (149,0x2e907141ca0e004f0260082021)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47100aac11b402ab046900aac2d5402ab070d00aac128402ab067500aac203402ab070900aac0fd402ab000300aac01ac02ab006d00aac019402ab029700aac0b3c02ab04f100aac276c02ab090d00aac175c02ab024500aac2cfc02ab051d00aac169c02ab012d00aac0b240bc5010380018040e03560103800c8040e038e010381f48040e00560103839e8040e07ea0103833a8040e059e0103814b8040e002e010380088040e12a6010382388040e08da010382348040e08a6010380818055605060155813d805560256015581e980556027e015580a78055609aa01558487816520207002b0081c000c020706750081c0b3c0207042b0081c109c020706510081c1094020700190081c22ac020704530081c1144020703f50081c071c020703e90081c0a5c020701ab0081c005c020700110081c01ac020700690081c0194020709530081c11c40207046d0081c11a40207010300aac04ac02ab00bd00aac0f4c02ab013f00aac0aa402ab055b00aac053c02ab058500aac132402ab090f00aac0a2402ab04b900aac146c02ab02bf00aac096402ab0baf00aac20ac02ab04c300aac0ad402ab047100aac11b402ab015500adc11ac02b7046f00adc129c02b7089d00adc2b9c02b7050500adc1c7402b7071f00adc217402b7070d00adc1cc402b706db00adc005402b7048300adc120402b7087d00adc1b4c02b704a900adc02c4097901558233805560d6a015583598055610fa015581a680556002a01558252805560db60155846680556090601558058805560bda0155806c82922029f03d300a7c056c029f013d00a7c167c029f016704b0404fe0b0e013f82c5804fe027a013f8099825820207002b0081c000c020706750081c0b3c0207042b0081c109c020706510081c10840207041f0081c0fd4020700190081c071c020703e90081c14ec020702970081c06ac020700170081c00440207006b0081c01b4020700650081c18140207086f0081c040c027f0455009fc049c027f0457009fc11bc027f019d009fc11ac027f0961009fc119c027f013d009fc146c027f04c904f54040e03560103800b8040e0432010384c28040e166a010382c58040e027a010386038040e076e0c088015c0064005701c70015c0fa4005706750015c0b3c005702970015c000c005701ab0015c005c005700110015c01a4005709530015c11c40057046d0015c11a4005702cd0015c2abc005709e70015c119c0057046b0015c11bc0057002b0081c107c020704530081c10ac020704270081c1094020709150081c2274020708ab0081c2d84020705050081c1cc4020704a90081c1b6c020700e70081c120c020700b10081c040c027f0219009fc0b44027f0985009fc2e44027f0b67009fc162c027f028d009fc017c027f04ab009fc0a24027f0a55009fc0f1c027f047f009fc2a4c027f027d05994040e12a6010382388040e08da010380088040e13ce0103833a8040e059e010380158040e084a0103800c8040e0856010384558040e0952010380018040e084e0103848a8040e16c2010382338040e08d6010382378040e113a010383988040e0a0a0103836d8040e07d2010382348040e155e010380738040e0906010380588040e0e420103815a8040e038e010380d58040e00d6010380368040e00d2010380338040e00ca0103814b8040e15be0103826b8040e024e010384018040e0c0a0103823f8040e07e60103854c812aa01cf02330073c0a0408b9002b8008800ae13ce002b8233800ae08d6002b8237800ae08e6002b823a800ae0986002b84a9800ae08e2002b8236800ae08d2002b8557800ae112a002b800c800ae038e002b833a800ae059e002b814b800ae0006002b80d5800ae002e002b8035800ae00da002b8032800ae1792002b85ff800ae026e002b8572800ae057e002b85ce800ae0052002b8482800ae1392002b8393800ae0e1a002b8357800ae1416002b8252800ae101a002b85c4800ae0db6002b8466800ae0e12002b8241800ae005600e7859f8039e025a00e782f18039e0bca00e780738040e01ca010383728040e02120ab48015c11cc005704750015c0b3c005700170015c04dc005700290015c2034005707090015c11dc005707030015c121c005708290015c1f8c005701f50015c04b4005706590015c17940057016b0015c039c09450019833a80066059e0019814b800660006001980d580066002e001980088006600d6001980368006600ca001984a98006608e2001982368006608d20019800c800ae00560103844a8040e155e010384f38040e08ce010382358040e095e010382378040e08e60103823a8040e098601038081804fe026e013f8014804fe020e013f8393804fe0e1a013f8505804fe094a013f857a804fe101a013f85c4804fe0db6013f8466804fe149a013f8384804fe1392013f8241804fe132a013f8096804fe1052013f859f81c0a026f0017009bc162c026f096b009bc04ec07f1010380088040e0056010384f38040e08ce010382358040e08de010384a98040e08e2010382368040e08d2010385578040e00320103833a8040e059e0103814b8040e0006010380d58040e002e010380358040e00da010380328040e059a0103820f8040e08a6010382148040e084e010382128040e122a0103844e8040e16c20103808b8040e0a0a010383988040e024e0103836d8040e0432010381688040e130a010385c88040e16ce010382418040e0b16010381468040e0aa2010382558040e05120103809c8040e078e010382548040e1526010385278040e17ea047e8015c0064005706750015c0b3c005702970015c000c005701ab0015c005c005700110015c254c005704710015c11b4005704690015c0b34005701030015c107c005704210015c1144005704530015c10ac005704270015c1094005706510015c00ac026f0587009bc162c026f013d009bc0454026f0961009bc04ac026f03b9009bc0edc026f0b61009bc27e4026f0455009bc0b44026f0b91009bc2a940421) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x198001800660356001980358006600da001980348006600ce0019803280066052e001984a98006608e2001982368006608d20019833a80066059e0019800b800660032002b81f4800ae038e002b80158040e0e7a01038081804f61792013d85ff804f6020a013d8572804f6057e013d85ce804f60552013d8014804f601fa013d85aa804f613d6013d8386804f608ce013d8235804f608de013d8239804f608ea013d8250804f60986013d8505804f6094a013d85c4804f60db6013d8466804f613ae013d8075804f60902013d8274804f602aa013d80a5804f6027a015b80a18056e07f2015b80568056e03e6098880aac27ac02ab046700aac11ac02ab046f00aac11cc02ab047500aac254c02ab) (ReplayFast.packedGroup 2 0x15c19d4005702cf0015c000c005700190015c2594005703af0015c0a5c005703f50015c0044005709190015c070c005703ad0015c16fc0057090f0015c06ac005704eb0015c0b34005701e50015c19e4005701530015c254c005704710015c11b4005704690015c156c005705950015c09ec0057052f0015c23cc0057043f0486400660022))))
def a14 : List (Nat × Nat) := [(12,0x1a80c10578238082021), (21,0x3801a80c10578274082021), (115,0x3e41ca0e10628304170099), (155,0xe406a034018a0b0050026412208e), (159,0x6802c014009d04c824411c084), (167,0xd105c02dc14009d04c824411a084)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc78063804f60942013d835c804f60e52013d80388121a006700b10019c19d40067044b0019c11cc006704750019c000c0067006b0019c01b4006700690019c0194006702970019c0b3c006702cd0019c055400670add0019c1284006706b90019c1c7c0067085d0019c121c006700710019c01bc006707630019c00940067028f0019c25ac006701e10019c04f40067022d0019c2ed4006705c10019c0acc00670ba30019c120400670ad90019c04bc1291002582ec800960bea0025801980096006a002580128056e004e0baa80aac000c02ab006b00aac01b402ab006900aac019c02ab006500aac0a5c02ab067500aac0b3c02ab015500adc04dc02b7028f00adc056c02c3093100b0c0114147d015b80588056e08e6015b823a8056e059a015b80ad8058614920161856b805860bc201618417805860172072880adc02c402b700d900adc036c02b700dd00adc03fc02b70b5b00adc17b402b70aab00adc176402b7064700adc0a2402b7032f00adc00cc02b7003500adc160c02b70bab00adc0a3402b7038303f0405560162015580368055600d20155814b805560cea015581678055603b6015580f080556027a0155815680556045a015585b880556176a015582e080556082e015580a98055608fe015580a0805560a8e0155816180556057a015582f38055601fe078a80a9c02c402a70a4100a9c03fc103d013d83a3804f60b1a013d811f804f6171e013d823f804f612be013d8144829ba02370019008dc254c02370471008dc11b402370469008dc2abc02370003008dc0a5c02370675008dc0b3c023703f9008dc2c3c02370231008dc04ec023709c5008dc07840237080b008dc2e3c0ce1002b85b28174a003309e7000cc119c0033046b000cc11bc00330011000cc254c00330471000cc12b40033046d000cc11a400330aaf000cc0fb400330003000cc01ac0033006d000cc019c00330297000cc19d4003302cf000cc0b3400330219000cc08940033021f000cc08a40033083b000cc244c00330731000cc141400330721000cc0334003306db000cc0064005701b30015c06bc005704a90015c249c005704ab0015c00ac02370029008dc190402370189008dc08cc02370483008dc2d0c023700d9008dc036c02370a3f008dc136c02370521008dc00d40be1002b841d800ae0a0a002b836d800ae019a002b8390800ae07da002b8167800ae059a002b815a800ae01ce002b8241800ae1686002b806c800ae01b6002b851f800ae09b6002b8290800ae006a05f0800cc000c0033021f000cc279c00330467000cc11ac0033046f000cc19d400330225000cc20ec00330505000cc1b6c00330219000cc244c00330011000cc254c00330471000cc12b400330229000cc1cc4003300cd000cc11b400330469000cc2abc003303ed000cc01ac0033006d000cc019400330297000cc0b3c00330103000cc00a40033041f000cc10840033042b000cc109c00330425000cc039c003305c5000cc120c00330127000cc2e8c003300190015c0fdc005708030015c18dc005701cb0015c2ba4005707c70579400660cea001980328006600da001980358006600060019810c8006613ce001982338006608d6001982378006604520019816780066052e00198008800660206001980148006612a6001982388006608da0019823480066155e001981f68006601ce001980938006604f20019810f80066044a0019841d800660a0a0019836d8006608fe001980158006202070b65000b400ae03a6002b8001800ae043e002b8233800ae08d6002b8237800ae0cea002b8112800ae1076002b8282800ae0db6002b823f800ae0452002b8398800ae0432002b8489800ae08e6002b823a800ae0022002b84a9800ae08e2002b8256800ae07da002b8035800ae00da002b8034800ae00ca002b814b800ae059e002b820f800ae0856002b8213800ae084a002b8073800ae0906002b8093800ae074a002b80e5800ae162e002b8257800ae0f8e002b8253800ae15d2002b853f82ada00330003000cc087c003309e7000cc119c0033046b000cc11bc00330219000cc19d400330225000cc244c00330011000cc254c00330471000cc12b40033083b000cc08a400330731000cc033400330505000cc0aa40033046d000cc11a400330aaf000cc0fb40033006b000cc01b400330069000cc019c00330065000cc0a5c003302cf000cc1184003307cd000cc0fc4003304ab000cc129c00330031000cc0304003307af000cc17740033028f000cc001c003300db000cc0374003300ff000cc132c00330017000cc1434003304d9000cc19bc00330b45000cc00a4003308a5000cc28cc003300e70175400460006001180368004600d20011814b8004612a6001182388004608da00118234800460cea0011816780046059a001180d58004600220019800c800ae02a6002b84b2800ae0cf2002b80f2800ae09d6002b8154800ae00560103844a8040e155e010384f38040e07da010383208040e0cee010382338040e055a010386108040e08d6010384c68040e038e010382378040e0952010384118040e0312010384898040e0a0a010383908040e0e1a010382a08040e0db6010383278040e0492010381198040e091e010382418040e08c20103826b8040e0162010385248040e07ee0103807f8040e103e047e8015c000c005706750015c0b3c005701ab0015c0a5c005700190015c2594005704eb0015c0aa4005703b10015c0ebc005702cd0015c0794005703ad0015c19e4005701530015c00440057006b0015c01b4005700670015c254c005704710015c11b4005703f50015c2464005705bf0015c27d4005701c30015c0ac40057002b0081c193c0207086f0081c091c020702430081c1184020707d30081c27ac020703eb0081c119c020704ab0081c12a40207046b0081c11bc020708230081c0624020709130081c1414020707210081c1cc4020704d70081c1b6c0207047f0081c120c020707d90081c0e94020700c10081c046c09b9) (ReplayFast.packedGroup 3 0x13d815e804f60916013d82ec804f6074a013d81cc817e2006706750019c0044006709530019c11c4006704670019c12b40067046b0019c11bc0067044b0019c031c006702c10019c000c0067006b0019c01b4006700690019c0a5c0067046d0019c0b3c006702c70019c0324006704a90019c02c400670033009ec12ac027b03f3009ec06bc027b0147009ec04dc027b0583009ec0a24027b03b3009ec2584027b03cb009ec13bc027b0acf009ec0a64027b02bd009ec17b4027b00d902f04032607da00c980d980326027200c983218032612c600c9843680326078200c9847580326164e09608019c19d40067044b0019c031c0067034d00194031e08e600c781678031e059a00c780668031e0192))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2cf0088c1cc4022308cd0088c2bd4022308270088c2ac4022308310088c1c0c022306dd0088c02d402230b890088c123c022306f70088c12fc02230111009ec2394027b04ab009ec249c027b0025009ec01140bd90111814e8044607ba0111814c804461186011185e5804460bda0111849d80446159e0111821180446008a01118088804f608fe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x46b0088c11bc022304730088c11d4022304c30088c000c0223006b0088c01b4022300690088c019c022300650088c0a5c022309530088c11c40223046d0088c19d40223) (ReplayFast.packedGroup 0 0x88c0a74022302a70088c119c0223))))))
def a15 : List (Nat × Nat) := [(8,0xd406082bc082021), (12,0x7083501a20c104f0270082021), (18,0x6af09701c80dc06401f00c005e02d014808801c004), (21,0x68033818a0ae0500278122085), (25,0x1dacba20e407083501a00ce066830413208403c81c4082021), (99,0x197438a0ce06401c40de02f), (100,0x7c03c01c80d006683201820a90500264122084), (129,0x6703141600ae0500278122085), (136,0x1dacba20f0072038419a0c105802a813208c03c81c008202f014808401c008), (141,0x1c80e106a033018209e04e0210082021), (169,0x8003e81e40e205802780e005a029)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b823f8046e0182011b850281782016b0969005ac2614016b0b67005ac017c016b03c7005ac083c016b0a93005ac16ec016b022d0451402be113a00af8282802be0db600af8167802be07da00af8073802be084200af820f802be024e00af82e2802be174600af813c802be022200af82bf802be045a00af85b8802be082209568019c0064006709e70019c119c0067046b0019c11bc006700110019c254c006704710019c12b40067046d0019c11a400670aaf0019c0fb4006700030019c0a5c006706750019c0b3c006700330057c1b6c015f05050057c208c015f0ab10057c046c015f02a70057c112c015f07030057c02bc016b0137005ac2704016b0af5005ac05ec016b00b500a3c12a4028f013900a3c190c028f03c100a3c2584028f0b2700a3c23ac097500b58147802d60cea00b58233802d608d600b58237802d60db600b58282802d6054e00b58381802d6104600b58239802d608ea00b58001802d600d600b58036802d600d200b5814b802d6016a014781f98051e028e015782c18055e0512015781d98055e12c2015781e58055e0b9e015782778055e16060157814c8055e0166015785988055e01b205ec805ac0a74016b0467005ac11ac016b046f005ac19d4016b06db005ac1414016b0831005ac209c016b0473005ac11d4016b0ab9005ac0cb4016b06dd005ac1b84016b04c3005ac1bd4016b006b005ac01b4016b0069005ac019c016b0065005ac254c016b0471005ac11b4016b02cd005ac12ac016b0927005ac0094016b0045005ac011c016b0763005ac1994016b0b85005ac009c016b06eb005ac126c016b0035005ac2514016b02bd02f8402be08ce00af8235802be08de00af833a802be0db600af8282802be106200af8413802be08e600af823a802be0dba00af8370802be002200af84a9802be08e200af8256802be000600af8035802be00da00af8034802be00ce00af8032802be052e00af8236802be059a00af80da802be036600af80d7802be03c200af8581802be095200af8255802be124e00af8062802be018e00af8059802be0ec600af8250802be166200af8012802be105e00af8147802be11ae00af802182a3a006700190019c279c006704670019c11ac0067046f0019c11cc006704750019c0044006709530019c11c4006704ad0019c11b4006704690019c2abc006700030019c01ac0067006d0019c01a4006700650019c0a5c006706750019c0b3c006700330057c2e44015f00870057c12a4015f00970057c06d4015f01af0057c0784015f04ab0057c0314015f0bbd0057c2dd4015f057f0057c1704015f05050057c1c7c015f07210057c2174015f07310057c0fe4015f02ad0057c08b4015f02330057c0a14015f05d30057c0624015f0b7b0057c120c015f028f0057c138c015f047f0057c02c4015f00250057c03e4103d009782758025e12d201368043c06cc010f04eb04c3400ce0032003384a9800ce08e200338236800ce08d200338557800ce07da003384f3800ce002200338001800ce052e0033833a800ce059e00338015800ce0236003380198021e0952008780d98021e0272008783218021e12c6008781e08021e12c2008785938021e11d604ba8019c19d4006702cf0019c0a5c006700030019c00440067002b0019c2f3c006704830019c00cc010f02a70043c119c010f046b0043c11bc010f04730043c11d4010f04c30043c254c010f04710043c12b4010f006b0043c01a4010f00670043c0194010f046d0043c0a74010f0087004bc25ac012f01b5004bc06bc012f0731004bc2334012f04ab004bc249c012f0827004bc2ac4012f0831004bc1284012f0703004bc1b74012f00b5004bc2e24012f048f004bc1bdc012f04bf004bc025c015f00250057c001c015f0a1103f54025e008a009780238025e147e009782f68025e1552009781448025e006a009782c48025e051a05ee8043c0a74010f0bcf0043c120c010f00330043c0a9c010f04670043c11ac010f046f0043c11cc010f04750043c130c010f00110043c254c010f04710043c12b4010f00030043c01ac010f00690043c019c010f00650043c11b4010f06750043c0b34010f028f0043c02bc010f01b50043c06bc010f07310043c2334010f04ab0043c249c010f08270043c2ac4010f08310043c1284010f07030043c1b74010f00b50043c2e24010f048f0043c1bdc010f04bf0043c0094010f00450043c011c010f00990043c28fc010f05ed0043c2aa4010f008b0043c021c012f0035004bc025c02af039302f8402be051e00af814e802be179e00af8241802be08ce00af8235802be08de00af8008802be12a600af8238802be095a00af81f6802be000600af8035802be00ce00af8032802be052e00af8236802be0cea00af8167802be015e015782c18055e051a015781e08055e0412015781058055e028e015784b08055e0956015785938055e0776015784af8055e0b3e015781568055e045a015781ef8055e07ae015781f28055e16e2015780888055e09020157802e8055e14ae015782538055e02aa015780ec8055e0382015782dc8055e095e0157823f8055e143a015783888055e01f205f480aac014402ab074300aac0a7c1011011185d18044604f205c08057c0a3c015f029d0057c2f3c015f04830057c00cc015f04670057c11ac015f046f0057c0044015f09530057c11c4015f04ad0057c000c015f006b0057c01a4015f00650057c0a5c015f046d0057c19d4015f02cf0057c0a24015f03b30057c055c015f09610057c0f24015f03cb0057c0444015f02830057c1744015f04ab0057c249c015f00af00aac04f402ab02bf00aac017402ab057b00aac120402ab020700aac2e8c0a2500af8153802be008a00af8023802be147e00af82f6802be0e9200af815c802be015e01558381805560ffe015583948055610a2047e809ec11c4027b0467009ec12b4027b046b009ec1764027b05f5009ec00c4027b0711009ec129c027b04af009ec0fc4027b03d5009ec0704037d) (ReplayFast.packedGroup 3 0x2970019c0064006701510019c174c006702cd0019c0b440067007f0019c00440067009f0019c075c016900198008800660006001980358006600da001980348006600ce0019803280066052e001984a98006608e2001982368006608d20019833a80066059e0019816680066155e001984f38006607da001982338006608d6001982568006608de0019800c800ce0066011b820f8046e0842011b815a8046e08a2011b82298046e03d2011b80738046e113a011b85b18046e0a0a011b83908046e0e62011b836d8046e09c6011b82418046e015e011b81688046e1722011b84b48046e016a011b80d98046e035e011b80f08046e0952011b82558046e0b82011b82bf8046e0162011b81168046e16f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33803f800ce0066014783068051e016a0147808d8051e0392014780e28051e03aa014780e98051e17520af6808dc0544023705d3008dc1b1c0237003902b4402d60cea00b58167802d603b600b580eb802d603ba00b5857b802d617be00b585df82ea2006700030019c19d4006702cf0019c114c006704510019c2d8c006704210019c107c0067) (ReplayFast.packedGroup 0 0xce00060033814b800ce0cea00338167800ce0032003380a8800ce0ba6))))
def a16 : List (Nat × Nat) := [(12,0x3841a80c104f0270082021), (25,0xe507083501a00cf0608270082021), (67,0xe406a034019e0c506082a4140091), (75,0xe406a034019e0c50580280132091), (87,0x197438a0f007283841a80d0067030415c0a004c820007c030), (90,0x7283781a80cf06082c414009f04a0238108041), (136,0x3fc1c20dc06a03401820a0), (141,0x3841bc0d0067831417c0b0050027c130091), (158,0x65e2e884b81820ae05502a013406e01f00c005a00e), (170,0xc6c5f906d82f81780bb05c02c814c09603700f807803a01780b405200c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f100b3c0fcc02cf048300b3c21b402cf07b300b3c02fc02cf04a700b3c12ac02cf092700b3c036c0c0100998390802660a0a0099826b802660d7e009983ad80266118e00998394802660132016783ab81a02006300110018c254c006304710018c119c006304ad0018c000c006302250018c087c006306750018c11bc0063083b0018c1414006306db0018c08a4006307310018c1c84006302a90018c01fc0063006b0018c01b4006300670018c0a5c0063046d0018c06cc006301af0018c0784006301590018c12a4006304ab0018c15a40063056f0018c05c400630b710018c104c0063041d0018c060c0063058f0018c129c006305a30018c00c402cf054900b3c11fc02cf0a2d00b3c036c0fb1016180088058612a6016182388058608ce01618256805860e42016182828058609ae0161833a80586059e016181d8805860006016180358058600da016180348058600ce016180328058608da0161816680586095e016184d08058602c2016780d98059e035e016782548059e0956016784938059e11ae016780558059e11da016782628059e006a07a480b0c119c02c3095300b0c11c402c304af00b0c12b402c304d700b0c000c02c3006b00b0c01b402c3006500b0c0a5c02c3046d00b0c19d402c302cf00b0c005c02c308b900b0c0a3c02c3080500b0c12a402c3072300b0c03740a310157833a8055e0d8a015782618055e0dea015780018055e052e015784a98055e08e2015782368055e059e015781668055e03a2015780e48055e03ae015780e28055e03aa0157845c8055e002e015784848055e0ff2015784028055e03260157833b8055e13a6015782338055e0952015782558055e08d6015782568055e095e015782538055e146a0a5e8066c000c019b00330066c08a4019b02190066c0064019b00110066c01ac019b00670066c0194019b06750066c0b3c019b041f0066c0ad4019b082b0066c10ac019b04270066c1094019b04c30066c1bd4019b00cd00abc074402af01c900abc075c02af01c500abc075402af01d300abc053402af07c700abc2ba402af046f00abc200402af06ab00abc11ac02af06a700abc1aa402af046700abc1ad402af06b300abc28d402af034f00abc140402af080900abc21ec02af006100abc003c17f500cd800c80336000600cd833a80336059a00cd81678033603d200cd84b780336006600cd810c80336002200cd821080336045200cd820f803360b8a00cd803f8033600d600cd80368033600ca00cd814b80336013e00cd84e98033608ce00cd82358033608de00cd80668055e04f2015781408049a019b007f0066c15bc019b05690066c0b3c019b04250066c0b34019b01e90066c10a4019b041f0066c02bc019b01270066c0fbc019b08c10066c1174019b0b790066c05b4019b095d04b0402be0ae600af82ba802be083a00af820682dc2006700190019c01fc006700030019c0a5c006706750019c0b3c006702cd0019c0334006701e90019c25bc006700330057c075c015f01e10057c1704015f015b02bf400ce003200338001800ce0cea00338166800ce059e00338066800ce03d2003384b7800ce08a200338229800ce16c600338019802be00fe00af8008802be00d600af8036802be00ca00af814b802be015e015784e98055e08ce015782358055e08de015780a68055e0ad20157801c815ba029b067500a6c0b3c029b042500a6c10a4029b041f00a6c01ac029b006d00a6c0194029b01d100a6c0754029b0ac50093402be059a00af8167802be03d200af84b7802be0b0e00af8146802be139a00af8144802be08a200af8229802be16c600af803f802be015e014d858c80536013e014d8099805360272014d80e28053612e609e28066c00cc019b00190066c000c019b02970066c19d4019b02cf0066c0334029b014d00abc13ac02af096f009b4053607da014d803f805360022014d80018053600d6014d80368053600d2014d803280536052e014d84a98053608e2014d8236805360cea014d816780536059a014d80da805360366014d80d78053603b6014d80eb8053603c2014d8338805360b82014d82bf80536045a014d81198053602b6014d85b880536176a014d85bd805360abe014d81478053612de014d80a68055e0ff2015784028055e0822015782098055e1802015783628055e0cee015785098055e096e0157803a8055e0292015781518055e1752015782618055e0522015783138055e151a015782938055e104a0157837a8055e16de0157814f8055e0576015780b08055e08de0157841d8055e02ae091280b0c1a9c02c306a900b0c1f5c02c30a3500b0c176402c3005300264055e0a0a015783988055e17de015783948055e0db60157804e8055e1586015782408055e09060157809682532019b00330066c0064019b007f0066c0044019b00030066c01ac019b006d0066c0194019b02970066c254c019b04710066c11b4019b06750066c0b3c019b02cd0066c274c019b04670066c11ac019b04ad0066c11bc019b04730066c11d4019b01570066c06d4019b01b30066c06bc019b01d70066c0784019b04a90066c12ac019b05c10066c15fc019b015b0066c0a3c019b096f0066c1fe4019b02850066c19e4019b01e50066c208c019b09130066c2014019b071f0066c2174019b07310066c033402c304e700b0c03740049015b82b48056e0fa2015b820982dc202af007f00abc000c02af029700abc19d402af02cf00abc13ac02af096f00abc051c02af01d900abc15a402af003902b74051e0b0e014782758051e14ea014782e08051e041203f88019c0064006700030019c0a5c006706750019c0b3c006701510019c00cc028f015700a3c04dc028d015780018055e02a20157803f8055e052e015780eb8055e03c2015783638055e0ad2015784678055e0b82015782038055e08260b7080a3c000c028f029700a3c19d4028f02cf00a3c0544028f05d300a3c01fc028f098500a3c046c028f01d900a3c29d4028f05c100a3c082407f1) (ReplayFast.packedGroup 3 0x7e90037c120c00df0b430037c037400df01610037c1aec00df07a90037c03bc00df06a30037c01d400df006f0556405860e4201618282805860fd60161859e805860dce0161825781ad2006300030018c08640063021f0018c0894006306750018c11bc006309130018c20ec006307210018c0b3c006300290018c0624006305050018c08a4006307310018c135c006306db0018c0ec4006303ab0018c0aa40063007f0018c00440063006b0018c01b4006300650018c0a5c006309530018c11c40063046d0018c0b34006304670018c12b4006301610018c284c0063003100b3c005c02cf028f00b3c201402cf007500b3c026402cf03e900b3c120402cf080300b3c1e7402cf0bd700b3c11fc02cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b0018c01b4006300650018c0a5c006309530018c11c4006302cd0018c11bc0063083b0018c244c006301890018c14140063071d0018c1c7c006307210018c1cc4006306db0018c135c006300310037c274c00df08790037c0fb400df06410037c19dc00df0a130037c059400df04650037c0ab400df02490037c08cc00df02910037c259c00df) (ReplayFast.packedGroup 1 0x6300110018c0064006300030018c00cc006302190018c0894006302290018c19d4006302cf0018c0334006300290018c055c006302850018c087c0063))))
def a17 : List (Nat × Nat) := [(24,0x18d41c20d40608270082021), (25,0x3841a80d00608270082021), (76,0x1ac41a80ce04001fc0e206402a014009e04d01f00c005e00e), (87,0x8003fc1dc0de06a02f8136097), (102,0x3941c20d40608270082021), (163,0x8003901c20de06a034018a0c1058028012208e), (166,0xcba0f0072835019c0c105f827c082021), (171,0x3c019c0c806082fc15c09f04e0214082021), (173,0x6f03741b20d405f028013e08e), (176,0x6b131b155025c0b605601b80c804f01f00c005e004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718254801c60e2200718493801c60956007185e9801c6013e00718250801c6146a00718159801c6101e00718038801de142a00778507801de0eea0077816a801de05ca007785a0801de024609968038c235c00e300b10038c02ac00e304830038c0b9c00e306d70038c23dc00e3003503d24012608e60049823a8012609860049801880126001e00498000801260006004980358012600da0049803280126052e0049833a80126059e00498386801261416004982528012610460049844e8012617120049836d8012600320049800f80126090200498466801260e0e004984e4801260906004980198012609420049857a8012603ae0bd28019c20340067089d0019c11cc006704750019c1c24006709950019c04b4006708290019c2cfc0e050031833a800c6052e00318000800c6002a00318008800c6000600318032800c612a600318238800c6059e00318257800c60d520031835d800c608ce00318237800c610f600318239800c600360031823a800c60e1a00318505800c60ed60031816c800c605de00318261800c6113a00318413800c6101a003185c4800c600320031843c800c6094a00318181800c608ca0031806b800c612ce003184e4800c606020031800f800c6119a00318018800ce03ae003384e0800ce15ea00338384800ce0fd60af88018c1aa40063046f0018c11cc006304750018c130c006304a50018c282c00630b890018c1c34006308270018c1dac00630bd30018c027c006302ff0018c0acc006307eb057c4007e036a001f8083804da002b03ed000ac14ec002b01c9000ac058c002b0635000ac15b4002b0977000ac2e94002b03d700db4003e0002000f80018003e052e000f833a8003e06e6000f81ba8003e001e0015829d8005607d20015800a8007e156a001f82378007e08d6001f82338007e13ce001f84e98007e0ff2001f80e48007e02c6001f831a8007e0ada001f84bb8007e174a001f81eb81cea002b000f000ac0fa4002b0675000ac14ec002b0001000ac000c002b0297000ac254c002b0471000ac11b4002b0469000ac006c002b0015000fc007c006308950018c241c0063088b0018c1fe4006301c90018c15b4006309770018c18d4006301b70018c0f5c1749000f833a8003e059a000f81678003e00ee000f81c38003e0702000f81c18003e070a000f81ba8003e06e6000f815a8003e0002000f80088003e0006000f80358003e00da000f80328003e052e000f84a98003e08e2000f82368003e08d2000f8007800c608ce00318235800c6095a00318257800c608de003180c4800c610620031855a800c60a0a0031844a800c6135200318483800c60db6003183fc800c609060031800c800c6090200318369800c60e8a00318469800c601fe0031807b800c600ba0031847f800c612020031810d8021a001f06750007c1b0c001f04c30007c0b34001f03810007c0e0c001f03750007c0dcc001f02b50007c0004001f00110007c000c001f02970007c0b3c001f087b0007c279c001f09d30007c006c001f07f90007c1c34001f04a50007c2ad4001f07f70007c11bc001f06a70007c1aa4001f000f0018c0064006308ff0018c06d400630107009b4006603a2001985bf8027a001f046b0007c19d4001f02cd0007c0e1c001f03810007c0e0c001f00030007c01ac001f00670007c0a5c001f00d90007c036c001f08fd0007c2c94001f01b30007c04e4001f06b50007c1614001f028d02f4400060022000180018000600d6000180368000600d20001814b800060cea0001816780006059a0001800c800060066000181548000604320001811280006043e0001811480006019a000180148000602ae000180188000608d6000182338000610f6000184e98000607da00018320800060cee000185098000602ca0001815680006049200018119800060002000f82848003e00e2000f81c28003e0706000f81c08003e0622000f81898003e088e000f807f8179a0003046b0000c000c000307e90000c1ad400030b710000c1aa4000302910000c119c000300110000c1a9c000306750000c0b3c000300290000c1b14000304c30000c11ec000302290000c087c000302250000c0864000302a90000c01fc0003006b0000c01a4000300650000c0a5c0003000f0000c0afc00030a370000c15cc000305750000c02bc0003026b0000c187c000305690000c10d4000301590000c2014000308d90000c10fc000300010024c1acc009307d70024c27840093034d06084003e00fe000f80358003e00da000f80338003e00ca000f833a8003e0092000f84898003e1216000f80378003e0a0a000f83908003e0db6000f80078059e17e604828037c1a6400df04a10037c10fc0d49004985b8801260cea004983628012609860049837a80126050a0049803f801260022004980018012600d6004980368012600d20049803280126052e00498037801261046004980248059e16060167850a8059e119a0167836e8059e0dbe016780778059e034e016782408059e0292016781648059e04d60167820e8059e1002016783558059e139605688024c01ac0093006d0024c01940093004900b3c1b7402cf06df00b3c03bc02cf00dd00b3c177402cf04e700b3c038402cf00b900b3c120c02cf031300b3c292c0dad00ef8269803be168200ef843c803be08ca09668070c139c01c30b3f0070c12440d49004980348012600ca0049836d80126090600498070801261712004981ce80126073e004981d1801260d160049807d8012201c3006b0070c01b401c300670070c019401c306750070c003c01c304e70070c14b401c3049103524003e0db6000f82418003e01b6000f80708003e01fe000f83d48003e0a7e000f81628003e01d2000f826d8003e098a000f82408003e006a000f80a48003e17c6000f82c88003e0592000f83558003e001e06828037c141400df071d0037c1c7c00df07210037c1cc400df06db0037c21e400df04830037c119400df0bf30037c259c00df00dd0037c1fac113d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x718024801c600360071843d801c608ce00718256801c6135200718239801c608ea00718261801c60dea00718018801c6001e00718001801c600d600718036801c600ca0071814b801c608da00718234801c60cea00718167801c610460071844e801c6104e00718406801c615620071800c801c600e20077809b801de13820077857a801de05520077851a801de144e0077803b80256012a00e382418038e05be00e3816b8038e05ce00e3850c8038e10ee00e3824f8038e12ce00e383f58038e0eb600e3836b8038e0eae00e3853b8038e0d0200e38091824ca012b0675004ac2034012b0473004ac11d4012b0a27004ac209c012b001b004ac21ec012b006b004ac01b4012b0065004ac0334012b012d004ac0374012b00e3004ac265c012b0481004ac221c012b07eb004ac17d4012b05d9004ac025401ef002f007bc0e6c01ef02e9036b4033612a600cd82388033608da00cd833a8033615de00cd8524803360e0600cd825480336167600cd8592812aa00ef0a15003bc283c00ef0775003bc0b9400ef07eb003bc265c00ef0b89003bc048c00ef0129003bc123c17f10071814b801c60cea00718411801c6003200718413801c60022007184a9801c608e200718024801c600360071843d801c608ce00718256801c6135200718239801c608ea00718261801c60dea00718018801c6001e00718001801c600d600718036801c600d200718033801c600ca00718236801c60366007180d7801c603ae) (ReplayFast.packedGroup 0 0x1c60022007184a9801c608e2))))
def a18 : List (Nat × Nat) := [(0,0x1c20d40608270082021), (7,0x1a80c104e0194082021), (10,0x1c507003501820b7050027c13208e), (12,0x7f83501820a004f826411c084), (15,0x1e20e406a03141820a004c824411c084), (24,0xd4060827c138099047010406c021), (25,0x1d58e066b032e87141c008003f81e40e206e02780f806e030), (36,0xcba0d4060827c1380990470180082021), (55,0xd601c5067033019004e), (56,0x1ac0cba0f006a030413e09c04c8238082021), (102,0x6b032e97442e00c103c81c40dc061028013c082030), (112,0x1ac02e00cc06402000f2071037013c06002d), (119,0x5d009701c80dc06402780f806e03001780b4024004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b48074c036401d300df0074c1c9401d3035105314033e002200cf833a8033e052e00cf80008033e002a00cf80248033e08de00cf83eb8033e00ca00cf80358033e0d4e00cf82fa8033e0c0600cf82698033e08d600cf83598033e08ce00cf843d8033e003600cf80188033e001e00cf80368033e00d200cf84928033e0d7a00cf83fa8033e143600cf805f8033e025a00cf806c8033e01be00cf82668033e0dd200cf825a8033e14a200cf819c8033e06a2004c803bc012400ef046f003bc11ac00ef0467003bc21ec00ef001b003bc003c00ef0001003bc1a7c00ef0011003bc19d400ef0297003bc005400ef07d7003bc1acc00ef06a7003bc00c400ef0003003bc01ac00ef006d003bc01a400ef0065003bc108c00ef02b7003bc01dc019f048b0067c2494019f0a1b0067c1fd4019f00cb0067c02fc019f012d0067c0364019f00dd0067c037c019f04cd0067c134c019f06030067c17d4019f06e90067c12d4019f0a510067c0ce4019f03510026402fe0cea00bf8007802fe000200bf8024802fe08de00bf8235802fe08ce00bf843d802fe003600bf8492802fe0d8a00bf8001802fe00d600bf8036802fe052e00bf8167802fe017e00cf81548033e026e00cf80d78033e03ae00cf841f8033e17a604e4805fc1774017f00bf0560401de08de00778235801de059e00778166801de019e00778080801de00ee00e982f1803a6056600e98054803a6008e00e98030803a610a200e9851d803a60d6a00e98355803a6035e00e980e2803a6002e009e8054c033c0153046f0054c11ac015308610054c1404015306ab0054c0a7c015300350054c0714015303f10054c1ad40153009f0054c06bc015303b10348401de08ce007781bf801de10f200778232801de023e00778090801de024600778092801de0faa00778428801de0a0200778301801de0bea00778374801de0d6a0077814f801de12ce007781f9801de035e00778348801de09f20077814c82942009700490025c11bc0097046b0025c119c0097087b0025c006c009700110025c1a9c009700310025c19d4009702970025c0004009700150025c0fb40097000f0025c000c0097006b0025c01b4009700690025c0194009702cf0025c03a4009700770025c02a40097069f0025c11f4009700fb0025c03fc009706b30025c1f5c0097004f0025c012c025300cf0094c17f4025305e50094c0e64025302b30094c112402530053007b403fe07da00ff80d9803fe027200ff800b803fe026e00ff82c2803fe0c7a00ff84c3803fe029600ff81f0803fe0ab600ff83f18219201f70049007dc11bc01f7046b007dc119c01f7087b007dc006c01f7000f007dc000401f70011007dc0fb401f70675007dc0a5c01f70015007dc00c401f70065007dc01a401f7006d007dc01ac01f70003007dc01dc01f700a9007dc1a7c01f7047d007dc0b3c01f70b6f007dc0aec01f7004f007dc2c9401f701b3007dc04e401f70017007dc04dc01f70585007dc261c01f7014b007dc2cac01f7055b007dc188401f701f305684013e01d2004f82378013e0d4e004f82358013e0d66004f83eb8013e0096004f8027803ee01ee00fb8159803ee16e600fb851a81792009f004f007dc03ec01ff09f7007fc29b401ff0a1b035e403de01d200f7852d803de106600f78355803de052200f780e2815ba015300e90054c1a9c0153046b0054c000c0153006b0054c01b4015300650054c19d4015302cf0054c0b340153041f0054c1144015304530054c20ac0153042b0054c109401530aeb0054c130c01530a0b0054c129401530b890054c2334015300a70054c1acc015307d70054c02c401530a530054c24a4015308b30054c178401530b510054c29240153030f0054c0e440153008b0054c0214015309250054c198c0b3900a780d981f1a00ef00e9003bc1c3400ef046f003bc1a9c00ef046b003bc005400ef03ed003bc0b3c00ef01b5003bc005c00ef09a7003bc007c00ef041f003bc114400ef082b003bc10ac00ef0425003bc1f1c00ef06b3003bc1f5c00ef004b003bc01c400ef04ff003bc01dc014f06ab0053c0714014f0bdd0053c2f7c014f006f0053c0acc132d007783a7801de0ea2007780678249200e304290038c108400e3041f0038c0fb400e303f70038c09ec00e30c130038c234400e30b1b0038c10440c29004b80748012e023e004b80928012e025e004b83db8012e009600718419801c60512007181a9801c60522007184af801c6055a07908024c00c4009306750024c0a5c009300010024c0054009303ed0024c003c009300110024c000c0093006b0024c01b4009300650024c254c009304710024c11b4009304690024c0b3c009300490038c006c00e309a90038c21ec00e304670038c11ac00e304ad0038c038c00e30071003bc06d400ef0017003bc269c00ef001f003bc107c00ef0451003bc10ac00ef0425003bc227400ef0ae7003bc269400ef07c7003bc141400ef071d003bc1c7c00ef0711003bc1b6c00ef0877003bc120c00ef0481003bc127c00ef07fb003bc1b4c00ef0967003bc252400ef0073003bc048c00ef04a7003bc2cf400ef01c5003bc2f7412250071833a801c6052e00718000801c60092007184d4801c601c600718008801c612a600718238801c600360071843d801c608ce00718256801c600620071800a801c6001e00718001801c600da00718034801c600ca00718236801c600e200778282801de0e4200778398801de0db600778271801de090600778240801de01d20077804a801de00ee00a780548029e014e00f783a6803de024a00f78097803de0bfe00f782cd803de06a600f7815c803de016200f78025803de095200f7814d803de036600f7809c82b4201c703ed0071c0b3c01c702cd0071c074401c70b7f0071c006401c7056f0071c079401c706410071c05940b410095807f80256025a009583a680256148606d2803bc01ac00ef006d003bc254c00ef0471003bc11b400ef0bf3003bc292400ef04ab003bc2c940951) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfb833a803ee01e200fb807d804060f1e010182f2804061066010184668040606d2010181b380406094a08528067c0044019f06750067c0a5c019f00010067c0054019f00490067c11bc019f07d70067c11ac019f06b30067c119c019f087b0067c006c019f06a70067c00c4019f006b0067c01b4019f00650067c180c019f05f50067c033c020300f10080c03ec020308cd0080c2834020304a50080c130c020307f50080c1b14020307eb0080c13e4020306b10080c0ce402030bd30080c20cc020301c50080c049402030a6b0355403ee000600fb8035803ee00da00fb8034803ee052e00fb833a803ee059e00fb8055803ee01d200fb83cc803ee0bc200fb8154803ee018200fb809b803ee035e) (ReplayFast.packedGroup 2 0x5fc0044017f0675005fc0a5c017f0001005fc0054017f0049005fc11bc017f07d7005fc11ac017f06b3005fc119c017f087b005fc006c017f06a7005fc00c4017f000f005fc033c017f0123005fc0374017f0053005fc03ec017f06bd005fc02fc143500fb8036803ee00ca))))
def a19 : List (Nat × Nat) := [(36,0x65d06a030413e09c04c8238082021), (37,0x3f81a80c104f827013208e03f81e4082021), (39,0x39f99701fc0f007003501820b605702a014009f04c823810007f03c81a80c806001f00e006e030), (56,0xfe07e83c41ca0c506082c013e099), (59,0x3f01e00e707203501820a804f827013208e03f81f4082021), (74,0xd6217104001fc0f2071037018407c037), (83,0xe807303041700b605702a4148091), (84,0xcb812e07e03c01d40e406f035018a0c1050027c13209104701fc0d603e01b80c005e029), (95,0x3c01c80d406082a013e09c04c82380fe07d03701a8082021), (113,0x38a0ff07c03801a80c1050027c13208e), (116,0x2e20b603f81c40ce04101c00dc05e029), (123,0x65c09b03781820b6050027c11c07f03c80f806e026), (127,0x78039c1c80e006a03141820a9050026412208e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab50025c1ee40097004b003ac12bc00eb03e9003ac072400eb0bbf003ac244400eb0709003ac015c00eb04a7003ac0fc400eb0a39003ac0f5400eb0b0d003ac05c400eb018b003ac260c0379005780858015e139e00578091824ca009706750025c006c009709d30025c119c0097046b0025c11bc009700110025c254c009704710025c12b40097046d0025c11a4009709070025c0004009704730025c11d4009704c30025c12940097070d0025c035c009707670025c21dc009709d10025c2034009708270025c2274009708230025c003c009700030025c01ac0097006d0025c019c009700650025c0a5c009702cf0025c00c4009709110025c2f44009708cd0025c0124009704a70025c0d3c0097010b0025c00f4009700570025c01840097072b0025c1c44009701b304c340126038a0bdc8018c282c00630b890018c130c006304a50018c1c24006307eb0018c227c006301230018c1a14006309330018c03cc0063010903724006e001e001b80008006e0006001b80368006e00d2001b80338006e00ca001b814b8006e0cea001b81678006e059a001b81f68006e0036003184b7800c602a20031833c800c60d8a003180f2800c603d200318320800c60cee00318509800c6098600318402800c6055a00318203800c605220031821f800c600ea003185b8800c60b4200318157800c61352003184d1800c6138600318372800c60ed600318505800c609fe00318252800c6062a0031818b800c601e600318052800c617120031853e800c6135600318098800c60cba003181a9800c601020812800dc003c00370001000dc004400370003000dc01ac0037006d000dc01a400370065000dc0a5c00370675000dc0b3c00370015000dc00c400370049000dc11bc0037046b000dc1a9c00370467000dc21ec0037001b0025c033c0097009d0025c1b6c009704a50025c130c00970b5d0025c1fd40097082b0025c1b140097001f0025c03ec009706b30025c1f5c0097004b003bc21fc00ef0325003bc0ca400ef0b87003bc1f6c00ef0077005bc1af4016f00ab005bc0134016f02a9005bc04dc016f01af005bc075c016f06b5005bc2f4c016f0a97005bc1fac0d61004d8055801360f32004d846b8013601b2004d806e8013601be004d81a8801360b3a004d830180136009a00b7819b813e200ef046f003bc11ac00ef0467003bc0bcc00ef0879003bc119400ef0675003bc0b3c00ef0297003bc000c00ef082b003bc1b1400ef001f003bc0c9400ef0011003bc005400ef07d7003bc1acc00ef06a7003bc01ac00ef006d003bc01a400ef0067003bc019400ef02cd003bc040400ef06b5003bc06bc00ef0137003bc0aa400ef00a9003bc036400ef00dd003bc037c00ef072b003bc25ec00ef06ab003bc0c7c00ef01c505ee4012e0022004b833a8012e052e004b80008012e002a004b80248012e08de004b82358012e08ce004b843d8012e0036004b804e8012e0db6004b82528012e0986004b84158012e0d8a004b807d8012e0fae004b83598012e059e004b80018012e003e004b80678012e0d4e004b80188012e001e004b80358012e00da004b80348012e00ce004b80328012e059a004b8025801de01960077803b802de138600b78190802de05e200b78074802de10f200b78336802de08ca00b78080802de0d6a00b780d7802de026e00b78154802de015200b7806c802de01ba00b7806f802de10c200b784bd802de0d5600b7818e802de038a0bdc8054c17740153074b0054c02dc0e0100778000801de001e00778008801de009200778237801de0d4e00778235801de08ce0077843d801de00360077833a801de059e0077814b801de00060077804e801de0db600778252801de098600778415801de0d8a0077800f801de01960077800a801de01f6007783eb801de0d660077834f801de08fa00778018801de00d600778036801de00d200778033801de00ca0077803b802a6064e00a983b7802a6170e00a98196802a601d200a9824d802a60d7a00a98211802a6020200a9835a802a6035e00a9809b802a6055200a980548047e01ba011f82ee8047e0e96011f805b81c02015305010054c02a4023f02b303ab40406006a0101805c81e9201d302cd0074c03c401d300ab0074c03a4020305df0080c137c020307010080c022c020300850080c198c0b3900fb833a803ee059e00fb814b803ee000600fb800f803ee000200fb8008803ee164a00fb80d9803ee027200fb807f803ee026e00fb82c2803ee029600fb8595803ee07f200fb8310803ee03e60ad0804ec033c013b0675004ec0a5c013b0001004ec0054013b03ed004ec0044013b0003004ec0b3c013b0481004ec012c013b009d007dc120c01f70b25007dc06cc01f70139007dc02fc01f70017007dc1f1401f709cd007dc161401f70987007dc03fc01f7014b007dc2cac01f7055b007dc188401f701f305684033e000200cf814b8033e0cea00cf84d18038a013b0049004ec11bc013b046b004ec119c013b087b004ec006c013b0011004ec1a9c013b0675004ec0a5c013b0001004ec0054013b000f004ec000c013b02cf004ec0b2c013b004b004ec120c013b09c3004ec11fc013b00bf004ec032c013900bf81f6802fe036a00bf813f802fe002e00bf84d3802fe003e00bf8497802fe083e00bf821482302013b09c3004ec0b2c013b0011004ec19d4013b0297004ec0004013b0015004ec0124013b046f004ec1f5c013b046b004ec1acc013b0467004ec21ec013b001b004ec1c34013b06a7004ec0fb4013b0003004ec01ac013b006d004ec019c013b02cf004ec0b34013b0077004ec107c013b0451004ec114c013b082b004ec10a4013b01e9004ec1094013b04c3004ec2b14013b08c1004ec1294013b0bd3004ec0784013b08cd004ec156c013b0aed004ec2734013b0587004ec0a24013b0133004ec0a34013b0973004ec29e4013b06b5004ec2374013b030f004ec0274111d0077803b802fe017e00cf815d82dba0197073f0065c032c1435) (ReplayFast.packedGroup 3 0x9d8091802760bc6009d838580276021a06e4803bc254c00ef0471003bc12bc00ef01c9003bc19d400ef0527003bc01dc17bd0081807880206113e008180918179200ef03f1003bc071400ef04af003bc0fa400ef03d5003bc01d400ef097700db401d607aa007580b8801d60316007584c1806f2009706750025c006c009709d30025c119c0097046b0025c11bc009700110025c254c009704710025c12b40097046d0025c11a4009709070025c0004009704730025c11d4009704c30025c12940097070d0025c035c009707670025c21dc009709d10025c282c00970b890025c000c009708230025c25bc0097080d0025c209c0097089d0025c003c0097006b0025c01b4009700650025c0a5c0097))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d82568027608da009d823480276120e009d80008027608e6009d823a802760986009d8252802760e1a009d806b802760ece009d843b8027613a2009d8505802761712009d8001802761046009d84b780276101a009d841380276001e009d80358027600da009d803280276052e009d8384802760fd6009d80408027600ee009d8253802760ec2) (ReplayFast.packedGroup 1 0x9d8025802760cea009d800d8027613a6009d82338027608d6009d8237802760022009d84a98027608e2))))
def a20 : List (Nat × Nat) := [(13,0x35018209f04e0264082021), (24,0x35795501c008003f81b80d6064030015009e03e01b80c005e004), (36,0x35019e0c105d828013e084), (37,0x6a030413e09c03f8198082021), (38,0x155016c08003881b80ce05001f00e006e03001780a404c004), (43,0x756381955015c08404001fc0dc06b032017809e03e01d80c005e004), (58,0xdf06a02f81780bb05b827c12e03a), (59,0x17e41c00d406082ec14009f0470210082036), (64,0x1d58e0655404001fc0dc067032017807c03701800bc01c004), (78,0x6a030413e09c03f813c082021), (84,0x1ab838a17004001c40dc06b0280104060029), (95,0x3f81f20f106a03141820b6050026412208e), (101,0x3c01c007f03781900c002f), (128,0x7103701ac07c03c01b80bc05a029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb25000dc06cc003704ab000dc261c003706e7000dc1fac0941000f806d8003e01b2000f833a8003e113a000f84118003e08e6000f80008003e0006000f80358003e00ce000f80328003e12a6000f82388003e08da000f81678003e0952000f844d8003e0162000f83f58003e0cae000f82508003e09f2000f85fb8003e0676000f81a08003e0956000f8493817ba000300110000c000c0003006b0000c01b4000300690000c019c000300650000c0a5c000309530000c11c40003046d0000c11a4000306750000c0b34000300010007c003c0037001b0013c2254004f0aaf0013c279c004f070d0013c119c004f046b0013c12b4004f046f0013c11cc004f08270013c11d4004f04c30013c282c004f04a50013c2e24004f07670013c1b6c004f08770013c004c004f003f0013c2414004f0af50013c06d4004f01b30013c06bc004f01db0013c075c004f01e10013c2334004f04a90013c12ac004f09270013c138c004f09c90013c120c004f00b10013c014c004f07bd0013c226c004f00270030c036400c300db0030c28fc00c305f30030c148400c3004302f84009e13ce002782338009e08d6002782378009e08e60027823a8009e0986002782528009e119a002780588009e1416002785c48009e0e1a0027848a8009e059e002781668009e152a0027826f8009e0bc2002783818009e0a42002780608009e0112002780428009e004e00618176801860f4e006185718018601ca07268029c0b3400a700dd0029c1d8c00a704df0381400fe0002003f800d800fe12a6003f8238800fe08da003f8234800fe112a003f84f3800fe08ce003f8235800fe08de003f8239800fe08ea003f8261800fe094a003f83b3800fe10ee003f8009800fe0db6003f82a0800fe1416003f85c4800fe0e1a003f833a800fe101a003f8413800fe1046003f8008800fe095a003f8557800fe07da003f848a800fe001e003f8001800fe00d6003f8036800fe00ce003f8032800fe052e003f8167800fe1126003f84e4800fe0906003f8003800fe00c2003f844f800fe01ba003f8022800fe01f2003f8017800fe1436003f80da800fe003e003f8083800fe00a6003f84b0800fe0912003f8593800fe0266003f8475800fe0b06003f825d800fe051a003f8254800fe13ee003f855a800fe0f72003f8018800fe007e009d8240802761716009d8404802761706009d82558027615f6009d831f80fe2002708830009c004c0f0900618000801860036006184a98018608e2006182368018608d20061844a801860022006184f38018608ce00618256801860e1a0061833a8018608d60061823780186104e006180038018608e60061823a801861416006185c48018609860061825280186001e0061844980186155e006181f68018600d60061803280186095e0061803080276013a00b780e0802de07aa00b782fa802de0bb200b7814d802de053e00b785ac802de14620b708003c001c016f088303f54027612a6009d82388027613ce009d823380276095a009d82368027608d2009d844a8027608d6009d82378027608e6009d823a802761416009d85c4802760986009d8252802761126009d8386802760cea009d8413802761046009d80358027600ca009d84df802761832009d80038088a00c3001b0030c279c00c304670030c254c00c304710030c12bc00c3046d0030c11a400c308950030c000400c3046b0030c11bc00c304730030c11d400c304c30030c129400c306db0030c2abc00c300110030c12b400c30a0b0030c2e2400c3000f0030c224c00c309c90030c120c00c305410030c19d400c3070d0030c208c00c303ed0030c245400c300030030c01ac00c3006d0030c0a5c00c302cf0030c037400c300450030c00bc00c30a1b0030c06d400c3001f0030c041c00c300530030c258400c30b270030c04cc00c303bb0030c1c3c00c3059f0030c0f5c00c30b290030c235400c301d90030c072c00c306890030c10bc00c3043102bc4014e0cea005381678014e0006005380008014e12a6005382388014e08da005382348014e00360053844a8014e0e1a005384f38014e08ce005382358014e08de005384118014e122a005380838014e052e005385578014e003e0053823b8014e00d6005381e08014e0796005384268014e0c86005381448014e0276005382548014e07f2005382438014e0e92005382e78249a009703c9030d400be105e0a94800dc003c00370001000dc004400370003000dc01ac00370069000dc019c00370065000dc0a5c00370953000dc11c40037046d000dc11a400370675000dc0b3c0037001b0017c241c005f09d30017c1c34005f04670017c11ac005f04ad0017c11bc005f04730017c208c005f089d0017c209c005f04750017c25bc005f04c30017c282c005f04a50017c2e24005f07670017c1b6c005f08770017c2744005f002f0025c1204009701d10025c2dfc009709a30025c2c840097056f0025c2f7c009704830025c0a4c009704a70025c012c00a708930029c1fac00a709cf0029c018400a7003d0029c12bc00a701710029c05b400a70b710029c257412c1003d829d800f6069e003d80c7800f6156a003d801e82fea009702970025c244400970bdb0025c2df400970be70025c084c07f1002f8000800be12a6002f8238800be08da002f8234800be0036002f8483800be13a6002f8233800be08d6002f8237800be08e6002f823a800be0986002f8252800be0ece002f843b800be13a2002f8386800be0cea002f8406800be0926002f8001800be1046002f84b7800be104e002f8008800be095a002f8035800be00da002f8034800be00ca002f814b800be01ae002f8025800be013a002f8488800be16e6002f85e8800be0092002f8466800be094e002f8052800be095e002f8106800be01e2002f80178014e069e005380928014e00a600b78301802de0cfe00b78399802de09f200b78244802de06d200b78143802de0dca00b7834e802de055600b780c0802de0c1e056a8052c0724177d) (ReplayFast.packedGroup 3 0x8cd0013c1c34004f08ff0013c137c004f00c10013c02e4004f04910013c0bb4004f0abd02464003e00ca000f84a98003e08e2000f82368003e0e1a000f800d8003e0952000f844d8003e0a56000f81478003e0cea000f844e8003e0932000f84118003e08e6000f80008003e0006000f80358003e00da000f80348003e052e000f81678003e059a000f80078009e0162002780178009e152a0027826f8009e0bc2002782508009e0552002783818009e0922002785fb8009e020a002780458009e1592002782558009e14de0027805c8009e05da0027855e8123200370675000dc227400370823000dc11cc00370003000dc01ac00370065000dc0a5c00370953000dc11c40037046d000dc0b3c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2783868009e113a0027824c8009e1046002782398009e08ee002780008009e0006002780358009e00da002780338009e00ca0027814b8009e12a6002782388009e03ae002780f08009e172a00278013800fe0156003f8059800fe156a003f83dc800fe090e003f801a800fe0202003f8224800fe095e003f814d800fe04ba003f83f381c12004f) (ReplayFast.packedGroup 0 0x9e07de002784668009e0cea))))
def a21 : List (Nat × Nat) := [(0,0xd40608270082021), (3,0x38013c06002780bc01e004), (7,0xeac70332e9744aa812e070035018207903881b80c806002080bc042004), (9,0x2d415541c009e04e0180082021), (13,0x3ab1c0cd6065d2e8955025c0d406082a40dc06402080bc042004), (19,0x1d58e0665d2fc85c025c0fe07c83c01c00d4067830416206e032018008202f01680a404201e), (23,0x7563819ac0cba1c50b802000f2071037013c06002f), (30,0x32e87142740e003c81b80c003e01e00ec07003701800bc03400e), (37,0xba04f027013608f), (41,0x358197438a12f04001c40dc06801c00c0052024), (82,0x35019e0c105b828013e084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8430042c092c010b043702bc401a60cea0069844e801a6104600698023801a6008a0069806e801a608e600698000801a6000600698035801a600da006980348021600ce0085814b8021612a6008582388021608da0085816780216059a00858543802160942008585fb80216010a008b80448022e13d6008b84938022e0956008b83b18022e00c2008b83818022e0186051e8044c000c011309690044c0004011302970044c19d4011302cf0044c2b2401130b950044c0fe4011301d70044c08540209008584118021608e600858543802160942008584b480216113a008581fa80216059e008581f68021607a6008580428022607f2008981098022609e6008983e78022614ce008985d28022616e20089829a80842010b04730042c2a1c010b04a10042c2274010b08230042c1b6c010b02a50042c2f6c010b06870042c1c0c010b04810042c08d4010b08b30042c02c40905004383788010e0dce06a08007c19d4001f070d0007c2274001f02cf0007c000c001f003f0007c06bc001f01b30007c230c001f01d70007c06d4001f00010007c208c001f000f0021c009c008703f50021c01ac008700650021c05740087015f0021c010c010b087d0042c27ac010b052b0042c262c010b06f10042c227c05e9004384668010e08e60043823a8010e0e1a0043833a8010e101a0043844e8010e10460043836d8010e0002004380018010e00d6004380328010e052e004381678010e1592004385ca8010e0106004381fc8010e0942004382408010e01d6004380f98010e03e2004383f58010e0e12004383168010e15f20482801fc0004007f0675001fc1c34007f0823001fc003c007f0027001fc2274007f0473001fc0044007f0003001fc01ac007f0065001fc0a5c007f02cf001fc0414007f00fd001fc27ac007f0ac9001fc0fe4007f0215001fc13c4007f04a1001fc050c007f09cf001fc1fac007f06e7001fc227c007f06b5001fc01dc05f5002781fa8009e00060027814b8009e12de002784f58009e07da002781e98009e0a6e002784aa82582001f06750007c1c34001f089d0007c208c001f00010007c000c001f00650007c0a5c001f09530007c11c4001f046d0007c0b3c001f001b0007c12a4001f089b0007c0a3c001f000f0013c06d4004f010700824003e12a6000f82388003e08da000f83868003e0036000f80018003e0cea000f844e8003e059e000f80008003e1046000f82398003e00ca000f82548003e1136000f83f58003e0942000f85fb8003e124e000f82558003e0a56000f81478003e08ce000f836d8003e00d6000f80368003e00d2000f80338003e052e000f81668003e119a000f80078009e0906002784968009e007e002780138010e01b6004380218021601560085855a802160a420085801a817c2008700db0021c0364008706570021c17cc008704f90021c010c010b033b02f740186059a00618408801860e060061805980186011605ec801fc0b3c007f00ad001fc0aa40209) (ReplayFast.packedGroup 3 0x47837c8011e0902004785c58011e17060ba08022c0044008b09530022c11c4008b04670022c12b4008b06750022c2274008b08230022c0004008b00030022c0a5c008b02cf0022c0a74008b00690022c2334008b01b50022c041c008b01050022c00d4008b02a50022c0fe4008b01450276400d60006003580da800d60cea00358418800d6113a0035824c800d608ee003581fa800d600d600358033800d6052e003584a9800d608e200358236800d60e0600358243800d6006a004580a180116109a004584be8011612aa004581e58011607c208e4801ac0a74006b0047001ac0114006b06db001ac249c006b04ab001ac2d4c006b00350042c136c010b048d0042c28fc010b04830042c09fc010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5830032c16d400cb03c10032c0eec12c1004784668011e0006004780d98011e0db6004782a08011e07ea004780368011e00ca0047814b8011e12a6004782388011e08da004782348011e0cea004781678011e028a004785b58011e1096004783218011e12e2004785aa8011e0792004785058011e0c72004783c48011e04760047823f8011e0d3a) (ReplayFast.packedGroup 1 0x23c2a44008f08cd0023c041c008f01050023c25bc008f00470032c0fe400cb04fd0032c093400cb))))
def a22 : List (Nat × Nat) := [(7,0x3ab1c0ccba55409703801a80d106081b80c806002080bc042004), (19,0x174018209d0478210082021), (26,0x3ab1c0cd6065d2e884bc1e20d0060827411e04802080bc052021), (31,0x3ab1c0ccba55409703801a80c105801b80c806002080bc042004), (33,0xeac7032fd155025c0ac05401b80c803e01800bc01c004), (34,0x7563819ac0cba5d109783501820980370104052021), (35,0x1d58e066d93581abccba1c50bf05c01c80d406283041700b0054828013a09104202000dc04f02080c005a021), (48,0x6b032e8714258128038814407803801800b4052024), (52,0xeac703358197425e0d406082a00e206e02080bc052021), (68,0x72035019e0c104f8210082021)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1560 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1560 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1560 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1560 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1560 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1560 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1560 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1560 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1560 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1560 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1560 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1560 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1560 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1560 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1560 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1560 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1560 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1560 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1560 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1560 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1560 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1560 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1560 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1560 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1560 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1560 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1560 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1560 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1560 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1560 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1560 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1560 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1560 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1560 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1560 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1560 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1560 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1560 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1560 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1560 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1560 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1560 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1560 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1560 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1560 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1560 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1560 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1560 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1560 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1560 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1560 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1560 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1560 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1560 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1560 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1560 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1560 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1560 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1560 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1560 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1560 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1560 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1560 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1560 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1560 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1560 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1560 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1560 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1560 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1560 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1560 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1560 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1560 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1560 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1560 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1560 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1560 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1560 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1560 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1560 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1560 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1560 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1560 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1560 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1560 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1560 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1560 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1560 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1560 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1560 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1560 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1560 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1560 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1560 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1560 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1560 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1560 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1560 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1560 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1560 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1560 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1560 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1560 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1560 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1560 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1560 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1560 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1560 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1560 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1560 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1560 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1560 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1560 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1560 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1560 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1560 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1560 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1560 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1560 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1560 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1560 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1560 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1560 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1560 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1560 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1560 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1560 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1560 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1560 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1560 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1560 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1560 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1560 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1560 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1560 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1560 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1560 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1560 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1560 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1560 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1560 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1560 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1560 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1560 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1560 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1560 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1560 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1560 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1560 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 59, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1560 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9595) : outRef i%2≠0 → outRef i/2<1560 ∧ newAt (outRef i/2)=i := by
  by_cases he0_75 : i<4800
  · by_cases he0_37 : i<2368
    · by_cases he0_18 : i<1152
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
        · by_cases he9_13 : i<832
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
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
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
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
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
        · by_cases he27_32 : i<2048
          · by_cases he27_29 : i<1856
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
    · by_cases he37_56 : i<3584
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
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
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases he41_43 : i<2752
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
              · by_cases he54_55 : i<3520
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
      · by_cases he56_65 : i<4160
        · by_cases he56_60 : i<3840
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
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
          · by_cases he60_62 : i<3968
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
          · by_cases he70_72 : i<4608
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
  · by_cases he75_112 : i<7168
    · by_cases he75_93 : i<5952
      · by_cases he75_84 : i<5376
        · by_cases he75_79 : i<5056
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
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
        · by_cases he84_88 : i<5632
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
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
      · by_cases he93_102 : i<6528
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
        · by_cases he102_107 : i<6848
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
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
    · by_cases he112_131 : i<8384
      · by_cases he112_121 : i<7744
        · by_cases he112_116 : i<7424
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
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
      · by_cases he131_140 : i<8960
        · by_cases he131_135 : i<8640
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
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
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
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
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
          · by_cases he145_147 : i<9408
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9595 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9595 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9595 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9595 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9595 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9595 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9595 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9595 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9595 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9595 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9595 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9595 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9595 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9595 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9595 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9595 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9595 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9595 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9595 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9595 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9595 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9595 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9595 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9595 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 24, newAt (1536+i.val)<9595 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1560) : newAt i<9595 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
