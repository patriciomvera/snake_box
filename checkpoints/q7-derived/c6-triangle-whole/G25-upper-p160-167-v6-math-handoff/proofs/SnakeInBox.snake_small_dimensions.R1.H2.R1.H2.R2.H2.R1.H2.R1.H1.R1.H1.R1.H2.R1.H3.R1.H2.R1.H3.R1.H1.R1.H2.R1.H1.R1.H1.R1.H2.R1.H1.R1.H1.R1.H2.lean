import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x668999daa52a8eaa12a79a9aaa205264fd33f54fcf3f64fd03f45456595575f513162aaa0cc1e30c12eeaa089c2286d1724e2d24250d925a4daea76a99c58e0e4d2e50e452e14b7c38e4b7916e08081ff458c1fe4588fed1ef8bac1c64d6b1d4cc500df89ff28047bc15dc43c0d1c2f3 else (if page < 2 then 0x5df578b5e41c067336adeaa8aa9159a967659a567559e1be072d2aa151ad4686d2d4696d3546a6d41b4a6d313a24ec1a946a35c8f4eb5a9273212a34ac1a2a7231a2c72b2aa0aa5901d6ce9b3b6a28d9b6875a7f2135b202109a1a69e9a7968505a06cf839b68d99ca05c59b066a816d else 0x7ed61fa8e9e170921e48883660d8920648083560578e920548eb23ad7e89fa18e8239f7e7a03e880620087b61ec7e060bc859a17285a1ece7b360ad82ae0a9812a05681320478119ec27b05f707dbdf6d7db190e643eae3ab8aae0ab62ac6aa92a9aaa4ea8bab86adfaa8ea995df978c)) else (if page < 5 then (if page < 4 then 0x6d9a17ea31a17c85ee8c283e60f8a4460f5a43a90da3de06581928c0818e8b67f05fc0a3768d6a3559bd67119c36705f28a2ee5399506535951253794fe46f5c9d79d5e6979b5e7e38b57d16835a016818baa30198f8001993e2e498ba709981269b85da17a85e60ef83b66979989fb6 else 0xa1429e6a07a81da0b299e9eb67699dae9d89db29e29ca6954a78e6e89b9e6f99bc29c8a4f26f599e6684a42a905a422959a62e98c956e563956a55f95869a1940251093fe932a5ba92c943250ba662459918e458917e8f99186460a3ee8f8a5068f5a4869208795b65a449b5c6da9b63) else (if page < 6 then 0x16d28b16659d6b75a1d60752dd4774b9d2a7459ce87359cce7309cb5726dc7070a9c13701dbf46f85bc26e2da956921a3061856e0569958c52293b24bd52b2460111740dceb5367cc692fe4a2321785a4116c39d0c4c20f05e29b5a6da9eca6de9eea6f69f0a7da876a1d6877a1e29a2 else 0x427dc927229c016f599af2645bb36f65bb75f74d875d196d42f5928d58991165fc510f44395a2568559f442110241888a10e081f304aab1eac69c4868019fc5bfd6f157515cb57215ac50093ef4fa13cd4210cef3360a4128c08e5238869919f8662190863218805d917505d3173c5c3))) else (if page < 10 then (if page < 8 then 0xa32e96aa60296da5a5eb093d26d793727fa939e6d1911242d90e66648d5a3788dba3729fa637197727e49dea3709dd9f137c4a5d17bd636d7bce366836a0b182be0ac7eedfa37dcdf717db9f147bd1ed47b49ec87b19ec37dddec97ae9c946efdc937499d1a4bc917e45f1cae66d9caf else (if page < 9 then 0x5d0678b587dd67756eb1dac5eb0fac3ab0dac2eb0aac26b08ac1eb06ac16b03756404160265845f2256c308e940a4ea907a3cd81a53ca38392edf60a5ce9cba7ca919a4629dda3928e3983e8e2a74a9d0977a8d0a33e9d3a71e9c3926699ba6663b9a5fe8df8dd68cd8dde970a33296c else 0x71deb148dcdeb8872c1c600e9d829b1a93f84a259958c94f384ddeeb4e01494548a4251a61a5a5f15c786d1486841e57ccac45b4651b49c030896669d5a379a42e8d4a5ed6165079364485d73d7185b986f51b17347dcaa7221bf96ec1baf69d9d0f73180696845d3e751287a6bfe7f7)) else (if page < 12 then (if page < 11 then 0xa11a3c9a3a64a3a46e1caa558418966a59280bdfd87f160ff96425949d4e7579d567d97fce1a7866e19c86d9d947d8a8ea987291d84f613996f9da09ac299f759a7be5269f2f6fdd756ac6d66c5f1914d43525c55a2e33b197e77b5e956c87ac9d7081ad7049bb45256a3e9643085847 else 0x7a2a7f582067f19fc1f4ea59d5214a4545e9b2e4655ac17d01489b6e100c2ac0aa040d5ae16c60881817544951414d218a9499f0a7b5e8287fbe8217fd61a08d8634884526fc8e62596846a87ca1fa8809bfa700a11600997da153826a68f984e228888e02b855e7da91e6867a6a2844) else (if page < 13 then 0x6849b1869dd3664865c606fe973f5861420684db994695c316fd5b918b1544730c96a308243968459f3148757927bd9b6044d148f5e2813f42cd6ab0ced15c4b410f44b64c4a9cf247b7ce60a497de8145e0993e900e0c85e1df018bc1fab8bc4cd299024d891a27889e2a5f87d61f5a else 0x592dd0b71d92370b6eb1542b8908274977f72a22d60ae11754bbccf5717d8006cc61c595159ee67bd18d20964b824164b56006b19087a0cc7c3da9186cc09f71d48bd92b50ad44e0907747eb1c6021f201f526c56e49b9f6cca41b931e2b6964e3da7cd5c9e6e71c2e4f1d365486141f)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa47d62c27157ce5dad511278166f5e3544959953874a69a8c80562d58388d0c7b2d8f44aea94e0ae8159597a3dc99cdd0417d23d91770a4d90a521657650b1525c5312769496153c2cd49a163c01858055d6d44120dd64d12b57740ab4bd277f69ad4e0e48b6d4a1246cb896f8ce5c15 else (if page < 16 then 0x48da3445edc1fd4bc29777c428e63fb9e00991dc9c6ca4852a73c17b9f098427ccd8459c1a5c69e0e73d81ce7f221c9bc58b085a32fce06a4bda33f1595c981479ebe725e0d305f6975566213602b04155d5584649f9120460816287025b36d0e61771ed388508c085278d14f4a4937a else 0x5f082cc8c628368ad1d0da60548e5926028a6f9c72652a47e92492cca108c189ec942b451c08d845e9cd83158f103cd493519834b9529b9a7aa8cc5519d7e18ad46b07148d21218d055795d0569cc65c9605a2b28049f9888c666a58b950e7484408155c8c9951927c55ac3656f3db5f)) else (if page < 19 then (if page < 18 then 0x768c5b95241fe578adcf48432963797a03986522a38a91df7766203877c5df8862e0fd2241d724e411868e5dffb7f5554b852a0b8758d7fd604980b538a8698f496a445ee5f481a1f539e0149814b1eb6916a53b4461c2d3f8556ca10cfe38464ff21445fad91c964486d1b6f5fddc34 else 0x8e164ac8d3650f94118f863dd3aa99622b3839a2de7e696674de1c427508fe88f79cf87105c46219005601d17508731e400ded2c621c526a992200a401a5887b5a0df949578384bd0004045fe640550047750ff5276226d898dd8f3fbe3413ff637e65718e758bd8dd650d98c9f6e470) else (if page < 20 then 0x904e0b656405aa023c07250c176813a14b714fc7e658c053e30d1634489959220392565ffd24a765949c5a356420b045445d3964158cd8ed7219e1679b02ca50f969e838167a452169f807c554a1894347749e6e6d0529d538d29b59850c55109ddc79c127651ed6b45dc190988f9fc2 else 0xa7ac7fa915e4c444e67f849e500e171549f79cd4e54dfdf9d3ffdfa4563558b8add94419753b698e16da6caa0e798d92c82145e8954f153b55520eba2057525d7139259cdd0a72128388d7dbc373edd3c150239c6eb9db6536df75806e14355c169cac49c33a709e6f5325c9f5d0e0b4))) else (if page < 24 then (if page < 22 then 0x84ba343a6f29ef66fa4c2918a4aa9031de5903a7727aae58f86d634c7a99e6595761bba512642a541d18745e9c0957a951a5e6727955e962a6fcc395892683569eb1f55e93187e6e27ba11e07919710c48bb5e789b55018979d6ae9e7861555d1c7a4c51ebd996d6af51817f48b8d3af else (if page < 23 then 0x7bfd81e6e940fb4065f0050bc4e902300f903dd492891e26876849db57a56223fa886d0291c9614e61ac9dbd6a253295623411f0279a69431ab4c1f960a27e4e19c817991e1879dd9b97a6e7fda7c5e74897e576761dd78797dea99b25e96a09886175ee404930de71a7b692e942a2fb else 0x5ecd8eb52f1751743a4c6932d23b5af44af79a9e6281b40aa30b962992ba10b5b0d26755992ed5ed12da47102c6748950c5ded0ac1ab998b196dc538b9c17a7269b3358f94dc71028ca7c85947652193764e993f65259459cfd8217a6a69458c5567553deb754e956a4dd286b72e11b0)) else (if page < 26 then (if page < 25 then 0x7a557665e3d4c85f957f8644e49452be3d44a5a21990d2418400481d8f59424906911d1014c4b755db8d730d6c94dfa0820ae57b28e749e198863b69255e630b201f95a868e89aadf3266cdf469e71c736d212c375d15dd6f259b46ed9cb226f982d6ee9c3260d041a51d57e49e4dc50 else 0x66e1e59796141c5074b049050a595235dd003f52b402202be00096dd6e00ff118506168b4125440e9670a40a73295261b992e61bc7825db5829657c40166b49bd1e8472864ba649191da3f5e61081d0023f9a4ca43628b864822c096dd91f402555e1a7a4c171740f6717a62b7e01621) else (if page < 27 then 0x1095da653809ed30e149e52d14b18669f976d4db3f433c7bd1eec81c63817446be28063f1c9c975866ef76fdf4a5aed2a4184c2bf827a0374a1568c40d1f3e40981018e00fc190720b23fe9da552ca067565e02a717227505e5f1d874d4fb82d52223f4993b7129189010a004150c816 else 0x2b225b58feb7744fc94029e2d40341025401fd34030fcd49acfca40415643f94fd463c0fe78a992b53f2d0383f30fc0402c42d601d692)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x88da119ad32b4cad32b4cad3008ead32b4c0ce6b4c784ab4cad3149091224f8ad32b4cad32b4c779cfd0ad3000052e94fe875d56f03ed9503fc1e6964c8fe3799a5aa79904d189bc5d158ad9307838fcb4d6e42d4019625506582690a500c21b9c91788cff593d10095075e7d400500d else (if page < 2 then 0x8d98077ad3174cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c59feb4c7db6b4c02764d870f0a57ad314a896c63fa1022446ad32b4c8fed35c402d67e402ab4c54d2b4cad319c67274fe101e18f97c4557e3f4969964a9f2982e1755ad32b4c3fb6b4c7eccce78726b4c else 0xad32b4cad32b4cad31d87ad32230ad32b4cad32b4c5886b4cad32b4cad32b4cad32b4cad32085ad32b4cad32575ad3100058dab4c219d76719fab4c643969e151ab4c58d626b0b51f057c0ab4cad318ec7e4eb4cad32b4cad32b4cad318edad32b4cad32b4c8f92b4cad32b4cad32b4c)) else (if page < 5 then (if page < 4 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad31ddaad32b4cad32b4cad32b4c58d2b4cad32b4cad32b4cad32b4cad32b4cad32b4c3f46b4cad3176d5961f10ad32237ad31e0dad32262ad3149ead318f14b32b4cad32b4c90bab4cad321de else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad31629ad32b4cad32b4cad32b4cad32b4cad32b4cad31ee8ad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c) else (if page < 6 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c546ab4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c7feab4cad32b4c817eb4cad3228b523ab4cad32b4cad32b4cad32b4cad32b4cad32b4cad32286ad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c))) else (if page < 10 then (if page < 8 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c824ab4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else (if page < 9 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c89b2b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c)) else (if page < 12 then (if page < 11 then 0xad32b4cad32b4cad32b4c8f72b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c) else (if page < 13 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else (if page < 16 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c3f26b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c)) else (if page < 19 then (if page < 18 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c) else (if page < 20 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c))) else (if page < 24 then (if page < 22 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else (if page < 23 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c)) else (if page < 26 then (if page < 25 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c) else (if page < 27 then 0xad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c else 0x2b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4cad32b4c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x3140aa049022e5026812408b4109dd0426f41097d0425b41094d0422340060020008203e01e00e006102041018808604082039010c101c80c40430204101e8086080f40620218203f0188087f810407e02ffe04101f80dff810407e03b8203f01d80be080fc0760379d84be740ba01f00f0076032015006a740ba03d00f807803b019006aec0f603b015cdc25f3605b00f8070037019009802d6e07701b805edc0ee037013f102080c405b0406202d014f102080c405f0406202f014c101880bc05b2f096cbc253880bc04e00fd603b015802f580ec05e02bec05e02b005eb01d80b4057ac05e02d015de02d015802fb01780b40579c06e02f013ee02f013801f7014809c00f9c05e029013de029013801f701780a404f02061020808708104042011c2041010806608084032011c204101080760808403a011ba02100e806fb00e806c0176404201900bd701b806402f04062021008cf017804401f3405a011006da01d006802e480a4022009,0xb660b370b090af30add0ac70ab10a9b0a850a2109f209c3099509660938090a08dc08ae088008520824080e07aa074607170701069d066e063f061105e305b5058705590543052d050004d204a404770449041b03ee03c1039303660339030b02de02b102820254022601f801ca019c016e0141011300e500b70089005b002e0000) else (if page < 2 then (0x3e81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2141bc84dff81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037fe07903b815ff81e40ee067b88507f81bc09e02fde06702780bff81bc0ce04fde06b02780bff81bc0d604fe206f02780bff81c40de04fe206f033813f881bc0d604ffa06d02680b7e81c40da02dfa0710368137881b40ca04dfa0710368197881b40d602de206d0358137e81c40da06bf206902480a7c81c40d2029f20690328127c81c40d2065f20690338127c81c40d2067b08506c213bc205d02c8087f817c0b604ffe06102f813fe81840ba04dfa05d02d8077881840a2049e206102881378814409e011e2061028813e8813c092011c205102781278814409e04dc205102781368813c09a049cf02f813c01f9e06f02f813ed813c09600bd604f026812f3813c092047c502a811400b8a06502a8117140aa04d022e2812408a005,0xaf60ac80a9a0a6c0a3e0a1009fa09e409ce09a009720944091608e808ba088c08760848081a07ec07be079007620734070606d806aa067c064e062005f205c405960568053a050c04de04b004820454043e042803fa03cc039e03700342031402e602b8028a025c022e020001d201a401750146011800ea00bc008d005e002f0000) else (0x15e0a9053821efc13e09b047df827c136097dd04e826c11b7e0bb04f826f6c17609f04ded827c13608bbb04f826c117b609f04e826eec13e09d04dcf827413608bd905c8264113b20b904c825f64132097044df82dc13e097d705b827c12fae09f04b821edc13e097043eb827c132097b704f826412f3e09904b821ec412208d044ef833c13e08fcf057827c11f9e09f048823ebc13e091047cf824411e0879f048823c117620ad04882373415a09d046e682b412208dcd048823410b5a0910468216b413a08d045e6824411a08bad0488234117620a9048822724152099044e482a4122089c904c824411352099048822724122089042d48244112085c904c822410f52099044821f24122089043d482441120878103c81c40830207d0388106fe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84defe12fbe85e6fa171be8506fa13bfe07b02d80eff81ec0d603b,0xa790a4a0a1b09ec09bd098e095f0930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e205b305840555052604f704c80499046a043b040c03dd03ae037f0350032102f202c3029402650236020701d801a9017a0164014e01380122010c00f600e000ca00b4009e00880072005c002e0000))) else (if page < 5 then (if page < 4 then (0xd1067832c09fda0cd0628237b41ba0cd062e8833418a08dcd065831411bda0cd0658317ac19e0cb045ed833c19608beb06d833c1979e0cd065822fac19e0cd065ed833c19a0cbe106c8344193d20c90628227641920c5044f483641920c5d10648314113b20c906383179c19e0c7043eb833c18e087e706b833c18fce0cf064831f5c19e0c9063f2831410a045e506a831408baa0cd0628117541920c5022e6832418a085d5066832418bfe0bf057827ffc17e0b704fdf82dc15e09fff05f82ec13f7e0bb057827efc1760b704ffd02f81780bb05902a8135f40bc05d82c815409a01d7d82ec13603bbb055826c0777a0bb04d80eef41760ab01dfb02f81700b7059029812dec0b805b82c814c09601b7b82dc12e037b7053825c06f720b704b80dfc41620a9048f882c415a091f105882b4153e20b10578247c41620af054d882bc152091b105782b4153de0bf05882befc1620af053df82c415e0abed056829411bda0b10568237b415a0ab046dd82bc15608bbb05682ac117d60af05682afc41d20b1054db82a414e087,0xc5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a2809f909ca099b096c093d090e08df08b008810852082307f407c5079607670738070906da06ab067c064d061e05ef05990543051404e504b60487043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041fa0fb05ec041fa0fb076ff83ec1b60bbfd07d836c177fe0fd07d82effc1fa0fb06dff83dc1ae0b78083c41d20b18083c41da0b18083c41da0e98083c41de0b18083c41de0edf1077833c15ffe0f1077833e020fd07883b7f41da0cd056f883b419a0adfd07883b415be20ed07282b7f41e20ed072fe83b41d60cdf107683ac15be20e906482a7e41e20e9054fc83c41d20c9f10748394193e20e90738326020e106c8346020e106e8366020e106f8367fc1be0cf04fff83841be09fe106f833c13fc20df06b827f841be0db04fc041fa0e106efe837419a09dfd070837413bc20dd0668277f41c20dd066fe83841ba0d5e106e835419bfa0dd06d8277841ba0db04efe83841ba0dbf906c8324133f20e106c8267841b20c904cfc83641aa099e106c8354193f20d906b8267841b20d704cf083641ae0c9f10708344193e20e1068833fc41a20cf064f8834419e0cde1068833c19bdc0de068033c1940c604777833c18e04fef06f833c197a20cf047813fbc1a20cf027e8833c18e04f,0xbf30bc30b930b640b350b060ad70aa80a780a480a1809e809b80989095a092a08fb08cc089d086e083f081007e107b207830754072506f606c6069606660637060805d905aa057b054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000)) else (if page < 6 then (0x7802400e0013008714189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026e5812f240937e03fb901cd980cec40635e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f220118f007c680362c0171200987003c28016020f90788386020fd0788386020fd07c83c6020ff0788386020ff07c83c6020ff07e8386020ff07e83c6020ff07e83e7fc1f60f705fc041fe0ef05fc041fe0f705fc041fe0fb05ffe83d41da0dd,0x6c7068b0675065f06490634061f060a05f505e005cb05b605a1058c05770562054d05380523050e04f904e404cf04ba04a50490047b04660451043c0427041203fd03e803d303be03a90394037f036a03550340032b0316030102ec02d702c202ad02980283026e023e020e01de01ae017e014e011e00ee00bf008f005f002f0000) else (0x32808f9819738197d817c0b77c0b2057ba055022d902a8056e81640ab6c0af6c0abf408203d8203d00ec101e80efc81040730407201982039014c101c80dfa8097a80f79012e6025f4067c80cfb01b80cf280b404b680a404b5808f6013ac03600b9c02e0078a00d002f40396f16381ff03e01c007e03c0183f81c00c803f0180091e00e006401c00c0048f007002e80e006001d70032017406002400ebc01c00b6038018006dc00cc05b0180098036e006402d80c004801b7002e816c06001d00dbc01c00ae038018005dc00cc057018009802ee006402b80c00480177002e815c06001d00bb8017406001d008fe019009c03c0120039c00ba04e018007401cf804e02600f001c00c57027013002e00e00638017406001d004f8016c06001b004fc01c00900380180021980c80480130090010c805d024009003a0087002b012006001600438015009003000a0021e0090038008c021f809804801f0030010ce04c024009c01800866026012004c00c0042b81300900170060021380980480070030010,0xc1e0c0a0bf60be20bc10ba00b7f0b5e0b3d0b290b150af40ad30ab20a910a700a4f0a2e0a1a0a0609f309e009cd09ba099a0979095909460934091408f408d308bb08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04b20469042003d7038e0352031602cd0284023b01f201a9016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0x1b20d5062ee83641abb60d7db06aeb8357901a80cc0640314109fa0bd04efe82f415b7a0ad04efe82f41777a0bb04ede82ec15bf20b904cdc82a4133720b704cdc82dc153e80bc05c02c8148094f504ad28256f412bea0b9b904adc8296f4173ea0b3b304adc82ceb414a085a90528216b41520a5d504a82175413a0959d04a821674132095ab04d822f2c11a08bab046822e6c11a08bc7053821e9c12e087c7044821e9c11208797044821f1414a085c504a82171411a085a5046821714112085a50448216541120858b043c582161c10bf40ea065f207502af903a8197e81e40ebdc0e7b40d602bee067013e9033809fb81a40cfb40ca045d6067,0x7d907b707950780076b0756070d06eb06c906a7068506630641061f05fd05db05b90570055b05460531051c050704f204dd04c804b3049e047c045a0438041603f403d203b0038e036c034a0328030602e402c202a0027e025c023a021801f601d401b20190017b016601510130010f00ee00cd00b9009800770056003500140000) else (if page < 9 then (0x710075c405b71006ddac1fc07eed60fc03e73e38bf0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bff6907f03f00fc07caa808604200180097e04001fc0f407602780fa000ff070837019e0cd0505f00fe07d03d01e40b803cfe07e03c01c20de06e03401800a09d01e807c03c01d80a8035fc0f007783a81cc0cee2839419bc507283278a0cd064df810007f03d01d80bc03eb802000e206e036013c09a030de05f028013e09a04b7e83841ae0cf064827c13bcc0d6067031c10dfa0f506afe83d41cbfa0f907afd83ac197de0eb065f783b41d7ee0e7063f7839c18fd20e7053f4839c18fee0e9073f783a41cfca0c5052f6839418bd20e5062f5839fac1cbce0e5fb06d826fec1be0dbfb06e836f641ae097f706c835f641ae0c7d50628257d41aa0c5dd06a8257d41ba0d5dd06a8317d41b20d5,0xa2b0a1509ff09e909c4099f0987096f0957093f0927090f08f708df08c708af0897087f0867082807e90792073b06e40674061d05d405b1058e056b051404b00467041103d503b30391036f034d032b030902e702c502a30281025f023d021b01f901d701c201ad0198017601540132011000ee00cc00aa00880066004400220000) else (0xe806ed03501980c9c08d63c80cc064031412be20e406a034419e0c50427702f815e0aa053023a5c03e01b80c005e02a007001eaa002800c004d006602801380910470228110084f107603a01a00cf05782b7f81c00df06d035819db80bc050027413408cf107083781b80d80507f03e81e409e04d01d80dee008003f81c40d804f02680c2f01600ad0550290119a00c50580280122085b802000e206e027813406002da0030010004101f00ec070030f007403001700ae05602a414c0a40187e83541780b80590290133c009003501980c80600087003300d406603201800997c04001f40e806c02e00f3ab1c0c0d406603275638181c40de064027f203001740b405602a01300380129701b807c030017808ef808003e81e80e206501e6ec357f5638183900fe06f032013fa01c5c0de04f017c001fc0f407603700f8070037019009802d0007f03d01d80dc03e01e00ec05401abc02000fa07902f815c06ff20f107703b01a00b0d805c027c13a09904b75036819c0cc065f3035819c0c8063ff03e01ee0e606b6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306da35783581a805602a6da35883580adac0d0e0ce0275a82bf8270039cb0e2e0e603372c38183900c9c08db20da02d6da35883500a9b60d5e0d402a6b03438330099d58e820f003875639683a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338181c5060013b880ba,0x111010d110b9107d10270fde0f7a0f480ed80e820e390df00da70d520cee0ca50c5c0bf80b940b170ac10a6b0a1509be097f093308c4087a0823080b07b2077306e9066c061505cc05830547050b04cf049d046b0439040703d503a30357032502f302c1028f025d022b01f901c701950163013100f200c00081005c003900160000))) else (if page < 12 then (if page < 11 then (0x8003f41f40f406e02f3e01b20d606a0320131f00e006c83581a80c8fc06e83681a80cc04e7e03801ba0da06a0333b81600af055029811d0007883b81d80e80684b00d803001680a80190007083781b80d80504001c20dc06c0340141d00d80680324188088d0058028012208e04468028012208e0460223401600a00488238119c20de06e03601a00a08003841bc0d80680282000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3601700a004c8250111bc0be050027c12c08ebe050027c1340960476f028013e09a04b023b7817c0a004f826811d900a804c0240112084c6053025811c088043fc03c01d20e60720323e01d20e60720320151f80f007683a81c80ccec05e02c015a0a40467602f015a0aa0520233b01780b005682a8149980ac04e0234114084f007683a81c80cc0564001fa0fa0760373b584001f40f607703780fd0007c83a01aa0c505c65e31a850018008001f00f0070030e2832410bb6c1aa05abf02000fe076030816c07c03be80703bc02000f2071033816006f7c04001f40e605c01e71026c05902b810404d2c02680f006002d0150093c41d60bb05802b4149c505b80df601700a004c82581296c09001b0043880b3e282ec0777804001f40f207603400e3f41ea0cc0640314109900a804c022410c084e283701920bc0560274134090046822b801980c805d01800750007e83d01e20dc056cb807c03701800bc0540290077140ca04ddb06af06b0352740ba01f00ec07202a00d71008203f,0x11a8115e111510cc1083103a0ff10fa70f5d0f130ec90e800e370dee0da50d5c0d120cc80c7e0c340bea0ba10b580b0f0ac60a7d0a3409eb09a20959091008c7087e083507ec07a30766070d06c30650062d060805a4058c053504eb04a1044a040103de039503660350032d02d6028d024401c6017d013300cf00ac007a00230000) else (0x7202b01500a50427f03f01f60ea05d6d02e813809b0457f03ec1d40da05d7e03ec1d40da05d6b02d81300970437e03e01ea0e406a4001e20ee07403401800ae05402400618008003881b80a004902080f8078029b801c40d0061027810405ffe0fd07883b81a00b0056e6832c18a0bc05002741357804001e40ec05d02a80e2f808003e81e80e806c01e4b80dc03e01800bc04c00eb002000c205e02e01600a12c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c4400a00300088038018008bf02000fe07a037017807d7004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400ecf06482c0140099048823b841b80d7068032414009fc505e028013a09a042e803141400910470216000fd07a03c41d60bbe105c026412c0940444001fa0f407603701776e0a004e826412c088e105f027c1340960477a03701b00d50620253701780a004e8268129b80a004e826812808cfe06002fc1740b60577b03781b00d7063025a000e106f03701a00a0dc05e028013a0940464041fc0f807803801810107f03f01f00e00604041fc0fc07c03c0181fc0ef075039819c0aefe07803bc1d40e60574001fa0f40760370179d00b80548298148088f607703a01ce0c60537603701a00cd06202332815409a0470230117f40ee07603ac1940aaf006002c415c0ac0547803001620ae0560243001620ae05602a0121b00d00648318188088ec06e034019a0ca0464001f20f60740360171f40de06e036c19409aff07d03d81dc0de05f4001fe0fa07b03b81bdfa0fa07a03b01b80bc,0x136b132f12f312b7127b123f120311c7114910cc1075101f0fc90f720f1b0ec40e6d0e160dbf0d680d110cba0c630c0c0bb50b5e0b070ab00a5a0a0409bb0972092808df0895084c080307ba0771072806df0696064c060305b9056f052504dc04930449040003b7036e032502dc0293024a020101b8016f012500dc009300490000)) else (if page < 13 then (0xcbe0c8024689067013b4483300997e015802cbf00a80146db07001836d83680b597017403ac680b601b63405700bb430320091ac41ac0d402b0152e882b015002c01471607203800c8060db20e006d01800b5c08d5e05a02b0153f41e20e106f0370140091bf02000fe07602f013c06e02fe284e80f403e01e00ec06e01abc02000f207602a81140713605b01d807c03801b80c800f3a05d01fc0d603e01e00ec06400be105e027413409404671419a08596013407802f01680a8053dac1bc0db066832813407f03d80ef141700a004c825810b0007083701b00cf050013e5c04f01f00c005e02a01350018008002080ec06e030be02000fa07403881ac0772c01e00c005a02a00880165004901c00c00520260125e010007903b01d00920389d812805401a00700300177903b01b80d0067023009a5a07a03701b00d604a0154b40e806c0340194088024bf81e80dc06c03581280557f03d01780b805b025006a000f1072833c18a0b0fa070836c19e0cd04d640314150090044821af015e0ad0548230117ec0f1073833c1920a6fd07a03c41c20cd05ddf00fe07d03c8170077fc0fc07c0380102041d805e82dc14009f04ce802c014009b048822ef807f03e81c40ca03bd806282e0140099042f883341780ad0550246dc1600a9052026410fe20e505e02b4154091d505b027006c01cf107382dc15a0a9f106682b415209dfd06a828013a09afe07c03dc1ac0b6fe07c03dc1cc0b6e605b02b81500a7e605b02a014e086e605b02b814e086,0x116c1147112210fd10d810b3108e10691044101f0ffa0fd50f960f570f180ed90e9a0e440de00d7c0d250cc10c500c070be40b8d0b1a0ad10a7a0a2309cc0975091e08c70870081907c2076b071406bd0666061c05d3058a054104f804af0465041c03d3038a034002f702ae0265021c01e001a40168012c00f000b40078003c0000) else (0x5f810007f038819c0bc03e01beb107801c35881a80cc064e201b80d802f01680a6aa00a403200a004f57358eb1011eb1009f1026c12e03380e006002f015005bab1c0c2f808003e81c40cc05c01df5638181f40e206d0337883ac1760ad0520246fd17442500ac05400dc0600260046362e882b8150037013e3405702b007602bae01800be05d02a0130039ac41c0060bf02000fe06702b813c07dabc1c007f02f815009fdc0bb05802bc15a09f0477d03781b80db06502ec13fac0cba1c50260123570714098048c680ec05d80b8058028b802000fa0710370134060011fe07e03c01c20cf066830013e09daa8013e106782ec15e09f04edf810007f03e81b80b604f01f73e376ec02800f005a0290088038018008bb056828013a094045dd82b414009f04e8217ab1c0c0fa06d0330137841bc0be04f827413408eaa804f008803c009da8d5e06a03301926c0b601f00e006e026009ea83341760a004f8277b51abc0472e02780f807603001780b404dc08d5e013e046af039f6a381df810007f039813c07dd80c505e02b41540859401a00920300148098023e20e8067833415e0add6205a02b01535881fc0c205f02a70235781fc0be054027f083781b80cf0648280133fc0fc07803841bc0cf066830014009dff07883841b009f048fe83841bc0d806802836016e09f04e826757071410bab838a065d620d702d0153a003800d406603201831b02d815c0360175d305600b2e982a00517ec15c02e,0x10ef108b106610340fea0fab0f930f7b0f630ef20e7f0e330dea0d770d2b0cec0c950c700c190bcd0b770b210ae20ab00a640a0009900978092f08cb08b3084407fb07b20766071006d10692063b05f205cd05690544051f050704bd0474041d03d403a20363031702c1024401fb01b201760151012c00fa00ae006f004a00250000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x4001fc0e106c03541a00ce066ff03e81e40bc04902080ec06f3605b0104076037013005af807f03e81d00e206b01e5f80fe07d037017808203bb801f40e206e0340140061c509b01d808203b01b805af008003f81e40e805801bdf010007f03e81d00d803bbf02000fe07a03380dc05f7804001f40f205802b80df8814104001f40ca030016dc00f2071036013c082029be01f40f40710308137e41e20b00548290111e20cd05d82b4148091bb05802b414809d045da82aa838013806000e5d828013e09d0460216f007d03c81d80b00419601f40ca03001680abfc1e20ec074038419f2801b80bc05a0290044b006002d015007400b7803f81f40f204901be682ec13e09d04cfe839419a0c9054f3f07f03c00fc070ba409c0480070021920b704f827413374813009000c0042e9027013001c00c78832415a0a904cd5507f02a00fc028e006a82d80c0036e06023c004001fc0ec06e02f010407c03c01c00c30010006e02080f807803801800bc05400eb604001fc0ec06e02f00f8070037019005b0010007103701b00a004101f00f00700308003f81c40ce05e02800f806002f0075e025008003c81d80d00300148022f012805b82000f206501b80c0053fc0fa07a03c817009e03e01e00df901a80c8037017809c02400a0025f810007f03e81ac0bc04f01f5f810007f03b01b80d603e01ddf810007f03e819c076037017d0017608002080f8076038008df80fe07903881b80bc03e01bcb80dc04101f00bc0540110075f010007f03e81d009a03b9401e409203001480900117804001f40f205701b8067601900b805402801320940480213f81f80fb075037ee008003e81c40d004f01800b6e815c0ac055826fab1c5c1d40e603881bc09fb80bc050027413208cd6206102f815009f4103481940780380190053880f9048f5638187102fc08003f81c40c805e,0x155314ef148d143613df1388133112da1283122c11d5117e112710d01086103d0ff40fab0f5f0f160ecc0e820e390def0da50d5b0d1f0ce30ca40c650c290bea0bab0b6f0b300af40adc0a5209c8093e08b4083707c6075506e60677061305af054b04e70483041f03c80371031a02aa026e020a01ce0175012c00ed009600730000) else (if page < 16 then (0x25807d03580bc05a0298003e41e80c906282e014009904a5f010007d032817008a03c9401e4092030014809000f7c04001f40e807103580f0057ab838a0d5cd05d828013e09d042eb032e87141980c8ba40980480184082021e283541780ac05002741280900427883b81d60e806802b4153ac0cba1c5032eb032e87140e2051027eb032e87140a204f008eae0e2839758197438a005f907b03941c20c505c6a82d815c04101feb032e871410b8d8bf20b6057010407fe20ec074034019e0b0057e6832c18a0bc05802b41490107c03dc1ac0bf05b7883b81ca0d006282c3b81d20e705802bc15808e0457f03ec1de0da05d7030bf05f02f00e403f81f40f207203201780a804101f0088025ac0cba1c502ac001c20dc06c0324140091e283000a200fd6207902d0164033b80da068033819a0c4046022b2e02e815c0ac015fc835c1700a004f8264129ac429c0ce03701900bc054028013c09200e9f048823c0cb2e01f00ec06002f016809801d6e0a004f8264110085d601c50428197880fa05e02bc13408bd5c1c5002eb032e87141ab3a05d01bc0d603e01e00ec065760b005682a814808caa804f017803c0092c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03bc680b6057010407fd58e0617004001f40e206e02800c0053280328114070030014809b1a02d815c0a8013ca008a03801800a404c005d906b82f814009f0477403981700b605802b81520a4d5e0fe03881bc0c804f8003e41e80f006c032018a0b805475638183981c8066032756381871028208003e819806002db704001fc0d604101d80dc06002faa812e03700f805e02d01480380097105b02000f207602c00f806e0168003c81d80dc068033816008c026c003c81c40dc05002080f8078029be04b010007d03580ec06002d,0x14d21488141713c01369130512e012971258120c119b1145111310c7107b105610240fdb0f9f0f6d0f210ecb0e750e2b0de20d7f0d430c750c430bec0bbc0b7d0b1a0adb0a8509f809c90965091c08ea08a0087b084907e5079c075d0706066c062d05ad0556051704c00477041403c80357030b0298022801b5014400d400640000) else (0x17c04001f40e206502e00f38814104001e409203001480238a0f107703941800b0048c001fa0e506e031417900070836019e09f048f0307801c38810007f83f41bc0d7a003000fe07902080ec06e0308003f81e80f207402f016007c037f107282e01600a90446b10e203fc1fa0e1e0607203501980c9dac1fc0fc04081072c17409c04dff03f01f60ba04de5c09d02e80e603e01e00aa000fd07a03ac1b80bc9d02e807c03c01d808c0350007f83e81dc0de05bdc0100079038813c092030017f6b09d04d82000ee06f02d814009f04701f808203e01e00ec06e026eac7032aa04b80dc06401f00dc06002f0070012fc1760a004f827412808cd6065d0e28397880fa05f02f011e08bc005f81840aa041eac7032aa04b80c804f01f00bc05a02900250018006102080f807603801876a35781bc0c804f017ce817403e01e00ec06400d005f1017e09fd620f803081680b2054f107703b01d00e406a033c18a0b004263406f033c17c09f04b00b8039d58e0606f032013c05f7e01b80cd050027412804101ef141c20d504f8246e802400215541fc0e003f0182e80270039fc0fc07c8300023740b4e022de06782ec14009f04d8264109748b520228003e41e20e806c03401700b0d906a82f01700b20526af0e205f81fc0f806a82000f006e02f00fb841b80d8067827c123f00f007203201700b00548290111b00b8050027c132094043ec02e01520a004c82501230007c83d01e20d805c02a72e833019007f03e81e40bc04101d80dee008003881b80ca0500186b1039c001c40dc05002680f006002d01200332e04b81740ae05601b807c0300074e817403e01e00ec054013fd06f03701b60ca05d827ee008003c81c40dc05001800a6fc02b0150041018dd00f807803b01900c005e02600d0044017bb038a05a02b4001c20d5067831414004f,0x151114ba145613ff13b5136b134612fc1298122811df11a01161112210f310b7105e10140fbd0f730f0f0e340d9a0d440d120cc80c8c0bff0b9b0b4f0aeb0ac80a7c09ff0999094d08e708aa08850846082107e507c0075d073806d4068b05fe05b5054504ef0499044203c2036b035302d60263020c01b601520113008900570000))) else (if page < 19 then (if page < 18 then (0x3781ae0a004f827011c08a0425b024010007f03b01b80bc03e01c00c802c010d620c004001fc0dc06402f015008203c01b80c3401600ad050027c122088e406a033c18a0b00548280122084d621c403e01e00e1a00cf06282c01400910467d837c1ac0d4de06782f81760a004f8264109920910450227401920b0056828012208ed005682a414009f048f883341520a004f8246bc13e08f0426f02f814009f04b02241098a0a904882281133e09104782133c13e08f0426803341600a004c824411da00cd054828012208e04657e2aa804a2810c084c004001c40dc050026810407c038016e362e883b813208e04200d805c02c0147f839c1bc0d806b831812db00a004c8258111e00d006002b81500a00488238111e00e7053824010e041018fe83e81d80dc05802b4119bc0db05b828013e08e045f6b08003d81e20ee07583781a00b003f6b10bf035010007f03e81b80c805402780fafc08003f81e80dc05701f6b10bf035010007f03c81b80c805e02a00fbab1c0c2e008003e81c40c804f02480c3fc1f40f9077037817dfa0e104e82681337804001e40ca05802280e2f008003c819c0b0027f6077039c1b20c9062829af01740b005702b414808c0456482e016c0b005702b41520990434001fe0fa07c03781ac0be05b50018006102080f80780380184b80ce04f01f00c005e0290077c83c41d20d406603141090007c83d01e20c904cf703841a00cf065031815e09fbf45d105602a004babc1c006a03301900c1c00ce04c024009c041010e362e882b8150041018c001fa0f90758370179c00ce04e026009c041010ed82f014009d04a0232e9027013006102080865c03e01800bc04600ede05f028013e09a043f101f40af056826afc08003f81e80f204f01f00df7816e0a004f826811dac42c00dd06b027410005e02c0142fc07f03d01e40ec06e02080fb801980ac03e81c40da060,0x15a6154314ac141213bc134c130d12b71288122511f611a01157110e10df1089104d101e0fef0f990f430f1e0efc0e7f0dff0da90d6d0cfd0ca70c510bfb0b7b0aee0a970a0a098a0941090508ae0864080e07ab073b06d70673060f05b9056f050c04cd0481042b03df0395033f02f602aa0260021701da0176012d00ba00560000) else (0xff06d82ec14009f04b6a83141760a004f8277f41b60a004f82741290007f83f41e80db04ec001fa0f4078833413b7c03e81e40d805c020df00fa079036016c083abc1f8071036819805bec0e7067832415e0a9e106e036019e09f048e682ec1600ad052022ef816e0af05502a41239e0c905782a412c087bc01f40f206102b80df8812e038819c05e02de820f007001c00c1cfc1fc0f803f01e38806102a8104043fa0db04f8274133cfc1f00f003c01c2aa83c01c00700306af07001cc0c10107c83c40232e039019009e03e01b80c005e02a00900380140049701c80dc06401f00dc06002f016804801c004eac7030bf02000fe07d032017809e03e01df882f815e0aa053023b880ff07882bc1220849d02e807c03b01900b403400b9d02e80fe07d01f00ec06402abf05f010007f03e81e40e4071037013c08a03e01e00ec044012bc04a010007903380dc060029e203c415a0a9f105c02a414c0a40445d004e0240082021ff07e83841bc0d00668283401600a0048823810bb80cd05e028013e09d045fe83841b00cf064828013fdac2f80fc07c01fc0b803bd506282f014009d0465d004c0240082021ba009c04c0104043a00c5058028013e0910447e83e41380990208087e41380900208087781b60be050027c13208e0427c82700c2041010f1418008003b0104076037018005a000f90788324140099048ea83141700a90500264123c80cc06403141700a004c82201097481380900308104043b00c90548280132094ba409c04c0240082021d806a82dc14009904b7101a00c9058028013e091046022408397c28208002f015009e041bf01fc0fa07902f0104076037cbe14104001780a804f02681075887101fa0e104081072f8714083f20f607a03c41b00b8e283ac1b60bc05d82c815409a,0x1490144713fe13b5136b132112d7128d124111f811af1166111d10d4108a104010010fc20f850f490f0a0ecb0e990e690dc40d2c0c9f0c560c0c0ba80b440a780a1409e4099b095c090608bd0867081107b8076f073006f1069b0652061605b30577050604af045903e9039d0354030802bf024101e80184011e00d200ad00640000)) else (if page < 20 then (0xfd07083781a00c904f8267841bc0be04f827411c08bbc04d816c08003c81d00ae03e01c00dc0656a0aaa0900090043ab1c0caa80c004001b80c804101d80e006002f0070012b80e406e034019007c03701780b40520120070013ab1c0cd6065d0e285c010007903881b80a0030017e890be04001e20e106f03600fa07902d81040778d01740ac03700f807603201800bc03400ec680b605401fc0f207103701780a003e01875638184b80e206401f00ec06e030017803aaa04b825006501f00ec06e03001780a4023ac0cba1c503f81f40f205e02080ec06fc503e81b80d603c01d80dc06002f00771410007f03e81b80bc03c01d80dc035ac0cba1c503f81f40f206e02780ec06f80080024810407003701800bc05a029bc04d816c08003e81e40ce03e01b80cae012e03e81c40ce04f01f00c005e011e205f825c08003f81b80bc03001780a78185f81c808003f81f40c805702780fbab1c0c38808003f81f408202d014ed832818e0b1055027c1220890426001f40f207602c010407c0380187f03e81e40ec06e03400f80760388003f81f40f407902c013c07c037c004001a008203b01b80bc052008f2067027812407c03701800bc01d7e04001fc0e205b02780f80777e04001fc0e205702780f806f7e04001fc0f205b02780ec06fac438814103e81e40e2054020eb10e205f02f007d03c81c40c99e0cd06583141400990488213b81bc0be05802bc14009f04250410007902c01240600290044d816c07f03380e006e032017eb10a081f40f206102a8104071c407e836c17c0a004f8274117c20bb05b82bc14e09f04200de6c0b603f81e407c03b01b809b5885040fa07902e0160082038ec05f82f01700af05682a411155038812e04281b806002f0074001fe0f907703901bc0d405f7102fc12e04001fc0ce030017ef036c19a09f04e826411c084e203841600af050027c109c507f03c01c006f030013ee983c418007f03e81040537004001c40ce04f02480c2e007903881b80a0041014de010007f03c81600aa0379401e40ce03001780a4049c509d01f40d603b01b80bf781760b7050027c11c084de06782ec16e0a004f82138808003c8194082030014f3f07f03c019c06f03200bef007d03c81c40ce05701c5f010007f03e819408a03bbc01e40ec07103281078419e0bb04f82581239e0cd0500244116088,0x1ad81a821a2c19a1196218ae180a176316c9163c15af152214951415139713191299121c119e112010a210220faf0f3f0ecf0e600df00d800d110cad0c490be50b7f0b190ab60a5309ef098b092508c1085e07fa0794073106cb0667060305a0054904f20499044203eb0394033d02e60290023a01e3018a013300dc009200490000) else (0x35887101fc0fc07c03c25c06e02780dc06002f0150047681b20c904ceb03341760ad05002778812e03700c005e02d0137f83f41e80ec06e02f0177abc2e00f804001c40dc04f02680c00537481bc0cf05f02ec13e09804b0104043bc0cf05f02ec14009f04c02580380180086340a082d815c0a804201b809e03e01c00c3fc1a80cf05b828013e084b802000f2071037013c092030b801e40e206e027813406002df807083501a00c804f8274130097043dd20e283941c00980480104043d00b0054825c10ffe0ef06780c72e030015c0ac018e8033c19a0b00548280123cfc1f80f807802040839781740b604800cc0219781740b605700cc05de20ee073834019a0b005682a7e016c09802080e78a0f00700330120051027e582f01600ad052022f8a0e505e02e01600ad054f3f35783f81e008003801b00d6054027812807603701565d0e283c00a204f008f203301900c505e02e01640a404263605702400e2041018dfa05602400e2041018e3605702b0120041018f583341780b005682a41178dc38a0c0bf02000fe07d03b013c07c03bbf02000fe07603881ac07c03bbf81fc0dc06b027813407602dd6217807c02000e8071035019006fda8d5e0f00386b10e205040fa0790388192000fd07d039418a0bce506282f01700b204a65d0e283940abac438807e03e01c3b587101e207c03c5f825c0bb05b82000fe06e01f00ec06e030017803b5816c0a704c025f5885e01c20d906a026410007f0340153b81ce0de067833418a09104702341097004001c40ca04f02280c3fc1d80e406f03701b60d0067832815c0ac04f8238114087e805802a414c088ec05802b415408cc6c5d105702b0082031ed60fe07e02000f207603701a00bc03e01c76a3a09abf2e87141c006a03301838b1ac0cba1c50726a033c1760b7050027c109c40a0030010004101865d0e283c00e006a0335f010007d03c817c0b603c01def035814009f04e826011c08b,0x164a15fe159a156b152214cb147513f5137512eb125e120811a4114010c3105d10210ff20fb30f5d0f110ec50e790e160dda0d830d3a0ce30c2f0be30b730b270adb0a8f0a390a1409b0094c08e80875084307ea07a00757072506e606a7060205c6054604c9047203b40378033c02f00263023e01f201b3015d011300c700630000)))) else (if page < 24 then (if page < 22 then (0x1c20d605d828013a08cf906d035016e0a004c8253880ff07c8387880ff07c83c7841bc0d6067832418a09d04c8117880e104f8277e41b40d904cf1019a0af050027c13bc20d805d82dc13e099f107202f815e0a90470213841b00be05b827c133740b6059c001e20e806a033c18a0b00427141e20e106e03601a80d00506a033c17c0a004f826811dc80d606a032018a0bc050027c13a094e406f034019e0ca06302bc109a80cf05f028013e09d04270837c1a809fe203fc1fa0a004f827411dc20df06a033fc41c80cf06682ec15a0a9f1077839019fd5c0e5da8e82072ff07883bc1c9fe0df06a027ffc1de0e4067fe83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea07303938813a03681ac07c01abc02000fa079037819c070037f907503a4153c4019f6839ff803801800a804801c00c0031e201c406202ce203d817c0a904b021f8419a0b00578264123fa0fa07a03b01c20bce106482c015a0a004f82441159781800a804801c4062010d5e12807f03e00fc06a03200c005e0290124001f20f10770340152091e203fc19e0a004f8213f41f40f406e03341780adba01c40600104043e20e505c02c01520a6eac6b10e205f02f013a04001e40e807002c01500710007f83e81c20d705f02df5897483880be0480104042010ba61c407882b8082031d621c403d81c00cc064c6c5d10e203c405c02cf106682c01400910440217880f105782a6f008003c81d80b005501c71018008003f81c40bc041017f1007bc405682a4123a1c1f80f006601c00da02d,0x11b5116c111610e610b6104610160fe70f9d0f540efe0eb50e930e2f0dcb0d750cf80c950c3f0c100bb90b8a0b340b050aed0ac80a990a6a0a3b0a0c09dd09ae098c096a092008bc088d0877085f07fc07cc0782073906f0068d063405a70550050604b0047104280381032a02c40278022c01e0018a015a0103009f008900590000) else (if page < 23 then (0x5b82a414009f04c82178817e04001fc0f207103580fb5887102f817803e81e40c2054eac7032aa04b815c084032013c07c03b01800bc00982041010eb83141700a004c8217ab1c0cd6065d0e285c010007903881b809e030017e5d0e284e81c0079037018007c03c01d80e006e030017806801dd58e0655404001fc0dc067032017807c03701800bc01c004eac7032aa02b810808003f81b80d606402f013c07c03b01800bc009abcaa80e004001fc0dc06b03201800a804f01f00dc06002f0027563819ac0cba1c507002000fe07903881b809e03e01b80c3841bc0d0067831417c0b0050027c130091e406a034019e0c50580280132091cc05802b014009c04c824411c08a04276b07f03e016c080037017807c03801b80c802d8d8bf20d4057828013e08e04380dbb584001c20de06a032418a0b6050027c13a08e04382000fe06e01f00ec070037b5055507002601200600208086d4155413009002080840256a012004f017804801e004cba1c50428196d80dc06702b80f807003701900c005e00ed906b828013e09a04c823bd01c80d4066032018a0bc05c02cb5885e018a08003f81e40d405502280e38814004001040618d8ba21c40580244082031e2833019009c02a8073e41b00c5050026410b0007f83901c20de067832018a0a004e8212000ff07e83e41dc0eb06b835019fac4ba455504800438a13a01f00f0076032015006bf41e20e106f035c1920a0fd07083781ae0d004c82475885c010007903881b80c805001800b75883f80e206f0327101f40ee06d02f81780af0550298138084e283f81f20e406f035c1a00cd060028013e09c0488213b81a80d006782f814009f0426783141760b0057828013e09904201179019e0be05802bc15a0848003fc1ec0e106b035017c0bbe203fc1fa0f1d406782f81760a004f8213880c004f82641230007e83841a80cf0648314141b40d4067829813e09d04c8238110084da06a033c13e09d04c823810c084d406782f814009f04c8213f41f20f106a034019e0c50580213880f105782b6000f107703501a00c505802a41090007e83e81e80f107302ef880f90788300023ac0b8050027c13609904b0218109800be05b828013e099e2038413e09dd406782f816e0a004f8213880fd07c83c7841ba0d6066f083741ac09de202bc15a091,0x1a7b1a3219ce196818c1189f185617af16e116201545147713b6132c12bc123f11a5113210300fca0f710f180ee60e5c0e060d960d160cd90c800c360bed0b620af10ab20a4e09f809a2092208e3085807a6074306c60670060c05dc0586054904e5046803f803a2033203020291023a01fd018d0144011400be008e005f00300000) else (0x5f010007d03c81ac0b804101e6b10a082000fa07902f81600a8041eac6b10a083f01e00e404001f40f20710280114082030bf02000fe06b02f013c07c03bed473f07801c2000fd06d82f01760a004ec001fa0dc068833418a0a004ef6a35785e025812805b82000f207101d80dc06002d014de01000790398160071970bf012e05d02b815806e01f00bc02200e8003901c20d4067832418a0a004e82135019e0be050027c134084cc06282b012008d0455a807002400c004f017803c0093a05d01fc0d603e01d80bc035c0c2fc08003f81c80dc06402f00f8076037d6065d0e2833c17c0a004f8277c41a00af050027c12208ced61c40bc03e01e208003f01bc0ce038d5e17809403f01f008003e01a80c803701800a71b174438809102080c6e882b815806b01d80af4487102f80ff07883841a00b004001f40f407902080f38808003f81e40ba05b0156362e8871016002e01476a357871025c12803880bc052008dd8073e0617004001fc0f207203881a80c80500185f010007d03c81840b603baa8023ed455504800431b17443881400788380083c407002400e20600188043a083f81c007e03071015e0a9048eb00e28330190005cba1c506603200cbac40fe05f02a013f5885f810007f03c81b80a804f01f00df5899742e00cc06402000f2071037013c08a030e283c01c00cc06401c00c10007883b81ca0d0062e282f01740b005702b410bcfc1fc0fc07c0204083dac1f80f804081077687141f80f80700330190081020eed07f03c01c0081020eed07f03e01c0081020f6b07f03e0102041e7e0fe07c03c01020418003fc1e20ec068031416197438a17e072838010007f03c81b807dec0e8072033c17e0af05682ac109960ba05602af5885040fa0790308104076037c6c0ae05602a0082031bf40ac0540240082031e407083501a20cf0628212fd02a012007102080c6fd17441580a802080c758871010007f032010405e02dff07d03d81e20de05f6b103c81c40d4069bf45d10e203c4058028,0x1703169f162c1578151414e2148b142713731329129c121e11c8117f111910b510280fc20f6c0eec0e520e060dba0d060caf0c630bf00bd80b4b0af40adc0aaa0a5109fa09bb098b094c090d08ce084e07b4075d071306bd0671063205bf0573052704e8049c044503c50355032602c00274022801d20186013a00d4008b004c0000))) else (if page < 26 then (if page < 25 then (0x3fc1e20ee07083501a00c505802a4109d58e066af0bf038010007f03e81900a804f02080efab1cb42f80f107682b410007d03c80eefc85001800ba05b0200082030e283301900ba04e010407b4007003301900b9057828013e09904001c408203ed5e14107803801980b904f82640e2041dd06b031413741078033017209f04c81c408203e0187f82e415e0a004f8274133abc2e00fe07c03c00e20640278124082029ff07803781a80b9057828013e0990487803301720ae04cf803301720ae05002672e97401fa0e006a033014009f04c8240082021e046af2aa038018008002a013c09a04502080f8060011d6065d07e83501980a004f8274133974c6c1c509703c01c80ae05402400e004f01f00dc06002f8003841a80cf0648280133c506001e40e204101c00dc06002f014809b0010006c02080f807003001780b404800ce2050410007f03b01ac035dac3880f407081f80f95d03901a80cc06402d01580a9c0c2000fd07d03c417607903a81c80d5d58e0617808003f41e20ee06802c010007903b01a8071ac42e0080038819009e04d01800b77417409c04d822afd17442500ac05400e00600260046b10be05e01f80e004001fc0f205402080f31c16c09804be362e8871426c0ae054010407603700b7c03c01de0e907202a3981900c704bf5033019609bd4067831c13e09d04d82125006502280e00600290044d816c03e01c00dc06402900c801ef008003c81a00aa04501c6ae0e28330191e20ee07503a01c80d006602c0159c506a82172e83301900c502a8117fc1ac0d406782f81760b604f823810d0007f83b81c80de06a02f816fabcba057e2aa81a80cc064d6207f037819009f9e0c004001c40dc06c027810407c03c01c00bc055fa0e106f034019e0c5050026012208e04602181090807f03e81ec0f207701b6b032e87140e406a03301680adac40fa06102e815808b7c03f81f40f205902af102f00fd072037019a08003c81c40cfc40a0819c07c030014809002dbc0d406782b814009f047021008203fe283801980c803001578a0e006603200ca060cbc6350e283f817408502080fe5806c01d80c005e02d0066af07f03f00f806f03200befd02b013804101ec001fe0ee06f035017c0bb05beb10e203fc0f8060,0x19ca194d18a6182617c0176916c4164416151597154114b4143713fb13b21318126411f1113010d9104e0fc40f6d0f210ebd0e3d0d890d160cda0c670bda0bab0b2b0ae20ab30a840a2e09d70966090f08dd086d084a07fe0781071d06c4068505e1053d04e70481043503eb036d0309028c024201f80192013b00e200a3003f0000) else (0xe106783141800ae050027c13a09b04c821008bac0cba1c5070833c14009f04e8264109c20cf06282ec14009f04e8264109ac038a0de06e03581a80cf06402e814009f04e82641200840176b00e283e01c20d7067828013e09d04c821005dab838a0e1067828013e09d0420063d81ce0e106b833c13e0999b02d80ec07202d01580a803e01c00dc06401e00c74038b830016c08003f817809e04101f00ec06e030de056828013e09d04d026411c084aa813a05d027c13a09b04200f807803b01900bc009c50a004e826c0e406f030017e0ba050027c11c04101d80dc06002f01680aba0155025c0e003701900c003e01800bc05a00e0024a00ca03801b80c005e029004480110060024010005002400c004c6c0b60540104073f20f106602400c2051ba41c40480184082021d621c4078830013e09003f81f40c20410108043880cc06002400c204c0108043c41920b805802a4148091eac70309401e40e206f01b80c005e029cb81c40600087b585e01fc0f804001d00b0037e106d0364193fa0f1070834019a0bb0587142020f907b838419e0bf04fc041f40ee07083781b60cf065031813408ee283e41c20c004f82778a0e106f02f81780b704f827411dc507c83841bc0d006002d814009f04e026012e0910427703a81cc0e106f03641a80d006783301900a004e024411c08d0427703981bc0d9068033c19008e046822e000ff07083601a00c50505d20e20270120041010fe03c01da0cc0564001fa0fa07a039815bc507f83b81bc0d0065031817e09f04265d0e2833019006a0336b032e87142000fd07a03b81bc0cf064031813e09ddda1c407002441020418103f8106000f9073835c1930007c83d01e20e8072033018a0990424b80fe04f01f00c005e029003eb00e284001fa0f90788264120041010dd208003f41e20e1067831412004f0208086000fd07883341960c50500277ab1cb42580fd07883b407803001780b40490007c83d01ce0e0067831c18bc404081fc0830007e83c41c20cd05d8280123e20ea07202dc1600a905271012008103f8106e907101c209002080871b17443880f10480104063748aaa0e004801800210007e83841bc0d004f8277579740aaa0e003065c2bf04e825c0ba05702b00dc04f01f00f0052004ed45d02aa83800c1e20ee07383401980b005602a7e41dc0b005782b415208e043f0332e87142820f804001f40e206401e00ec070037,0x1b881af11a711a0119331899182617d0172b16841614156d147a13d3136f130012c11278122c1192112e10d8105810260fc00f910f3b0ed70e4c0e020d910cdf0c070b8a0b330ae70aab0a6109e3099708f008a40882084507c7076306e3065605f20565050104d1046d041703da038e033502e90292025301ac016d010a00a70000)) else (if page < 27 then (0x18d8ba212c05702b015003b0066c028013e0990488228109abc2e00f007002000dc06a033018008a030c6c5d10e284d81740b605702a0082016cbc6362e884e81740b605702b007c03c00d75638198d02820b605702a010806402780f8070030cb812e05d02d815c0ac054013c07c030e284b81c00d506602e815c084030013c07c030cf06282e014009f04d026412c08ea9050027c132094043f560e283c01980c803f81bc09fc5078033019007f038017c09f8008003b819c08203e01e00c0052024d5e6340bf035013e08003f81b80c805e02a013c08203e01d808402397038a140070830013e08404000f8060021008d041980c804001fc0fa07903881b80c805002780f0060011e205001e20ee07503a01c80d006703301600910330138083c0c2f80fc04001e40d806603200f007774438812c067033015c0ac054013a020fe07d03e01e80f107003701800bbcbc1c406002b0058021ed61c409b03f81f003e013005b5887101e008103f7101fe0fd07082b7e01e20ec070837c1900be05c02dc1640b0054028013e09804b024411c084ec05d82c015a09104376b0e203f81f007d0360160071dac3880fe07c01f40d8049014e5e0e203c418002e0160084021cfc3880f8078030010004902080f806002f01480237c1b60bb055023811808b9904882281139741fc0f807803381980c806002ec15c04801f00f0076037014c001e20d005802b40fe07d03c81d807c03c01d80e38a0ad0488087841b00d406783301920a004f8270130091047022c10d97818009c04c0184043abcc6855407002d815c08003f81900c005402780c0009aa0c505c0280132096e283801aa0cc06402a01380410140086000e106f034019a0a004cf141e00e1067830017e0ae050027c13809904b024411c08be283841900a804e02601220890420104043c5070833c1900a004f8270130096048822810997438a0fe07e03c01c006002780f8061c5067833414009904882301153a05d01b40d603e01e00ec065ce0d8068033c1920a90446af2aa87141c00cc06401839418a0b0054826412397438a0cc0640017a018a0b805802a410bfe0ee07202f81600af05682a411dd58e06170066032015808003e81c40dc064028013c061bc0b7050027c13a08e045cb80dc03e01b80c005e02a014e360e20184082031010eed0e203c01c0081020f4107c03800f0060ba21c407882c005c02c01455404c824411200600270835c14009f04c8223b517e41800ba05b02000dc04101f00dc06002f00776a35787141c20c0050027c13a099042010405e011,0x1d4d1ce71c911c041b841af71a5019d0193818c8187f181917b51738165d15c31504144513c5135212d41288122211e311a610b4106b10050f9f0f390e920e3c0e0d0d3f0c9a0c6a0bb90b6d0ab90a7009f2099b08dc085107b9073906d50671061b05c20579053a04f1048103cd0377031302c7027b023c01e30197014e00a70000) else (0xcb86342fc17401e20c005d02c41580a804882000fe07a027810407c03c01d80e006002d00edf8078834013e091047010407397438a0e006a027c122060020808758197438a0ff07e83b81bc0d7068033c14009f04e026411c084cba1c507703801a809f04e026411c08404001fc0c004101e00e0060021e2838013e0980488104043e20e406a033c18a0a90500244109c5078038013e0910208087ab1c0ccbc6362fc955025c0d406782dc14009f042019009e03000265d0e285c01e00e006402000d406002780c3b81c80de068033c19a0c505d02a814009c04d824411c088d104f8244082021e203e01e00ce066032015e0ac054023810005002080c0043a242f017009403e01e00ce06602dc10003701800a72f174438817809604a01f00f007003001580a804e026010003801800875887102fc17807f03e01c00c80570270130041010dd10e203c0122041018eb10e205041c009c04c020009e041010f101e20e005802b81380980488104062021d621c40a083fc1e00e10400150083c407f03c01c00ae05402701300910280104043c406a033c14009f048f3f0bc05c02580f807802000ec068027813407803801800bc05a02ad605d10e203301800ae05602a009e03e018008758174438812c066030015c0ac05400872f174438812e06002b81580a802780f8060021cbc5f90e204b81800ae056013c07c03001300867c13a09102080872f18d8ba212c05d02b81580a800665d0e285f81f80f806a033019008003f81b80c804f01f6af0be05e01fc0fc07c01f80c805c02c0104078038,0x120c10e3107d100a0f3c0e540dfd0d8d0d360c5b0bce0b100ad40a15096e088607df0793071306880615057d0533045803be033e02a4020a01ce015b00a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1759 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11042 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000000010000000000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000001040211000002000184000000000080025901200020000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11043 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11043 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11043 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11043 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11043 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11043 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11043 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11043 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11043 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11043 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11043 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11043 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11043 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11043 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11043 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11043 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11043 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11043 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11043 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11043 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11043 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11043 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11043 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11043 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11043 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11043 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11043 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 31, refAt (1728+i.val)<11043 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1759) : refAt i<11043 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11043, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1759) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11043, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1759
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8232800be180a002f8241800be003a002f8490800be002a002f8454800be1062002f8039800be00ee002f8079800be08be002f8256800be113e002f8372800be08c6002f8257800be0c8e002f831f800be08ce002f801780c860642034b84a0832ca0687061101a1c00540e75002180ac8244200070db30001c0aac00070daf0001c2ddc00070a3b0001c1194000704610001c369c000702b30001c0bf4000704850001c053c000705c30001c361c00070d3b0001c3014000709050001c120c000702fb0001c0a9c00070ac30001c2c6c000702c70001c0cf4000700030010c0074004309210010c0054004308310010c117c004304ad0010c284c004304630010c12bc0043000f0010c12ac0043089f0010c0d84004308a90010c01cc004300750010c01dc004300790010c01ec0043002d0010c12c4004308870010c263c004302ad0010c12a400430d850010c21740043002b0010c1abc004302a30010c0d0c004308290010c20340043002101a5c159c0697049f01a5c235c1a0d002d851d800b608ca002d8255800b606c2002d822f800b608c6002d8233800b608d6002d8237800b6095e002d8163800b6120a002d8241800b605f6002d828f800b60dca002d84ef800b60ea6002d8357800b60c8e002d835a800b60f3a002d83cc800b60952002d81a5800b6005a04c380178130e037e04c386718130e194e0aa48007c068c001f0d1d06d84000e0566000385bb8000e1b4e000386d78000e1b660003819e8000e05fa000382428000e029e000382e18000e1636000381638000e15860003869d8000e0906000386dc8000e08ce000382318000e0cf2000380078000e14ba000383368000e000604c381328130e037e04c385358130e051a04c383388130e0f7e04c383378130e175a04c386d88130e1ae604c3803b8130e009e04c3802b833a2067b0485019ec0bf4067b0267019ec0674067b087b05b24000e1b0e000386d98000e001e000384938000e1b4e000385bb8000e090a000380a78000e1b5e000386dc8000e08ce000382318000e1b760003822f8000e10620003869d8000e0cf2000381598000e05fa000382e18000e1636000381638000e15860003851d8000e08ca000386028000e0906000383368000e0006033d801180cf600de033d803a80cf600f6033d819d80cf6098e033d864580cf6094e033d85e280cf60a56033d841680cf6177a033d822e80cf6100e033d806f80cf60346033d853680cf60cee033d84c780cf60f7e033d83a8832220677007b019dc119c0677066d019dc118c06770679019dc117c06770ac3019dc0bf40677068d019dc1ebc067707e3019dc199406770db1019dc19dc0677033b019ec037c067b04cb019ec29b4067b082d019ec263c067b045d064440cee177a033b841980cee0986033b83d381e2200470cad0011c2e8400470bbd0011c20cc004704c70011c1a34004707af0011c1f8c004706650011c1e9c004704c306734000e1a760003833c8000e16ee000382428000e05fa000381598000e00ee0003801d8000e007a000380378000e195a000385d08000e177a000384198000e067a000382638000e0d1a000383d78000e0fc6000386d88000e0cee000381a68000e132a000383448000e005e000383278000e0bbe000383698000e0006002383fc813ca001f0da70007c2ddc001f04850007c053c001f0daf0007c36e4001f04670007c118c001f0dbb0007c34ec001f06790007c117c001f02b30007c0bf4001f05c30007c36cc001f0b1b0007c0b1c001f0d870007c28ec001f04650007c3014001f04830007c003c004706a90011c321c004704a70011c131c00470bcb0011c1a34004707af0011c1f8c00470acf0011c199400470b650011c36c4004704750011c0b040047019d0011c19dc00470ab50011c19b40047034d0011c1e9c004704c30011c1e24004700770011c00ec0047003d0011c013c004700570011c01bc004702f90011c32b4004708670011c18840047045b0011c2474004707ff0011c0cec004706890011c008c0c7d086782338219e0cda086782318219e0cf2086785bb8219e090a086785618219e0566086780df8219e14d6086783388219e0f7e08678674819ba001f0db90007c119c001f0da70007c0acc001f02fd0007c2ddc001f04850007c053c001f05c30007c36cc001f0b1b0007c0b1c001f0ac30007c36bc001f0d870007c28ec001f04650007c34ec001f0c050007c120c001f04770007c003c10cf02f90433c01b410cf0cad0433c219c12530ba70494c0994125301c50494c06fc12530a6b0494c2a8c125306710494c19bc12530d730494c1e6c1253004f0494c015c10ad000f86d38003e16ee000f82428003e029e000f86d78003e1b72000f82338003e08c6000f86dd8003e1b0e000f822f8003e1062000f869d8003e0cf2000f81598003e05fa000f82e18003e1b66000f858d8003e058e000f851d8003e08ca000f86028003e0906000f84948003e08f2000f80e28003e037e000f85358003e14ba000f83368003e0ce2000f83df8003e0cde000f80378003e06a2000f803a8003e00f6000f803b8003e167a000f83a88003e0eae000f84068003e10c2000f84c98003e0d5e000f800781c9a12530da70494c2ddc125304850494c053c12530daf0494c36e4125304670494c118c12530dbb0494c361c1253045f0494c20c4125302b30494c0bf4125305c30494c36cc12530b1b0494c0b1c12530ac30494c28ec125304650494c34ec12530c050494c120c125308070494c0b04125301a30494c06741253006f0494c19b4125300df0494c29b41253098f0494c19c4125300fb06de4201e08c60807822f8201e0dbe080785618201e05fa080780a78201e0b860807846d8201e1252080782e48201e16c6080785b28201e1772080780978201e1862080786068201e181e0807830e8201e0fa208078403834d619160d358443834d604ce0d3486dec19c41b7b046706dec118c1b7b067906dec117c1b7b02c106dec068c1b79) (ReplayFast.packedGroup 3 0x210017c0c84005f002f01a1c067406870bdd01a1c0edc0687057501a1c180c0687042b01a1c1074185d032181f28246a005f07dd0017c0d0c005f0b770017c1214005f02fb0017c0bf4005f01cf0017c2b4c005f07f50017c131c005f04090017c0734005f01cb0017c28ec005f04650017c3014005f04830017c2e44005f0d310017c0d84005f002f0190c1b7c064309550190c303406430d1f0190c129c064307ad0190c2ee406430ad10190c1b2c0643049b0190c119c064304630190c19b406430d750190c19e4064307a70190c20ec0643006f0190c0d340643084b0190c27d4064302f90190c00f4064302e30190c15cc06430ca90190c327c1749002f81b0800be16ee002f851d800be1722))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f865c800be03e2002f81f3800be1996002f83ef800be16ca002f8562800be07ea002f856f800be0322002f82ca800be03aa0abe8001c369c000702b30001c0bf400070b770001c12140007014f0001c170c00070d3b0001c0bec00070d870001c36bc00070db30001c000c005f01cd0017c0ffc005f01cf0017c35f4005f0ad30017c0e6c005f) (ReplayFast.packedGroup 1 0x2f817e800be090a002f80a7800be0b86002f841b800be1636002f80e2800be067a002f856b800be1afa002f8410800be0ac2002f8349800be0af2002f8209800be0b4a))))
def a0 : List (Nat × Nat) := [(1,0x38a0e004f8244082021), (7,0xf106a033c18a0a90500264122084), (16,0x1b00d505b828013e099), (17,0x1c509703f81f00e0040818009e04101f00c005e02d), (22,0x174438a13609704a01f00c005f82b815009f040010406e0300168090030010), (23,0x1c507083601a00cc06002bc1580a004f8270132091), (400,0x1aa0c50548280132091), (413,0xd5c65c0e2850425c0fe07883801a80cf05702b014009f04882100c004f01f00f0070030), (414,0x1c507883501a00c00578280132091), (1075,0x65c0e2850027413607f83901a80bf05702b013e08e0420104060021)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b0097c361c025f01910097c130c025f04cb0097c04bc02630d410278404be1b4e012f8159804be05fa012f85bb804be090a012f80a7804be0b86012f8001804be106e012f8261804be1636012f80c8804be15ae012f86c3804be025e01318696804c60aa2013184c1804c602e6013182d8804c6158201318149804c604320cbc8097c0acc025f0b770097c361c025f0da70097c34ec025f00030097c0644025f04c30097c132c025f02fd0097c1214025f014f0097c170c025f08370097c2c6c025f0ad70097c056c025f017b0097c2b04025f01f10097c04bc026306990098c16b4026305630098c161c026303f50098c0594026302830098c10640263041b0098c15a4026305670098c32fc0263026b02d0404be16ee012f8242804be0006012f841b804be0986012f80ad804be1582012f80f8804be1b4e012f8159804be05fa012f80a7804be0b86012f858d804be02f6012f81cd804be1b0e012f869d804be0322012f8265804be15ae012f8608804be1476012f8232804be180a012f8241804be05b2012f8113804be0826012f8098804be076e012f80978088e10ee0223862d8088e05aa022381118091e02ca024780b38091e1862024781fa8091e0ad2024782638091e08320247816f8091e083e024782108091e0846024781608091e0d8a024783008091e197e024782ce8091e05d2024786708091e1196024783aa8091e1752024780378091e01e6024780838091e0226024785368091e1b02024786c18119a025f04130097c089c025f02b30097c0bf4025f05c30097c34ec025f0b770097c1214025f02470097c09bc025f03e50097c04bc0b17000f02c5c206c0b17056902c5c32e40b1703d902c5c0f6c0b1703cd02c5c0b040b17028702c5c0fd40b170d2102c5c2afc0b17090102c5c16540b170ac902d840a1e08320287820f80a1e0c0204da8137c0be404df0b770137c121404df0ad70137c0acc04df02fd0137c170c04df0d3b0137c28ec04df04830137c338404df0b910137c01bc04df01130137c075404df05c90137c2d9404df04190137c106c04df02df0137c15cc04df020b0137c0ba404df02870137c29b404df05a10137c119c04df02990137c1fc404df0d830137c13f404df0479035440756090a01d5817e807560b2601d581358075604de01d58105807560b2a01d582b98075607ea01d580ea82afa0ae7041902b9c112418790131856b804c60b8601318479804c60ace0131809b804c60262057380b2815ce0b26057381fa815ce0ac205738135815ce08320573861e83322099702fd0265c12140997014f0265c170c099708370265c2c6c09970ad70265c26f4099708db0265c34bc099704cb02b9c04ec0ae708d902b9c164c0ae7029302b9c09bc0ae705b102b9c162c0ae7098302b9c056c160904cb82428132e106e04cb856b8132e1a5e04cb817e8132e029e04cb82e18132e137a04cb82258132e163604cb86be8132e11aa04cb86928132e11fe04cb81238132e02ae04cb80fe8132e158204cb84c18132e143205b08261c2ddc098704850261c0acc09870da70261c0bf40987014f0261c170c098700030261c20dc09870ad70261c064409870c110261c361c09870a3b0261c119409870d3b0261c3014098709050261c120c0987092b0261c284c098701950261c111c098703b90261c23fc09870d290261c2c1409870cc30261c15f40ac503b9822380ee6056603b9817e80ee60b8603b985bb80ee6090a03b9809d80ee6130203b9846c834aa032b045f00cac12c4032b04af00cac118c032b046500cac12b4032b083700cac2b5c032b014f00cac0bf4032b019900cac1b94032b03ab00cac0e6c032b019501dcc15440773098301dcc0ab4077304a901dcc35dc07730057035740eae05fa03ab80a780eae0b8603ab846a80eae09e203ab847680eae07560d2880ccc053c033305c300ccc0664077308e102784066615ae019980a7806660736019980ca806660aa20199830e80666076a0199809b8159a032b0ad700cac17d4032b03fb00cac1044032b082100cac1a4c0af1019185bb80646090a0191800180646106e0191856b806461b4e019181598064605fa019180a7806460b860191869d80646120a0191851d806460906019186c380646005e019184958064608be0191823180646096201918233806460322019581af8065603320195852d806560aca019585b38065611ee0195829e80656058e019580de80656038a0195820c8065608360195820f806560842019584288065614520195830e806560952019583eb8065609fa0195837a806560dfa019582a88065606a20195819f806560d5201958385806560552019586618065608f2019585cf80656176a0b6080c8c0acc03230b7700c8c361c03230da700c8c34ec0323000300c8c00bc0323083700c8c0bf40323048500c8c053c032305c300c8c0644032b019501dcc34ac0773012501dcc078c07730d3904764065615ae019580a7806560ad2019582b38065609e2019581da80656077201958571806560aa2019580ca8130e188608a080c8c0acc03230b7700c8c361c03230da700c8c34ec0323000300c8c00bc0323048500c8c20dc03230ad700c8c0bf40323014f00c8c170c0323044700c8c112c03230d2b00c8c2b140323056900c8c159c03230b2f00c8c0644098701f70261c06f40987034b0450400be090a002f841b800be15ae002f817e800be029e002f82e1800be1636002f819e800be037a002f80e2800be005e04c382238130e089604c384de8130e155a04c386978130e158a04c3856f8130e032204c381a58130e13a604c385608130e166204c3859c816920697014f01a5c170c0697056701a5c36a406970a1d01a5c30f40aa1002f817e800be090a002f80a7800be0b86002f841b800be1636002f856b800be005e034b810c80d2e0442034b856080d2e07ea034b820c80d2e0836034b81a180d2e0ad2034b82b380d2e032a0cc081a1c053c06870d4101a1c05a40687016501a1c05cc1add) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19182b380646183e0191809b806460af2019182e3834aa026304850098c20dc02630ad70098c0bf40263014f0098c170c0263098f0098c221c026308650098c2c24026301630098c070402630a6b0098c0f8c0263013100c8c0e6c032308c500c8c187403230d2d00c8c2c3c03230b3900c8c08640323086300c8c20840323056100c8c15e4032301fb00c8c09ac0323044b00c8c082c0323059500c8c075c157d0131817e804c60b8601318242804c61a82013182fd804c61892013182b3804c609e2013182df804c6082e013180fe804c60896013181ec804c607ba01318555804c61b520131856981142025f00030097c369c025f02b30097c0bf4025f0b770097c1214025f014f0097c170c025f) (ReplayFast.packedGroup 2 0x6460566019185bb806461b0e019186d380646000601918097806461a760191817e80646090a019180a7806460b860191841b806461612019180e08064615ae019184c780646110e01918386806460262019181cd80646118a019181dc806460c3a019181da806461582))))
def a1 : List (Nat × Nat) := [(23,0x7141c20d006002bc1580a004f8270132091), (151,0x38a0b604f8244082021), (152,0x7141c20d006002dc1540a004f8270132091), (200,0x38a09f048822c082021), (202,0x32f18d8ba21c5070834019e0cc05b02b81580a004f827013009102780f8078030), (204,0xe106a034019e0cc06282d81520a004f8270130091), (234,0x1c508083e81bc0d406803301940c005882b81580aa054025c11c084), (323,0x78039418a0c005c02d815c0ac054829010c030), (417,0xdb06c833c18a0a004f8264122089), (421,0x7703901bc0d006783341900c706282e81540a004f8270122088), (469,0x7141c20d0067833014009f04e026012208a), (613,0x1c5070834019a0c005b02b81580a004f8270132091), (697,0xe2839418e097)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46b00fdc11bc03f704c700fdc1b1403f70a9d00fdc117c03f7050100fdc1c0c03f7093700fdc0f0c03f7022d00fdc0b0403f7022300fdc0f5c03f703e100fdc07ec0477021d011dc0ff404770245011dc15fc04770ba9011dc067404770a07011dc2c040477013f011dc068404770191011dc159c04770a7f011dc11a40477029f011dc11c404770465011dc12bc0477048b011dc3514095501fb8159807ee126e01fb8160807ee078601fb82e1807ee05a201fb81fb807ee16ee01fb8669807ee08d601fb8237807ee098e01fb8362807ee153a01fb822f807ee0a0201fb8381807ee150a01fb8240807ee08fe01fb823d807ee0b6e01fb8117807ee175201fb8503807ee032201fb8234807ee08ca01fb8255807ee025a01fb80ce807ee160201fb809f807ee034201fb8257807ee0ace01fb869f807ee053e0d4480cec2ddc033b0a9d00cec334c033b046b00cec11bc033b04c700cec1b14033b070300cec2ea4033b02c100cec281c033b019100cec11a4033b046500cec12ac033b00f300cec0384033b007300cec11f4033b047b00cec07ec033b019d011dc369404770a7f011dc368c047704a1011dc124c047700930245404b6072e012d8096808ee0ad6023b82c6808ee0852043c80d7c0494035f02b300d7c369c035f000300d7c11ec035f047d00d7c11fc035f048100d7c1464035f018100d7c071c035f02d100d7c0fdc035f084300d7c0574035f01a700d7c0694035f08d500d7c170c035f093700d7c0f0c035f022d00d7c088c035f03ed00d7c0fa4035f01af011dc06c404770887011dc0b6c04770241011dc08ec047b012d011ec0874047b056b011ec1634047b0429021e408ee16ee023b8669808ee08d6023b8237808ee098e023b8362808ee0e06023b85d4808ee0582023b8503808ee0322023b8234808ee08ca023b8079808ee01c2023b8039808ee153a023b823e808ee08f6023b811d808f612d2023d80ce808f60956023d86d2808f614fe023d86d1808f60942023d8249808f60126048a811dc2ddc04770cd3011dc11ac0477046f011dc131c047706c5011dc1c0c04770ba9011dc0b0404770a07011dc064404770d57011dc11a4047700f3011dc038404770077011dc01d404770a9d011dc117c0477047b011dc0d7c04770501011dc2a140477047f011dc11f4047701fb011dc12bc047701a3011dc136c0477002b011dc29fc047702e3011dc128404770493011dc36240477004906c84088e0582022381688088e16ee022380018088e19a6022382358088e08de022382638088e0d8a0223854e8088e0a02022383818088e0a32022386d38088e056602238111808ee104a023b81ef808ee05b6023b8120808ee0876023b8202808ee1752023b82b6808ee140e023b82d2808ee00ea023b803b808ee0322023b80ce808ee0342023b80d1808ee1b160d5a8116c0e8c045b039f02b34088e104a022381ef8088e080a056280e3c08fc038f098300e3c221c038f098f00e3c0694038f01b100e3c0f0c038f01c70111c0e8c0447039f02b34071e104a01c781ef8071e080a08208092c0acc024b00030092c0604024b05190092c1204024b047f0092c11f4024b047b0092c369c024b012500e3c170c038f014100e3c159c038f039d00e3c0e7c038f022d00e3c0554038f096d00e3c08fc038f098300e3c1004038f088700e3c0694038f01b101ef406061086018182408060608fa0181856d80606110e018182aa8060602ea018180b082b0202ab03f900aac08b40f81012585bb804960006012586698049608d60125823780496098e01258362804961086012583818049609020125823e804961b4e012586c3804960566012584c88049611aa0125816d80496047e0125811d8049615b60125811e804960482012580ae80496045a012580e3804960f82012580a18049602aa0125809180496024a0181817c8060617520181864c82e72024707030091c11f40247012300c0c060404470aaf0111c152c0447042f02594049605a2012585bb804960566012580fd80496024a0223810e8088e0f8e022382b48088e119602238138815aa02ab048100aac11fc02ab084300aac11f402ab015d00aac16e402ab01b500aac06cc02ab01b100aac264402ab024100aac08f402ab0adb00aac08ec02ab023f00aac1c0c02ab047b00aac25a402ab09a100aac26c402ab0b3300aac067402ab01550111c152c0447042d0111c12d40447044d0111c08740447041b0111c30fc0ad501c780018071e090201c7823f8071e108601c7823e8071e11aa01c780ae8071e0b7201c780da8071e036601c780d88071e056601c784c88071e15b601c781168071e05a201c781208071e047a01c7811d8071e047e01c7816d8071e16ee01c786698071e08d601c782378071e08f601c781af8071e153a01c782808071e0e0601c786d38071e1b0e01c781ff8071e081201c780e38088e0efe0223817c8088e044602478123809ae03f6026b84d0809ae1362026b8599809ae0582026b80ce809ae05d2026b8503809ae0b4a026b8039809ae0226026b80c8809ae0b02026b8411809ae08d2026b80fe809ae08ca026b82b3809ae0956026b844f809ae053e026b843e809ae0bba026b8245809ae0176026b837e811c2048f06170123c2a7c0b49022383818088e08fa022384708088e0302022385578088e0a9602238217812ca03f70b7700fdc2a7403f701fb0111c2e24044706810111c01040447003f0333407ee16ee01fb854e807ee08be01fb823d807ee06be01fb8669807ee0a0201fb8503807ee00ee01fb80c8807ee08d201fb86ab807ee1b1601fb8232807ee095e01fb833e807ee095601fb84ef8122a0323046d00c8c24340cf9012f8232804be0dca06e68001c369c00070d870001c2ddc000702b30001c0bf4000704850001c34ec0007014f0001c170c000700030097c20dc025f0ad70097c04bc0323088700c8c263c03230b0900c8c07040323016300c8c1c340323013100c8c064403f70d2900fdc111c0755) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x23d8174808f6006a0d10811dc11ac0477046f011dc131c047706c5011dc1c0c04770ba9011dc117c04770501011dc367404770a7f011dc281c04770471011dc06440477048b011dc11a404770465011dc12bc04770d4502554088e1602022382358088e08de022382638088e0d8a022383818088e17520223822f8088e0a02022381608088e0342022385038088e14fe022380c88088e08e2022382348088e0916022382328088e095e022386a2812aa03f7000300fdc120403f7047f00fdc210c03f701af00fdc16e403f701b500fdc06c403f702b300fdc155403f7024100fdc0b6c03f7012500fdc369c03f7047b00fdc11f403f7051900fdc060403f701c700fdc0b4403f70b7700fdc334c03f7) (ReplayFast.packedGroup 2 0x8f616ee023d8669808f608d6023d8237808f608f6023d81af808f6153a023d8280808f608fe023d8503808f600e6023d803b808f601e6023d80c8808f608d2023d86a3808f608ca023d8372808f60956023d8672808f60bb6023d84e5808f606ba023d8171808f619a2023d82ad808f60d6e))))
def a2 : List (Nat × Nat) := [(1,0x1c504f8244082021), (145,0x1c407f035817c0a904b024411c087), (146,0x70833413e0910470228082021), (150,0x6c03581a00ce0648310122085), (151,0x6362e884a015c0ac05400dc060008), (170,0x7083541a00ce066831011808a), (192,0x3880e106a028013e08e), (200,0x197c2820ce04001780a8041), (206,0x7101fc0fc06703301900b105602a012208e02f0150082021), (215,0x70827c12e0910470228082021), (227,0xe106a834019e0bb05b82c814009f0488238076037), (253,0x70827c12208e0450214082021), (273,0x32e97443880fe07e03381900c005882b415009102f0150082008), (278,0x1a00a5050024411c085), (285,0x32e97443880fe07e03c019c0c806002b815009102f0150082008), (286,0x1c408003f81f00f106803381600ae05402000cc05e02c01500820300160084020008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3980d2800e6034e00398154800e60732003984c8800e604820039816d800e61b4e0039823f800e60a32003980c0800e6038e00398168800e616ee00398669800e608d600398237800e6098e00398362800e6153a0039822f800e606be00398280800e60e0600398542800e6024a00398474800e617760039801c8024e173a009386ce8024e140e0093803a8024e00ee009380798024e0226009380c88024e08d2009386ab8024e095e009380158024e00fa009381518024e0bbe0093815a8024e06ba009381a78024e09b6009384c58024e05c6009384118024e14ee009380248175200fb0565003ec04dc0acd0039815c800e607ee00398563800e60902003981f6800e608760039817a800e605a20039823d800e606be003985bb800e6153a00398280800e6156e0039828c800e608fe00398159800e605d600398312800e6052e003980d1800e61536003982b6800e60afe003982de800e610be003982b2800e605aa0039810e800e6104a00398179800e605ce0039855f800e605460039815a800e605c200398642800e605d20039803e800e608da0039833f800e608e20039833d800e60cfa00398049800e6120e0039847a800e6144e00398484800e610e200398073800e6176600398437800e609820039808a800e60722003983dd800e60df60039801c802e6146a0d08803ec2ddc00fb0cd3003ec11ac00fb046f003ec131c00fb06c5003ec11ec00fb035f003ec2a7400fb0501003ec1c0c00fb0a85003ec11fc00fb0469003ec355c00fb0bd7003ec2f3c00fb05d9003ec00ac00fb0c57003ec326c00fb0b9f003ec241c00fb095f003ec283c00fb0471003ec128400fb0493003ec122c00fb018f003ec13fc00fb00b9003ec01f4033b0391031a4063e011606368092c0fdc024b0ac70092c1204024b03ed0092c10ec024b03990092c1464024b02b30092c0494031f029700c7c15b4031f05bd00c7c142c031f082500c7c09640bfd012581688049616ee012586698049608d60125823780496098e0125836280496153a0125822f804960a02012583818049608f60125815980496173a012586ce80496140e012580398049600ea0125803b8049600f201258079804960226012580c88049608d201258232804960956012580928063e1602018f84658063e095e018f83728063e053e018f86aa8063e179a0bf68092c11a4024b04650092c12ac024b0cd30092c11ac024b046f0092c1c0c024b047b0092c0acc024b0d570092c0494031f012f00c7c0a7c1195012582408049607da0125821d8049605ea01258263804960d8a0125823f8049608fa0125823d8049603120125827b804960f62012581748049605e601258411804960ba2012586298049617e20748807ec0acc01fb0da7007ec000c01fb047b007ec11f401fb047f007ec120401fb0519007ec060401fb01c7007ec0b4401fb03f9007ec0fdc01fb0843007ec361c01fb0b77007ec049401fb01af007ec155401fb05b9007ec0b6c01fb0241007ec06c401fb01b3007ec06d401fb01fb007ec235401fb04f1007ec048c01fb03ad007ec08f401fb00fd00c7c14f4031f019d00c7c1594031f043b00c7c2b1c031f058100c7c15b4031f026300c7c164c031f0b3300c7c10c4031f044d00c7c10640a7500fd811e803f61b4e00fd86c3803f6056600fd8092803f603f600fd8278803f611da00fd814f803f6000600fd8421803f6035e00fd82aa803f6048200fd80c0803f607ee00fd846a803f6024600fd8240803f608fe00fd82dc803f6036a00fd80d8803f605b600fd823d803f608fa00fd828c803f6038e00fd8168803f616ee00fd8669803f608d600fd8237803f6098e00fd8362803f6153a00fd822f803f60a0200fd8381803f6150a00fd8580803f601fa018f821d8063e158e018f82c08063e0ada018f812e8063e05f2018f86ce8063e140e018f80c88063e08d2018f82328063e095e018f82558063e1a8a0d3e807ec000c01fb0b01007ec0af401fb0da7007ec361c01fb02b3007ec049401fb01fb007ec13c401fb08ed007ec0a7c01fb0843007ec06bc01fb0555007ec090401fb0181007ec0fdc01fb08d5007ec048c01fb0481007ec11fc01fb05b9007ec06cc01fb01b1007ec0b6c01fb047b007ec11f401fb0519007ec071c01fb02d1007ec2ddc01fb0cd3007ec11ac01fb046f007ec131c01fb06c5007ec0d7c01fb0b23007ec2a7401fb0703007ec2a1401fb02a7007ec2ea401fb0223007ec08ec01fb0565007ec184c01fb018f007ec14fc01fb06e9007ec0b9c01fb0abf007ec0b8401fb0245007ec11a401fb0d47007ec119401fb0bd7007ec1b9401fb04ab007ec281c01fb0073007ec01dc01fb0107007ec044c01fb0ce5007ec176c01fb035d007ec091c01fb076f007ec179401fb0479007ec03f40d6d024782638091e0d8a0247855a8091e08b60247860382762048b046d0122c19fc048b04710122c13f4048b06a90122c121c048b04770122c1df408f1018f82aa8063e07a6018f80c78353a047b0da7011ec361c047b02b3011ec0494047b01fb011ec13c4047b08ed011ec0a7c047b0003011ec210c047b01af011ec1554047b0241011ec0604047b03f7011ec2354047b0123011ec1204047b047f011ec16e4047b01b5011ec06cc047b01b1011ec0b6c047b047b011ec11f4047b0519011ec071c047b02d1011ec2ddc047b0b23011ec334c047b0a9d011ec1c0c047b02d5011ec0ff4047b0245011ec1004047b057f011ec0674047b0b01011ec088c047b023d0123c08ec048f05650123c0f4c048f018f06a7406760566019d82788067611da019d829e80676033a0564811ec2ddc047b0cd3011ec11ac047b046f011ec131c047b06c5011ec1c0c047b0ba9011ec11ec047b035f011ec2a74047b0481011ec0a9c047b02bd011ec2c04047b0223011ec14fc047b02e7011ec08ec047b0613011ec1ba4047b0abf011ec0b84047b023d0123c2d24048f04690123c11b4048f04710123c13f4048f06a90123c352c08ed) (ReplayFast.packedGroup 3 0x93854e8024e0e06009384748024e00fa0093809d8024e012600b98160802e6169200b982b4802e608d200b980998091201270bbb0049c2ddc01270cd30049c11ac0127046f0049c131c012706c50049c1c0c01270ba90049c2a740127045f0049c11ec0127035f0049c2a140127047f0049c11f401270a070049c01d4012700770049c01e4012701070049c0644012704690049c355c012704af0049c00ac01270c090049c1bbc012705df0049c25c4012702b50049c0d740127034f0049c2a04012701a30049c2a6c01270c970049c0b94012706fb0049c1adc012704930049c11dc01270719023c400e600060039823e800e608f600398421800e6056600398240800e601fa003980b8800e60aa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9380b88024e0aa6009380d28024e034e009381548024e0732009384c88024e04820093816d8024e1b4e0093823f8024e0a32009380c08024e038e009381688024e16ee) (ReplayFast.packedGroup 0 0x93801c8024e00060093823e8024e08f6009384218024e0566009382408024e01fa))))
def a3 : List (Nat × Nat) := [(28,0x3f41c209f0488238082021), (62,0x1a00a9050024411c08c), (73,0x7082a413e091047010404200c), (126,0x38413e0910470228082021), (199,0x9681e80dc06c035813c09a02a), (290,0x65f07f03f01f00c802f0104076037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3823d8028e16ee00a3827e8028e0dea00a3836f8028e0d5200a384488028e090e00a383418028e0d0a00a380228028e069a00a385038028e131a00a380398028e00ea00a380798028e128200a382ef8028e006204d08020c2ddc008300030020c334c0083046b0020c11bc008304c70020c00e400830caf0020c11ec0083035f0020c2c8c00830a9d0020c1c0c00830da70020c361c008302b30020c1594008305670020c01f4008302c10020c0a7c00830a070020c01cc008300750020c03cc008301070020c044c008300410051c23b4014700a3005cc02e401fb0bdd007ec368401fb046d007ec19fc01fb0471007ec13f401fb06df007ec1aa401fb0891007ec121c01fb087d0341402e6058200b985bb802e6153a00b9823d802e60b2600b98097802e605d600b98234802e608da00b98238802e609fa00b9836f802e61b3e00b98354802e612ba00b9817b802e6090e00b985bd8289a01470b770051c334c0147046b0051c11bc014704c70051c32bc014702c10051c281c014700730051c1404014707030051c2a140147047b0051c2c04014701a10051c02e40147046d0051c19fc014704710051c13f4014706f50051c1b7c014706fd0051c1aa4014700190051c2244014700150051c028c01fb0487007ec1a0c01fb031b007ec33540bdd00b985bb802e619a600b98235802e608de00b98263802e60d8a00b9854e802e608be00b98280802e608d200b9869b802e608ca00b98257802e60dbe00b98255802e608e200b986a28122a008300030020c2ddc00830cd30020c11ac0083046f0020c131c008300390020c32bc008302b30020c369c008305650020c0b0400830a070020c159c0083029f0020c01f400830a9d0020c117c00830b230020c210c008307030020c1464008304810020c11fc0083047d0020c11ec00830d870020c0e64008301710020c2644008305530020c058400830041005cc2c04017303e9005cc061c017301a1005cc06e401730597005cc23c4017302d1005cc02e401fb0469007ec34dc01fb0465007ec12bc01fb04a7007ec12ac01fb09cb007ec14ac01fb0875007ec02ec1a1500b9816d802e616ee00b98001802e619a600b98235802e608de00b98263802e6195e00b98591802e61b0e00b98236802e6032200b98238802e6048600b980f6802e60dbe00b9837e802e61b2a00b98050819ea008300030020c2ddc00830cd30020c11ac0083046f0020c131c008300390020c32bc008302b30020c369c008305650020c0b0400830a070020c01cc008305670020c0a7c0083007d0020c2c8c00830a9d0020c12040083047b0020c361c00830041005cc06240173012f005cc11a40173046d005cc11c4017306df005cc006401730891005cc005401730683005cc1a1401730753018d4010600060041823d8010608fa00418421801060566004182408010602e2004182a9801060352004180d38010602c2004181cc8010613220041816d801061b4e0041803e801060736004185bb801061646004182b3801060a22004186698010608d60041823780106098e0041801c80106195e004182b2801060582004185038010601e60041803b8010600ea004180398010606be0041854e801060a0200418381801061b0e004182cb801061a86004185608010605a200418020802e6154200b9844a802e6032200b986c5802e612920da08020c2ddc008302c10020c281c008300750020c2a74008304ed0020c07b4008302070020c07cc008304f70020c164c00830d8d0020c189c008304fd0020c1b7c00830abf0020c1aa4008300190020c2244008300150020c0b7c008304790020c1a1400830b87018d400e616ee00398001800e619a600398235800e608de00398263800e60d8a00398591800e610860039854e800e60e060039828c800e609020039823f800e608fa0039823d800e61b4e00398159800e60302003981fc800e605a2003980e3800e601fa003981cc800e60736003980b8800e61322003982a9800e605b600398120800e6034e0039801c80106175200418020802e6054600b982b2802e60ace00b9803e802e6058200b9814f802e60a2200b98503802e6043a00b98039802e6032200b98234802e6012600b98097802e6031200b985ee802e609ee00b982cb802e60b4a00b98219802e60efe04b68049c0fa4012701870049c06e4012705970049c10d40e210041801c801060566004180018010609020041823e8010601fa004181cc801061322004181208010602e200418421801060a32004180208024e012600b981f4802e6030e00b980dc802e60b2e00b9821a81c4201270093005cc2ddc01730003005cc2a74017302b3005cc12040173047d005cc03f401730399005cc2644017302db005cc369c0173047b005cc11fc01730519005cc0604017301c7005cc0b4401730cd3005cc11ac0173046f005cc131c017306c5005cc090401730703005cc00e401730ba9005cc010401730565005cc0b0401730a07005cc064401730469005cc1194017304ab005cc01d401730073005cc159c0173029f005cc210c01730171005cc154c017301a7005cc0aa40173035f005cc140401730a85005cc355c01730d7f005cc227c01730c47005cc1e9401730189005cc2f74017304f7005cc304c01730049005cc25c401730749005cc0ba40e6d004180498010616ee004180018010619a6004182358010608de00418263801060d8a004181598010609020041823e8010601fa004181cc80106132200418120801060e060041801c8010617520041823d801061086004180b8801060aa6004180d38010605520041816d801061b4e0041823f801060a32004180c080106038e0041816880106153a0041828080106150a0041809c801060276004181db80106008200b98503802e600ea00b980c8802e608d200b986ab802e608ca00b986bf802e6095600b9844f802e6129600b983d2802e6182600b984b882a02008302c10020c2e24008309a10020c1a0400830041005cc00fc0ccd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x750061c01dc018700f30061c044c018705710061c177c0187034f0061c02e4018709a50061c258c018700290061c21d401870bdb053b402e6098e00b98253802e60d5200b984aa802e615a200b9823f802e608fa00b9823d802e6113a00b983c6802e60f1600b98061802e608ee00b9823c802e6164e08748051c2ddc01470cd30051c11ac0147046f0051c131c01470caf0051c2a74014707030051c2a140147047f0051c11f40147047b0051c028c01730471005cc11b401730469005cc34dc01730d57005cc119401730bd7005cc129c017304ab005cc227c01730a07005cc14ac01730073005cc01d4017300f3005cc342c0173072b005cc2504017305df005cc00c4113900a385428028e08fe) (ReplayFast.packedGroup 2 0x1870b770061c334c0187046b0061c11bc018704c70061c32bc01870a9d0061c117c0187047b0061c0d7c018707030061c2a140187047f0061c1b7c018704a70061c11c4018706a90061c11b4018704690061c355c01870bd70061c12bc01870a070061c00ac0187))))
def a4 : List (Nat × Nat) := [(28,0x1c209f0488238082021), (32,0x13e0910470230082021), (73,0x3f81f80df05f02ec1640ad04d023811808b), (81,0x3880e005602a0138098048810404200c), (92,0x6af0e205041c008003681980c806002080c005e02d), (97,0x1c407002b8158091030010404200c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cf005ac03ec016b0a39005ac1ca4016b067b005ac0e1c016b00b5009bc2734026f010f009bc046c026f02d9009bc179c026f0141009bc0554026f0525009bc19fc026f05c70334404ce08f601338381804ce08da01338238804ce09fa01338354804ce090e01338074804ce070201338170804ce0dea0133833e804ce05d60133816e804ce10860133828c804ce09020133823f804ce08fa0133823b804ce180201338513804ce052e01338099804de023601378626804de0b46013782e0804de086201378176804de0abe01378171817520267046d0099c11c402670c230099c0a5c026700e90099c0b84026708130099c13f4026708890099c2f84026702f30099c0b6c02670b130099c197c026706930099c0f5c026702270099c2b1c026702810099c0b540267040f0099c333c026701610099c157c0267067f0099c06b4026702e30099c0224026702b703c2404960e06012582388049609fa0125835480496090e012584098049605d60125823d8049606be012582808049608fe012580798049602260125808a8049615220125807480496024a0133823b804ce144e01338611804ce1766013385f0804ce15120133816d804ce05aa06928092c1d64024b0a390092c0b54024b0695023c404560226011580838045608e20115827e804560d5201158175804560a02011585428045608f6011584448045608f2011585e98289a008300390020c1ee40083014d0020c053c008302a50020c2ddc008300030020c334c0083046b0020c2a740083045f0020c14040083047f0020c11ec00830a070020c01dc00830041008ac1284022b067d008ac13f4022b06f5008ac11b4022b0469008ac355c022b04af008ac1edc022b0b87008ac27ac022b0029008ac1e34144d004180018010616ee004185038010601e60041803b80106007e0041801c8010611be0041814d801060f72004180a680106054a0041823d8010606be0041854e801060a02004183818010608fe00418159801060082011582368045608e20115827e804560de20115837a804561026011583548045601fa0115834080456095a0115808a80496024a01338267804ce18460133843a804ce144e013385ed81e32024b07030092c11b4024b04710092c13f4024b06a90092c121c024b06f50092c044c024b01070092c03cc024b00e10092c01d4024b00730092c0b74024b047f0092c11ec024b01250099c1bec0267078d0099c3004026704790099c039c0e45012583818049608da012582388049609fa0125835480496090e012585428049608fa0125823d80496128201258074804960956012581f080496078e01258092804ce0dfa013384cd804ce137e01338533804ce0cfe0133823b804ce0cf601338118804ce0e960c148092c11b4024b08e70092c068c024b0cd70092c19ec024b067f0092c148c024b035d031e404560e060115827e804560d5201158243804560226011580798045605ba011582808045609020115823f8045608f6011585ea8045600a20115837d804561112011580748045608f20115860080456145e011583ac8045610ea0115816a81a5201fb083b007ec172c01fb05e3007ec2f5401fb003303934028e08be00a382328028e095e00a382568028e1076094e8020c2ddc00830a070020c01dc00830cd30020c11ac0083046f0020c131c00830a9d0020c117c0083047b0020c0d7c008305010020c2a140083047f0020c11f4008304690020c355c00830d8b0020c3624008304af0020c0f84008303c70020c04ac008302b70020c00a40083002b0020c24f4008307350020c0364008300d50020c13fc008308750020c1244008306ab0568400fe0072003f83dc800fe029a003f80a7800fe054a003f85bb800fe0006003f8669800fe08d6003f8237800fe098e003f854e800fe08be003f823d800fe06be003f8591800fe0a02003f8542800fe08fe003f86c3800fe195e003f844a800fe007e004180208028e140e00a386cd8028e08e200a382368028e08d200a3869b8028e1aae00a382578028e12aa00a382538028e005600a385688028e107607348020c2ddc00830a9d0020c0b0400830d9906ce400fe1b0e003f801c800fe029e003f85bb800fe0006003f8591800fe112a003f8669800fe08d6003f8237800fe098e003f8657800fe029a003f8152800fe153a003f822f800fe0a02003f823d800fe1506003f801f801060582004180d080106140e0041803b801061b36004182388010608da00418234801061a6e00418257801060dca00418253801060bc60041806a821d2007f0039001fc237c007f013f001fc000c007f0a83001fc0534007f0b77001fc2c8c007f0da7001fc361c007f02b3001fc23e4007f090f001fc0a7c0145003985bb800e6000600398591800e61b4e003986c3800e605660039801c800fe0082003f801f803f6150600fd8580803f6027e00fd80a1803f6028e00fd8475803f6014600fd809c803f6053e04f08051c2ddc01470cd30051c11ac0147046f0051c131c01470caf0051c2a74014707030051c11fc0147047b0051c028c01fb06df007ec129c01fb0471007ec14ac01fb046d007ec122c01fb0d0b007ec11a401fb0465007ec2f5c01fb04ab007ec21f4140d00a385bb8028e003200a3869b8028e112200a3800a8028e063a00a3833f8028e0d0600a3818d8028e017a09ca801fc0104007f02a3001fc2ddc007f0003001fc334c007f046b001fc11bc007f04c7001fc00e4007f0caf001fc2c8c007f0703001fc2a14007f0519001fc1204007f047f001fc11f4007f047b001fc361c007f02b3001fc028c007f03e1001fc2eec007f00c3001fc0064007f0d37001fc2244007f0015001fc0c74007f046d001fc1a14007f031b001fc11c4007f003f007ec00ac01fb04fd007ec281c01fb06a9007ec01d401fb0d9b007ec2e4c01fb05df007ec302401fb067d007ec11dc01fb02b5007ec0d3c01fb02e7007ec364c01fb043b007ec0fb401fb0b87007ec0f7c01fb0479007ec101c14e9) (ReplayFast.packedGroup 3 0x5ad0099c0b54026701050099c042c026703fd0099c113c026707590099c0ab4026702ef0099c1104026701610594402d60e0600b58236802d608e200b5827e802d60d5200b58243802d609c200b5823d802d606be00b58421802d60a0200b58542802d6090200b5823e802d601d200b58099802d6071e00b5805a804de08f201378120804de05260137834a804de0b5a0137816a804de05b2013781fe804de0eb201378601804de021601378566804de17a601378269804de05e601378173804de152e013782af804de049a057c805ac11ec016b0703005ac11b4016b0471005ac13f4016b06a9005ac121c016b00e9005ac19f4016b035f005ac1404016b0a85005ac11fc016b0c23005ac139c016b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1185428004608fe0011823d800461b4e001186c3800460566001180998004608f2001186118004601ce0011839480046139a0011825f8004617a200118008804de0f8607408099c1c0c026704710099c13f4026706a90099c121c026708430099c140402670a850099c12040267047f0099c11f4026702410099c0a4c026706950099c2f4c0267) (ReplayFast.packedGroup 1 0x118001800460e06001182388004609fa0011835480046090e0011801c80046029e0011833e80046007e001183dc8004616ee00118591800460a02))))
def a5 : List (Nat × Nat) := [(8,0x34497481e20b004f824410007d03d0104054021), (28,0x9f0488238082021), (31,0xe004f8244082021), (32,0x2b013e0910400104060021), (81,0x3ab1c0cc6c5d109702b8158072032013c07c037018004801c004), (90,0xcbe1c407883841a00ce05802b814009f04c0244114085040019c0c8041), (126,0x756381974425c0ae05601c80c804f01f00ec06e030017804801c004), (138,0x34487102820f1070834016008003d01e409e041), (146,0xd121c40a083c41c20d0058028013e091040019009e041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35854e800d608be00358240800d6000600358070800d6006a003f8238800fe08da003f8234800fe08ca003f8257800fe08c2003f80a8800fe11ca003f8649800fe1976003f866e800fe1136003f835f800fe0fe6003f8686800fe12aa003f8253800fe1aae003f8249800fe15a2003f843a800fe099e04de801ac044c006b00f3001ac1404006b047b001ac000c006b04fd001ac1bd4006b06fd001ac1aa4006b0035001fc2cd4007f0479001fc32b4007f0701001fc00e4007f06df001fc2c2c007f0c93001fc2494007f0461001fc121c007f0465001fc1a04007f0b7d001fc039c007f0883001fc11a4007f0151001fc1bec007f0a33001fc0de4007f0393001fc1a7c007f046d001fc1b740cf9003984ae81a72006b06fd001ac2ddc006b047d001ac0acc006b0843001ac2c34006b0003001ac0bdc006b0d53001ac0044006b06df001ac2574006b0cdd001ac006c006b0019001ac1184006b0303001ac1194006b0151001ac11a4006b089b001ac1c1c03210011827e800460d52001180838004601e60011816e8004615f60011860080046137e04868001c2ddc000702b30001c369c000700030008c11ec0023047f0008c120400230a850008c1c0c002305010008c2a7400230cd30008c117c0023046b0008c11bc002304c70008c1b14002300390008c0a940023014f0008c237c0023014d0008c1ee40023003f0008c0b7400230011001ac2a0c006b013f001ac0f24006b008b001ac3674006b003b001ac281c006b0073001ac01dc006b00e1001ac03cc006b0107001ac044c006b00d7001ac3544006b00350028c12bc00a304690028c11b400a304710028c13f400a30c010028c1bf400a306a90028c26fc090d003581f4800d608de00358263800d60d8a0035809b800d608e200358250800d608da00358234800d608ca00358372800d6095600358323800d60bc60035815d800d6006a00518028804e601aa013982a0804e617b2013984ac804e605ce013981c781792026f04fd009bc1bd4026f09eb037e4035e098e00d783628035e0a0200d782408035e08fe00d7823e8035e08f600d7806b804de1316013782f1804de1446013784d4804de003e073c806bc117c01af047d006bc11ec01af04af006bc1a0401af0469006bc12ac01af046d006bc11c401af067d006bc368c01af06fd006bc29fc01af0261006bc08c401af0c6b006bc166401af01c9033f4022e0072008b846f8022e0022008b81e48022e027e008b815e8022e007e008b80a58022e0f72008b80a48022e029e008b81528022e16ee008b80018022e19a6008b82358022e08de008b82638022e0d8a008b823d8022e06be008b84218022e0a02008b83818022e150a008b82408022e08fe008b823e8022e1b4e008b81598022e05d6008b83b08022e0342008b83748022e1a9a008b85548022e0f52008b81738022e04ba008b812d8022e0576008b80d98022e157e008b81708022e0056008b805a8022e011600d7806b804de09fa0137837a804de152201378354804de093601378243804de08f20137863d804de01ce0137869e804de020e0137808e804de04d201378136804de11120d5e806bc2ddc01af0cd3006bc11ac01af046f006bc11ec01af035f006bc2a7401af0501006bc1c0c01af0a85006bc0a9c01af0471006bc128401af046d006bc122c01af0469006bc351c01af0465006bc2f5c01af0735006bc2e0401af0d4904234022e08de008b82638022e0d8a008b855a8022e08ee008b822d8022e0912008b83548022e0d6e008b827e8022e0202008b82508022e0926008b84448022e01ae008b8045818ca016b0293005a400ae05f2002b809982ea20023003f0008c00e40023014d0008c237c0023014f0008c0a9400230b770008c000c00230cd30008c11ac0023046f0008c131c002306c50008c2a740023045f0008c210c002305010008c1c0c002304810008c11fc0023047d0008c11ec00230da70008c0acc002300110015c0be40057006d0015c326c0057003b0015c0104005706a90015c13f4005704710015c12840057046d0015c11a4005704af0015c04cc00570ba90015c257c005702f50015c32640057002b009bc363c026f09c9009bc0f84026f03c7009bc068c026f0cd70245404ce04820133834a804ce016a013382d6804ce02ea013380da804ce07fa0133854b82b02007702f9001dc2e7400770a59001dc090400770873001dc2b1c0b59002b8001800ae0022002b864d800ae00da002b817c800ae007e002b801c800ae0f72002b80a6800ae11be002b80a7800ae054a002b85bb800ae19a6002b8235800ae08de002b8263800ae0d8a002b854e800ae08be002b8421800ae0a02002b8381800ae0902002b823f800ae08fa002b823d800ae1b4e002b8159800ae05d6002b8513800ae08e2002b8250800ae08da002b8234800ae1aae002b8232800ae095e002b8015800ee0082003b8423800ee0d6e003b82e5800ee05ca003b801d804ce007a0133802b804ce0266013780d1804de0956013786c6804de0df20137864c804de157a013785d4804de055a00b48099c11c40267046d0099c11a40267047d0099c11ec026702b30099c04ac0267012f0099c36340267029f0546404ae07c2012b81e3804ae0256013384368325a016b0241005ac1a54016b05ad005ac1104016b03fd005ac0584016b01a9059440106174e0041859382e7a0023003f0008c0b74002300390008c1ee4002301490008c0534002308df0008c053c00230b770008c000c00230b230008c2a74002305010008c1c0c002304810008c11fc0023047b0008c369c002302b30008c0104002302c10008c2d2400230d9d0008c11a4002302eb0008c2a4c0023046d0008c11c40023067d0008c13f4002306a90008c121c002300b50008c1bec00230a910008c0b9400230bd50008c0044026704770099c300402670a270099c0a5c02670ccd0099c308c026708890099c19ec0267008b0099c18cc026702e70099c15740267055f0099c10940b45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d30045c0c1c01170243059a4014600a2008b82348022e08da008b82388022e0dfa008b802382ac200a300090028c119400a30d0f0028c118400a30c930028c2efc062900358001800d6007e003585bb800d619a600358235800d608de00358263800d60a020035823f800d608f600358503800d600ee0035801a80146026e005182388014608da005182348014608ca005182308014619260051866e8014612aa005182538014615a2005184f5821d2007f0b77001fc334c007f046b001fc11bc007f04c7001fc3254007f0d0d001fc354c007f0c93001fc11c4007f0461001fc11b4007f04690232400d616ee00358669800d608d600358237800d6098e0035823e800d6056600358421800d6161a) (ReplayFast.packedGroup 2 0x11706fd0045c000c011700510045c2ddc0117003f0045c281c011700e10045c11f4011702b30045c210c01170b0d0045c11ec0117035f0045c1404011704810045c006c011700190045c0054011703030045c0c0401170af10045c05b401170cd90045c221c011700a10045c312c0117))))
def a6 : List (Nat × Nat) := [(1,0x4f8244082021), (8,0x1ac438814107f83840e2064), (21,0x39f83f01f00f1070834017c0bb05b828013e0910408104076037), (26,0x1c4078027c11e06402080c004200e), (28,0x1ac438807f030817c082021), (29,0xe7e1c407c03c01c20d0050027c102041), (31,0x3880f00480204082021), (32,0xed61c407c03c4102041), (40,0x3880f00480104062021), (69,0x1ac43880f004f82380c806102080b805a021), (90,0x7f83c41c20d005f02ec16e0a004f8268122037), (149,0x3c41d40b705802a4122085), (153,0x10007f83c41c20d005f02ec16e0a004f8244076037), (155,0xd6212e078019007c03b01b80c005e00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb784e0802de08d200b78177802de009600b78024802de08ee00b78236802de1aaa00b78435802de04ee00b786cd802de0b0a00b78564819f2014f0a850053c1204014f016d0053c0fac018d00a1804b8028609fa00a1835480286000600a1804580286006a00a181be8028615a200a181bd8028600a200a185bb80286007e00a1850380286020e00a180798028600f200a1823e80286056600a1842180286161a00a1823d8028606be00a1828080286090200a180508029e122600a784928029e08c200a782438029e08ca00a784c28029e016e00a781c88029e08d200a780258029e009200a780758029e0bae00a782368029e1aaa00a78053804e61b2e01398334804e60dbe013986cd804e602c20139800d804e600320139800a804e614de067c8053c13f4014f047f0053c2574014f03710053c1bb4180100a1804b8028609fa00a1835480286000600a1804580286006a00a180288028616ee00a1801f80286140e00a180838028608fa00a1815980286108600a1858680286150a00a182408028615ea00a180b6802860dbe00a1822080286111a00a1866e80286003600a1800c8028602c200a185608028601ae00a1823b802860ed200a1843f802860d0a00a180538028614f20304804bc000c012f008b004bc00d4012f0051004bc2ddc012f003f004bc281c012f0107004bc334c012f046b004bc11bc012f04c7004bc210c012f0a9d004bc2a14012f0481004bc11f4012f02b3004bc11c4012f046d004bc11a4012f0465004bc1184012f0c93004bc32ec012f0cdd004bc05b4012f03eb004bc129c012f06a9004bc0284012f00c7004bc025c02730441009cc223402730161009cc2b04027300d7009cc11dc02730769009cc1324027304ad009cc0bcc027306bf009cc213c11a900d784218035e12f600d784d98035e077e08d4804bc0acc012f0a85004bc000c012f003f004bc0144012f0b77004bc281c012f0107004bc022c012f0035004bc11c4012f046d004bc11a4012f0465004bc1184012f0cbb004bc1204012f016d004bc0fac012f0c93004bc334c012f046b004bc11bc012f04c7004bc3374012f04a7004bc1aa4012f00c7004bc14ac012f0097006bc2b2c177900c781e08031e0c1600c782da8031e08ee00c7816c821fa012f0003004bc11c4012f046d004bc11a4012f0465004bc1184012f0c93004bc2ddc012f047d004bc0acc012f0843004bc2c34012f00a1004bc054c012f089b004bc0b6c012f0cbb004bc022c012f0035004bc0144012f003f004bc281c012f00e1004bc334c012f046b004bc2a74012f045f004bc2a1c012f00d3004bc12bc012f0815004bc2bc4012f0097024940286000600a182388028608da00a182348028608ca00a1823080286192600a185bb8028619a600a182358028608de00a182638028619ba00a18253802860d5200a1824080286197600a180b680286011600a1801a8028600a200a1801f80286140e00a180838028601c200a1823e80286056600a1842180286161a00a1854e8028608be00a1823f80286110e00a1816d80286014200c7823c8031e150e00c7830d8031e095e00c7823b8031e15e200c783058031e092600c785618031e018e00d782728226a0143047d0050c12040143016d0050c221c014303eb0050c2a1401430ad90050c2b2c014304770050c0f040143087f0050c0b640b69008b85bb8022e19a6008b82358022e08de008b82638022e10ea008b837e8022e08e2008b82368022e08d2008b82328022e08c2008b86498022e19ba04a6801ac00d4011702a50045c000c011700510045c2ddc0117003f0045c281c011701130045c11f4011702b30045c210c01170b0d0045c12040117008b0050c13f4014306f50050c028401af06a9006bc1b7c01af095d006bc337401af001b006bc006401af0015006bc118401af0301006bc119401af016d006bc11a401af0887006bc0b6c01af0701006bc064401af0243023c4022e006a008b81528022e0006008b80288022e16ee008b801f8022e140e008b80898022e01c2008b86698022e08d6008b82378022e098e008b823e8022e0566008b84218022e161a008b82408022e08e2008b82368022e08d2008b82328022e08c2008b86498022e1976008b866e8022e12aa008b82538022e02da008b85688022e0a56008b83548022e110e008b816d8022e0e02008b85de8022e15b2008b81218022e1596008b823b8022e1136008b83598022e099e008b82498022e01920442801ac000c006b0051001ac2ddc006b003f001ac281c006b0113001ac01dc006b0cd3001ac11ac006b046f001ac131c006b047d001ac0acc006b0843001ac2c34006b0a9d001ac117c006b047b001ac0d7c006b0501001ac2a14006b0481001ac11fc006b00350045c022c01af0471006bc11b401af0469006bc119401af0461006bc324c01af0cbb006bc337401af0955006bc129c01af016d006bc2b4401af052b006bc1aa401af0875006bc221c01af09eb006bc0b6c01af04af006bc1c0401af0af1006bc2ef401af0493006bc2b6401af0243006bc11dc01af089b006bc032401af04cf006bc025c0e61008b80018022e00a2008b801a8022e16ee008b801f8022e140e008b80838022e00ee008b823e8022e0566008b84218022e161a008b82808022e0902008b823f8022e08f6008b837e8022e026e008b80508022e0dbe008b866e8022e0036008b800c8022e002a008b80458035e060600d781808035e0d0a00d785788035e02da00d784458035e19b200d784438035e0aa600d781798035e082a00d780b08035e0eca00d785608035e0c1603088050c13f4014306a90050c1bf4014308130050c000c014300510050c2ddc0143003f0050c281c014301130050c03cc014300e10050c140401430a850050c11ec014302b30050c060401430b0b0050c0044014302d10050c249401430b350050c11e401430a7f0050c121c014308fb0050c2df401430bc90050c0b6c014306fb0050c0b3c014305290050c0b540d25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa10024c0b6c009300970024c13f4009306a90024c000c0093008b0024c00d4009300510024c2ddc0093003f0024c281c009301070024c03cc009300790024c11f4009302b30024c210c00930b0d0024c14040093047b0024c0b44009300a70024c244c009309250024c1184009304870024c1194009309850024c11a40093004b0024c0124016f0191005bc090c1aa900a1804b8028609fa00a1835480286000600a1804580286006a00a1816f8028600a200a185bb80286007e00a1850380286020e00a180798028600f200a1823e80286056600a1842180286161a00a1828080286090200a1823d80286014200b78168802de014e00b78489802de124a00b78230802de090e00b78232802de130a) (ReplayFast.packedGroup 2 0x3585bb800d608fa00358159800d6108600358586800d600060035801f800d600a200358503800d601c200358045800d6006a0049804b8012609fa00498354801260142004980248012e15b6004b85618012e1596004b836f8012e1136004b823c8012e013a004b8069820520093))))
def a7 : List (Nat × Nat) := [(26,0x1c4078027c082021), (69,0x3880f004801c0082021), (83,0xed61c40be035414009f04e82000e2065), (107,0x7101fa0db050027c13a086)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x300a0c0524028306a900a0c01240283003500a0c025c02830b7700a0c334c0283046b00a0c11bc02830a9d00a0c12040283047f00a0c0acc02830cbb00a0c33740283016d00a0c0fac028303c100a0c1acc0283060b00a0c1b7c0283095500a0c16d40283049300a0c11dc0283047100a0c2b44028302d900a0c11b40283046900a0c119402830c9100a0c2f040283007300a0c03cc0283010700a0c052c0283048700a0c2be40283014100a6c11e4029b0395038c4052e08f6014b84ba8052e0d7a014b80668052e12820b8080a4c2ddc02930cd300a4c11ac0293046f00a4c131c029304fd00a4c11c40293046d00a4c11a40293046500a4c118402930c9300a4c3374094d004981598012608f60049823e8012608fe004982408012610860049801a80126028e00498024811e2028f0acb00a3c036c028f044100a3c25fc028f01b500a3c2b04028f027305c24036e159600db80b08036e035200db85608036e04f60b848024c000c009300350024c025c00930049006dc2ddc01b700db00a3c11a4028f046d00a3c11c4028f014700a4c11dc0293013b00a4c324c02930cdd036f4051e01b6014782348051e00060147801a8051e012e014780248051e0282014782438051e16ee0147823e8051e0566014784218051e161a0147823d8051e06be014780a38052619260149856d80526052e0149802280526140e014980a48052e158e014b82748052e0b5a014b80f3815f2029300f300a4c0a5c0293046d00a4c11c40293081300a4c13f40293047b00a4c039c0293084300a4c12040293047f00a4c11f40293016100a4c2cec0293044100a4c19fc029302ad00a4c06d40293063d00a4c3154189d0147806d8051e08d2014782368051e08e2014780018051e006a0147804b8051e0092014780a08051e090e0147823d8051e01ce0147817b8051e16ee0147823e8051e0566014784218051e161a014782808051e09020147823f8051e0dbe014784ae8051e19ba0147800d8051e00320147800a8051e092e014780228051e0602014785038051e028e01498089805260a5a0672806dc000c01b70035006dc025c01b70049006dc050401b70487006dc11ec01b700e7006dc0bdc01b70b77006dc334c01b7046b006dc11bc01b704c7006dc11f401b702b3006dc210c01b70b0d006dc2a7401b70501006dc120401b7047f006dc119401b70c91006dc118401b70a07006dc324c01b70cbb006dc337401b700f3006dc041c01b70113006dc0abc01b7016d006dc129c01b70955006dc1ce401b70829006dc2d6c01b706cb006dc050c01b70477006dc051c01b70ac1006dc058401b70553006dc110401b702db006dc054c01b7004b006dc111401b7089b006dc040401b700db04344051e07d6014784bd8051e17ea0147813c8051e0456014781ee835620287047b00a1c039c02870a8500a1c11fc0287038f00a1c242c0287075900a1c188c0287071900a1c0ddc02870a0300a1c305c09990141800180506006a0141804b8050616ee014186698050608d60141823780506098e0141842180506153a014181788050615f20141858880506124a014185128050608f20141857a8050602760141866e80506152a014182538050612aa014182388050615a2014182368050608d2013f8648804fe08be013f823f804fe08fa013f823d804fe140e013f8089804fe027e01418547805060e42014183c58135a027f0113009fc11fc027f00fb009fc11ec027f078d009fc2754027f076d009fc0c34027f0a8b0257404ee08c2013b84ce804ee08ca013b8341804ee08d2013b849f804ee1516013b8236804ee0d0a013b8340804ee170e0470804bc3254012f0041004bc2be408f10049801a8012608f6004981af801261086004985bb80126153a004982808012609020049823f801260006004980248025e16960097838f8025e1922009780228025e08d20097854a8025e08e2046c8024c00d40093047b0024c0d7c009305010024c000c009302b30024c03cc009301070024c0124012f0097009dc11a40277046d009dc11c402770139009dc0284027700b7009dc1b7c02770c930022c2a4c008b0b170022c2a2c008b06850022c01140d0501398236804e608e201398089804e601e601398175804e6156e01398542804e608fe0139823d804e608ee01398513804e611ea01398583804e6164e01398073804e6072201398668804e60baa0139831e804e605aa01398382804e60cfe013981b9804e6018e0139836f804e60a5a08408063c08540d2500b78083802de01e600b78039802de006a00b7823e802de08f600b78001802de0ed200b78050802de0dbe00b78585802de192600b78492802de0d0a00b78243802de127e00b7839581a0a014300350050c000c01430b770050c25740143001b0050c2dec01430cdb0050c121c01430af9023c4025e00920097803b8025e00e6009781bf8025e006a009785bb8025e08fa009781598025e1086009785868025e08f6009781af8025e153a009782808025e09020097823f8025e0006009782328025e1922009782308025e19260097865d8025e19ba009784148025e02da009785ad8025e110e009782208025e111a009781528025e02c2009785608025e01ae0097823b8025e0ed2009785478025e1702009782848025e13d2009786728025e00660097837b81d0a009301130024c03cc009300730024c0df400930ad10024c0dec009300350024c2ddc00930cd30024c11ac0093046f0024c131c0093047d0024c0acc009308430024c2c3400930a9d0024c117c0093047b0024c000c009302db0024c2b6c00930ac30024c2b2c0093089b0024c11e400930049004bc1b7c012f04a7004bc11c4012f046d004bc11a4012f0465004bc3244012f004b004bc037c012f0a8f004bc12bc012f078d004bc2a2c012f0a25004bc1cac0955004b823d8012e06be004b82808012e150a004b823f8012e0e6e004b83bb8012e01ce0a248024c257400930cdd0024c0644009304610024c11a408c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa1800c80286016e00a181c780286027600a1854c8028608f200a1816a80286048200a18149802860ac200a184f880286042600a1834f80286097a0190800cc11c4003302eb000cc12040033047b000cc11dc00330a27000cc0fb40033043b000cc0a5c0033022f000cc039c0033057f000cc0bcc00330889000cc11140033067d000cc0b6c0033021302d6400560006001580a4800560d520015802480056006a0015804b8005616ee0015823e8005605660015842180056161a001582408005602820015823080056008a0015823280056140e001582348005601e6001580838005608da00158238800560dbe0015800d8005600320015800a802860142014b81808052e08ee014b80b68182a0283) (ReplayFast.packedGroup 2 0x560006001585bb8005605660015823d8005608fe001582808005606be0015801a8005605d6001580a4800560d520015804b8005600920015816880056002a00a1858580286192600a184928028608c200a1802280286090e00a1823280286140e00a182348028600f600a1807980286020e00a180898028608da00a18238802860dea))))
def a8 : List (Nat × Nat) := [(10,0xe2027c082021), (12,0x3b59a2438817e07883841aa0a004001f00f203e), (34,0x5d30e203c4082031), (37,0x1dac38817e078830010007f0370178082030), (75,0xed61c40788240102041), (99,0x3f41e20e106f03601920a0), (109,0xff078835017c0bb05b827c12e037), (156,0x3b5997c388141078837814008003e019407c038), (157,0x5d30e203c418008003f81f40c8041), (159,0x3ab1c0cc6c5d10e203c41c00c004802000fe07d0320180082010), (161,0x1c40bf05f02f008003f81f40f20720300104038012), (163,0x1fe0f106a02f81760b7050027c076037), (164,0x7020e20240082021)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167816b8059e0442016782428059e0426016782438059e15860167816a8059e09fa016782418059e05f60167858d8059e161a016783288059e16aa016780e88059e0a36016786158059e0d3e016783b58059e0236016784eb8059e08f2016781498059e115601678209816b202a70b7700a9c005402a70a3b00a9c121402a702b300a9c01bc02a702c700a9c2c3402a70c7900a9c1f6402a7017500a9c054415c500a5800a8029605fa00a581ff80296009200a581b58029605ea00a585bb80296090a00a5815980296014a015380048054e00360153836f8054e016e015382438054e029e015381b28054e15ba01538163801ba014b0b770052c0054014b04850052c0bf4014b03ff0052c2b0c014b00490052c0dac014b02f50052c28ec014b04650052c000c014b02b30052c20d4014b00a500a9c121c02a7036500a9c053c02a708dd00a9c2b7402a702c700a9c01bc02a702c100a9c03fc02a7016f00a9c268c02a7055100a9c33b402a7015700a9c059402a7016700a9c2e3c02a70a1300a9c235402a7086d00a9c099c02a701f100a9c246402a704f900a9c0774041500ff800a803fe05fa00ff81ff803fe16ee00ff8242803fe056600ff856e803fe058e00ff846e803fe08be00ff8231803fe077a00ff816a803fe120a00ff851d803fe090600ff8560803fe163a00ff810c803fe16a200ff86b6803fe0dbe00ff80b6803fe113200ff8426803fe095200ff85af803fe038a00ff8345803fe08f200ff807f82732029f03bd00a7c0bf4029f03ff00a7c1944029f053100a7c0e94029f014b00a7c2b04029f021900a7c2dd4029f057700a7c0f440b55014b81fd8052e02de014b82bd8052e045205b28052c000c014b08350052c117c014b0b770052c0054014b0a3b0052c1194014b02fd0052c0acc014b03e70052c2bcc014b016f0052c02940297064b00a5c1714029703a100a5c0ea40297015900a5c0fac029703ef00a5c31e4029702c100a5c1d8c171d00a585798029602de00a581128029616ee00a5800a80296090a00a5817e8029607fe00a5856180296147600a5823280296000600a581598029611ba00a5856e8029619da00a5844380296134600a582a880296058e00a5828d8029607ea00a580b28029606be00a582118029600de00a58160802960ec60b8e8024c0dac00930b770024c005400930a3b0024c1194009304610024c2414009304850024c120c009302fd0024c0bec009300030024c0acc009300790024c01ec009300b10024c0124014b06df0052c006c014b09170052c1fbc014b08350052c0ef4014b045f0052c118c014b04670052c0184014b03e70052c1ef4014b00a500a5c0b540297021f00a5c2bcc0297022500a5c2b0c0297016f00a5c052c029f047900a7c0994029f029100a7c0534029f04a900a7c053c02a702c700a9c213402a701c300a9c071402a7070700a9c146c02a704af00a9c264c02a7015300b8c237402e309a300b8c215c02e3002906594054e05fa015383288054e074a0153866f8054e110a05b280a7c2b0c029f0add00a7c0744134d014d80df8053604f608b880a5c0ef4029703e700a5c1ef4029700b100a5c02a40297014100a5c12a40297074d00a5c0fac02970cdf00a5c22140b690141808980506020e0141837a8050609fa0141802e80506130e094c8052c000c014b00490052c1b7c014b001b0052c20d4014b045f0052c118c014b0b770052c0054014b0a3b0052c1194014b04610052c1fbc014b09170052c2414014b04850052c120c014b02fd0052c0bec014b02b30052c1a44014b051b0052c0294028302db00a0c2b0c0283024300a0c25f40283047900a0c12a40283005f007c40296000600a585bb80296002a00a5851d8029608ca00a5823080296009200a5836f80296122e00a581598029605fa00a5817d80296090a00a5848280296003600a583f78029600c200a585a28029607ce00a581de80296103a00a5846a8029602d600a5828e80296055200a5846e802960d2200a5828d802960f7a00a5841a8029608be00a5823180296022600a5803c80296090600a582a78029619da00a5816380296109a00a5838380296014a0141823c8050601f2014182548050612fa014180de805060cd2014182578050601de065c807cc044c01f30107007cc1bd401f304fd007cc261c129900a5822f8029608c600a5848280296147600a5814880296038a00a580df80296147e00a586bc80296095200a5812880296123e00a581778162200c308350030c117c00c304630030c1b7c00c301070030c03cc00c3036b0030c0bd400c304870030c0d9400c309b50030c311400c304790030c090c00c300610052c1a44014b051b0052c2e4c014b04a90052c06fc014b08ef0052c05b4014b03eb02e2401860dbe006180798018605aa006181ff8018601420061860c8018605a6006184b2801860af6006183a28146a009301130024c03cc00930b770024c005400930a3b0024c1194009304610024c2414009304850024c120c009302fd0024c0bec009302b30024c08fc009302130024c00d4009300490030c0b5400c300b70030c121c00c303650030c22d400c307590030c028400c302d90030c0dd400c305ad0030c2ff400c302930030c11e400c30c230030c039400c308bd0030c1ddc00c306690030c1a7c00c302c70030c0184014b02190052c1044014b00a5007cc20f401f30a710254402de002a00b78001802de16ee00b78663824920143036504d64012605660049800a8012605fa004985bb80126090a0049811f80126006a00498109801260226004980838012606d60049851d8012608ca004982308012609060049817d80126000600498572801260ac20049816c8012605260049814c801260ff60049823c80126090e00498229801261846004981b280126135a0049807c80126182e004983458012611820049863880126160600498163801260a9e0049849d801261226004980a88012608be0049857581f62006b03ff001ac100c09d1) (ReplayFast.packedGroup 3 0x2d70085c119c021702210085c084c02170ac30085c0b54021709050085c042c02e3017100bac34bc02eb0b0500bac07a402eb029300bac11e402eb09cd00bac0bcc02eb00fb00bac1b5c095101718109805c605fa017181ff805c605aa0171817d805c6176e01718615805c607ea0171834f805c608420171820f805c60fa2017183b5805c60eaa01718174805c6023601718460811e2021702c10085c119c021706f50085c13f4021709050085c0bf4021702fb0085c194402170b550085c074402170c2b0085c126c0217069f0085c1dac0217011b0085c042c02e309d700b8c11e402e3029300b8c071402e301bf00b8c2e6c02e30a3f00b8c31ec09510167817e8059e07fe0167810c8059e1582))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10b848b8042e08be010b82438042e0dbe010b82318042e06ca010b810c8042e08ce010b85608042e02a6010b81608042e0012010b80318042e02ce010b8085805c60a36017180e0805c602c6017181f1805c6147e0171844c805c60c96017181e2805c611ba0171830a805c6118a08d48085c0b04021702fd0085c0ffc021702190085c2b040217) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa5800a80296090a00a5817e8029607fe00a5856180296009200a581b580296147600a582328029608c200a5824180296000600a5815980296014a010b849d8042e124a) (ReplayFast.packedGroup 0 0x29616ee))))))
def a9 : List (Nat × Nat) := [(26,0x1e20e106f035418a0a0), (36,0x76b35885041e209f04001f4082021), (48,0xed66b132f05041f00e0067831414009f04e826412008003e8114082010), (80,0x1ac428207d03c81700b0041), (82,0xed66b1078836413e09904001f4082021), (91,0xf9070827c082021), (124,0xd6214104001fc0fa05e027811407c03b), (127,0x1dacd625d106d036413e09d04c821010007d03c8104062021), (160,0xd6214104001fc0fa05e027811408203b), (165,0x1f00db06c83501900a004f827412808c), (166,0x3fc1f20ee06f036c17609f), (167,0x1c507e03e01b20a004f8274132085), (169,0x2fc85001b60d404f826410004101e00e0060021)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a500c4c0684031301a300c4c25f4031101a381598068e002a01a380528068e02e201a380018068e16ee01a3851d8068e08ca01a382308068e033a01a3836f8068e122e01a380d28068e0d2201a3828d8068e106a01a3822f8068e08c601a384828068e095201a385748068e14ae01a280d2c0ef4034b02fd00d2c0bec034b053100d2c30b4034b01d100d2c0e84034b061900d2c2334034b03d100d2c056c15c101a380018068e16ee01a3800a8068e147601a382328068e08c201a3836f8068e122e01a381608068e08be01a382318068e08ce01a380528068e090a01a3817e8068e056601a380d08068e034601a5851f80696113201a581f78069607ca01a5839f80696078a01a585258291203470b7700d1c00540347048500d1c2374034700a500d1c000c03470a3b00d1c11940347046100d1c1b7c0347091700d1c1a44034703bd00d1c018c0347006900d1c0b04034706f500d1c13f40347048300d1c0bf4034702fb00d1c0acc034701a300d2c2e3c034b03e500d2c2454034b051d00d2c2edc034b0c2b00d2c0aa4034b070700d2c0694034f01cf00d3c2a6c034f0add00d3c0adc034f01c500d3c1dec034f047900d3c043c129901a5837a8069609fa01a585768069607ea01a580e280696081201a5823c80696098a01a583998069616c201a581778240a0347000300d1c2ddc0347001500d1c28ec0347046500d1c1184034706df00d1c245c034702f500d1c1214034702fd00d1c0acc034703ef00d1c0694034701a300d3c0f94034f073f00d3c0f14148901a581de806960c5e01a585158069607ce01a586368169a0347000300d1c2ddc0347001500d1c28ec0347046500d1c11840347091700d1c0ef40347048500d1c120c034702fd00d1c0bec034702b300d1c2cac0347084d00d1c07140347070700d1c11e4034701a300d2c072c034b071300d2c205c034b03e702434068e11ba01a385618068e07ea01a386768068e02de01a380bd8068e163a01a3809482332034308dd00d0c1a44034303bd00d0c1194034302fd00d0c0bec0343044b00d0c083c034301cd00d0c2b4c03430b2f00d0c2b0c034309a300d0c2b0403430b1d00d0c056c03430d6d00d0c07640343081d00d0c2e3c0343089900d0c16bc034303e700d0c097c034301c500d0c13bc0343042703034067600c6019d8160806760006019d841a8067608be019d82318067606d6019d800a80676120a019d85bb806761476019d8242806760906019d817e806760566019d811f806760426019d805b8067609d2019d801a806760ac2019d82438067605b2019d81498067608f2019d80ce80686095201a1807d806860e5201a1828d80686161a01a180ac8068607c601a1830f80686038201a18466806860c9601a1828e80686147e01a1844c80686079a01a181ee806860c1e01a1839f80686024e01a1852580686169e01a1855f80686147a08d480cec08fc033b04e900cec0b64033b02fd00cec00d4033b083500cec117c033b046300cec119c033b036b00cec1bd4033b04fd00cec1194033b02fb00cec145c033b0aef00cec146c033b072900cec0bcc033b00f700cec061c033b0c7100cec2c14033b018900cec2d54033b01d100cec1864033b049b00cec0f44033b03cb00cec0f94033b048f00cec06dc033b0b8f00cec06141131018981608062605fa0189817d80626165a0189851f806261132018981f48062607ca0189839f80626149603f480c3c08fc030f0d0500c3c056c030f03a100c3c2374030f082b02a8405c600c601718160805c600060171841a805c608be01718231805c6014a017181b5805c616ee0171800a805c6147601718232805c608c201718482805c6090a01718241805c605fa01718159805c60fde01718489805c60dbe0171811f805c604260171805b805c609d2017182b0805c605b201718581805c6046601718149805c608f2017180b88061e0952018780b68061e07d6018783648061e0b8a0187851f8061e11320187846e8061e078a018783af8061e0aa2018780af8235202e3048700b8c20d402e3045f00b8c118c02e3046700b8c0bd402e306f500b8c13f402e302fd00b8c24c402e300fb00b8c047402e3072900b8c115c02e3051b00b8c0bbc02e300e300b8c058402e305af00b8c082402e301d300b8c075c02e307d100b8c2edc0f1d00a580248029606d600a585bb80296002a00a5851d8029608ca00a582308029605fa00a580018029607fe00a58052805c6125a017183f7805c612260171822f805c60dbe0171805b805c6090e017181b2805c602ea01718004805c202eb046300bac2ddc02eb001500bac121402eb0ac300bac241402eb02fd00bac0bec02eb02b300bac01bc02eb02c700bac2b7402eb01d100bac0e9402eb0ad300bac1d6c02eb0c7900bac302c02eb02930613405c6016e017185bb805c6002a0171851d805c608ca01718230805c6000601718489805c6125a0171817e805c607fe01718242805c6090601718159805c6058201718031805c602e20175856e805d60a62017581d2805d60afa017583ad805d60f2e017580a8805d6147e017581f782eaa02e302c100b8c121c02e3045f00b8c118c02e302fd00b8c0ffc02e30ac300b8c0b5402e3090500b8c0bec02e3010b00b8c2b0402e30ccf00b8c104402e3040f00b8c05c402eb051b00bac070402eb01bb00bac28fc02eb089900bac0fbc02eb03e100bac183402eb0bab00bac292c07e901718109805c605ea017180b8805d603a2017581d2805d615a6017583ad805d60952017580b3805d608f201758149805d60b0601758461817da02e3021300b8c237402e3055100b8c05b402e304a900b8c059c02e3047900b8c0a4c02e3026500b8c2eb416850167807d82732021702130085c0bf4021703ff0085c2b0c021703fb0085c05bc021702290085c15f4021705ad0085c1124021705310085c077402170ad30085c23740217020b0085c221c021705510085c07bc021707d30085c17d4021703b10085c22c4157d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19d841a8067608be019d800a8067605fa019d815980676033a01a1861680686074201a1830c80686119a01a181628068602b601a180a982b02033b0b7700cec0054033b0a3b00cec1194033b046100cec1214033b02fd00cec000c033b02b300cec0624033b092500cec245c033b048700cec1b7c033b036500cec08fc033b006f00cec00d4033b02c7058d4062600060189841a8062608be018985bb80626002a018982428062605fa01898159806260d220189828d8062618f2018981af8062612fa0189859280626058e006e80b8c000c02e3083500b8c029402e30b7700b8c005402e30a3b00b8c119402e3046100b8c121402e302fd00b8c0acc02e3017100c4c0674031306df00c4c245c0313) (ReplayFast.packedGroup 2 0x2e300a500b8c012402e3036b00b8c2ddc02e3001500b8c28ec02e3046500b8c118402e3048500b8c0bf402e3000300b8c0acc02e3083500b8c117c02e3017100cec0674034307ef00d0c244c0343074300d0c1b7c0343036300d0c08fc0343003500ba406760006))))
def a10 : List (Nat × Nat) := [(82,0x76b35883c41b209f04001f4082021), (133,0xe283e01e20e106d836419e0bf050027c13a098), (179,0x8003f81f40f205802780f8076037), (184,0x76b35883c413e08003e8104042010), (186,0x5f90a003c41c20d404f827410004101e00e0060021), (195,0x70835c19e0c505d828013e099), (196,0xa0036013e09d04c821010004101e00c0042010), (210,0x7141b00a004f8274132085)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9584998025601a6009580908025606ca0095851d8025608ca0095823080256120a0095817e8025605f60095800180256012a00a9849d802a6122600a9822f802a608c600a98233802a6185600a985da802a60d1600a9834f802a6158200a98072802a6101600a9863b802a6095200a9802e802a60f0600a9839b802a6095600a98160802a6148200a981f2802a607e200a9830c802a614960b8c804ac2ddc012b0015004ac120c012b0485004ac08fc012b02b3004ac158c012b01ff004ac0804012b0205004ac0834012b0933004ac0d94012b00b7004ac2414012b0a3b004ac0bf4012b02fb004ac000c012b00950054c24b40153045f0054c118c015304670054c30ac01530bb50054c1a2c0153069f0054c2b04015300e50054c05bc0153080b0054c221c015305510054c1aec015304a90054c12c4015302a90054c0b1c01530351039940256047e0095817e8025612b60095834880256034a0095856080256171a009580ad802560b5e0095820c8181a00930b770024c005400930a3b0024c1194009304610024c1214009304830024c0bf4009300030024c0124012b0477004ac0254014b029706514025600920095823b80256014a009585bb80256002a0095851d8025608ca0095823080256090a0095824180256000600958159802560dbe0095800d80256122e009583f780256077a009584ad80256012a00a98131802a6051a00a9814a802a608f200a98243802a60152011783488045e034a011780ba8045e02ae0117840e8045e119a011781eb8045e02520117808b8069e0ce601a780d18069e015e049680d1c146c0347005f00d1c20d40347045f00d1c118c0347046700d1c0fcc0347090500d1c0bf4034702fb00d1c0fdc034701cd00d1c100c0347097d00d1c182c034704a300d1c2edc0347058100d1c12a403470a5700d1c0ab403470c2300d1c0bcc0347036700d1c014c03470111045f4045e0006011783488045e0a360117802f8045e106a0117822f8045e08c60117800a8045e120a011785bb8045e09060117817e8045e05660117808b8068e12fa01a383058068e095201a381568068e06ce0098808bc0acc022f0b77008bc0054022f0485008bc0694022f0175008bc055c022f08cd008bc0ebc022f0129008bc2374022f0691008bc256c022f0ac3008bc2b04022f0551008bc16bc022f011700d1c10640c0d00a985bb802a6002a00a98241802a60dbe00a980548068e000601a3800d8068e106a01a3822f8068e08c601a382338068e147601a382328068e08c201a3848b8068e0fde01a384ad8068e07e601a3859f8068e014a01a384828068e090a01a3817e8068e05f601a381598068e07fe01a3853d8068e0af601a382088068e081a01a380578068e0d1601a380be8068e055a01a380b68068e02d601a3808b8068e095201a3820d8068e05be01a382258068e087201a380e88068e00ba01a380818068e0bf201a386118068e1a3601a382c08068e173201a382468068e05b201a38046818c202fb0b5100bec171411b9011785bb8045e002a011782428045e15a6011785618045e00060117841a8045e08be011782318045e077a011781f98045e120a011782418045e05fa011781598045e055a011780b68045e0952011781b38045e00ba0117804c8045e0a36011785868045e07c6011780be8045e0c960117827c8045e07ea011781058045e046e011780fb816aa015f00030057c006c015f08350057c117c015f04630057c119c015f0b770057c0054015f0a3b0057c1194015f04610057c245c015f04850057c0bf4015f02fb0057c0acc015f084d0057c30ac015f0651056e402660206009984e1802660222065a804ac20d4012b045f004ac118c012b0467004ac256c012b03bd004ac0fcc012b06df004ac2414012b02fd004ac0bec012b0171004ac121c012b01a1004ac0b54012b03ff004ac29ec012b057b004ac2b0c012b040f004ac05a4012b0651004ac0744012b03a1004ac0e94012b05c5004ac30ac012b0ad3004ac1ed4012b075b004ac1c24012b02ad004ac1c1c012b068b004ac146c012b04a9004ac0b64012b0367004ac0164012b00af004ac1784012b0099004ac0254062500af808b802be015e01a384e18068e0cb601a38179814da02d3040d00b4c0ffc02d30ac300b4c256c02d30a7b00b4c0ef402d303f300b4c237402d3017500b4c2c6c02d30b5100b4c35b402d3016d00b4c05a40347019300d1c2b4c034704f900d1c0fd403470ca101054064e0836019385158064e145a019385748064e038605f880b4c237402d3095b00b4c29ec02d303ff00b4c0f5c02d303e300b4c05a40327097700c9c2c7c032703f500c9c10640327062f00c9c064c0c0901a1817e80686077a01a184ad8068602e201a181f9806860d2201a180d28068602ea01a180ab80686103a01a184668068607ae01a1809480686075e01a184bb80686033a01a1856180686158201a1858d8068607ea01a182d780686083201a18516806860512060680cec0fcc033b02fd00cec100c033b050b03f6405d611ba017584ad805d611aa0175858e805d602d6060a80b8c10dc02e30af300b8c2d1402e303e700b8c228c02e3081903894029616ee00a5800a80296147600a582328029608c200a5824280296090600a5817e80296000600a5817c80296003a00a5865181b7a009300150024c000c00930b770024c0bd4009300490052c0074014b0ba70052c1b7c014b0cc704924012606d6004985bb80126002a0049851d80126090a0049817e8012600060049815980126009200a58052805c602e201758004805d600360175836f805d6047e01758109805d6016e017582b0805d6006a01758243805d60526017581b2805d608f201758037805d600be01758163805d602ea019d8575806761636019d825880676034a019d822f824ea02eb02b300bac005402eb02fd00bac2ddc02eb048500bac08fc02eb003500bac28ec02eb046500bac118402eb000300bac24b402eb091300bac05d408bd) (ReplayFast.packedGroup 4 0x4ac2ddc012b0015004ac120c012b00d3004ac0484012b0365004ac1214012b023f004ac28ec012b0465004ac2414012b02fd004ac000c012b02b3004ac24cc012b0563004ac0b3c012b020d004ac080c012b0205004ac0254015303f70054c0b4401530c2d0054c102c015304090054c14bc015304a30054c2ed4015300e50054c02a4022f03f3008bc25f4022f060b008bc24bc022f07ed008bc05ac022f08d5008bc045c0317092d00c5c117c0317046300c5c12a40317036700c5c01740317078300c5c1cdc031704ab00c5c0b040317000900c5c290c0317017f00c5c26ec0317057500c5c07040317018b00d14045e16ee0117800a8045e0906011780698045e0242011781b28045e1476011782328045e120a011780018045e0566011783488045e02ae011786b68045e0aaa011785c58045e058e0117839b8045e13da011781b3812a2015300150054c30b401530b770054c120c015300d30054c048401530a3b0054c1194015304610054c2414015304850054c0bf4015302fb0054c000c015302b30054c24ec015309130054c117c015300210054c118c015304b10054c119c0153005f0054c2714015301190054c2ec4015302c10054c002401530aa70054c290c01530a410054c0f94015303c50054c2cb4015303f10054c2ba409b1009585bb80256002a0095824180256090a0095811f802560566009582b18025603fe0095810680256059e))
def a11 : List (Nat × Nat) := [(36,0xed66b1078827c082021), (74,0x6b107f03f41c20dc06c027c0fe0790388168082021), (76,0x71410007f03c816c09e03e01e00ec06e01a), (82,0xba40fd078838419e0c5048013c082021), (87,0x35019009f0308154082021), (180,0x8003f41e20d906b833c18a0a004f8274132084), (184,0x2000fd07c83c41b40c50500264128090), (186,0x7e833c14009f04e826410c084), (190,0x1b20d706783141780a004f8274134099), (201,0x4001fa0e506d031417e0bc05d02e013e094), (206,0x7142000fd07a03c41aa0a004e8250120084), (208,0x7142000fd078836019e0a004f8274132090)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1859b80306179200c182338030605ce00c18060806b6071601ad8338806b60da201ad853e80c4a008f04650023c0bf4008f02c10023c290c008f0a410023c2e2c008f06d90023c0fc4008f03e50023c0f14008f0ae90023c1864008f0a4b05224010e05ae004385bb8010e002a004382418010e01a6004380908010e06ca0043851d8010e08ca004384828010e0006004381598010e035a004380d78010e0952004381b38010e00ba004380d48010e0f06004380898010e09ba004380048010e008e00438021806c6171601b1841a806c60a3601b185bf82342035f000300d7c118c035f066f00d7c117c035f0691049d406b616ee01ad800a806b6147601ad8242806b605fa01ad8001806b6056601ad8577806b6030e01ad8258806b60a3601ad8560806b608be01ad8009806b612fa083080d4c0174138d01a385bb8068e002a01a382428068e090601a3811f8068e056601a3811c8068e009201a3837e8068e016e01a382438068e051e01a3823c8068e010e01a380b28068e0ac601a381028068e040601a381068068e126601a380558068e01a601a380908068e147601a382328068e08c201a3817e8068e05f601a380018068e125a01a384898068e08be01a381f98068e08c601a3804a8068e08ce01a380c58068e055201a380d1806a6176201a9808c806a6034e01a98258806a602c60cc480d3c017c0e3901a385bb8068e002a01a382418068e08f201a380698068e016e01a382438068e024201a381b28068e090a01a3811f8068e147601a382328068e120a01a380018068e056601a381608068e001201a380318068e148601a385208068e137601a3836c8068e038201a382588068e14ae0b6080c5c000c0317092d00c5c117c0317046300c5c2ddc0317001500c5c28ec0317046500c5c11840317091300c5c04840317036500c5c24140317048300c5c0acc0317055500c5c1544031702c700c5c0ab40317016d00c5c12a40317036700c5c271c0317009900c5c044c031704b100c5c1374031701c105214059606de016581b6805960242016581b28059616ee0165800a80596090a0165811f805961476016582328059608c2016584828059609060165817e805960006016581598059607fe016583348059604320165820880596125a016584898059608be016581f98059608c60165804a8059611ba0165856e805960aa20165816380596055a016580b68059602d6016582548059611aa016581b380596138e0165804c805960226016585af80596148604dc804ac0e9c012b03a502d54021e16ee0087800a8021e09060087837e8021e01a60087811c8021e051e008780908021e016e008782428021e047e0087851d8021e08ca008782308021e05fa0087817d8021e0006008781598021e012a0087816a8021e049200878043805961276016584898059608be0165834c8059608c601658233805960152016581f28059602ca018b83288062e03a2018b81d08062e0752018b83258062e16fe018b840f8062e0552018b82588062e0582018b802f8062e01ce018b83c382ec202cb0b7700b2c005402cb0a3b00b2c119402cb046100b2c000c02cb091300b2c0f9402cb02fd00b2c0ffc02cb021900b2c2b0402cb02b300b2c08e402cb048500b2c08fc02cb069900b2c24ec02cb045f00b2c092402cb028f00b2c02dc02cb08dd00b2c248c02cb016500c5c062c034708d500d1c055c03470d6d00d1c1544034703d900d1c0f6c034703dd00d1c05dc0347086500d1c105c03470aab00d1c1084034704fb00d1c207c0347026100d1c095c0347059100d1c2afc034701db056f4062e08c6018b80908062e16ee018b800a8062e1476018b82328062e120a018b82428062e0006018b81598062e118a018b80b98062e03e2018b82588062e0aa2018b84058062e0b0e018b80738062e0552018b82548062e0b62018b813f8062e04fa018b848f8062e13560a4080b2c0f9402cb016500c5c049c03170b0f02a84045e08c6011781b28045e002a011784828045e16ee0117851d8045e090a011781598045e02a60117826e8045e06b6011782548045e0ee201178504812c2015300030054c24ec0153045f0054c118c015304670054c0054015302fd0054c0ffc01530b770054c28ec015304650054c1184015309130054c086401530ac10054c120c015306fd0054c034c015301210054c0d94015302fb0054c2e2c015304ab0054c02ec015300a9008bc03cc022f00f5008bc054c022f0809008bc0da4022f0a4703a3402a618660a1e8043c0054010f02fd0043c0ffc010f00870054c256c0153021905604021e07e60087800a8021e05fa008781ff8021e05aa008780908021e016e008785bb8021e090a0087811f8021e1476008782328021e120a008782418021e0006008781598021e125a0087822f8021e08c600878043802a60a6200a980f0802a6199e00a980f1802a6042e00a9846e802a615ba00a980b7802a612f600a98500802a6058e00a98443802a60aa200a981ed802a607aa00a981ee802a611aa00a98258802a6055200a981d8802a601ce00a983c3802a60b3a00a985c5802a6095600a9848f802a60ece00a98254802a605ce00a9813c82aaa010f00030043c24b4010f045f0043c118c010f04670043c0054010f02fd0043c0ffc010f01210043c2ddc010f0a3b0043c1194010f09050043c1214010f02fb0043c0acc010f057d0043c1044010f040d0043c1a2c010f0a290043c30ac010f06510043c2374010f0add0043c1544010f02c70043c05b4010f04a90043c021c015300a905c54021e002a0087817e8021e05f6008780438045e010a011780018045e125a0117822f8045e16ee0117851d8045e08ca011782308045e0de6011784148045e0de2011785ac8045e07fe0117816a8045e06ca0117837a8045e09fa011784828045e090a011782418045e05660117826e8045e00ee011780798045e1b5a011784cb812c2015304650054c0b0401530a430054c290401530adf0054c0f140fa9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4384718010e09520043863b8010e059e004381018010e040a004381638010e0086009982a880266055a00988060c2ddc018300150060c12140183023f0060c0acc0183016502b74021e00920087837e8021e016e008782438021e0242008781b28021e16ee0087800a8021e090a0087811f8021e10260087827e8021e1476008782418021e05f6008780018021e0566008781478021e04720087823c8021e01a60087804380306015600c180b280306126600c182b180306059e00c1810680306040600c1810280306034600c18021803060a3e00c1802f8030601ce00c180d380306022600c1808680306023200c1808d80306133200c184c280306008e00c185d8803060b9a00c1826e8030614d2) (ReplayFast.packedGroup 2 0x10e05660043800a8010e05fa004385bb8010e090a004382418010e1002004385908010e02420043811f8010e1476004382328010e08c2004384828010e0006004381b68010e06de004383348010e0182004381188010e046a0043849d8010e12260043822f8010e0432004386828010e02b6004380c38010e08c6004382b08010e0742))))
def a12 : List (Nat × Nat) := [(33,0x1ac42000fd070827c0fe079038816c082021), (35,0x31b07141fa0ee06c03301900b6050027c13209004701c4082031), (67,0x3b59ac42020fd070827c082021), (74,0x1b80c505e028013a085), (84,0x1ac41e00e106c82a013e09c03f81e4082021), (139,0x2fc85e02800db06a027c13208404001fc0f205802080f8060021), (197,0x37813e09804b02380fe079038816c082021), (211,0xbf01fc0f20710370178082037), (212,0xbf02000fe07102d813c08203b), (215,0x18d01b009f04c810406c021)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa981b2802a6115200a98520802a601fe00a980b7833b201330003004cc006c01330835004cc117c01330463004cc119c01330b77004cc005401330483004cc027401330485004cc0acc013302fd004cc0ffc01330add004cc0b1c01330ac3004cc23740133011f004cc0dac01330a3b004cc119401330af3004cc08940133016f004cc268c01330887004cc33b401330bb7004cc146c013304ad004cc2904013304cf004cc0d7c013300cb03984011e077a0047837e8011e16ee0047800a8011e1476004782328011e09060047817e8011e0006004781598011e0ca2004782988011e185a004781d08011e074a004780d28011e0f6a0047816a8011e029e004786638011e15e60047810d8011e0dbe004785278011e02de004784498011e0036004780578011e0b66004781f78011e106a0047828d8011e0e0e004785208011e08be004781af8011e110a004780588054a008700490021c2ddc008700150021c28ec008704650021c1184008704850021c0bf4008700030021c0acc008700430023c1b7c008f09170023c1fbc008f03bd0023c25ec008f00990023c02a4008f06510023c30b4008f01a50023c2b0c008f0ac10023c2bcc008f0b750023c011c0b5100a9804c802a6000600a98021802a60dbe00a9800d802a6106a00a9822f802a616ee00a9800a802a6147600a98232802a608c200a983f7802a6122e00a981de802a6009200a9837e802a6090a00a98159802a602ea00a980ab802a61ada00a985c5802a6095600a981b0802a6015200bb8348802ee097200bb8258802ee07ce00bb8243802ee0b5200bb8636802ee095e00bb83728316201530b770054c005401530a3b0054c1194015300030054c010c015306df0054c006c015308350054c1184015307ef0054c0acc015309170054c0ef4015304850054c05d401530d6d0054c12ac015303610054c0124015306fd0054c2e2c0153097b0054c055c015300870054c2374015300990054c117c015304630054c0fcc015309050054c120c015302fd0054c0ffc01530af30054c15ec0153017d0054c1e5c015304870054c16a40153016d0054c0b1c015300bb0054c0714015304a90054c2124015304af0054c03840bd9009980018026600860099836f8026600360099841a8026608be00998231802660566009985bb80266002a0099851d8026608ca00998230802660fde0099848b80266077a009984bd8026607e6009982418026600920099837e80266013a0099800e80266120a009982428026605fa0099804180266012a009982d5802660b6a0099843c8026611ba009980ba8026602da009980ab802661ada00998254802660956009981b380266010e0099804c802a607fe00a98579802a60af600a98206802a60f2e00a98561802a607ea00a98243802a6058e00a985f9802a603ee00a983c1802a605d2020a804cc000c01330835004cc117c01330463004cc005401330905004cc0ef4013302b3004cc0fcc013305b5004cc05b4013304a9004cc0d9c01330b77004cc28ec01330465004cc1214013302fd004cc025401330175004cc35b401330b8b004cc055c013305ab004cc119c0133046b004cc11bc013304b9004cc0624013303d7004cc31cc013301fd02cf4021e14f60087809482332010703bd0041c25ec010702fd0041c100c01070ac10041c056c010700830043c14c4010f0a7b0043c05d4010f012904664020e046e008382318020e08ce008382358020e08de0083803f8020e08f2008380418021e18ca008781f18021e18e6008782588021e00be0c748041c0ef40107097b0041c100c01070ac10041c056c010702370041c0fcc01070b750041c147401070add0041c0fd40107017d0041c05b40325007f81de801fe12f6007f8201801fe1582007f8561801fe046e007f81f9801fe008e007f85ba801fe15ba007f81fa801fe037e01928023c31a418c9004380248010e0dfa0043837a8010e09fa004385bb8010e002a0043851d8010e08ca004382308010e090a004382418010e05fa004380018010e05660043811f8010e016e004382438010e06ca004380908010e010e004384008010e1642004380218011e08f20047803f8011e0462004785638011e046a004784898011e0432004786828011e02b6004782b08011e0742004784718011e0406004781028011e0402004782898011e171a0047847f8011e14d6004780e28011e0b5e004784678011e0846004781cd8011e008e008386338020e0512008383158020e196e0286803fc0acc00ff0015003fc0bf400ff0b77003fc121400ff0483003fc200400ff0b21003fc02dc00ff023f003fc28ec00ff0465003fc118400ff0003003fc15bc00ff05ad003fc115400ff02cf003fc080c00ff01ff003fc017400ff093b003fc244c00ff045f003fc086400ff0463003fc2b0400ff0467003fc09d400ff080b003fc2edc00ff085b003fc22ac00ff0539003fc31dc00ff04cf003fc0b1c00ff01c5003fc0b9c00ff0a4303984017607e6005d804a8017610f20b8c8021c0acc008700150021c0bf400870b770021c1214008704830021c200400870b210021c08fc008706fd0021c010c00bb007f002ec16b400bb005d0041c0fcc010700950041c21e41719005d85bb80176002a005d824180176090a005d811f801760566005d817e801761002005d8590801760dfa005d80218017600fe005d82d68017603fe005d8106801760ade005d8069801760242005d81b2801761476005d82328017608c2005d84828017605f6005d8001801761276005d8489801760152005d822f801760432005d81f28017608c6005d85608017608ce005d840580176176e005d8615801760952005d863b80176176a005d834f8017600ba008380728020e117a0083839b8020e0236008381608020e14820083850f8020e07e2008381718020e10f20083868c80fd200ff0015003fc0bf400ff02fb003fc000c00ff0231003fc2b1c00ff0235003fc1a2c00ff0b47003fc01fc01070083004cc004c0625) (ReplayFast.packedGroup 3 0x3ff004cc2b0c01330add004cc0b1c013300990054c02dc015302190054c33ec015302210054c121c01530b030054c2b04015303650054c05bc0153014b0054c268c01530ced0054c2f9c015303f50054c2904015301f10054c10640153041b0054c0b7c0153006f0054c161c0153070b0054c01dc015300e10054c17f401530bb10054c3454015301c50054c1f14101d009985bb80266002a00998242802660092009980218026608ee009981b5802660dfa0099808f80266008e009981598026605fa009981ff8026615ba009981638026615860099846e802660dea0099827e8026614760099823280266120a0099817d8026600060099836f8026600360099841a80266013200a98243802a600c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9846e802a602de00a98114802a6124600a98324802a60ac600a982d2802a603fe00a981418161a01330b77004cc005401330485004cc012401330043004cc11dc0133036b004cc1bf40133011f004cc011c013308dd004cc0ef4013304fd004cc0cfc013306f5004cc28ec01330465004cc120c013302fd004cc0bec01330003004cc0acc0133) (ReplayFast.packedGroup 0 0x2a6047e))))
def a13 : List (Nat × Nat) := [(33,0xed66b107e827c082021), (35,0x1ac41f80f004f82741320850400104078021), (46,0x2000fd07083701a80d1067831414009d), (63,0x10007f83f41e00dd067832018a0a004f8274132090), (65,0xed66362fc87142000fd07803801ba0cf050027c13a09904802000e2041), (67,0x1b40c9050026412c087), (76,0x3b59ac41b209f04e8264082021), (84,0x1f80f807803841b60d8067830014009f04e826410804f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc18616830a201770467005dc1bd4017704fd005dc0bec017700e1005dc286c017704cf005dc320401770bb1005dc12a4017706510477402a6008600a9823b802a6000600a98023802a6124a00a98243802a6071e00a981b2802a616ee00a9800a802a6147600a98232802a608c200a9848b802a60dbe00a9849d802a608be00a98489802a6009200a9837e802a6023e00a981b5802a6090a00a98241802a605fa00a9817d802a6056600a98257802a601aa00a98058802a600de00a98054802ee01c200bb8079802ee020e00bb8089802ee0b4a00bb823c802ee143600bb83bc802ee100200bb85a682302016300030058c24ec0163045f0058c2ddc016300150058c28ec016304650058c1184016309130058c0acc016302c70058c2c340fb100a985bb802a6002a00a98241802a601aa00a9808f802a606d600a9827e802a6120a00a9851d802a6090a00a9817d802a6056600a98037802a601c200a98079802a6020e00a9850d802a6013200a98586802a6096200a98519802a6017e00a983fb8308201330463004cc119c013301bf004cc070c013304a9004cc32040961004780218011e08ee004780248011e0dfa0047837a8011e09fa004785bb8011e002a0047851d8011e08ca004782308011e090a004782418011e05fa0047817d8011e0006004781598011e008e00998496802660fde0099822f802660dbe0099823180266047e0099805b8026608ce0099824380266013200a98328802a60a6200a98616802a603a200a981d2802a6075200a985aa802a60eb600a98267802a600b600a98160802a6148600a98520802a607de00a982a1802a609c600a980c28151200b70463002dc005400b70905002dc12a400b70467002dc0bf400b702fb002dc30ac00b7038f002dc0d9400b7011f002dc0dac00b70b77002dc28ec00b70485002dc120c00b702b3002dc2ec400b700e1002dc03d400b70109002dc01bc00b70c79002dc190c00b702c7002dc016c01530cb30054c12bc015309890054c0544015306690054c05840aa9009985bb80266002a0099851d8026608ca0099823080266000600998023802660fde0099836f80266016e009982438026606ca009984968026608be009982318026608ce0099824280266047e00998024802660dfa009980218026608ee0099808f80266120a009982418026605fa0099817d8026605660099846e80266013200a98031802a6148600a98057802a60d9200a9846a802a6095200a9804e802a60b4a00a9823c802a6100200a9834b802a601a600a9856e802a616be00a980e0802a616ba00a9840b802a618560bb4804ec0b04013b01c5004ec297c1375009985bb80266002a0099851d8026608ca0099823080266000600998023802660fde0099836f80266016e009982438026606ca0099824280266047e009984968026608be009982318026600920099837e8026600860099823b80266023e009981b58026609fa009984828026609060099817d802660132009d81f58027607de009d825480276095a009d806580276013a00a98070802a6020e00a9850d802a60e1e00a9805983572013b0b77004ec0054013b0485004ec2374013b02b3004ec01bc013b0c79004ec0b1c013b0d13004ec1554013b015d046a4026616ee0099800a80266090a0099846e802661476009982328026608c20099800180266008e009983f7802660dbe0099805b80266090e009981b280266047e009984968026608be00998024802660dfa009980218026608ee0099808f8026606d6009984828026609060099817e802660566009980308026600de009981638026615ba009986628026612fa0c788030c237400c304870030c08fc00c304630030c204c00c306f50030c1bcc00c306f10030c13f400c302fb0030c038400c301070030c044c00c30a1b0030c133c00c30061004cc12c40133098f004cc3314013304a9004cc0b1c013301c3004cc250c08f1006180838018601e60061824380186071e006182338018609fa0061864080186146600618254801860ef2006180b68018608f2006180df81aea008f00490023c1bf4008f00430023c11dc008f011f0023c0dac008f06f50023c13f4008f0b770023c0054008f0a3b0023c1194008f04830023c0bec008f00030023c0acc008f03bd0023c011c00c300990030c1a4400c300a90030c1b7c00c3001b0030c027400c308350030c146c00c300610058c0f9c0163051d0058c2074016302a90058c2354016300af0058c0624016300e10058c286c016304cf0058c22ec016307750058c17340163079f0058c032c016306eb0058c12ac016304ad0058c0e14016309150058c1b040163091f0188402be08ca00af8521802be148200af85c5802be07de00af809e818a200c300a90030c1b7c00c3001b0030c026400c306910030c012400c300430030c11dc00c3036b0030c1bf400c3011f0030c011c00c303bd0030c2ddc00c300150030c28ec00c304650030c241400c304850030c0bf400c302fb0030c000c00c302b30030c0184015f01890057c0b04015f0a430057c2904015f0b8b0057c2cb4015f03c50057c0fbc015f03e50057c292c015f0ae90057c0f7c015f040902f9402a6013200a985bb802a6002a00a98242802a6009200a98021802a608ee00a981b5802a60dfa00a9808f802a6008e00a9846e802a6077a00a9851d802a608ca00a9817e802a605f600a98001802a6056600a9811f802a6016e00a98243802a606ca00a98054802be02d600af867f802be11aa00af80ab802be1ada00af840e802be0aaa00af85c5802be18da00af8163802be00de00af834b831ba015302b30054c2ddc015300150054c120c015304850054c0dac015306fd0054c047c015300470054c02dc015300a90057c0d94015f023f0057c2374015f06f50057c28ec015f04650057c0bf4015f02fb0057c000c015f05510057c33b4015f06bb0057c056c015f0a410057c0b1c015f0b030057c2b04015f006f0057c158c015f01cf0057c0b3c17f5) (ReplayFast.packedGroup 4 0x4385bb8010e002a0043851d8010e08ca004382308010e090a004382418010e05fa0043817d8010e0006004381598010e00920043837e8010e00860047823b8011e06d60047808f8011e008e005b849d8016e1226005b84928016e122e005b822f8016e090e005b836f8016e08c6005b81b28016e071e005b811f8016e08ce005b802d802a600c600a98521802a6148200a985c5802a6015200bb82d2802ee08f200bb8400802ee18b600bb8060802ee01a600bb8615802ee176e00bb85da802ee118200bb808e802ee0ef200bb837d802ee170600bb807182842015301510054c0b04015301c50054c297c0153009d0054c07441a2d005b80018016e008e005b849d8016e08be005b82318016e08ce005b85bb8016e002a005b82428016e1476005b82328016e08c2005b848b8016e0dbe005b811f8016e124a005b82438016e06ca005b84898016e0092005b837e8016e0086005b823b8016e023e005b81b58016e0906005b817e8016e05f6005b81598016e0152005b805d8016e0b4a005b823c8016e1002005b862d8016e01a6005b80608016e1762005b802d803fe01c200ff80c3803fe02a60ac08060c08341a5d00bb85bb802ee002a00bb8242802ee02a200bb811f802ee06ca00bb8231802ee023e00bb81b5802ee120a00bb851d802ee090600bb817e802ee056600bb80e2802ee161a00bb82aa802ee0a9e00bb8258802ee02b600bb80ab802ee18e200bb834c802ee017600c1863c8030611de))
def a14 : List (Nat × Nat) := [(33,0x76b358827c082021), (48,0xed66b132f18d8bf21c50a083e01c20cf05e028013e09d04202000fa07102780f0070030), (76,0x3819978c6c5f90e285041fe0f805f827c10007d0388190078038), (78,0x7f837819e0af050027c108031), (87,0x18d813a09004581c4082031), (88,0x15c09f04e010407e021), (96,0x4001c20de0678334140099)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f3003fc0f9c00ff03bd003fc1ff400ff0af3003fc156400ff007f007fc1e4401ff0897055c4035605d600d580658035600b600d585bb80356002a00d5851d8035608ca00d5823080356120a00d5824280356090600d5800180356056600d581b280356024200d5807f8035608ce00d583f3803560fb600d583d68035614d600d5808480356095e00d582588035601aa0119808c804761636011d80df804760952011d863c8047606ce011d81a88047600f6011d8070804760e62011d842c804760b9e011d8691804760daa011d805980476059a011d85068047618be0916808cc2ddc02330015008cc120c023300d5008cc11ac0233046f008cc131c023307ad008cc1214023302b3008cc1f6c02330a6b008cc1f9c02330121008cc0bac023300cb008cc28ec02330465008cc1184023302fd008cc000c023307ef008cc244c02330955008cc129c023303f3008cc2b44023309f3008cc0344023300e1063c4043608ce010d82358043608de010d826380436002a010d84828043616ee010d8242804360906010d8001804360566010d841a80436125a010d800d80436000e010d858d8043612aa010d8253804361916010d80df8043615a2010d84fb812a20213046b0084c11bc021304c70084c0054021307ad0084c1fa4021307db0084c2ddc021304830084c1f9c021304850084c000c021302b30084c117c021308350084c24b40213093b0084c006c021303bd0084c318c021301750084c2554021304a70084c0b34021302370084c20e402130d6d0084c2b44021306d50084c19dc021304cf02f7403fe024200ff81b2803fe00b600ff85bb803fe002a00ff8242803fe090600ff817e803fe000600ff8159803fe08c600ff8336803fe08be00ff806a803fe125a00ff849d803fe077a00ff81f9803fe019e00ff8068803fe0ce200ff83ed803fe0f5a00ff8535803fe02ea00ff862f803fe1ada00ff811b803fe107200ff8536801ba01a3016d0068c25f401a301bf0068c171417d100cf80018033e08c600cf822f8033e127600cf81f98033e125a00cf81de8033e16ee00cf800a8033e090600cf83368033e106a00cf80038033e013e00cf806a8033e024200cf81b28033e090a00cf817e8033e056600cf81b38033e0f0600cf83988033e0e6a00cf833b8033e05ce00cf815d8033e0dc600cf86b68033e0d4a01748065c2ddc019700150065c1214019702430065c120c019702fd0065c0acc0197028f0065c200401970b210065c032c019f045f0067c118c019f04670067c1f6c019f08510067c1fc4019f0b8d049c4032e056600cb800a8032e05fa00cb85bb8032e090a00cb81478032e090600cb84008032e164200cb81218032e000600cb84968032e127600cb803f8032e00ba0c8c8058c2ddc016300150058c1214016302430058c010c0163005b0058c241401630a3b0058c120c016300030058c0acc016300470058c121c016309250058c331c016300b10065c119c019707db0065c1eb401970bdf0065c29ac019701bf0065c12a4019700cb0067c0354019f00cf0068c034401ff04af007fc283401ff045f007fc006c106900cb85bb8032e002a00cb82428032e0fb600cb846e8032e0f5a00cb82418032e0fce00cb82358032e000600cb84928032e198e00cb808f8032e06d600cb802d8032e05d600cb851d8032e08ca00cb82308032e056600cb805d8032e095e00cb82588032e18f200cb81af8032e00f600cb80708032e0e6200cb84c98032e019200cb836a8032e092600cb81648032e1b5600cb83f78032e077a00cb81f38032e134600cb83de82b0201770b77005dc005401770485005dc237401770003005dc249401770cc7005dc047c0177036b005dc0acc0177045f005dc20d40177092d005dc006c017703bd005dc0f9c017707bd005dc2b040177016f005dc268c01770ced005dc124c01770881005dc19e401770731005dc0014017703590408402c616ee00b18001802c6124a00b1800a802c6198e00b18159802c608c600b18336802c608be00b18496802c6077a00b181f3802c60f7a00b18058802ee06be00bb8337802ee03860b0c8058c000c0163045f0058c24b4016303bd0058c2ddc016300150058c120c016308350058c027c0163001b0058c03540163011f0058c0dac016302fd0058c0bec016302b30058c01bc016307310058c01dc016300e10058c0324016300bf0058c032c016300c50058c276c016304d50058c19e4016304470058c112c016301cd0058c0fbc15c10047808f8011e06d60047802d8011e16ee0047800a8011e1476004782418011e0006004781b28011e008e00b18037802c601c200b18054802c608ce00b18024802c601aa00b18067802c601a200b18257802c6141a00b1822f802c6003608348054c0054015302fb0054c047c01530b770054c120c0153036b0054c0d940153006f0054c038401530a1b0054c041c015300770054c0e3c015300030054c118c0153066d0054c117c015300d50054c2164015308350054c006c015306cf0054c001c0153071b0054c276c015306d30054c1fdc1139005b85bb8016e002a005b82428016e0006005b81598016e058e005b80588016e17be005b82338016e08c6005b83d08016e08be005b8586824b2008f03650023c047c008f036b0023c2ddc008f00150023c28ec008f04850023c120c008f00030023c0acc008f006f0023c0384008f0047002dc119c00b707db002dc012400b700d5002dc12bc00b7045f002dc24b400b70cfd049d401260fce00498534801260b9a0049806481b52008f036b0023c0d94008f011f0023c2ddc008f006f0023c0384008f00770023c0bd4008f00150023c1214008f04830023c0bf4008f02fb0023c000c008f02b30023c118c008f066d0023c117c008f00d50023c2164008f08350023c24b4008f093b0023c027c008f06cf0023c001c008f071b0023c276c008f05cd0023c1b4c008f02bb0023c25c4008f02e70023c19e4008f03ef0023c1a94008f08dd0023c33fc19d9) (ReplayFast.packedGroup 3 0xd5824980356095a00d582588035606be08d28054c0bd4015300b10054c010c0153005b0054c0bac01530b770054c0054015304850054c120c015302fd0054c000c015302b30054c118c0153045f0054c20d40153082f0054c121c015305a50054c011c015300a9006ac200415b500b18175802c6008600b185bb802c6002a00b1851d802c608ca00b18230802c6090a00b1817e802c6000600b18159802c6048600b180588035608ee00d580658035601aa00ff8243803fe124a00ff821b803fe051600ff84bc803fe00fe00ff8496803fe14c600ff822f803fe159200ff8231803fe08ce00ff83d6803fe158200ff85a0803fe157e00ff864e803fe19560cb0803fc0a2c00ff0437003fc25e400ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47851d8011e08ca004782308011e090a004780018011e05660047817a8011e0152004782338011e08d6004783f38011e0fb6004783d68011e11ba004785618011e008e00bb8243802ee124a00bb8663802ee105e00bb805d803561a4e00d5841a803560fde00d581f380356077a00d583de80356158200d580b780356134600d5867680356110e) (ReplayFast.packedGroup 1 0x4785bb8011e002a004782418011e01620047823c8011e01a6004786568011e00860047802d8011e05d6))))
def a15 : List (Nat × Nat) := [(35,0x3b582b813e07d0388104060021), (36,0x1ac0cba1c50b802000fa07903881b809e030), (45,0xd600ae04f810407e021), (63,0x3fc1fa0f9078033c18a0a004f8274132090), (88,0x3b583fc15c09f0388104060021), (101,0x35803fc1fa0f0070827c082021), (103,0x18d01fa0ae04f81e40e204101f00ec060021), (104,0x7f833c18a0bc05d828013e09d), (132,0x1ac0cba5f807e838013e080038810407c021), (134,0x31a97401fe0e006a027c108080037019008203801800bc042004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9050058c28ec016302fd0058c0acc016300b70058c2e34016304870058c2cbc016303650058c0484016302c70058c0704016301c50058c06f4016304b10058c31e4016304790058c1e4c016304a90058c039c016300e10058c044c016303670058c28dc016307370058c1a9c01630bc9034d4027e008e009f81758027e0086009f85bb8027e002a009f82428027e0906009f817e8027e0006009f81598027e08be009f841a8027e125a009f849d8027e0036009f81de8027e0162009f80628027e08f2009f84cf8027e195a009f802f8027e0166009f81f98027e12b6009f80848027e0176009f83388027e013e00bf8243802fe07ce00bf8579802fe034a00bf840e805d2013f0367004fc000c013f045f004fc24ec013f092d004fc256c013f0cad004fc0ef4013f0b77004fc0054013f0483004fc20d4013f009f005fc006c017f0485005fc0bf4017f02b3005fc0d94017f0783005fc1374017f0677005fc044c017f03e5005fc35b4017f01a9005fc05d4017f0663005fc30b4017f068f005fc2dd40a0900b3823c802ce195a00b38175802ce090600b384cf802ce013e00b3823b802ce105e00b380598121a00bf0b77002fc005400bf0485002fc0acc00bf02c7002fc017c017f0b0d005fc2f7c017f04670337402ce06ca00b381b5802ce05d600b38241802ce05f600b38037802ce0e6200b38070802ce019200b3805f802ce14d200b382e7802ce0da600b38059835ea018b01510062c090c018b01c50062c1554018b054f0062c056c018b01570062c05bc018b016b0062c2b04018b0c2d046a402c6000600b1849d802c6125a00b1841a802c616ee00b1800a802c6090a00b18023802c602a200b1815f802c605d600b18021802c605fa00b1817d802c6056600b1811f802c6016e00b18243802c6024200b18041802c6058e00b180588031607e600c584ad80316046a00c5845b80316012a00c580bd8031619ee00c5867e80316158200c586b180316039a00c58637834ca01630b770058c0054016304830058c011c016302b30058c1214016301510058c000c0163092d0058c24ec0163023f0058c020c016301c50058c11e4016300d30058c0b1c016300b70058c121c016301210058c0d94016308350058c027c016302eb0058c0bf4016304770058c1b34016305a50058c0dac016308010058c316c0163006f0058c1cc4016300c506b04020e13fa0083835d8020e0aaa008380b78020e02b6008380ab8020e15820083861682352008f00430023c2ddc008f00150023c1214008f04830023c000c008f02b30023c016c008f00b10023c11e4008f0cad0023c011c010704770041c033c010704670041c1f9c010707db0041c1fa4010707ad0041c1f24010707e10041c2b0c010700d50041c03d4010700ff0041c020c022f0925008bc0f9c022f095b008bc0ef4022f07bd05604020e002a008380218020e019e008382338020e0f5a008385bb8020e090a008383ed8020e05660083802d8020e01620083823c8020e0906008383f38020e0fd2008383e48020e0fc2008385618020e195a008380238020e08ee0083806a8020e01ea0083807f8020e16360083851d8020e095e0083846e8020e05d60083817e8020e0006008382438020e0b520083808b8020e07e6008384ad8020e077a008380ba8020e18be008380418046615820119805d804660b56011980ec8046617e6011980fe8046603ee01198105804660f9a0538808bc0d94022f046b008bc11bc022f04c7008bc2ddc022f0015008bc120c022f00d3008bc32b4022f0a3b008bc1194022f0461008bc000c022f0917008bc2554022f04a7008bc2b44022f0b73008bc2da4022f00e1008bc12c4022f006f008bc1374022f01bb008bc0da4063d00ff8233803fe08d600ff8237803fe16ee00ff800a803fe090600ff836d803fe147600ff8257803fe098e00ff8242803fe11ba00ff8069803fe195a00ff8232803fe08c200ff8482803fe000600ff8159803fe0fde00ff84aa803fe094e00ff8568803fe0e7200ff8414803fe16b600ff85f2803fe0e5e00ff8506803fe16da00ff85b5803fe095200ff84c8812c201eb0043007ac02c401eb0479007ac32b401eb0047007ac11dc01eb00cf007ac119c01eb00d5007ac2ddc01eb0015007ac121401eb07ad007ac2b0c01eb0851007ac1f6c01eb0483007ac034c01eb005b007ac11c401eb02fd007ac0acc01eb00b7007ac2e3401eb0487007ac1a4c01eb02d5007ac03fc01eb09ff007ac086401eb048b007ac2b0401eb0a69007ac038401eb00f5008b403fe16ee00ff800a803fe090a00ff8233803fe0f5a00ff8561803fe056600ff83ed803fe10a200ff817e803fe171a00ff8349803fe05aa00ff81b2803fe147600ff8656803fe01aa00ff8257803fe08d600ff8237803fe0f9200ff824a803fe11ba00ff83f4803fe090600ff83f3803fe01a600ff802d803fe08ca00ff8230803fe120a00ff8001803fe122600ff85ef803fe01fe01198254804660b620119826e8046602c6011984438046600f6011980708046601e6011980c580466055a011980b78046617c6011985f78046617920498807fc08d401ff03f3007fc0b5401ff016d007fc264401ff05b5007fc154401ff04b1007fc0f7401ff02a9007fc104401ff00e7007fc2b0401ff0787007fc09e401ff05cd007fc0b9c155500d5802d8035616ee00d5800a80356090a00d5817e8035605f600d5800180356056600d5822f80356021200d58496803560152093a8067c011c019f04770067c02c4019f04790067c32b4019f00430067c016c019f0b770067c0054019f04850067c0bf4019f02fb0067c000c019f02b30067c118c019f045f0067c24b4019f093b0067c256c019f03bd0067c0fcc019f00a90067c0424019f00bb0067c19c4019f00cf006ac121c01ab03e7006ac2bcc01ab01a5006ac207402e900bb80b6802ee12fa00bb82e2802ee158600bb8560802ee11ba00bb80ad81542015303f30054c22dc015302350054c025419fd) (ReplayFast.packedGroup 4 0x16300430058c0acc016300150058c2ddc016304850058c000c0163045f0058c24ec0163092d0058c03140163005b0058c090c016308350058c005c016304830058c0bf4016302fb0058c02dc016300a90058c121c016304770058c2e9c016303650058c0dac0163006f0058c01d4016300770058c041c0163009f0058c237401630cf50058c33fc01630cfb0058c33b4016308870058c1544016301570058c33f4016306790058c117c016304670058c19b4016300070058c223c0163082d0058c1174016306710058c2fb4016307bf0058c19bc016307810058c0374016307570058c13d4016306410058c309408b1009f80a780692008f00430023c0054008f09050023c2ddc008f0a3b0023c120c008f02eb0023c011c013f009f0058c118c016304670058c11ac016307c90058c11bc016304c70058c02c4017f00b3005fc0b1c017f01c1005fc0714017f01bd005fc12c4017f0479005fc2e8c017f04a9005fc1914017f06db005fc044c017f06ff005fc2fe4017f06a7005fc06a4017f09c5060d402ce002a00b383d6802ce0fb600b385bb802ce147600b38232802ce08c200b38242802ce000600b38159802ce17be00b3858d8244a01630b770058c0054016304850058c011c016300430058c027c016304630058c119c016308510058c2b140163046b0058c11bc016307c90058c1eb4016307e90058c1f6c016304830058c1f9c0163))
def a16 : List (Nat × Nat) := [(35,0xed609f0388104060021), (47,0x358027c13a09903f810407e021), (65,0x1c5070837817c0a004f827413208e), (79,0xe283f01f00a004f8274132085), (84,0x3f41c20cf062830015c0a004f8274132045), (88,0x3b597e01fe0e104f8104060021), (89,0xd6065d05f027c082021), (93,0xda06783141780bb050027c13a099), (98,0xe283fc19e0af050027c13a099)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8159800f6002a003d817e800f616ee003d8242800f60006003d849d800f601a2003d8021800f6125a003d8062800f600b6003d8121800f605ee003d841a800f60036003d8241800f605f6003d814d800f60ca2003d8298800f6185a003d8347800f60fb6003d83d9800f603a2003d81d0800f6034a003d806a800f60b8a003d868f800f60a1a003d8560800f6098e003d84aa800f608ce003d8564800f60f6a003d8207800f605f2003d8033800f6055a003d835c800f6094e003d8568800f60cda003d8337800f60a6e003d841d800f601a6003d81a8800f605e6003d802b8014a000b00b10002c010c000b02b30002c0054000b0b770002c1214000b00030002c117c000b093b0002c24b4000b00c50002c016c000b02430002c0ef4000b08350002c006c000b00470002c120c000b04770002c0dac000b00bf0002c0f9c000b07bd0002c01d4000b02f90002c01ac000b00f50002c2374000b00d90002c2b04000b003d0002c05bc000b09a30002c11ac000b07e10002c1f94000b0ced0002c1fc4000b046f0002c124c000b06790002c0894000b00ff0002c322c000b00cd0002c001401bb0557006ec19dc01bb06b9006ec0a7c0d8500d981f38036605fa00d9817d80366039a00d981ff80366039600d9829a80366175e00d9812881c4a007b0b77001ec0054007b0483001ec000c007b045f001ec20d4007b02b3001ec1214007b093b001ec24b4007b00c5001ec119c007b066d001ec001c007b08dd001ec0f9c007b03bd001ec1ef4007b0243001ec006c007b02fd001ec2c6c007b0a6b001ec2b04007b01bf001ec05bc007b09a3001ec33b4007b0551001ec19e4007b02a9001ec055c007b08d5001ec0a84007b003d006cc036401bb00dd0084c033c021308a50084c2b9c0213058f0084c03fc02130c310084c3034113900ff811282452007b0467001ec19c4007b06e3001ec19bc007b0351001ec19b4007b036b001ec203c007b09ef001ec2794007b003d007fc013c01ff0057007fc0d2401ff0757007fc190401ff077b007fc21840e4d00f5833a803d605fa00f5814d803d60ca200f58298803d6185a00f58347803d60fb600f583d9803d6074200f581d2803d6181e00f5868f803d6098e00f584aa803d608ce00f583da803d60eb600f58252803d60d7200f58253803d615a200f58336803d60cde00f58338803d6107600f584f2803d606a200f585a98227200eb0003003ac117c00eb092d003ac0f9c00eb093b003ac0ef400eb02b3003ac1ef400eb0015003ac2ddc00eb0485003ac031400eb005b003ac090c00eb0835003ac006c00eb00d5003ac237400eb0075007ac11ac01eb0851007ac1eb401eb046f007ac2b2401eb0ac1007ac131c01eb09a3007ac129c01eb07f1007ac21d401eb0211007ac089401eb024f007ac254c01eb091502f8401d616ee0075800a801d6090a0075846e801d606d600758159801d600060075822f801d6127600758496801d6018a00758121801d6106a00758241801d608ce00758336801d6000e0075807a801d6163600758535801d61582007580df801d60cde007580b7801d60ce200758322801d619da007582a8801d600ea00ff803b803fe00f600ff833c803fe0f7e00ff80ab803fe101a00ff83ab803fe0c8200ff8430803fe12a200ff81508235201eb0003007ac20d401eb001b007ac24ec01eb092d007ac2ddc01eb0015007ac120c01eb02fd007ac0acc01eb03ff007ac25f401eb0021007ac1cec01eb00c9007ac19c401eb0077032240356000600d5841a80356003600d5849d80356125a00d585bb80356002a00d582418035605fa00d5815980356053600d58328803560a6200d58347803560fb600d583d980356074200d581d2803561a3e00d582638035612aa00d58233803560f6a00d583ad803560d7200d582538035615a200d58336803560cde00d5833880356107600d581af827da017f0477005fc0dac017f00b1005fc010c017f02b3005fc0054017f0b77005fc1214017f0003005fc117c017f093b005fc24b4017f00c5005fc016c017f0835005fc004c017f001b005fc2414017f0a3b005fc120c017f0487005fc2e9c017f009f005fc0d94017f006f005fc01dc017f007b005fc03cc017f00c9005fc2c6c017f0a6b005fc06fc017f00bf006ac11ac01ab07e9006ac1f8401ab046f006ac131c01ab0955006ac129c01ab0ad1006ac035401eb083b007ac1a1c01eb0a55007ac0c9401eb0abb007ac1eac141900d5800180356106a00d5800d8035608d600d582378035612aa00d585688035616ee00d5800a80356090600d58645803560d7200d5826380356094e00d5824280356125a00d5815980356127600d580628035606d600d581b28035600de00d5803b80356019200d5858d80356037e00d5853580356020e00d580798035600f600d5803c80356120a00d5851d8035601a600d5825480356021a00d583438035614aa00d584ee80356141a00d586918357201a7066d0069c21540cdd00bf8062802fe00ee00bf8064802fe163600bf80df802fe14d600bf8083802fe01e600bf803c802fe00e600bf846e802fe071e00bf81b2802fe06d600bf8121802fe077a00bf822f802fe08ce00bf8336802fe000e00bf805f8034e0cde00d3806c8034e01ba00d383388034e06a200d384fd8034e010a00d382378034e0d1a00d3806980356158200d5858e8035602b600d586b680356010e00d583cd803560cee00d5833580356017a06a28069c0b5c01a7016f0069c268c01a708030069c33b401a704d50069c129c01a706790069c03341ab9008581b58021605fa0085817d802161916008584aa80216113a00858365802160a0e008583fd802160706008580428034e12e604cc8067c21d4019f09610067c129c019f06890067c131c0d1900c9817e8032605f600c980e68032612fa0d70805fc119c017f0077005fc2374017f0243005fc0ef4017f0b1b005fc29ac017f01bf005fc29b4017f080f005fc35b4017f0ced005fc05bc1639) (ReplayFast.packedGroup 3 0xb7000fc02a4013d000580018001608be00058496800161276000581de80016106a0005800d80016008e000580218001616ee0005800a80016090a0005817e8001605660005812180016018a0005802d800160162000580028007e07e6001f84ad8007e01a2001f801e8007e11ba001f80ba8007e0736001f80ab8007e1ada001f80438007e0aa2001f82aa8007e0cee001f81568007e0386001f80338007e0666001f81958007e066e001f80358007e06a2001f800f801d606ce08048033c256c00cf01750033c055c00cf00870033c0ef400cf02fd0033c0a3400cf01710033c068400cf0067003ac0ffc0af5006b817e801ae05f6006b84ab801ae0672006b80408123200cf02fd0033c05a40341))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x679003ac0b6400eb0413003ac1fec00eb0975003ac2ffc00eb01b7003ac033400eb02c3003ac0ca400eb0331003ac26dc09a9003d8242800f611ba003d817e800f605f6003d811f800f619fe003d867d800f60106003d8443816c2003f0003000fc24ec003f092d000fc2ddc003f0015000fc1214003f02fd000fc0bec003f02b3000fc0354003f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8dd003ac32b400eb03bd003ac0bf400eb02fb003ac145c00eb016d003ac1d3400eb03eb003ac02ec00eb0991003ac214c00eb0ced003ac16d400eb0be7003ac0edc00eb) (ReplayFast.packedGroup 0 0xeb0365003ac0dac00eb))))))
def a17 : List (Nat × Nat) := [(2,0x1dacbf00ff04f8104060021), (15,0x6b02e802b813e0850400104060021), (30,0x38a0fe070830015c0a004f8274132084), (51,0xe283fc1fa0f1070033c14009f04e8264120084), (53,0x1c5078038019008a04201c00c000a), (58,0x5f80e285f026c0e006f033c17e0bb057028013e09d04c824010807f03e81e40c0041), (66,0xd5e5d00e285f01c008003e81e40d4066030015808201c), (100,0x1c509703801aa0ae050027c13a084030013c07c030), (103,0x7141e00e003801a80cc060), (105,0x75638198d0aa812e05b02b80dc06401f00c001c004), (127,0x1f20c90548280132094)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f85bb8017e002a005f82418017e002e005f823c8017e01be005f805b8017e173e005f82438017e06ca005f80218017e0002005f82318017e08ce005f80598017e058e005f82428017e0f5a005f85618017e0fb6005f846e8017e08d6005f82378017e0f92005f83f48017e008e005f851d8017e08ca005f82308017e05fa005f80018017e0566005f80b68017e1322005f82a88017e0962005f81548017e01ce005f800d8017e08ee005f80528017e10ea005f834d8017e16c2005f81aa81cda003700e7000dc120c003700df000dc0d9400370467000dc11ac0037046f000dc241400370485000dc0dac00370533000dc1cdc00370077000dc044c00370091000dc1a6c003705e3000dc1a9c00370889000dc00a4003700f704344005e016e001782438005e0086001780008005e08c6001782338005e0166001781638005e16ee0017800a8005e090a001783d68005e1586001784288005e0fb6001780238005e14760017817e8005e0566001785358005e038a001780df8005e095e001780028005e0526001781478005e08ee0017817c8001e08c6000784828001e09520007851d8001e0962000781a88001e08ce0007863c8001e00f20007803d8001e01e6000784ee8001e13260a048002c2fac1685000180218000616ee0001800a8000609060001817e8000605f6000180018000605660001822f80006106a000184968000612760001800d80006000a0001823c80006195a0001802f80006017e000180008001e05a2000783fa8001e0f5a000780e68001e07fe000780e78001e0396000784be8001e00420007839d8001e098e000784aa8001e0db6000783388001e181a000783228001e094e000785688001e02260007826282f82000300bf0000c010c0003045f0000c0014000304790000c01d400030b770000c0054000304850000c001c000301510000c000c0003092d0000c24ec0003005f0000c32b4000303bd0000c20d4000300130000c005c0003001b0000c28ec000304830000c0bf4000302fb0000c0ac4000302b30000c2b0c00030b1b0000c0704000301bd0000c02ac0003095b0000c05d400030ac10000c0a74000301570000c35b4000300870000c0b4c000305510000c19dc00030ce10000c02c4000302ad0000c01c4000300730000c01e40003007b0000c03cc000301130000c0004010304870040c0f9c0f790001865680006017a000181b38000610ba000184168000608ba0001806680006062e000181978000611ae0001804080006013600018000803560e2e00d58279803560d7200d582e98035606ae08448066c1a9c019b03510066c039c019b09c30066c196419e100bd8196802f6066a00bd8073802f6017a00cd800081cb2015704790055c32b4015704830055c0bec015704770055c20bc0157036b0055c121c015703650055c0e3c0157006f0055c041c015701130055c1a9c015700cd0055c24c4015700fb0055c28e4015707190055c0dd4015708890055c038c015700e50055c0c5c0157066f0055c1334015704670055c02ac01ab0bf9050640336195a00cd82418033606d600cd81b28033600de00cd8089803360d4e00cd80838033601e600cd817d803360ce200cd818c80336064600cd81968033608d600cd8428803360fd200cd83e4803360e9e00cd8237803360daa00cd8645803360db600cd83e583182017f0043005fc117c017f0005005fc11e4017f0075005fc2ddc017f0015005fc1214017f0007005fc0544017f02bf005fc000c017f092d005fc24ec017f005f005fc32b4017f0835005fc011c017f0483005fc0bf4017f02fb005fc0acc017f023f005fc02dc017f06c9005fc33f4017f0083005fc33dc017f0487005fc19c4017f0467005fc358c017f01c1005fc2c0c017f0af7005fc0d94017f0367005fc19bc017f0113005fc33e4017f00e7005fc1a9c017f01cd005fc00d4017f0ad1005fc35a4017f0d6b039b401d6000600758496801d612760075802f801d6195a0075841a801d60036007585bb801d6002a00758241801d605fa0075817d801d6056600758328801d60a6200758616801d60d1e007583ed801d60f66007580e8801d60742007581d2801d6098e00758233801d60f6a007583ad801d60cde00758338801d60c8a00758089801d60d4e00758568801d6003e00758607801d60db600758253801d6098a0d64800fc0acc003f0015000fc000c003f092d000fc24ec003f01a5000fc0bf4003f03a5000fc0e84003f0c2d000fc14c4003f03bd000fc02dc003f0d05000fc052c1581000780218001e00060007822f8001e125a0007849d8001e000a0007823c8001e00be000786568001e077a0007841a8001e0036000785bb8001e002a000782428001e09060007817e8001e05f6000781598001e003e0007846e8001e007a0007803a8001e07e6000784ad8001e02ea0007805d8001e02ae000786b68001e010e0007833b8001e06c2000780588001e00ee000780648001e15860007858d8001e0aa2000782d88001e055a000783488001e15fa000782dd8001e05aa000782438001e053e00068058c2ddc016302b30058c01bc016304dd0058c143401630237041c4001e00e60007803b8001e00f6000784dc8001e186e0007819a8001e064e000783358001e000e00b185f1802c6114e00b1844e811ba00eb02b3003ac2ddc00eb0015003ac000c00eb045f003ac24b400eb093b003ac001400eb0043003ac11e400eb0cad003ac007c00eb003d003ac121400eb08dd003ac017c00eb03bd003ac20d400eb001b003ac120c00eb0477003ac20bc00eb036b003ac121c00eb0365003ac01bc00eb0077003ac01e400eb007b003ac041c00eb00c9003ac2b0c00eb0b1b003ac01d4016305b10058c147c016301590058c1d14016303e30058c1a44016305bb0058c221c01630d130058c0b540163057b0058c0a7c016302ad0058c2354016309d10058c103c01630d6d0058c0eb401630c1d0058c19dc016301ab0058c26e4016302c30058c014c0669) (ReplayFast.packedGroup 3 0x5f82308017e0006005f84898017e002e005f85cf8017e08f2005f82438017e06ca005f81578017e0fde005f80218017e0002005f82318017e08ce005f80598017e058e005f82428017e0f5a005f85618017e0fb6005f846e8017e08d6005f82378017e0f92005f83f48017e008e005f84828017e0906005f817e8017e0566005f82578017e01be005f802f801c60952007182d8801c609ba00718443801c600f600718083801c6022600718156801c602de00718353801c617c600718560801c615a200718169801c600e200758052801d610ea00758248801d60d3607a28038c1a9c00e304870038c11dc00e309310038c28e400e3038f0038c1c6400e307770038c1b1c00e306e10038c038c18a1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47000bc2414002f0483000bc0bf4002f02b3000bc02dc002f0487000bc005c00bf0479002fc2e7c00bf005f0038c070400e301bd0038c12c400e30c790038c12a400e300e70038c044c00e3091f0038c28e400e309c30038c0aa400e304770038c154400e300a50038c05bc00e30875024c4017e016e005f85bb8017e002a005f851d8017e08ca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x913000bc010c002f0001000bc118c002f0467000bc1eb4002f07c9000bc11ac002f046f000bc1254002f00b3000bc0b1c002f0485000bc2b0c002f07db000bc2374002f) (ReplayFast.packedGroup 0 0x2f0b77000bc0054002f0a3b000bc1194002f0461000bc000c002f))))))
def a18 : List (Nat × Nat) := [(0,0xed65f804f8104060021), (2,0x4001fe0e407083781a80cf062828013a084), (3,0xbf21c507803001740b604001f40f207002080f806002f), (11,0x1dac1c209f04c0104060021), (13,0xc6a1c506002000fe07d03c81900a804101f00dc06002f), (15,0xba00e104f8214082021), (102,0xbf05e026c0b604001fc0f2056027811407c03b01c00dc03c018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad8492802b607ce00ad8506802b6077a00ad83de802b616a604a48040c0004010304630040c0054010309050040c010c010304670040c02cc010301bf0040c12a401030b770040c28ec010301c50040c12bc010307db0040c1eb4010304850040c0acc01030a6b0040c12c4010300750040c005c010302c70040c11ac0103046f0040c1f84010307e90040c2144010300470040c120c010300030040c31e4010300770040c0204015b04770056c02ac015b03bd0056c05d4015b00670056c35b418b900ab8263802ae16ee00ab800a802ae147600ab8232802ae08c200ab8241802ae000600ab848b802ae12aa00ab8253802ae15a200ab839c802ae16f200ab8414802ae191e00ab800981d72010300010040c2ddc010300150040c010c010304630040c119c010307db0040c1eb4010304850040c0acc01030a6b0040c02cc010301bf0040c31e4010301070040c03cc0103007b0040c01e4010300770040c2414010304a90040c0d9c01030a3b0040c12c40103035f0040c0714010304af0040c01d4010300170040c0b1c01030ac30040c2374010308510040c011c010304830040c0bf4010300030040c264c010300810055c0ef40157009b0055c121c015703e70055c1ef401570ac10055c05bc015709a30055c33b4015705510055c1fc4015702a90055c0894015700ff0055c155c01570c410055c31740157058f0055c077c015701e50055c20d40157095304134026e06a2009b81c78026e13ba009b84fd8026e141a009b85e38026e1836009b85f78026e015a05268040c0004010304630040c0054010309050040c010c010304670040c02cc010301bf0040c12a401030b770040c28ec010307db0040c1eb4010304850040c0acc01030a6b0040c12c401030c790040c01ec010301c50040c12bc010309930040c03cc010300790040c0d44010300750040c0b1c010304650040c1184010300030040c2494010309170040c121c010309dd0506401d6002e00758155801d6008600758000801d608c600758233801d6016600758163801d616ee0075800a801d6090a007583d6801d6158600758023801d6147600758232801d608c200758482801d609060075817e801d605f600758001801d6056200758159801d6016e00758243801d606ca0075802f801d605f20075803a8020608f2008180408026e0952009b826e8026e00f2009b80798026e0226009b804d802ae038200ab8258802ae01ce00ab8066802ae111200ab851c802ae0dba00ab8080802ae08ee00ab80528281201370043004dc000401370463004dc119c013700b3004dc0b1c01370075004dc11e4013702b3004dc005401370b77004dc1214013707ad004dc2b0c01370017004dc017c013702f9004dc120c013700b7004dc121c01370365004dc241401370081004dc12a4013704dd004dc044c013706a7004dc2b440137007b004dc1f6c013708dd004dc11ac0137046f004dc1f24013707e9004dc011c01370a3b004dc119401370461004dc0bf401370003004dc12bc013705b1004dc037c01370887004dc0ab401370be3004dc024401370477004dc029401370875004dc12440137069b03d1402460d4e0091807d8024614720091836380246117e009180718306a010300750040c11e4010302b30040c005401030b770040c1214010300430040c0004010304630040c119c010307ad0040c2b0c010300170040c017c010302f90040c02dc010304870040c02cc010302c70040c1f6c010308dd0040c1f24010307e90040c28ec010302fd0040c061c010301bd0040c05dc010309910040c2b04010304af0040c1544010304b10040c006c010301570040c11dc010308d50040c08e4010301f10405401d605660075800a801d616ee00758242801d6008600758000801d608c600758233801d60f5a00758561801d6002e0075802f801d605f20075805b801d6090e00758059801d6058e007583ed801d6008e0075851d801d614d6007580e2801d6037e00758257801d6052600758147801d6000e0476802fc1eb400bf0c5b002fc03040fe1001780008005e08c6001782338005e08d6001782378005e098e001780218005e0166001781638005e002a001783f08005e0f92001783d68005e0fd2001784288005e0fb6001785bb8005e1476001782328005e08c2001784828005e0906001780018005e0fde001784898005e002e005f84aa8017e094e005f85688017e0e72005f84148017e16b6005f802f801d608f200758656801d60db600758262801d600ea00818257802060382008180de8020609620081863c8020609520081808982f8200eb0cad003ac2ddc00eb0015003ac28ec00eb0465003ac118400eb0463003ac119c00eb046b003ac11bc00eb04c7003ac129c00eb0739003ac20a400eb0955003ac2b4400eb02c7003ac121400eb0ac3003ac237400eb0905003ac120c00eb0003003ac0acc00eb0be5003ac01c400eb04b1003ac06ec00eb0887003ac344c00eb0dad003ac12a400eb02ad003ac123400eb0057003ac27dc00eb00330281401c608d600718237801c60db6007184aa801c615a200718263801c6094e007185b5801c616de0a0c802fc2ddc00bf0015002fc28ec00bf0465002fc118400bf0003002fc1fbc00bf0017002fc000400bf0463002fc119c00bf046b002fc11bc00bf04c7002fc129c00bf0739002fc20a400bf0b5b002fc0bf400bf0043002fc1f6c00bf0485002fc1eb400bf0851002fc011c00bf0875002fc13e400bf0ad3002fc255400bf0ad1002fc244c00bf092d002fc02cc00bf02c7002fc2b0c00bf08dd002fc1f8400bf07e9002fc241400bf0483002fc0acc00bf02f7002fc29ac00bf01c5002fc06fc00bf04b1002fc12bc00bf04a9002fc0d7c00bf0351002fc2f9400bf083b002fc0d9c00bf0b79002fc27dc00bf004f002fc015c00bf02f9002fc33ac00bf0857002fc154400bf02b7002fc1b9400bf0029002fc0aa400bf0c43002fc2c5400bf078f002fc1dcc00bf0183002fc0bbc0b35) (ReplayFast.packedGroup 3 0x4f9002bc2f9400af00ad002bc329400af0067002bc36dc00af0487002bc02ac00af04a5002bc013c00af00570058c03ac01630b710058c1dcc016302ad0058c0aa40aa100ad8040802b6003a00ad8000802b616ee00ad800a802b6147600ad8021802b608c600ad8233802b6016600ad80e2802b6095e00ad803a802b6090600ad83f0802b6000600ad8232802b608c200ad8235802b608de00ad8263802b6094e00ad839c802b6105200ad85f2802b60fd200ad84aa802b615a200ad841d802b60cea00ad8482802b6037e00ad8254802b606ce00ad83ed802b60f5a00ad8242802b6056600ad8535802b6096200ad81a8802b606be00ad800b802b6058e00ad83e4802b608ee00ad85d3802b613ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c9000ec1fa4003b0851000ec011c003b0a3b000ec1194003b0461000ec2414003b0483000ec0bf4003b0003000ec0acc003b0ac9000ec29ac003b01c5000ec06fc003b04b1000ec12bc003b04a9000ec0d7c003b0367000ec0204003b02f9000ec007400af0675002bc255400af04a7002bc2b4400af0739002bc21d400af083b002bc20a400af) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x463000ec119c003b046b000ec11bc003b04c7000ec010c003b00b3000ec0b1c003b0b77000ec0054003b0485000ec1eb4003b0ac3000ec1f6c003b08dd000ec1f84003b) (ReplayFast.packedGroup 0 0xec01d4003b0017000ec0004003b))))))
def a19 : List (Nat × Nat) := [(11,0xed609f04c0104060021), (14,0xed60ff04f8104060021), (47,0x6b032e87142000e106f033c140099), (56,0x65d2aa07141c008003f81b80c806002a013c07c03701800bc01c004), (58,0xed60e104f8104060021), (72,0x6b032e87142fc08003f81f40f206e035013c07c03b), (77,0xd6065d0e285f02f013607002d810007d03c81a807c03c01d80e006e021), (85,0x1abc25c0e0057027c138084032010407c03b01800bc042004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9050023c06f4008f04a90023c0074008f04770023c1a4c008f04650023c1184008f00a50023c2b14008f08dd0023c0b04008f09130023c08d4008f03f30023c00cc008f03fb0023c10fc008f040f0023c1034008f07f10023c2b7c008f09350023c07ac008f01f50023c07dc008f08d50023c2afc008f05f90023c231c008f08c90023c1f3c0b3500338562800ce038a00338561800ce11ba0033817e800ce140200338560800ce0c12003382be800ce02de00338223800ce03c2003382a8800ce09d6003385f3800ce172e00338510815d2003b09e7000ec023c13c1000b85bb8002e002a000b82428002e0086000b80018002e0002000b80048002e106a000b822f8002e08c6000b82338002e0f5a000b85618002e0fb6000b846e8002e0166000b81608002e1476000b81598002e1132000b851f8002e078a000b8005800760b62001d80bb800760aa2001d800e800ce07ca003380ab800ce115a0033846a800ce12d607f0800ec0acc003b0b77000ec0054003b0485000ec010c003b0003000ec0004003b0009000ec20d4003b045f000ec118c003b0467000ec1eb4003b0ac3000ec1f6c003b08dd000ec02cc003b0177000ec1544003b03c5000ec2144003b02fd000ec2e34003b00b7000ec0b04003b0a3b000ec1194003b0461000ec244c003b075f000ec2354003b015f000ec2994003b0a61000ec2c0c003b01e102b14002e16ee000b800a8002e1476000b80008002e0006000b80048002e106a000b844c8002e147e000b81e28002e08be000b82578002e1486000b82588002e016e000b82438002e0086000b82318002e08ce000b83ed8002e0f5a000b84288002e090a000b817e8002e171a000b85618002e11ba000b82358002e08de000b80598002e0fc2000b83e48002e00da000b80318002e00ca000b81608002e08ca000b82308002e120a000b82418002e0566000b852f8002e037e000b863f8002e0952000b852b8002e10ea000b80658002e05fe000b81858002e08e6000b823b8002e1052000b85ab8002e13f2000b800b8002e1226000b83a18002e07de000b800580076094a001d833080076003a003382a8800ce055a003380b5800ce19d600338246800ce115e003380198011e011a00478151818ea003b0c43000ec057c003b0cb5000ec293411a9000b80758002e0e2a000b80058007601e20772800bc0f14002f07ad000bc2b0c002f0851000bc017c002f03e5000bc0a14002f0283000bc005c003b0d05000ec33cc003b0135000ec15240f29001781f28005e078a001783d68005e1586001784288005e0fb60017817e8005e15820017800b8007602f6001d863880076161e001d834c80076024e081e800bc0f94002f07ad000bc2b0c002f07db000bc2374002f0551000bc18b4002f0157000bc22b40fe10001802180006002a000184828000616ee0001851d80006090a000182418000605fa00018159800060002001782318005e08ce001782358005e0fb6001784288005e0f5a001783e48005e0166001782378005e11ba001785618005e058e0017800b8007600ea001d800e8011e08f20047836d8011e008e0053828f8014e02b2005381f18014e0382005380dd8014e110e005382578014e0952005381568014e01be005380298015e08ee0057802b80206077a008181f98020612b6008180ba8020618be00818348802060b760081861c8020615820081857e80206046e0081820780206075a008182d5802060356008180fc8020603fa008180fb80206079e008182cf80206041600818569816a200af0001002bc118c00af0015002bc241400af0043002bc119c00af00b3002bc011c00af01bb002bc12a400af0367002bc2ddc00af0a3b002bc070400af04af002bc007400af0479002bc32b400af0075002bc0b1c00af046b002bc11bc00af07e1002bc1fa400af07db002bc000c00af0925002bc02ac00af0487002bc01dc00af036500374014e06ce005386568014e01f6005383bb8014e0226005380888014e00de005381a98014a008f00010023c118c008f04670023c11ac008f046f0023c2ddc008f00150023c120c008f00750023c010c008f07c90023c0074008f04790023c1b6c008f0cad0023c005c008f00b30023c0b1c008f04850023c1eb4008f0ac30023c2144008f0a0b0023c1f6c008f0047002bc241400af0a3b002bc0bf400af02b3002bc12c400af035f002bc015c01030ac50040c06f4010304a90040c31e4010303670040c33bc010301130040c1a9c01030ad10040c1244010304f90040c0204015b04770056c02b4016303f30058c256c016301750058c317c01630ac10058c08dc016301d90058c1c24016301f7056f402b6195a00ad85bb802b6002a00ad8242802b611ba00ad851d802b608ca00ad8230802b6000600ad848b836d2010300430040c0004010304630040c119c010300b30040c0b1c0103001d0040c11e401030cad0040c2ddc010300150040c120c010300570040c06f401030c790040c044c010306a70040c2b44010309050040c12a401030a3b0040c12c40103046b0040c11bc010300750040c1f24010306db0040c005c010307ad0040c1fa4010300030040c0acc0103090b0040c28e401030c7d0040c121c010300ef0040c11cc010309250040c0f9c010304a50040c0ef40f79005785bb8015e002a0057851d8015e0002005782588015e06be005782318015e08ce005782358015e08de005782418015e00ea005780218015e0f920057800e8015e08f20057836d8015e195a0057800b8015e0166005781638015e090a005783d68015e1586005783ed8015e11ba005780018015e0566005782578015e0b620057806f8015e02ee005782a88015e0552005780ad8015e02ae005785608015e05ae0057802b8020608ee008180ba80206124a008182438020616c2008180738020606aa0736802bc0d7c00af0cad002bc119c00af0905002bc120c00af036b002bc14cc00af0737002bc044c00af038d002bc03b400af00ef002bc1c941835) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b30005c12c40017000b0023c0714008f0ac50023c06f4008f04790023c12a4008f001d0023c11dc008f00a50023c1a4c008f00470029c27fc00a702190029c1fc400a70ac10029c07a400a70adf0029c014c00af0173002bc235400af03af002bc076c00af03b3002bc152400af0abf002bc15d400af0a17002bc0614171d005380738014e0aa2005383268014e0552005384448014e021e07728023c0054008f00430023c000c008f00010023c0024008f08350023c117c008f04630023c119c008f07db0023c1eb4008f08510023c2ddc008f04850023c0bf4008f0b8d0023c2b0c008f02b30023c120c008f00b70023c121c008f0a3b0023c12c4008f00b30023c002c008f01c50023c11e4008f) (ReplayFast.packedGroup 2 0x5c02dc001704870005c0054001700430005c000c001700010005c0024001708350005c117c001704630005c119c001707db0005c1eb4001708510005c2ddc001704850005c0bf400170b8d0005c2b0c001708dd0005c02cc0017006d0005c018c001702c10005c28ec001704650005c1184001709050005c120c0017))))
def a20 : List (Nat × Nat) := [(0,0x76b04f8104060021), (5,0xed60e105b027c082021), (11,0x6b032e87141fe0f8078038419e0bf05b02c015c0ad054828013e099), (14,0x1ac0cba1c506781fc0fa0790278104076037), (25,0x7141f00e406e03641ac0d406782fc1780b605802bc14009f04e8260120084)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0014c070400530a3f0014c2264005303c50014c290c0053000b0014c1eb4005308510014c1f6c005302c10014c1194005304610014c1214005302fd0014c1fbc005309130014c0c5400530ad30014c13e40053060d0014c325c005307f10014c094c0fd5000d80058003616ee000d800a80036090a000d8021800360006000d8000800360012000d841a8003608be000d82318003608ce000d83d6800361586000d83ed8003611ba000d82358003608de000d8059800360f92000d851d8003608ca000d8482800360906000d8159800360962000d801480036038a000d80de8003608f2000d8254800360db6000d8006800c60062005781de8015e00ae0063823b8018e13ce006382438018e07ce006383de8018e1582006380b78018e1346006386768018e0fe20063807f82e3a00af03bd002bc05d400af0c5f002bc0fcc00af0d6d002bc08dc00af0709002bc0514171d00318001800c6000200318004800c6106a0031822f800c608c600318233800c608d600318237800c616ee0031800a800c6090600318005800c60086003183e4800c6016600318014800c6038a0031823c800c60db600318482800c6037a0031852b800c6095200318242800c610a200318562800c6147600318258800c6098e003183d6800c61586003183ed800c611ba003183f4800c600da00318031800c600d200318032800c6058200318232800c608c200318159800c6124a0031848b800c6090e003184aa800c6094e00318073800c615a200318262800c617c20031847e800c6021e00318088800c60552003184d7800c60aa20031815b800c6055a003182ba800c6057600548006c000c001b00010006c0024001b08350006c117c001b04630006c119c001b046b0006c11bc001b0b770006c0054001b04830006c002c001b00430006c1f24001b00b30006c00a4001b01c50006c11e4001b06db0006c2414001b01bd0006c295c001b04a90006c28ec001b04b10006c131c001b04850006c1f6c001b08dd0006c1f84001b07ad0006c1fa4001b08510006c01b4001b00630006c01a4001b00650006c0b04001b04650006c1184001b02fd0006c1fbc001b09130006c1d0c001b09550006c129c001b0c8f0006c2b44001b049b0006c1314001b0be10006c043c001b01110006c046c001b000d0018c015c00630a410018c0c3c006303150018c13e400630b190018c11dc006309e30018c2514006303470018c00c400eb04f3003ac283400eb00ed032b4015e106a0057822f8015e08c6005782338015e08d6005782378015e12aa005785688015e08c2005786478015e158a005781608015e00a6005785c58015e061a005785598015e186a0057827c8015e09e60057825d8015e0caa0057812a8123a00a703ef0029c320c00a708d50029c04f40c51000d823c80036090e000d85b080036135e000d81a280036001a005384598014e09e60053832a8283200530b770014c005400530a3b0014c000c005300010014c0024005308350014c117c005304b10014c1214005300430014c118c005304670014c1eb400530ac30014c1f6c005308dd0014c02cc005302c10014c0acc00530a430014c226400530a3f0014c0f14005300290029c16c400a701770029c154400a70053002bc0f9400af0157002bc235400af08ad002bc25ac0fe1005381598014e16ee0053800a8014e090a005380218014e0006005380008014e00120053841a8014e08be005382318014e08ce005383d68014e1586005383ed8014e11ba005380598014e02ee005382a88014e078a005380058014e10a2005381608014e1476005382328014e08c2005383f78014e12260053818a8014e0ebe005382908014e15aa0053846a8014e157e005383f88014e04960a608014c000c00530b770014c005400530a3b0014c000400530a3f0014c0024005308350014c2264005304850014c010c0053045f0014c118c005304670014c1eb400530ac30014c1f6c005308dd0014c0acc005300530014c00a400af03bd002bc33b400af0d6d002bc05ac11a900298029800a60002002985bb800a6002a00298242800a614be00298001800a600120029841a800a608be0029851d800a6095e0029851f800a6113200298521800a6001600298231800a608ce00298235800a608de00298263800a60086002983d6800a60fd200298428800a60fb600298036800a600d200298160800a608e200298232800a608c200298241800a605fa00298492800a6122e00298243800a612aa00298253800a6062a00298568800a610760029827c800a60e7e002982f5800a60fe200298245800a608ee0029812f800a614a60029841f800a60f1e00298171800a601d2002980148015e01120057831c8145200a700030029c000400a700090029c20d400a7045f0029c118c00a700150029c241400a700430029c119c00a700b30029c06fc00a704a90029c2ddc00a704850029c297c00a70a3b0029c12bc00a70a3f0029c226400a70a430029c002c00a7046b0029c11bc00a704c70029c1eb400a707e90029c214400a707db0029c01b400a702c10029c119400a704610029c0bf400a707ef0029c244c00a709550029c129c00a703150029c2b4400a7049b0029c13e400a70b150029c17ac00a7060d0029c0a4400a704770029c1fc400a704870029c094c00a7083f0029c1fac00a70c7b0029c123c00a7010504c94002e16ee000b800a8002e090a000b80218002e0006000b80008002e0012000b841a8002e08be000b82318002e08ce000b83d68002e1586000b83ed8002e11ba000b80598002e10a2000b81608002e1476000b82328002e08c2000b817e8002e0566000b85c68002e0016005380e08014e02c6005380dd8014e110e0053844c8014e147e005381f08014e078a005380238014e12260053830a8014e11aa005385878014e0776005381da8014e04320053830f8138a008f08870023c1eb4008f0d130023c05bc008f03ef0023c22bc008f0ac10023c05e4008f01450023c171c0fe1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7ad0004c2144001307db0004c12c4001304850004c08fc001302fd0004c0acc001301bf0004c0014001302f906814000616ee0001800a800061476000182328000608c2000182428000600060001815980006008600018000800260582000980048002e106a000b822f8002e08c6000b82338002e0fb6000b84288002e0f5a000b80598002e11ba000b85618002e0016000d8006800a6038200298443800a614860029844c800a6147e002981e2800a600520031830a800c611aa003180b5800c60776003181da800c6122e0031850a800c6062a0031812a8325a005300030014c2ddc005300150014c28ec005300010014c010c005300090014c20d40053045f0014c118c005304670014c02cc0053) (ReplayFast.packedGroup 2 0x2e0f5a000b84288002e0fb6000b82428002e05fa000b834b8002e0b4a000b85f581fc2001300030004c0004001306a90004c118c001304670004c11ac0013046f0004c1ab400130b770004c0054001304830004c13f4001307e10004c28ec001304650004c1184001306b10004c20a400130b570004c1fa4001308470004c02cc0013))))
def a21 : List (Nat × Nat) := [(0,0x3b5827c082021), (4,0x17e41fe0e105b027c13a04101f00c005e021), (5,0x358197438a0fe07e03e01e00e106f030014009d), (35,0x358197438a0e106f03401740b705802b815a0a4050027c13a08e), (41,0xf907702c015e0ad054827411c084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c5001bc00cc006f0551001bc05ac006f0c39001bc2354006f0adf001bc259c006f07d503f8400ce1886003380af800ce15be0033852682352004f02fd0013c2e34004f023f0013c2c0c004f003302b1400960006002585bb80096002a0025851d8009608ca00258230800960002002584968009608be002582318009608ce002582358009608de0025835880096105200258354800960d5a002585ac80096141e002581a080096090a0025811f80096016e0025848980096001a0025827e800960f5a0025817e8009610a2002585c68009614160025823a8009600120025805980096038a00258014800960fc20025825880096120a00258364800960952002581a88009606ce0025802c8009611ba00258241800960566002583228009600f20025803d8009601c20025801b80096095a00258021800960aa2002580138009605520025825580096113e002583b9800960ef600258026800961ace0025817780096056e002580128013e07e6004f824e8013e08b2004f80058013e0c4e0a648021c0ab40087016b0021c251c0919002781598009e002a002785bb8009e0906002782428009e1476002782328009e00020027811f8009e016e002780068009e0012002780018009e125a002782308009e1226002783648009e08be002782588009e0d520027827e8009e08c6002782338009e0f5a0027817e8009e10a2002785c68009e0166002780e28009e14160027823a8009e0052002782358009e08de002783588009e1052002783568009e16b2002784828009e0952002783228009e006e0027803c8009e141e002781a08009e158a0027846e8009e0aa2002780138010e0552004386218010e07e6004383bd8010e15be004380058010e056e004385ca8010e03360574801bc03cc006f00e1001bc01ec006f0079001bc01cc006f045f001bc118c006f0467001bc11ac006f046f001bc283c006f0341001bc1aa4006f04fd001bc2144006f0a0b001bc11d4006f07ad001bc1f24006f0495001bc1f84006f07e9001bc2414006f04a9001bc0d44006f0367001bc0164006f03ef001bc010c006f04ab001bc0134006f02ad001bc05bc006f016b001bc196c006f0055001bc1264006f048d001bc00dc009f01030027c1adc009f094104af401360682004d82358013608de004d82638013610a2004d85058013608ea004d8562801360fc2004d83e4801360fd2004d81a88013606ce004d802c8013611ba004d817e801360aa2004d8154801361886004d83b9801360ef6004d856f8013605de004d81c480136056e004d8012801360596004d82f48013609fe004d824e801360b36004d8279801360fe2004d8249801360f56004d801b801361a46004d81258013614e60a488021c0fbc0087007b0021c01e4008708510021c2b14008703510021c0d9c008700590021c2374008701970021c009c008702ad0021c05ac008700550021c2354008702bb0021c05fc0ae9002784288009e14160027846e8009e05fa002782a88009e0552002786218009e0ee6002783bd8009e15be002781778009e0712002782f48009e093a002784b781fc20013000d0004c2ddc001300150004c12140013023f0004c0004001306a90004c13f400130a3b0004c000c001302b30004c0024004f001f0013c119c004f046b0013c2144004f00b30013c017c004f0cfd0013c11bc004f093b0013c009c00870a430021c226400870a3f0021c28c40087073f0021c0a4c008707f10021c2b540b61002780008009e0d520027827e8009e002a002780048009e0566002780068009e16ee002782428009e003e002782338009e19fa002782358009e08de002783568009e1476002782328009e08c2002783588009e1052002780098009e0006002782418009e0fc20027849d8009e08be002782578009e16ae002783f48009e108e002782588009e06be0027811f8009e00be0027817c8009e01660027802d8009e11ba002786818009e02ee002782a88009e0552002780ab8009e00620027801381162002700010009c000c00270bc30009c235c00270013024f4007e0556001f80068007e0002001f85bb8007e002a001f82428007e0006001f81598007e08c6001f83368007e08be001f841a8007e1276001f8680833d2001b00010006c1aa4001b04fd0006c0054001b07db0006c007c001b04670006c118c08bd0009805b800260002000983548002609fa000985bb80026002a0009851d8002608ca0009823080026090a0009817e8002600060009815980026125a000984898002608be000982318002608ce00098235800260fb600098428800260f5a000980598002608de000985c6800260012000d8160800361486000d844c80036147e000d85188003615a6000d863f800360b62000d80bb80032001300030004c0004001306a90004c24b40013045f0004c118c001304670004c11ac0013046f0004c1ab400130b770004c005400130a3b0004c12bc001304830004c13f4001307e10004c1194001304610004c1ac4001308290004c2d5c00130b590004c214400130a0b0004c11d4001307e90004c211c001307db0004c1eb4001304850004c0bf400130b8d0004c2374001300b30004c12c4001300b70004c2944001309130004c016c0013023f0004c0acc001300090021c16c4008701770021c0fac008705510021c0aa4008700290021c00c4008706e50021c009c0087000d0021c11640087039b0021c057c00870a650021c2c0c0087050f057f400c60bc60031803b800c6009e00318037800c606aa004c8014c0be400530c8d05d440036090a000d811f800360fb6000d846e800360aa2000d83d68003605fa000d842880036171a000d81e280036001a002983af800a611aa00298530800a602be00298532800a61606002980f08158a001b03eb0006c1f6c001b07ad0006c1214001b02fd0006c2144001b0b8d0006c067c001b000b0006c08d4001b06930006c16d4001b04eb0006c1044001b03dd0006c0634001b0ac10006c09e40b01) (ReplayFast.packedGroup 2 0x1361872004d846a8013615be004d80268013e088e004f810b8013e1876004f82d78013e083a06068026c2144009b07f10026c1534009b06a10026c152c009b042b02a3400ce07de0033846e800ce047e003382a8800ce02be003380198013611aa004d81ed80136027a0652801bc0fbc006f07ad001bc2144006f08dd001bc0bf4006f))
def a22 : List (Nat × Nat) := [(4,0x1c20b6057027c082021), (6,0xe104f8214082021), (9,0x16a0aaa09f04e0104042012), (15,0x18d01c20ae04f8264082021), (18,0x38416c09f04c0104060021), (19,0x38a0f807203841ac0d406782fc1780b605802bc14009f04e8260120084), (20,0xe7e0fe07c03841bc0d004f8274102041), (24,0xc005b02000dc04101f00e006e030017809802c00e), (25,0x3901c20d7068033c16c0b005782b414009f04e8268130084), (27,0x6b032e87141bc0d7068033c16c0b005782b41520a004f8274130084), (33,0x2aa04e817409f04e826c10803e01d80c805a004), (38,0xd6065d0e283f81f00f107203841bc0d706a034019e0b605782b415009f04e826c1300960480238114084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1759 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1759 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1759 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1759 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1759 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1759 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1759 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1759 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1759 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1759 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1759 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1759 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1759 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1759 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1759 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1759 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1759 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1759 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1759 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1759 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1759 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1759 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1759 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1759 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1759 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1759 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1759 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1759 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1759 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1759 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1759 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1759 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1759 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1759 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1759 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1759 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1759 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1759 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1759 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1759 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1759 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1759 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1759 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1759 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1759 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1759 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1759 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1759 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1759 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1759 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1759 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1759 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1759 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1759 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1759 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1759 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1759 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1759 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1759 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1759 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1759 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1759 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1759 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1759 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1759 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1759 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1759 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1759 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1759 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1759 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1759 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1759 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1759 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1759 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1759 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1759 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1759 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1759 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1759 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1759 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1759 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1759 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1759 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1759 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1759 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1759 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1759 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1759 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1759 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1759 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1759 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1759 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1759 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1759 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1759 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1759 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1759 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1759 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1759 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1759 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1759 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1759 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1759 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1759 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1759 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1759 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1759 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1759 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1759 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1759 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1759 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1759 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1759 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1759 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1759 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1759 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1759 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1759 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1759 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1759 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1759 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1759 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1759 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1759 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1759 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1759 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1759 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1759 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1759 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1759 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1759 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1759 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1759 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1759 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1759 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1759 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1759 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1759 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1759 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1759 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1759 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1759 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1759 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1759 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1759 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1759 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1759 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1759 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1759 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1759 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1759 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1759 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1759 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1759 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1759 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1759 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1759 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1759 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1759 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1759 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1759 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1759 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1759 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1759 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1759 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1759 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1759 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1759 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1759 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1759 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1759 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1759 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1759 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 12, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1759 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11084) : outRef i%2≠0 → outRef i/2<1759 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he87_130 : i<8320
    · by_cases he87_108 : i<6912
      · by_cases he87_97 : i<6208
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
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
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
        · by_cases he97_102 : i<6528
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
          · by_cases he102_105 : i<6720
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
      · by_cases he108_119 : i<7616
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
          · by_cases he113_116 : i<7424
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
          · by_cases he124_127 : i<8128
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
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
    · by_cases he130_152 : i<9728
      · by_cases he130_141 : i<9024
        · by_cases he130_135 : i<8640
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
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
          · by_cases he135_138 : i<8832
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
        · by_cases he141_146 : i<9344
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
          · by_cases he146_149 : i<9536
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
      · by_cases he152_163 : i<10432
        · by_cases he152_157 : i<10048
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
          · by_cases he157_160 : i<10240
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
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
        · by_cases he163_168 : i<10752
          · by_cases he163_165 : i<10560
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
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
          · by_cases he168_171 : i<10944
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11084 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11084 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11084 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11084 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11084 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11084 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11084 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11084 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11084 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11084 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11084 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11084 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11084 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11084 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11084 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11084 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11084 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11084 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11084 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11084 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11084 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11084 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11084 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11084 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11084 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11084 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11084 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 31, newAt (1728+i.val)<11084 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1759) : newAt i<11084 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
