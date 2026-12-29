import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3db0fb90b1c1ed3f0cfba07a0fb72b1c66e1a086d498ea62b986852926c8bbe14a09a798a8ccf24d040a2ee840c2edcbc00cf4bbb0cecbb89860b320b0c9a40b009a126d41db26989a20a9852d1480518145c30e10083fc104011b04684030ff83fd04583050c103000ac82c40acc1ac else (if page < 2 then 0x5a7041e578166a59ac3550b442cf07e160457513aa99ea670999a65b992e63f2f2911e2f154ba99be65a992a62f25b09be3f189b84f4cfc51f487e01ff106f9992659992663d98ba61d3f00533996264898f262d98704163dbd1100d451150d3d1110d3510e991e63b98b261b0b242c6 else 0x9a0e67d99da66c9982651991263598953df4fc13e04fbd3f349c526e47191c95aa51c443410cd436965c43390dd993e64298ccdf437cccf133e0cee5a80cff33c16a65e0ccef5a88cfd5f056a12d5cb672d596562d80b5f5dfcb625950b6120ed64920f164c20fd69999396f4143853b)) else (if page < 4 then 0x50254047ae9ed17b75d3b8b4e2d070b623588b5fb879da089823a08a821a0147dd5b7f7db1f687035db47695c8674e5d2a74a5aa871e1c277069c196a726ae9ab66a09a1667f99e266e998a653991a637989e6ac9a9e69b9a1267e99de66d99866529916636535d4c853594db9a9a694 else (if page < 5 then 0x21a8544107c2d207ec16b973e5d09746452917a3e38fb23e28fae3198cae327956a5f48ab62bb94ae2b894a65e995e2196967612a84fa55184da58b8186053949605b962251c9665f047bf651b7c0254a7c0a56094616da94c652e93edb106c3e4df81c54e853b94e57d5940250193ff else 0x30dcc363060c0a2f68a652990a62297ca5e28e89fd27648c522e08b21814604180c60217fc5fe17f45e417585c6166057d158c54b649d91963fd8fb63818db631d89a623988761f587160cd7e75f517ca5ee97a75e2d7604c8529147611264394fd43df4edb3834d022f48b6c2718944))) else (if page < 9 then (if page < 7 then 0x4f492f22588950c581c004fc11f04566dd565d596561d58655e557855dd57455cd57155b556c55a51fc47ed1fa47e51f747d91f547d1156454d152454515040d903540d103340c9031402cf183c50f133bf4ef73574d5c356cd5a3560d573558d5434d0d263450d0b30f4c3b30e8c38 else (if page < 8 then 0x80c629a7c89f448839f3b8829afc7ce9ad07cd9acf7ccdb586a89a9b6d65aa55e258535e21852635d8cd59d967561ad8693ddcf7a3de584d61b16732f3d7c527117a25830941250177e231d7875e0977d4e98b4942fc9433df09383dc01573db41563dacefc3bd4ef4050093504f8931 else 0x247c91d247091b248c91a246091948c917e418d5c4607579d5bc0c6c61298495efd77b5a5988061fc05c59158ee63e2425525e3b24e8192464526dc9b6e6da9b626d59b526d39b4a6cf0a1849c2e4235e258cdaf885c38b3a1154b7d4258f8b6e5049636587962a58690a210c8c263b5)) else (if page < 11 then (if page < 10 then 0x8e0e40b6f1ddc264b5d03298e5b8022c2663208ab147426e73d4c1d07a964d25430f4887d00928e994428c7c536135d0df9b815ff31b4a9b6cbe21f7624ea800b8c9a0600e42542983b261c8792dd0b85023e6de054896b2e3cb884f749553a89c622204eea3ba0010007401c2484922 else 0xa6460a0fc14375541517543438e3114e8d3a0027a0f383cc09f03d550c54400fc8209551554811e848412744cd1398208236024723e83949171d647cb9f167365cde735dbe8747a2c55805bfd066e413926e4776f042855eae0ac6e9a21995d63800f861c47001bc26f3dbab8e06385) else (if page < 12 then 0x48d176c3ff17bb0cd035436dcb7d2b89765543e44f251c4e5056d503320cf933e1c25a535039004b54240be41053d88999265892c3eccf6324b4929067cf5b2eac2f624011c08c76064888e44795494cd724d43f05290cc693258439053042c609c150a48ef39f41c433a62c39514248 else 0x2ce158a30f828723fcfca3f2511f0e616332cf024b606c39f0a746f50a711cf73849ae3711ad41ef02781a9887b227cabd9b956ac90158388df08d682e4f9b5d8601271a4f9623418d09ba065824dd76608444b8258a1c32d944bc53302027c783195dbd5c559196f15a5d18041955c6)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x27be5563cac87601fc47d24449691280914392c29342a004b23ccf4152d4cde52d92540c9cb7e33284aa2424178116490812094bf431413646f11bb2d397046b99f052e004bf25e89740cc9df053f58395aacb37380491632102a00d266e13ca08d125ec980541151153f0e9d7a7cc72 else (if page < 15 then 0x9c02071b5ce390490dd22e442282f0872a05388e5237519c461077f1f8653e25e065732bcc810ec83b14fe53fa097831b321caf90804f393ce03b80c70cb04f994d82bf525a2cd88e34f70dde53114c523b5bd233e5ae58dccaf343a8f8c41e11ca33e82896e1d3d5181c5a315bcbea else 0x123cce58d4009c8d61c8d49b094f86324a349b647e04e063655bd0392a70d9431b8c3f3578ef23bccd0346048f019d109963484742ccce751120cf22d7942e3e3408850c83b50750b666360128035cae370e1283615c9271344df074016eb2c7983e2bb826711f8b9a32808e602f494a)) else (if page < 17 then 0x2d916a47c5d1c12b2831d2b593de1b6180084d19df1ed8eb349a017937241594c7531b1a3090442a62773b4df0e496240d690da00628c0547029d5679bd1fe299d99a2251932550941d1360aaa082c4e02be8f7e26389642b9c8fe5fa93c34f88ed023a83c0257559a387983537a87b9 else (if page < 18 then 0x54884b427a84207325c13117de0d814a0e253405232cd07f675845e2968c9c02d318a824e8550234dbed74402569b7c06f21e80da2e94aa12b807381a0c36b4204da223653b01a1018e0608b434fd43d736e4ab7335924a2decdc50510b6b36e13d911c82b11f903361d286860504981 else 0x7f816d686e660115d65d31691e5173dde4974626038385ff682d25ee86ee2928d81d76866222c95bd8c997665638666595969257f976013a071955981e13379badedb2cbc3a82ba4ace3930ce02bb4b6d3728748367474043ec6c65f2141650e54ff60f513a43c41b338f9a998a35dd5))) else (if page < 22 then (if page < 20 then 0x1ecd89c0f9180c83900ac50a94361478e0407f10a744250193c98b996c2c4865e28910726cdfb5c213bc08416e737f4dc092605543784bef20044b29b350075da97c22b983391a6405e11ec06e50ad7767699556024e4465088f7b86f66055b01e125b6e30121ca4867eba0047f94d98 else (if page < 21 then 0x3b5d56374754ef08a9d487d2ceca3b645d544ee37733705d24210ccb0b7d9b00e3c55509745b25b5c5a936f454527a4ed558c4cd3394d3094f9c2d36c515c3074d441779c000115a29f6064f7f5368ba8510d42f431217a38b41bb0dc498f242c30b8b8020e8b8571d668554c18fcf42 else 0x7fdc6ed8c080893a6cac305f466467d4cc112a48102568b9725c824505c4fdf40210000b7035b389439a745838c6fd9bc811d57933ac88db67949454fc95107958e877aa58cf2e6caae272cdec2ddcc7d0cc1f0f7c7200586d9acd760149a93dd6e00154eba25cc0532509bb72c25b2c)) else (if page < 24 then (if page < 23 then 0x7b553fd8f1dbf76b6428b2fcc64b372cb2c2bd86e319794c31b7e3c046e48061b88b052bb200d18f22af867a5838d94ded7a65e1986dc12b0ca14c633f1e872b4a2b51f41ea38350fd16be86061ec9b4c2599cf13a7154d1df47643aac7f37e95cfc7ee50aa4eea56a1f707df4e8473e else 0x2f307cd6ba56c836d9af51fa96e10b84a0c0370e0e01a10fc207cc9401a542703dcf43554d3bb43d805a74953d704c8655062cacc2cc552a23ec0472b182ea200c9052b3424e1d247a95b601f107d1eb65b717864ff13fe67b0dc34fec67219c1189130080c19f4cd53e054be8de4c9e) else (if page < 25 then 0x43607e63ab04bb26c096012157bc83104af8b0810a77680ae04c1062101981f0f9444f64a9d9b16d083385c483520b56e519f88027a603cd0b54767157055206182e3407476642782ae1d948041ec457006251850f983fa07441f20610b9531dc36179f1fed1b9437802cdee55722067 else 0x9bb9de61d8475e028875d0de47630e9e2940e8075f2b158081de065f19b08610b68e1f)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x354de0055072f9c18b5125767069c18b1d37cc7f79c1a7061e3109b377897c2ad8ddf9c18b5939067069c18cea2bf67069c18c9f25e00680d70ca51c34557340c5dc05346c8264e70612aa70637587fd1fd47ba820cfc800049dd243c8040dc875108c8d5b8c687ef2b2d2b80001945 else (if page < 2 then 0x9c1a7069c1a70647789919c1a7069c1a706325a7069c1849a80a08319c1a7069c1a70677989203784ad89c1a7069c1a7069c1a7067e34ac537a10b081fa7063794ce344290a41de483016922cb9164dbd152091020be7069c1870c33e27069c18b561b26706808859f1de06e342c6706 else 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c18b219c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706201a7069c1a7069c1a7061d3e7069c1a7069c1a7069c1a7069c1a7069c1a7060b6a706097a7061fc670690727061b8a025625e706)) else (if page < 4 then 0x9c1a7069c1a7069c1a7069c1a7061fc27069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a70663b83ea9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else (if page < 5 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7061dcd41a9c1a7069c1a7069c1a7069c1a7069c1a7069c1823a9c1a7069c1a7069c1a7069c190af9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x1cc67069c1a7069c187729c1a7069c1a7069c1a7069c1a7069c1872a9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c190c59c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706))) else (if page < 9 then (if page < 7 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7061cc27069c1a706 else (if page < 8 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1877e9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706)) else (if page < 11 then (if page < 10 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706) else (if page < 12 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a70620627069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else (if page < 15 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706)) else (if page < 17 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else (if page < 18 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706))) else (if page < 22 then (if page < 20 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else (if page < 21 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706)) else (if page < 24 then (if page < 23 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706) else (if page < 25 then 0x9c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706 else 0x27069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a7069c1a706)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x6901880a404ba4062029013e20290138027380dc04e007ce037017809f380dc052027dc052027003ee02f014809f0808403a0198403a019008c201f00c8046100f80740231f08ec7c2331f088df00f806c01f7c04201f00bdf010807c0370807c03600f8403e01b00bc74233840ba02100edd010807402b0807402a00dba02100e806e100e806c01b0807c03a01bb603b00f806fb00f806c0176c07601d00df601d00d802fb00f807403719088e102c808403364042019004d9010806402f0806402e0098403e01900bd701b807c02fb807c02e007ae03700c805f700f806402f0804401a0099e02f00f803e780bc02200f9e01f008803ef00f804401ff008803c017880b402200d8403a011006cd016807401b3403a00d002da01d0068016680b402200d9a01d0088036d00e804401bd008803400b3403a00d005da01d006802ed0088034017080640220099202900c8026900c804401348064012007,0xae70ab90a8b0a5e0a300a0209d409a7097a094c091f08f208c508af089908830855082707f907cc079f0789075b072d070006d206a50678064a061d05ef05c20595057f0551052304f504c8049b046d0440041203e503b8038a035c032e030102d502a8027b024d021f01f201c401960169013d010f00e200b50088005a002d0000) else (if page < 2 then (0x6102e814409bb40a204d006ed028813408bb40a204d025eb02d81340973c09a04b005e9028812401344092047004e7024811c00f9c0ae049023d5026812408bfc07e03b01bcec26f3b097cec25b3b094cec23f3b08edd81ec07601bbb03d80ec0577603b015806eec0f603f01dcdc25f37094cdc23f3708ccd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc0ee03f01bdb80fc06e027c405a029008e202f0148047101780b4023880bc05a0299784b65e12997847e5e11d9784665e111de031017809f101780ac01f2d094cb423f2d08ecb42332d088ed01880b401bb406202d012ed01880b4057ac07602b005eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b94847e5211d94846652111d20310148027480a404a009,0x95f0931090308d508a70879084b081d07ef07c10793076507370721070b06f506df06c906b306840655062605f705e105cb05b5059f053b050c04dd04ae047f0450042303f603c9039c03860370035a0344032e031802ea02bd02a70291027b0265024f022101f301c501970169013c010e00e100b4009e00880072005c002e0000) else (0x2f213bbc84def212fbc84b6f2129bc847ef211dbc8466f2111ee06702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81bc09e02fde06702780bfe81b409a02dfa06d03280b7e81b40ca04dda06b02680b7c81a4092029d206502480a7c81a40ca029f206903281274819c092029f206903380a6c211fb08476c2119fe05f027807f0817c09e01ffa05d0268077e81740aa01dba0550268077e81740aa04dfa06102e80770817409a01dfa06102e8137e81840ba055ba05b0268077e81740b604dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c806708164092019f206102c8127c81640aa019c205902a8067c81840b2055f205902b8067c81640ae049c205902b806688134092011c205102681268813c092011c205102781268813c09a011c205102781369e11fc205f028813e9c0ce03701780a004f023003a8813c08e00f,0xa7e0a680a520a3c0a260a1009fa09e409ce09b8098a095c092e090008d208a408760848081a07ec07be079007620734070606d806aa0694067e0668063a060c05de05b005820554052604f804ca049c046e0440041203e403b60388035a032c02fe02d002a202740246021801ea01bc018e01600132010400d600c00092002e0000))) else (if page < 4 then (0x7b82e416e037b905b829c06fe20b10548247c41620ad048f882c415e091ad055829411bd60bb05782afac1760ad055d882a414e089e705b82bc14fce0b7054829f8414209d04cf0828413e091dd0508274137b60bb04f826f6c17609d04ddd827c13a09be106c8284133ae0b704f825edc13e097043eb82dc132097b704f826412f4209104682273c15e09f047e7827c12208fcf048823c1179a0ad04e82373413a091046d6827412208d9d048823410b9a09d046822f24152099044e48264122089a904c8244113320910448216fe17dbf85e6fe14fbf84eefe137bf84befe12dbf84a6fe11fbf8476fe119bf8446fa179be8586fa14dbe84eefa137be84befa12dbe84a6fa11fbe8476fa119fe07b03580efe81ec0b603bfa07b03580eff81f40f603bbc8586f2149,0x94b091c08ed08be088f08600831080207d307a407750746071706e806b9068a065b062c05fd05ce059f05700541051204e304b404850456042703f803c9039a036b033c030d02de02c802b2029c02860270025a0244022e0218020201ec01d601c001aa0194017e01680152013c0126011000fa00e400b60088005a002c00160000) else (if page < 5 then (0x91008c7803e3401b1200987003c28016020f90788386020fd0788386020ff0788387fc1f60db05dff83ec1d60bbff07b835c16ffe0f707382dfe41ee0d705bfc83dc1ce0b7f1076833415bfa0f107682b7c41da0eb056f883b41d60cdfd07883b41d7e20e906482a7e41e20e9054fc83c41d20c9f1074839c153e20e90738327e41e20e9073f0837c1ba0d1ff06f833c13ffe0e106f835f741aa0cd04efe83841ba09dfd070837419bc20dd06a8277f41c20dd06afc83841b2099e106c8324133f20e106c8327841b20d504cfc83841b20d5e106c8354193f20e106c835fc41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419e091f1070834419fe20d10678327b81bc0d0067832811c04eeb06d833c197d60cf066832f9c19e0c9063ea832418a085cd064831410baa0cd0648317e817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01dfb02f81700b7059029812dee0b704b80dfdc16e0a701bdb829c12e037,0xb9c0b870b720b5d0b480b330b1e0aee0abe0a8e0a5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c303940365033602e002b102820253022401f501c601700141011200e3008d005e002f0000) else (0x67030013804e02000733018009c0260100039800ae04e010005c01cc0056027008002c00e60027813804000f0073f818009803f0100031f80c004c01f0080018f806002600f004000c7003001300600200063381800980270100031800ae04c010005c018c004f026008001e00c60027013004000e0063f018007c020004f00158040016004f00150040014004ff818009003f0100021f80c004801f0080010f806002400f00400086002400e604000867030012004e0200043301800900260100021900c00480120080010c0057024008002e0086002b012004001600430015009002000a00218009e048010003c010c004e024008001c00860026012004000c0043001200400098043fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3ae057d502ae88146c40635e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f2a015,0xb170ace0a850a3c09f309aa0961091808cf0886083d07f407ab0762072606ea06ae0665061c05d30597054e050504bc0473042a03e10398034f030602ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x1900a8017a01900adc0275009d600f005ce00f003c500a80162803400b6005d846affe07c03000fc0780207e03e018007c03c0103f01c00c003e0180081f00e006001e00c0040fc06703000f804e0207c033818007802701038019c0c00300138081f80cc06001f0098040f806603000f004c0207003301800600260103f01900c003e0120081f00c806001e0090040e006403000c00480207f030015c07e02000bbf01800ae03e010005df00c005701e008002ec005701cc08002ee006002b80c004001767030015c04e02000bb301800ae026010005d900c0057012008002ef806002b00f004001670030015806002000b3381800ac0270100059980c0056013008002cc806002b00900400167e030015007c02000a3e01800a803c0100051800a80398100051c00c00540180080028ce06002a009c04001466030015004c02000a30015c0a802000b8051f80c003e0100047c00c003001000479c0c00270100047800ac02000b0047800a802000a0047fc0c004f01f808001efc06002780f804000f7c030013c078020007b0013c073020007b8018009e030010003d9c0c004f013808001ecc060027809804000f64030013c048020007b0015c09e02000b803d800ac04f010005801ec0054027808002800f60027808002300f7f030013807e0200073e018009c03c01000398009c0398100039c00c004e018008001c,0xff10fd20fb30fa10f8f0f6f0f4f0f2e0f0d0efc0ee40e9b0e520e090dc00d770d2e0ce50c9c0c530c0a0bc10b780b2f0ae60a9d0a540a1809cf0986093d08f408ab0862081907d00787073e06f506b90670062705de05950559051d04e104a50469042003d7038e0352030902c00277022e01e5019c0153011700ce008500490000) else (if page < 8 then (0xb905b8266e416e0a9f405e02e01640a404a7a8257d414b4a095bd052d6829410baa09d04ace825410baa09904acc825410b3a09904ae3822410f4a089042c6822410b160878b042fd03a8157e81d40cbe40ea055f2075032fd03c81d7d81cfd81ac097bc0d604bee069033ef034819f2811404bb40ca025d2065012ed03481975819fd816c0977c0b601bf605f02ddf02b805fb817c0af640ae047ba05500ad902a8056e81640ab54027cc0ab6c0ab5c0abe4072037e406e019e406e029ea015ea0259402b9405a025b404a005ca029012d2025002da029012d60239c0472808ea805400b5403a015e805400b54032015,0x7840762074006f706e206cd06b806a30681065f063d061b05f905d705b505930571055c05470526050504e404c304a2048e046d044c042b040a03e903c803a70386037203510330030f02ee02cd02ac028b026a024902350221020d01f901d801b8019801840170015d013c011c00fb00db00bb00a8009500820061004000210000) else (0x9d81d007803801900900292f03a00f007003201200525a07401e00e006402400a4a40e803c01c00c8048014bf81d007803801900900291f03a00f007003201200523207401e00e006402400a4740e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a32f18d4180040e046ed07001836c1b0c1ac056d60687067013ad415fc13801ce5870307201938b1bb41c8064e046d906d016b6c1abc1a8054d606870660133ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1c405d710075c405b71006ddac1fc07eed60fc03e6b0344eae343e8832fe8632ee362fde342fcdfa2e9df82e8da62bfca00ca04901c00a404c0088003081780b005001f008003e01a0074e80f403e01e00ec05401a8003c41d80e806802be3c05e02d80f807602000f805ac0080030817009e04d010007fd41d00b0054829af00f807602000f807402c01400658010006102f01700a0020bf02000fe07a03b017807dbc0be050027c134096f907a8357b41d60abdf06b831fd41ba0d5dd06c83576c1abae0d5fd05e82eef417609dbd05d82b7e41720b7,0xd300cd90c820c2b0bd40b7d0b260acf0a780a460a1409e209b0097e094c091a08e808b608840852082007ee07bc078a074b071906da06b5069f06890673065d0638061305fb05e305cb05b3059b0583056b0553053b04e40467041003c6036202fe02c2025301fc01a5015c013a011800f600d400b2009d00880066004400220000))) else (if page < 11 then (if page < 10 then (0x8003c41dc0e806802c2000f907a03a01b00b8d805c028013209404460028413c09c04c0242a01300900448218109d80bc05682a814808cb905b81e00800188003f41f40ec06e55400f804401e0048c01840ae03701000640110007d03d015407602000f80778806102a807c03a019eac70303e81b40cc02de807038003e81d00d603b01800b40492e01f00dc06002f015004400fe20cf05f02bc14c091e806c03401920c60625f010007d03981700792c02680f006002d0150093c41d60bb05802b414955005e01f0078013880b3bc02000fa07903b01a00710007e83d01e20dc056e0027812004f02000bc01f2e01f00dc06002f01500a401dd58e060e403c81a80d2029e046b1e2031408b69813801cb4c09800c6b02781300970437703a01ce0d706782dc14ddc0be05782a814c08ee006f030017c09f04e026813009601055400500180091c030815407601f00ed54042802800d0007903b01d00c205e02e0160070020be02000fa0740360170079d58e0606a03301926c06f03380f8070037019005b901800ba05a02b015009801c00971026c11e02b80e004c02000f806bd01b007c03b01800b405402400d54405e02200f804801e004dd86afbc81d007803801900a403a0058003f81e80ec06e01f00e006e032013005a000fe07a03b01b807c03c01d80a8035e80dc03e01e00ec06002f01500980357804001f40f205f02b80de000fe07a03b017807c02000f806802dc00d006002c013c09c0488238118020da067033019608ae406a03301900b405602a00880255103901a80cc06401151c0e406a0330190045c80b405602a008802400a0030012ba022009002800c004a3808802400a0030012f207401e00e006402400a5f40e803c01c00c8048014,0x140c13c21378132f12e6129d1254121811db119c114510e21098104c10340fd10f6d0f240edb0e910e3a0df10db20d9c0d450cfb0ca50c410be80bd00bad0b880b630b270ad10a880a0b09d9098f095d08e00889084a07e60777070606970640062805c4053a04bd044103ea036d02f002b4024501fb01b1014200f800ae00570000) else (0x14803401600a00490220022a007002881380980480085300d805c026812808800cbc02000f207603a01600717e04001fc0f407603700faf808003e81e80e806c01e5f010007d03d01d00b803c8e017007801d00d00500195c03001740b40540260072c008003081780b805801058010006102e01600a00209401a007002901300900112c03600f005a02a01200325803c01800b40540240064a00d003801800a40480089601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c5300d805c028013409400c88014004001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c03e01800bc0540260074b80dc03e01800bc05400e8800c004001100700300111802c00e004001900b005230038010006402c0140044700b803c01000740340148e017007802000e80500190007e83d01e20eb05df082f813e09a04b023bd01b80d806a8310129b80bc0500274134094dc05e02741340940466e02f014009d04a0232f014009d04d0250119d00b805802a4148088ec06e034019a0c40467d03b81d80eb06502aa8c06602b0138090047e8068032418c0c40445180cc04e024011c00d0007c83d81e80e805c4001fe0fa07b03b817d0007e83e81e80dc05e5c028013209604a02225006801800a404c008bc02000f20760340163f01c00dd06d0330139a00b00488238118088ee05f02c015e0aa0534001e20ee07603a01a1e20ee07603a01a00b09601b006002d0150032000e106e03601a00a0e806c03401920c40446c02e013209604a0223601700a004c8258111a00b005002441180888003c41d80e806802c2000f107703b01a00b0,0x140d13b6135f130812b1125a120311ac115510fe10a710500ff90fa20f4b0ef40e9d0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08e3089a0851080807bf0776072d06e4069b0652060805bf0575052b04e10497044e040403ba0371032802df0295024c020201b8016f012600dd0094004a0000)) else (if page < 12 then (0x18d015c02ed620d606a01580a97e81580a801600a36c83801b406002d71006002f014808003e019005ce80d605b01f00f007600be205f823c08003f815c04001f8f01840ae03e01b808003e01a8c01600aa037010007c033c08d5e05a02b0152f808003e81e80f205c01e4001fa0f4070836c1771802c00dc04001d00c805a5c07f03580f806002f015003a5006802480e0060029002df010007d03601840aa03c8e01f40aa03b010007c03b2e02780f806002f015009a5006803280e00600290134600b0037010007c032008be02000fa07903601ac0771c02e00f003e01d00a00323803c0100074034011002de010007903b01d00920389d812805401a007003001729022009002800c0040016f207403601a00ca0440125e40ec05e02c015c08c0169b81d80bc05802b811802d7903a01700b00550220052fe07603701a00ce0460135f40e806c0340194088024be81d00b805802a81100291903a01700b0055022005232046013005801c008003c7c0e806c03401940880248f81e80bc05c02d81280351f02500a803400e006002e3805c01d808003e01d00a5f010007d03a018409a02d8003c41dc0e806802b75418a0bc0500274135ec0f1073833c1920a6fd07a03c41c20cd05dfe83c41dc0e80708336f807f03e81e40b803bbb05802b4148091045de010007903981a00711c016808003a01a002de00fa0790308124053c80ac0540294109f80f807a83901a90007903b01d00c205e02c01400700208003c41dc0e8068030015c0a804800c2c0080030817809e0490100066f008003c81d00ae03800bde010007903b01740aa0388c01840ae03701000640296004001840b80570280082300370100064028011003df010007d03a016c07601dff07603ac19e0ca05d82aa000fd07883b81d00cf066c600b003800c8058028008,0x14f114cc148d144e140f13ab135412f0128c123511f6119f115510fe109a10430fec0f950f3e0ee70e900e390de20d8b0d340cdd0c860c2f0bd80b810b2a0ad30a7c0a2509ce0977092008c90872081b07c4077a073106e8069f0656060c05c30579052f04e504a9046d03f00372030e02b70260020901b2015b010400ae00570000) else (0xfa07a036015409a03c01c00c8048019d600cc06002b00fa06d02065e0e2030013804000e5fa2e884a01580a801b80c004c0088003e81e80e805c01d808003e01d00a63405702a006e027c6c5d105702a006e027c680ae05600ec057d007803801900c005a02a01200500199741e20e10688138091c404001fc0f406e02b8098033c403f815c04c02000c8050011ac41c0060e2046406002d012008003a0190065540148044014009aa8110027812406002000e8046aa006402200a004f4037681f40da066016ed833417609d04a0233811abc2c00e004001f40b4054010007402f36033815c07c03801b80c804c01fd806482e0132096042cb00d804d01e00c005a024008ca0070030014808c01155022004f02680c0040019008f2030017c0b405602a013803c0128c016007002000c804e3807d02d80ec04001d00cf3e376f5638181f40da066026c001f20f60708354171da8d5e06a0330193e41e20ee074038419e0b08003081780b005001c008003201600a6a83341760a004f82778808003f81f40d605e01800bc04dabc1c006002d01580a9c408003e41d00d80500266ec14009d04a02301172e02780f807603001780b404dc08d5e013e046af039f6a381c780bc04f01f008003e016008d8010006102f0154040015d6205a02b01522004f018008002200c0044780c205b01f00ec04001f0074001f40c205b02800f807602000f805bfc1c20dc06c0340141c08d5e07902d0164033c408882000fe07602f008003e00ebe02000fe07d0360170077e00c004001d00d005002200e0060023841b60bb05002741291c01e008003a01a00a0044017ac41ae05a02a63706001032f8320091a2419c04ed120cc0265f805600b2fc02a0051970180040,0x13f01374131b12cf125c11df11a0115411151099104d0fe90f850f600eef0eb00e4a0e0b0dbf0d760ce90c780c2f0bcb0b810b1b0aac0a620a0b09f309a7095d091e08c8084b08020791074506ee06a50641061c05f705df057b052404f2049b043703ba0371032502b4025d01e201990135010300de00b90094006f004a00250000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0xba409c04c0070031fa0fa078838419bc0c0477804001e40e806803001680a804801c006002555025c06e03380f80760300178038009c403b00e006002f013008003e0160077403400f007003201800a404c02400a7603400f806e03201800a404c02400b7a01f00f007603001780a804c01a0077402e01600aa04401e00e006402400a4001f40f407403081700b005001e0082f012804001e40ec06801800a40117809402dc10007903280dc060029e406a03200dc05e02700900280090007903a014409204501000640290007d03c819c06e0300148092fc08003f81d80da06b01f00ee000fa07402d80f807602a00edf810007f03b01b80d603e01ddf810007f03e819c076037017cb807c03b01800bc04c011005c001fc0f405701b808003e01ab002000fa06102f016004001d8f017807c03b010007c03a00e8003e81d00b603b0100074029c80d4066016809402400a00344009e04901800a40400110074700c205b01d808003a0148f017807602000f805801d7c04001fc0fa07402680eef008003e81e40ce037014ca00700300148098022005be02000fa07903580ec05b7c04001f40e806b01d80b6f008003e81e40ae03700ceb1030817c0a804ff405e02e01640ad04c8217880f9048eb10e204a410007f02a008003e01ae202000fe06e02f00c005e02a00f803b8807f03380e006002f015005b8813603f819c07c038014805a3803b016808003a019005ee02f013a09a04a0246f807d03d01940b804d01e6b103501980c9ac40fa06d0330137f819c09e04901b80a4048019d6207f02f815003ff40f4074036017007803801900900291f04001f40d805c01d808003e01daa802900c8028013e80d803e01d80c005a02400f802fab9ac758808f58804f88136097019c07003001780a802dc409b019c0ae038017805af808003e81e80c205501e5f00fa07a03a01b00c203cbe02000fa06c02a8134079c403f81f4041e20eb05d82b4148091e201f40aa038012008003e01d,0x16c016811645162d159515151497141b139f132312a7122a11b9114810d9106910060fa20f3f0edb0e770e130db00d4c0ce80c850c230bbf0b680b110aba0a630a0c09b5095e090708c80872084f07dc075e06fa0696063f05f6059f056d052e04cc048d041103a0036102f202da02c202aa023901e2018b013400dd00ad00640000) else (if page < 15 then (0x1c40bc04601000790308080032008d003001480980400110070030011e807c03b01800b405401f00e8046000f207403081780b805701b8083801800a404c02000e804401c005e006682f817009c030010005e01f8003e81e80e806c01f00ec05401abc05801f008003e01900b0038011ac438817e04001fc0a801f00dc4009e04901800a404001f008f1025811c01800b404001d002c001840ae05001b807c032014c205701f00dc03e01a00c8052f812c04001f40d603b01800b78808003f81e80ce03001780b6aa044009e04901800b40400119701b809e03e01b80bc0520118003f81c20d806a834019c0cde202000f207403380f8052016e201d805e029010007c02c011be047010007d02d80ec04001d8003e81b00aa03b010007c03b7901800b405402000e80680193b01800b405402000e8068019d00d805b82a414009904400dfa01b00b705802a413208801bcbc0b0030014809804001900447007801f00e805002200be204780fe057010007c03b6004001840b805700f80662002f016808002200b0044a00d003701800bc05202494012406e03001780a40491c02e00ec04001f00e80323803b0100074028011005c7c10007d02d80ec04001dbc02000fe07903a016006f7c04001fc0fa07403600ee3005801880a404a02000cdf810007f03d019c06e02f94019c09203001480900331802c00dc04001f00c8052f008003e81e40b005701bdf810007f03d015c06e01fbe02000fa06c030816c0777c04001f40e806102d80ee3005802b80dc04001900a7403601520a604c82581117c04001f40d805500efa02f01640a904c8217e41e20ee070832416118030815406e01f00ccb00fa06501800b40552803c81940600290134a00d003701780b40537c04001f40f4065016df010007d03d015403b2801b80bc05a0290045b82a414009d04c821ef007f03e81e4092037cbc0c0048010002174813c09000f0042e902601200180085d204f027003c01c,0x167916081599152a14ba144c13dc136c12fd1297123311cf116c110a10a610420fdc0f780f140eb00e4c0de80d850d210cbd0c5a0bf70b930b3c0ae50a8e0a3709e00989093208db0884082d07d6077f072806d1067a062305cc0575051e04c70471042703de0395034b030102b7026d022301d9018f014600fc00bd007e003f0000) else (0x11e02f00dc05e02000f806401d7c04001f40f404d0168077880bf057dd02aa047817609d04d80f80400160088013f41e20ec07403841920afe203e817c0bc047822fb51abc0de06402780be3005802a80e004001900b71017e09fe203fc17fd58e0606f032013c05ffe0fc07d03e01ec0e006f033c1800be9600f005e02d015004400b740120010aaa0c806001200815541800a802000a2e8026003174013c01eba009c00e555060027008001caaa0c004f010003d740b4e022ba45a90115d22d3827804401e8003e81e80ca03b01800bc05b0007d03c815c06e02000c8052aa071025e03001680740320119701fc0d603b01b80c005e029d62073bc05c01f00ec04001f00e805001d74813c09c03080840336004001840b80580278083e813c09a030016808003a0110075f010007d03a01b009a01db002000c205e02e01400337804001f40f206802b80e2f012804001e40ec06701800a404dac4aa814e06701b80bc054028013c09a00e0025e010007d03c81a00b00388e017004001d00d00323005801c0080032014003eb103c81680b2019ed610007d03b017607903af803801800b405402000c8058022005aa81c408f00bc05602000f80123007902a80dc04001f00cee03681a00ce066831011808ad6207f037819005f3e0910478196dc10007903280f006e03201800a40292e01f00ec06002f016809801dac40be054027807eec1600ad0550290119dc0e606f03581a00cf065032009dc08d5e16004001f40c20500278080033d58e060e607201980c9c08d5e5540e2018406002f014807c0337808c02dc10007902c00dc0400190046e02f00f806002f013008003e0160075b82000fe06b01e00ec06e030017806b8817c08e02000fa061012808003bc08d5e118030816806e01f00c8052aa04b807c03701780a805201100270235784600c205a01b8074032016,0x1565150114aa148713fa13a4135a130e12b712941271122511a81151112c10ed10ae10891064103f10000fc10f9c0f770f380ed50e720e0c0da80d900d210cd50c7e0c0f0bb80b610b0a0a9909ff09a8095e090708c8086f07f4078e073706d40695066605e90585054604fd048d040d03c1034102c3024701ca015900e600730000))) else (if page < 17 then (0x1abc1c007902d01640337c04001f40d605b026ee033415a09d04d0252f807d03c818409a02d8c018409202900e80663803b00e806402200b8e01840b603b00e8066f007d03c81840ae037e200bc05a01f00e80475783800e60608003841bc0d80680277880ff07882bc1220849401e40920300148090023dac3880fe07e00838803f017dd0016809402400a0034e80d605b01f00f007602a00fdf82aa0710122025002e3405702a0120031bf00ac0540240063e40bc04f02480f806e01f00c80478816104001f40e806101c008003a014bc04a010007903380dc060029e203c415a0a9ba009e04c0240043b00c90548280132094bf02000fe07902f013c06e02ff907b03d01e20d805c7101dc0b0057827c109b80bb05b82a414009d04c82135887100f80780385d004c00dc04401700500132412208a044e803241600ad050024411de20cd054828013e091aaa0c0057010005d55418009802000633c12208f04257e2aa804a2810c084bf02000fe07a037015c07d7804001e40ca05802280e25c06e01f00bc0540290075e02480ec06e01f00e80676014006002d015004401c00c0044b80ce04f01f00c005e02900771023c06102d807c0337e8ba20ac054009788136034819c07c03800b4001f40e806102d80f807602000f805b5787102f20e004001f40f206c030015804001f00cc7009a03b010007c03a014d5e0e003501980c8060bf02000fe07a03c813c07c037bc01f40f2076030816006f74813c09c04c02400437d05b82000f207402c00f006e03201000640291c030816c07602000e8033811abc23c06102a00f807601f00e805aaa83f018007c0207d03c81840bc04f02680b4041c0c0e406a03301938803f00fcb00d803c01680a8048011,0x13f513a9135f131612cc1282123811ee11a4115a112810de1094103d0ffe0fdb0f8f0f2b0edf0ea00e610df20d740d100ce00ca10c580bf40bab0b610afe0abf0a660a3709e109980959091a08eb08c608a4084d07f6079f074a06db0677062d05ee0597051a0473041c03d0036c031502c9023101da015a011b00b9007a00570000) else (if page < 18 then (0x71007bac423c05402780ec06e02000f803ae9035412a01c00c5d208f027813809001f00ec040016008003b0017809e04e82681300940480233880fa07a02f81780b8052023c11310027813406002d010004401dc404e8264123b40d906482675819a0bb056828013bc0c0fa07b0330190077740aa81c408c016007002f010006402c00fba01c403080840332e037013c07c03001780a8023fe0de05d827c1340960477101800ae03c010005c0108003e41ec0e806c5d004f026006e017bc02000fe07902a80dc033ac438807e03e01c30015c09c04c010005c015ba409c04c024002a010bc05801f00e004001f00d006402c014e805802a414c088ec05802b415408cba011804e026007002000b0023b51d04d5f55023c05e01d80dc04001f0070012fc08003f81f40dc06002d015009c03b01b8078025c08d5e55408f01840a8037017808003e0048003f81d80b805b027813407c03b00d4001840bc04902280f806e01f00d0066000fe07902780dc05e02000f80678812e08f01dc06002f010007c0232808c00dc060029013007c032011bc05c01f00ec04001f00e8038019d58e061c404001fc0fa02f01680a6000f207403081700ae037010007e000f207603a016004001900b0052fc08003f81e40bc05b01d80de6e03701800a404c01f00c8046aa071025c12801780a4022006aa812c03600ec06002d006001be81e40c205e027813405a019e105d82dc15e0a704f821006ffc0d604f02680ec05a0240067102fc11e04001fc0b602000ffd02d80f807602a01000740330007d03d015407003201200778817e09702000fe06701800bf8808003f813c05e02000f806b8813603c815c07002600fc6006e029010007c032005bc02000f207603a0184033c408e82000fe05b010007ef008003f81e40b005501bf100c205700f806402800eaa81c408f007c032011004cb80fe04f01b80bc052011e2047805e02000f8064017c409701ac05e02900f80478807601780a403e019008e00290130080032016002f1026c07f03380e005e016,0x1767175116de169f161215a2153114cd149d146e142513d9134c130d12a9125311fc11bf1180112910ea109410480fcc0f900f540eee0ec90e560db10d240ca70c2a0bba0b490ad80a6909f60986091608b2084e07e80782072006bd065b05f70595053204ce046a041303bc0365030e02b70260020701b00159010200ab00570000) else (0x3880e104e8267b81c80de06a034019e0c9047013a000f9070833c19a0a0e203f41f20f1ba01c400f0070021c407e83e41c374038809d00f00435819a0bb0500274123c20d605d828013a08ce2027c13a091e203b01cc0b00568233880ff07c83c7880e104f8277e41c20bb05b827c133c406682bc14009f04efc83c41d40e98003e41c20de06803341410007883b81c80d006682c0153e20ef07202bf5019e0be050027c13408ee106f835013fd40e405b82a414fe20ef072033fab81cbfc1e20ef0727f837c1a80cfff06f835013ffa0e106e835be41c20da06ced03581a9d40e607255409601b0076030016804400bc403b00e004c02000f8068022007e203e01800ae03c00ff880ff07582f015e09ae200cfb41cff880e406782c015e091e2047c10007903401840400199404701b00b804c81a00b803c01c00a404c01f00e8068019abc38811f07002000fa079036018004001f00cf02357955038816103080a403a0198003e81d00d806102f01700b003c01071027407f02d80a803bc403c81840aa02400f80663c06102b80f806e01f00e806a7407d02d80f807602a00fcb807c030017808c03e011e202000fe05b015008003f1e02d813c07c03b010007c023c409d01740b603e0155d02aa047823009e04c00f806e02000f8068023ac438807b038016f8813603b019c0ae04701f00e35885e010007d03c81a00ba05a01c5f010007d03d01e409a03cd621c403d81c00cc064c6c5d10e203c405c02cbf45d109602b015004d01e00c005510018008002e011006001e000f207603a01840bc05802680e0041e20cd0580280122088042f101e20af054f101fe0e406702f01600af055027813a090,0x1356132612b6126c123c11fd11cd118e114510fc10cc1082105210220fd90f8f0f600f090ea50e760e200df10db50d860d6e0d3f0d100ce10cb20c830c610c3f0bd90b680b1e0ad40abe0aa60a5c09f80939089f082c07af0765070e06aa065305fc05a5054104f7045d041e03ba034702f002a4025801e5018e011100bb008b0000)))) else (if page < 22 then (if page < 20 then (0x7023769740388021008f410e201f00f00720384b00d803b01800bc05a00cd621c407f81f00c10007e836c1780bb0500276e8071025c11e01800bc04c02000f80440097804001e40d006102a80e2f008003c81cc0b0038aa81c409704a005e029008803f811abc1c005f02a007ee8155400fabc2f012807e03e010007c035019006e030014f1010007f03c81740b602ac6c5d10e202c005c028aa8023e204e80fe06b016806bd01aa0bc05c02c815a085e046af0e205f023c08003e818404001f00b003b5887102f00e003c81d80ab74023809e04e013407602000a6e03341780bb04e82501176004001840b8058028007f5881fc0be054027eb10bf02000fe079037015009e03e01bc4006002f010007c02200c0047f83ec1c80d4068033c1980c9063013b5881840be05400feb1097019009e03e01780a804c01fff07d03d81e20de05f7101800ae02000b80380180085f40fa06b030816c07c03b00fdd00e2038403c01cba01c4070826405e02d008f1025c11e03d80c005e02000f803b589740aab7e8ba21c407880b0051ac41c20d906481580a9c40bf02000fe07902e816f588710230055010007c033c409d01f40d603e00d002f8817902c00c005202000c8046aa047807c03b010007c02c01100580123c06101f007c03401600757e0e2047805e02b010007c01c004bc02000f20760308154071ac438817c0bc01f40f206102a6783141600a0048823f5887100f807001fd54027807c01e004fd07883981c20cd05df4037685e010007903b01a80c204901c5f80e203c40ca025ff07883841b00cd0507101fe0fd078ff83901a80cf064824410804ee2030013e099048f703901bc0d4068033c19a08e0277101e20af056f101f20f10600047fc1f40f6072035019e0bee2027c13a099e2038413e099c005f02dc14009f04cdd007f837c1a801e,0x152314d7148b143413f5139e131112ba1270120a11be119910ff10a8105c10440ffa0fa40f0a0eb10e4b0df50d9e0d5f0cdf0c7b0bfe0bbf0b4c0b030a9f0a3b09fc09a30932090d08c10875081e07c5076e070a068a063305c00569050304ba047b043c03f30373033402eb02bb0258021b01ab017b013e00e800b80088003f0000) else (if page < 21 then (0x7020e2038018009e0488087880c0057027807fd80e106b034019a0c40464001fa0ec06e02ec1600ad01dee03400f806002f014809801c008d005802b4140099048823b841aa0b7050026412d97818009c04c018404374013c09c04c0086e8871018007001f80b00218d03880f101700b3fc1e20ec074034019a0b0e205f00fa07903080a403b9783880c002000b80580108003e81d00d603b01800b4053c40be047010007d036017004001dbf05d0094046015009801c00dc06002601000440159e0c906002f81760b705782b014c09904802138811c010007c03a01400665e0e2030008001c00c00438812902a80e004802000c8023880cc06002400c204c0108043fc1c80d4068033c19208e0276b12e907102f811e08e027813809004001f40c203e010004388061010807eaa871018004000e0060024010ba01c404880700317403880e104800872f83f81fa0e106c027c11e04e0246af0e204e80fe05602a008c03bc407f03f01f00c003c0100041da83880c00570240080031ed617807f03e010007402c00defc02a0130090004f403601a00c90630217b51554180040e201d80b00380178080032014003f6b0e205e01fa0e104001e40e806801c4001e20ee07603401800ae0560243a01c20d00648318152099d004f02480e0060029012008002200e8003e41e80e705b82a7579740aaa0e00306362e8871025c0f102780f806002801375639685f01e20ed05682000fa07901df102fc13a04001fc0ec06b01f006bab1c0c2f010007e83c41dc0d005802000f207603500e35887102f008003c81c00d005801c5e010007f03c819406e029e203fc1e20cf057827ee8044013c09c048013c09a03001046007002000c805001e007ba411c04e026012003c010006802000cbf0118054027013009001c005a38061028813408a03c01000740292807602d014807402200e005f883b81d40e807203401980b00565d004e026009e038018008002c0110060022000fc07c83c41dc0e706602c0159ac40fe06f032013f601900b7054028013209404802138817e03f81f40f205e01f71005a013008ca00f206701b80c0052024,0x1873181a17dd1787172316b4165e161515c9158a153114f2149c144513ec13891318127111da1183112a10c610620fff0f3e0f0e0ea80e690e2a0db70d510ced0c940c2e0bef0ba60b740b030a830a1209bc094008f608b7083707b707460692061f05c8057e050b04b4043403ce035d02fb028b01fe018d014e00de008700570000) else (0x3841800be05b827c133740aaa12c08e00f006002d01000740230007e83bc1d80e907202f01760b0056dd204f00bc044012008803c009dac3880e103c00835887102fc17c08e02000f207002b015004001d00cdf82aa071025812808e04601e2038018008003a019005001b1b174438812807882a006002e0100074032011ff06782dc13e09a04c8212c008003e81840b00500100077811abc23c05402780f807602000f807401dac425c066032013c07c03b01800bc023ac423c06102a00f807602000f807402d3a035816c07c03c01d80b4035c0c38813607c01f00e003e013005afc04a015a0a501b80bc022008ba0555002e360e203c405c02c0145f80e203c4058028bf41c407882bc058028aa811e08e00f8076037010007c03a0110055d02aa802f581a1cba011e08e038019c0cc04f027007c03b0178082e8071023809e04881700400180067101e20ee07603401920b00568232e8071023809e04880800300140064041e20ed07203341700b705802a4111b40d406482dc1320940445d00e2047813c09101f00800300160076b10e205e01c007903b01680addac388101078838404174038811c04f02440b802000c0053880ff07703501a00cf066824410974038811e04f02440bc03e010006002ddac2f00fe07c02000e806801bf6b0be03f01f008003d0170079e20ec056829013a091d6216007c02000fa06102f01400410007e83c41dc0e406802b0152091ba0555039ce80d605b01f00f007602f00d4600f206101b807c03a019ba41c404f024403c01c00c6af070017c0a804f00fc780c204f01f00bc04001f00d6af08f03800a804f01f00ec05e02000f8077b01800b404802000e8064017c20c90548280132094dc06682b414009d04a7883841920b00548280133fa0f107083781b00c90506c03581a00ce0648310122085e203841a80a004f823b8185f01f808003c81b00cc06401e00ef880e807203601a80d0066032418dea0f1073833c1920910275d00e2030012202200b80280099783880c005600b0043dac38813607f03e007c02600b57e01b807c02e00a0025d00e203840aa015c005c02b81580a90530290120088e202000f20490148080033d80bb05802b4122086,0x194a190118811803179d175e16b715f6155c150614a214151395131512b1123e11d811b31167112810dc104f102a0f760f030e920e1f0da10d4b0ccb0c650c190ba60b350ab50a4f09e909a0092d08bc0897083307dc0783073706d3064605e5059c055304fd04a7044403fa037a030902b3024d0201019b014f011000a000490000))) else (if page < 24 then (if page < 23 then (0xe203fc1e20ee06682b4123e20e105b82a413209101bc001fe0f107203781760b7ea074039016e0b00548223880b8054828013a099042ca00ca03701800bc052008e2038018009e04e008403955038817f00f80740280119d01f40b603e01d80a803fc40b082000f20550100066c007d030813c09201f00cdd02aa071013001f00e80463803c0168074034019008df010007d03c817c0b603b8e017009a03b00f8074023fe0eb072035c19e0bb05bdfc0fe06b027813407602d9601ac09a03b01800b40231e03f813c07601f00e8046000f204901800a4040019e201d00c2055012007c0330007c83841a00cd0500266300290100064026011fd07883b81c20cd054f101fe0f1072038413fc407f83c41c80e106a7e83c41c20cd05d82c35783800be054027807fc41920b80548290123e20cd0578280132091f907883841bc0c905046006e01f00c804400b2c01d80b4052011005df00fa079030816c077abc1c007d02e815803b9e0cd05802a41400918e018409a02d00e8066000f907a03c41b00a9aa81c401780b4052011f106482a414c091f9070830013e09de202440f0067013ed833417609d042d550600240080010ba01c40708084023b00b704c82501100878f04001c20d006482740b603e01d808003e016d506682f013a09a04676b0e203c40f0020d121c40bf033810007f03c81c00cc06401f6892aa07102fc12c08803f41e20e1040013c07c030016808002355025812808803c417c0af01e00ec07003701800b4052020008f6b0e203c41c20d806a834019e0af04f80825807d02680c005a02a008e002f816e09f04e8266000fd078833414009d0467101e80a404e82675885e02500b704001e40d403701800a7581a1c2f80ff07e03e01e20e4067832417c0bb05b82c815a09f04e82000fa07902700f006fc407f83c41c80e1067eaf0bc04b82500fe05b82000f204f01f00dc06002f014804757974038817809704a01fc0f804001a006002f01480475785e01fc0f804001e40e806a03201600700378f015c09e03e01b808003e011,0x178c173516df1688163215db1584152d14d4147d142613cf1376131f12c81271121b11c4116d111610c0106910120fc80f7f0f350eeb0ea20e560e0d0dc40d7b0d310ce70c9d0c510c080bbe0b740b280aec0ab00a730a3709f809b9097008d8088f085007c306f50627059a054304fa04a3046603e602bd027301b200fe00640000) else (0x17c04001f40e805b01e006eaa071025c12801f00c005e02a0148047681a80c905b826410bdc0de068033c1940ae04f024011404ed621c40bf047810007f02a008003f9a0c9054827410b7e8ba25540e204b02500ee067830015e0ac01c00c0052011e203901c20cf06482bc14c09f0276342e804a02300ae0540260070037018008002200aba01c404e807803155023c05e02780ec06e02000f8013811abc38811d03e81e40e406d03501840b805a02b0094044020e066362e884b815c0ac039019009e03e01b80c002400e00276b3a087102fc17c09d03c41c008003c81800b603e0155d02aa071023c11c08c04401c209d01f00e0060011e046af2aa071010007903081700a003c017807c03bc08d5e55408f015009e03e010007c03200e0026b10e205f02f013a04001e40e807002c0150071d58e06554097019009e03e01d80c005e004bc04a016e08003c81d00d003701800a4049dacd121c40bf03c41c20d505002000f803ed6217e07202000fe06402a013c07c037bf04e810007f03c816c07803b01b80aae8155023009c04c00dc0520200050013c41b00cf05b82b4132094048823811bc08d5e17804001e40e806102d015006f74038809e04c00b4052022010004400bb80c005e02a014808003e01a00b0046aa04700b604501e008003a019008801b811abcaa81c408e04600c202900e8067579740afc55508c03800f202000ceb10bf02000fe07d032015009e03e8003e81840bc0500100074034014aa812801b80c00520240088028009ac438817804001f40f202000e8066aa071025011801800a4040019005740376955038812e09600bc05a011e204640fa07903080e004001d00a702357955038812f03080a403a019f205701f00dc06402600c8050011a007c03701780a805202400f80479f87101fc0fc06001e0040011f107203841a80cf064823809d3603b015c07c03701900a400f3603c815c07c03701900bc00fe20ee066832416e0b00548247fc1c80d4068033c19a08e0276b10e2047c0fa07903801840abe20d005b82a414009904880dffc1e20d405d82dc13e09701bf101fe0f1067832413e0960424001fc0ec04f01800bc04c01fff07b83901760b7057823806f55038812f01800a403a019008f1025003001680a403a019008d7e07402a414809901880bc05bc08d5e1c408f01840a801f0075d00e205e41c209901800b40231802a80dc05202000f80640230007d03d013406002d0120077e81e40ca03001680a8052026be02000fa0790358134077f20f107703901c20cd058580100061027813403e01d,0x1d711d1a1c9a1c511bd41b611b251a6419f3194c190d189a17cc170b165715b01509146f13d5134812bd123011b0113210b210350fb50f350eba0e3a0dba0d470cd40c640bf10b7e0b0b0a980a2709b4094508d60870080d07a9074506e2067f061905b6055304ef048c042903c3035f02f90293022d01c90166010400ad00570000)) else (if page < 25 then (0xd621c4094839010007d03c8184053d58e065540e204b82500e403c80f805e029008f101fe0f807b03c41c80e0067832418009f0106b10e205e00fa07903b018407c02000f803b5887102f816008e02000fa079030808003a017d621c404001f40f207603080f804c02000f805b5887102f811e04001f40c203e010007c02c00ed621c40bc01f40f2076030816b880ff07c03c41c80cf06682a413e09dd621c409702000fa07903080c005e027010007c01d0107f83dc1e20e4067833416e0aae201d0060029013008002200e0040017880ff07b03c41d00e7072035019e0cd05702781217e0aa81c4097030015209904200c005e02d010007c022004aa81c403a00e006002f016808003e011002df80e203fc1e20e406f030015c0990480214051ac0d0e0d505e027413402d008803758871025e07d03c81c00c3c404001f40e806c02e00c005e02d0066340e203c415c0a902800c004001d008803b880fe0720380180080ee07202f81760b705802bc11dc406002701200610108043880fc06002bc0f8031008f101dc0e406782c015e09fe203f81800af03f00c4023c4067030015c04e0188046aa833818004ee806ed2aa07100bc02f016808003e019008e5e0e2030013c09c01780b4023e20ea07202dc1520a4048f1010007f03c815406002d015009001955038805001f00c005e02d010006402200c0055540e2047c1e20af01800b4052020008f1018009d00f0060021c4060027803c01c00c0042aa013405a00d0035d12aa07102fc12c09403b81800af05602000fe07903800c0052024008802b1a07101e202e0145540e205fc1e20af01c00c005a029010004758871025c08003f81e40cc03001780a6fc174038812e096030015203e01800bc05a0120088026aa07102320f105780e006002d0148080023d00dda5540e205f405e02d008e5e0e20300138021008dd00e2030013e0180085540e204b0238030016808003a00f0036b10e202000fe07d03c80c005e02dd621c40bf04b825808003f81d806002f0168032e8871025c128078830013803e01800b4038011006f1025c03e01800bc05a011003f030e204d825c0f803e01c007c03001780a800f55003a011006801bab1c0c38808003f81f406002f016806b811abcaa81c403080f806002f016808003e01d8003c41dc0c004800f807603001780b404c0200088038019c4078839015e09f048ea832416e0a904f8266e8071023e0f105780c005a0290100074023c408e030013c09c04c825812003e01800bc05202000f807402200cd5e5d00e2047c1fc0f804000f806002f014807c022004e203c41c80cf05782460ff83781b60cf06682ec13a09a,0x1e5c1de91d4f1cb71c2a1b901af61a5c19f6197818d1186017e2173d167c15ef155514e21489140b137e133412d1127a122311cc1175111e10ec105f0ff90fa30f250e8b0e0b0dc10d6a0d2b0c360bf70b6a0aea0a3609a9094308f708ab082b07b8071e067706130579053a04ba04200361031702ce0241016800b4006a00630000) else (0x344955038810007e83c41d00e407083401920c005702b015209904802000fe07602000f807603001700b404001f00e8046000fd07883901a00cf064831c1800ae0560243880f1072030015c09004001f00f203001780a0040011c681c407c03841800ae04f01f00f207001800b4050020008df80e2030015203e01800bc05a027010007c0320110027101e20e406002b812008003e01e4058028010004758955038808003f81e40ea02000f807402200ce203c41c80c0057027c12008003e01e4050020008e5f0e205e025810007e83c41c80e105802a410007903b013405a02a00c8032000fd07883901c20cf05802a75887102f012c07f03e010007903800f806002d015008003a0190066b00e203381800ae04e026006002d0140080023ac438812d04001fc0f20700100074033c407883901c00c004001f00c1ac0aa81c407883901c20cf064830015209f03e00c005e02d0100046fc15503880c005480c005e02d012808003a019008eb12aa07102f208003c81c004001d00c8047880f107203001200800308046e815503880f105f02bc07003001680a404001f00e8044015ac438817804001f40f2061028013c05a020,0xd9a0c160b7e0acc0a0b095708b208180773067e061a053f04a5042503c102e6023f01b2014e008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1620 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9966 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000120020112000102010000520002010001804000000000000148016001a0020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9967 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9967 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9967 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9967 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9967 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9967 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9967 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9967 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9967 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9967 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9967 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9967 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9967 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9967 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9967 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9967 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9967 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9967 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9967 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9967 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9967 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9967 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9967 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9967 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9967 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 20, refAt (1600+i.val)<9967 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1620) : refAt i<9967 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9967, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1620) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9967, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1620
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4670083c280c020f03d30083c110c020f03a30083c1114020f02890083c0044020f06dd0083c3164020f0c910083c043c020f01d50083c0d4c020f02570083c0704020f0c0d0083c252c020f013b0083c041c02c3016f00b0c05e402c3017b00b0c30b40c45013b8223804ee011a013b8431804ee1272013b847f804ee027e013b81c2804ee18b6013b8337804ee0a82013b8273804ee072a013b8058804ee02c206f68083c1fb4020f04490083c1114020f04430083c18dc020f04590083c1cac020f05f90083c0a8c020f026d0083c1c84020f020304e34040e1806010381458040e190a010383338040e087a0103821c8040e08d2010382198040e085e010380558040e088e010381a48040e011a010381988040e18ae0103814b8040e01ea010381e98040e1316010382218040e0c020103821b8040e0876010380818041e0602010785f68041e18de010781ac8041e0cfa0107800a8041e162a0107862d8041e02f20107809d8041e025e0107835d818da02070c030081c1804020704370081c10ec02070c850081c199c0207043d0081c10e4020704690081c10cc0207042f0081c28ac020700ab0081c111c020703490081c0234020703310081c03d4020703d30081c110c020703a30081c24e4020708ff0081c0044020701030083c0bbc020f0c890083c0df40cdd010386018040e18ae010381248040e0cce0103821e8040e0872010382348040e0866010382238040e0692010380468040e0fda010382218040e0746010382248040e088a010380ea8040e18c2010385778040e1736010381438040e041a010381a98040e0ea6010384e38040e057605d08055c300c015700f50055c0f4c015702c10055c110c015703a30055c3214015708ff0055c1124015704470055c1114015702b70055c1834015704350055c26e401570adb0055c2b74015704330055c218c015704690055c10e40157043d0055c131c015706930055c199c0157062b0055c1f5401570ac30055c219401570b090055c253c01570b4d0055c2d3c01570b7b0055c18240157029f0055c1f74015702a90055c0094015708fd0055c033c015700df0055c041c015701750055c064401570bdd0055c09840157029b0055c0ce4015705fb0055c02ac020706250081c245c020705870081c2dbc020709110081c15d4020704c30081c0a540207032d0081c0acc020701cb0467402ae088600ab81d1802ae113200ab83dc802ae076600ab80558040e055e0103808180cee053a05ae819cc300c06730443019cc0e8c067308ff019cc0adc06730851019cc0ce406770625019dc245c06770911019dc0cec0ab3022504ae40ce61806033983dc80ce6022e0339815780ce6067205598114813fa04c30c030130c110c04c3060d0130c10d404c309b90130c1f7404c300250130c111c04c30adb0130c10cc04c304690130c10e404c3043d0130c0a7c04c308fd0130c064404c302b70130c0f4c04c301750130c0e8c04c300df0130c2f7404c300630130c102404c306670130c131c04c3062b0130c2b0c04c306930130c1f5404c309bb0130c1a4404c30add0130c218c04c305590130c17ec04c305b50130c1f7c04c30b690130c193c04c308570130c130c04c3032d0130c182c04c302250130c09840c3301cb030cc084414f505b58601816d602ea05b58031816d607a605b58221816d6074605b58223816d6050a05b584bf816d60fb605b5850d816d60cc205b5839c816d6065a05b5837c816d6044a05b58157816520ab30c0302acc0a8c0ab3044302acc1f740ab3002502acc111c0ab3029f02acc23f40ab300df02acc018c0ab3006502acc26ec0ab3086302acc11240ab3085102acc0f040ab307df02acc2da40ab3064f02acc215c0ab30b4102acc1eb40ab302f902acc0cec0ab3033902acc2dbc0ab3040502acc08fc0ab303ef02acc2fd40ab3009302acc275c08a103c1860180f0610a203c184bf80f060fb603c1850d80f060cc203c1819d80f06067203c1811280f06042203c1812b80f060382050a807ac300c01eb0c85007ac262c01eb0449007ac111c01eb0443007ac183401eb0c8d007ac326401eb0a7d007ac327401eb0629007ac0a6c01eb0a41007ac02ec01eb001f007ac279401eb0ac3007ac10fc01eb0839007ac17fc01eb032b007ac0c3c01eb0995007ac2d2c01eb0c95007ac11a401eb0441007ac0d1401eb0c4b007ac10e401eb0165007ac042c01eb0145007ac009401eb043d007ac186401eb0559007ac0f0401eb02fb007ac25fc01eb07df007ac223401eb065f007ac011c01eb008f007ac03d40b6903c1801280f06088203c180a280f0611fe03c1822480f06088e03c1822180f06193603c185ad80f06117203c1803380f06014a03c180ba80f06035203c1809e80f0614b603c1855d80f06102a03c185ea80f06073203c1806c80f06078208008314c300c0c530c9d0314c32640c530a7d0314c32140c530c8d0314c110c0c5303a30314c262c0c5302b70314c18340c530ca10314c11a40c5304390314c10f40c5304c70314c23640c5309f90314c18ac0c5301650314c21940c530ca30314c20e40c53046f0314c0cac0c53030f0314c10bc0c530ca70314c23740c530b690314c0bec0c53009f0314c01e40c5303470314c05140c5300250314c18a4115706190455c06a4163500798601801e6107200798263801e60c5600798561801e6052e00798224801e6088e00798221801e612a600798110801e616a200798519801e6068a00798159801e6002a00798287801e6115600798329801e601ae0079803c824fa013f00a3004fc0284013f00a5004fc027c17c50653847f8194e088e065385ae8194e0ca60ca981cb81a92194f0c030653c1834194f046f0653c10bc194f08390653c10f4194f04c70653c18ac194f08650653c2b0c194f04430653c0594194f02970653c0e8c194f098b0653c111c194f097f0653c2e34194f07db0653c0044194f0c9b0653c2aec194f05d10653c0abc194f03430653c08a4194d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x26180bc8098602f60261838b809860fce0bda80b0c21fc02c3086d00b0c254402c307ed00b0c128402c3046700b0c0f4c02c3044300b0c0e8c02c3093900b0c23fc02c3044500b0c1aec02c3063700b0c1ecc02c3057900b0c0a7c02c3038100b0c0f2c02c302bb00b0c252c02c3080f00b0c139c02c309c700b0c0afc0ae9013b8223804ee011a013b8431804ee0c56013b8272804ee0312013b83e7804ee0fd6013b8472804ee035e013b8072804ee032e0be48083c300c020f03490083c0d7c020f00270083c1804020f04370083c10ec020f06670083c10f4020f04390083c11a4020f04330083c10bc020f0a2b0083c111c020f008d0083c218c020f086d0083c2544020f03310083c1284020f) (ReplayFast.packedGroup 2 0x10386018040e0c020103821b8040e0876010386428040e0cce0103821e8040e0872010382348040e0866010382178040e1456010380558040e088e010381a48040e011a010384318040e10da010384a88040e0942010382338040e18ae0103807a8040e11fe010381458040e0206026181af80986020e026181808098617da0261809d8098602c2))))
def a0 : List (Nat × Nat) := [(60,0x35887102580fd07883901c20cf06002b815209003b00e006002e016808003e011), (79,0xba05540e204b41c209d01f00e0060011), (85,0xe203c41c80c0057024010007901600a0040011), (122,0xe203c41c80c0057024010007c03c80a0040011), (129,0x3880f107203801800ae04f824010007901800a0040011), (131,0x3880ff078838019c0c0057027c10007d03c818006002d014008003a011), (157,0x1d58e061c4078838010007d03c81800b604f01800bc05a011), (176,0x1abc38817807f83c41c009f04001f40f206002d00b4040019), (480,0xba05540e204401e20e106c03541800a904f026412004f01800b0040011), (809,0x6b10e204b00d806602680c005a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb780c8802de17ba00b7805b8040e122e010385b78040e01320574805bc300c016f02a3005bc17fc016f0469005bc10e4016f043d005bc110c016f03a3005bc1114016f0625005bc1eb4016f07b9005bc045c016f02eb005bc0abc016f0343005bc07040e99000986018002601560009814b8002601ea000981e9800260d0a000982218002607460009826980026088e0009822280026056e0009805b80026020600098004807be107201ef82ff807be065601ef8187807be06a201ef8234807be07fa01ef8584807be129e01ef85a6807be04de01ef83f6807be087201ef81a3807be081201ef814f807be087a01ef8012807be11fa01ef8031807be01be01ef80ba807be032201ef8479807be0ec201ef85ee807be068a01ef81a1807be054601ef8112807be12ba01ef812b807be042201ef8519807be09ba01ef8285807be04b601ef81f2807be038201ef80f78098612860261825f8098604ce02068004c03d4001300ab0004c02dc001301030004c29f400130a030004c1a1400130c850004c23fc001304470004c110c0013008d0004c0984001301750004c05e40013017b0004c05fc001301a10004c1c5c001307650004c1f9c00130b150004c306c00130009017ac008c05eb086f017ac26f405eb0921017ac2dbc05eb079b017ac17ac05eb0427017ac011c05eb06e5017ac121c05eb03a902b74002618060009814b80026063e000983eb800260626000984a78002604de0009825b80026044a0009800480bd6146602f58159827ea04c30c030130c03d404c300ab0130c02dc04c301030130c29f404c303d30130c110c04c303a30130c262c04c304490130c111404c30261017ac0bd406130b090184c2d340613026f0184c0a7c06130b7b0184c0aa4061302ff0184c25fc061303090185c10f4061703070185c10e4061706030185c11a408650309860180c2600460309822380c26011a030981e980c260886030981d180c26098e0309834a80c26065a0309831280c2600660309835d80c2602d2030982a880c2605da0309837a80c26014a0309805980c2600ee0309838b82ba2060f0c030183c008c060f04470183c0234060f08ff0183c110c060f06010183c10dc060f043d0183c118c060f04390183c11a4060f04330183c10bc060f07df0183c2374060f07ff0183c1ea4060f00b30183c327c0c6102ff860180bfe10de02ff801180bfe088e02ff804680bfe14fa02ff850180bfe052e02ff822180bfe0c1a02ff862280bfe060602ff83ed80bfe0fb202ff817f80c1e08720307863180c1e11920307821e80c1e014a0307805980c1e098e0307838b82f9a05eb0c03017ac21bc05eb0447017ac023405eb03d3017ac1a1405eb0443017ac0e8c05eb0601017ac10dc05eb043b017ac128405eb0441017ac0c1c05eb062b017ac232c05eb0a39017ac25fc05eb0c29017ac0bd4061306bf0184c00b4061306bb0184c311c06130b650184c186c061305ed0184c1fc406130b030184c02840e2d026186018098601560261822380986011a0261807a80986016e026180818098614fa026181e9809860d0a0261847f8098608860261815b8098606320261818f809860fba026181858098612a20261858480986129e026185a680986085e0261818a80986053e026182198098608d20261821c80986087a026182638098604c20309817b80c2612fe0309817480c260d760309831280c26122e030983e780c260fd60309847280c2601ca030980cb80c2617fe04268130c300c04c307dd0130c10bc04c304330130c11a404c304390130c10f404c300270130c0a7c04c306850130c0c7c04c3026f0130c0c2404c3060d0130c10d404c304310130c1f4404c304470130c023404c303d30130c110c04c303a30130c111404c300110130c1b7404c307bf0130c2eec04c30c110130c189404c303130130c130404c300c70130c1ee404c302250130c08d404c305d10130c0abc04c303110130c070404c3021102854040e1806010381e98040e0d0a010382218040e0746010384c58040e12720103847f8040e088e010382228040e0c020103821b8040e0876010382508040e0fde010384b38040e169e0103857f8040e060e010382208040e06a20103817a8040e0022010383158040e11960103851c8040e10c6010380468040e1142010381be8040e0f960103830d8040e1852010383378040e176e0103835f8040e072e010380bc82c0a016f0c03005bc02ac016f0a03005bc03d4016f03d3005bc110c016f03a3005bc3214016f098b005bc1804016f0437005bc10ec016f0667005bc0cc4016f0349005bc10f4016f0863005bc10e4016f0469005bc10cc016f042f005bc28ac016f0103005bc0c5c016f0c45005bc318c016f00b70130c05bc04c301790130c05ec04c30c2d0130c306c04c30743025b402de180600b781e9802de0c0200b7821b802de087600b78250802de08ce00b78436802de12a200b78011802de065a00b78333802de087a00b7821c802de08d200b78219802de085e00b78515802de088600b781d1802de18c600b78223802de011a00b78431802de058200b78130802de0c6e00b7814f802de0b3200b7805b80ce605de0339864f80ce60f4a0339805781532016f0c03005bc1804016f0437005bc10ec016f03d3005bc1284016f0467005bc21b4016f0951005bc008c016f032d005bc0984016f0637005bc1124016f0405005bc199c016f043d005bc10e4016f0469005bc10cc016f042f005bc28ac016f0443005bc0e8c016f0c63005bc111c016f008d005bc24e4016f08ff005bc134c016f0b0f005bc1c74016f028f005bc3194016f04e3005bc02dc0673047d019cc1c5c067303af019cc205c0673016702bc40cb6088e032d804680cb610c6032d847f80cb60886032d80c480cb60092032d83b980cb60dde032d803b8139a04c304470130c023404c304430130c0e8c04c300330130c125c04c301690130c1b1c04c306f50130c029404c301910130c01dc04c307170130c1d94102d) (ReplayFast.packedGroup 3 0xb7826c802de031600b780d681062015707fb0055c110c015703a30055c23fc015704490055c111c015704450055c0a2c01570aff0055c2704015704c10055c00440157037d0055c323c01570c870055c324c015702950055c023c015700d70055c197c01570b670055c1854015700570055c09f401570a190055c12ec015704b3045340026180600098221800260746000986428002611fe0009822380026056e0009807a800260582000981e980026015600098004802de053600b78520802de017600b78432802de069200b782ff802de065600b78584802de169a00b785a7802de08d200b781a3802de053e00b7853e802de061e00b7821c802de004a00b7821e802de11fa00b7806f802de02ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a7007ac130401eb07f7007ac181c01eb097f007ac0acc01eb0015007ac130c01eb050f007ac010401eb00a3007ac029401eb01ad007ac1ec401eb013d05fb402de088600b780b2802de087a00b78263802de11fe00b78224802de088e00b781cd802de057200b781ea802de07ae00b782d4802de0a7e00b7822f802de0d3e00b78303802de08aa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x439007ac10f401eb04c7007ac18ac01eb0ac3007ac256c01eb03a3007ac111c01eb091f007ac02dc01eb0abb007ac1cdc01eb05d1007ac0abc01eb07ad007ac182c01eb) (ReplayFast.packedGroup 0 0x1eb0443007ac059401eb))))))
def a1 : List (Nat × Nat) := [(4,0x7101e20e406002b812008003c80a0040011), (85,0x6b12e81698aa81c407f03e01dc0e106002bc13e08003f81e40e003e01800b4040011), (91,0x75634487102000fd07883901c208003f81e40ea03e01800b405401f), (122,0xeac65f2d307102f00fe07e83e01e20e407082bc10007f03c80f806002d015008003e011), (383,0xe203381800ae04f02700fa07402f00e006002f016808003e011), (387,0x358071019c0c0054827813005e01f00e006002f016808003e011), (406,0x3ab1c0c38808003e81d00b603001780b403e00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783158001e0176000786108001e0882000781e98001e0d26000782238001e011a000781468001e0886000781d18001e0892000782228001e056e0007821a8001e0862000783e88001e000e001583038005602be0015800a800ee162a003b8085800ee18b6003b8071800ee032a003b8413800ee025e003b8489800ee17ba003b813c800ee0076010f81578043e0546010f83a781302000f0c030003c1024000f026f0003c0a5c000f028d0003c1834000f04350003c10c4000f02250003c265c000f0a330003c08d4000f02310003c0acc000f08110003c0ba4000f060b0003c25bc000f00070087c043c03df027b0413400761806001d8217800760866001d8234800760872001d821e80076098e001d83158007610c6001d805d80076051a001d84c5800760886001d815b8007611b2001d84fc80076087e001d80b28007604e2001d8055800760386001d80db8007602ee001d80bc8007602f6001d860f8007604f6001d800e807be002a01ef860e807be1622060680e1c09c40387044300e1c05940387043900e1c10f4038704c700e1c18ac038703a300e1c2aec0387073700e1c1744038702af00e1c0a8c0387060b00e1c2a6c0387022900e1c14340387023d00e1c09040387094900e1c1044152500ab821e802ae098e00ab8315802ae087e00ab8138802ae088600ab815b802ae11b200ab80b2802ae0d2a00ab8431802ae088e00ab8046802ae11fe00ab8224802ae073600ab815c802ae07aa00ab8081802ae0b5200ab83d0802ae0c0e00ab836d802ae035a04d8804cc300c01330009004cc0a3401330c85004cc112401330445004cc315c01330667004cc0cc401330349004cc32340133043d004cc2144013303fd004cc0f4c01330439004cc0cfc01330469004cc309c013300bb004cc10cc0133042f004cc02640157084f0055c0f9c0157070b0055c2ddc015708310055c2114015706330055c0a9c0157027b0055c070c0157067d062d4026618060099822480266080a0099805d802660c020099821b8026603be0099800f802660c76009981f78026618be0099833e802660a72009981538316a003f07ed000fc1124003f0445000fc110c003f0b9d000fc252c082d00098601800260886000981d180026190a0009847f8002608920009822380026088a0009815b800260c1a0009821a800260012001f814c8007e0ff6001f84818007e12b6001f856c8007e1866001f81988007e08d6001f82348007e0872001f821e8007e098e001f83158007e1586001f80558007e0536001f862a8007e04fa001f800f802660582009981e98026610ca0099858480266169a009985a780266065e0099814f802660fba0099847e8026610060099806f8026602ea009980c88026617ba00998098802660c4a0099848b8026616de0099804c815d2026307b90098c045c026302af0098c182c02630229027f4007e1806001f83068007e086a001f856c8007e0156001f800f804c6053601318481804c606620131814c804c6186601318234804c608720131821e804c6098e01318315804c6158601318199804c612a201318190804c608d6013183ea804c612b6013184c5804c6089201318223804c608860131815b804c6066e0131846c804c613f2013184d0804c61696013180b2804c60c0e01318098807be0fba01ef80f78096e04b2025b80b98096e02e2025b80ba8096e036e025b85fb8096e1366025b85438096e0982025b84bf8276204b30439012cc10f404b304c7012cc18ac04b303a3012cc2aec04b305d1012cc0abc04b3060b012cc08a409fd01ef8221807be02ca01ef8263807be11fe01ef8224807be088e01ef81cd807be07ae01ef8081807be0d3e01ef80c5807be012201ef80ac807be083201ef80d68200202630c030098c0a6402630c330098c11a4026304390098c1124026309030098c0cdc02630b4b0098c181c026304430098c0adc0263043d0098c2364026301650098c2684026304c70098c18ac02630ac30098c0ccc026309510098c0c840263060d0098c10d40263046b0098c1f54026307e10098c2b640263095b0098c1fec026304470098c11140263028b0098c2bfc02630c4f0098c2704026304c10098c0cbc02630c870098c0704026307370098c1eb4026300450098c04c4118501c1822480706088e01c181cd80706114a01028055c300c015709030055c0cc4015702990055c30cc015704690055c10e40157043d0055c131c0157062b0055c2b0c015702e10055c1f840157060d0055c10d40157046b0055c2b64015704430055c0e8c015708ff0055c1124015704470055c0adc015700ab00e0c0b04038303d300e0c219403830b0900e0c2d3403830b4f00e0c0cbc0383029f00e0c1f740383002500e0c23f40383006300e0c0294038300cf00e0c037c0383017500e0c0644038308f300e0c1d8403830bdd00e0c1afc0383060700e0c0894038301c100f7c036403df071100f7c15d403df06a500f7c0acc03df016700f7c109403df02af026840706100601c181e980706088601c181d180706088e01c185b7807060e2e01c18312807060f5a01c1837c807060d4a01c180198207a01570c030055c0a6401570c330055c11a4015704390055c10f4015709030055c0ccc015709510055c0c840157060d0055c10d40157046b0055c1f54015707e10055c0cc401570ad90055c256c015704430055c0e8c0157098b0055c0adc015703370055c2364015709f90055c2684015700ab00e0c1f74038300f500e0c05cc0383017100e0c05d40383016f00e0c2e3403830be300e0c2da4098500f58221803d602ca00f5821c803d6087a00f58263803d60c5600f58561803d612b600f581d1803d6089200f58223803d601ea01c1804780706012201c1808180706157601c182e880706055e01c18305807060b4e01c183fb807060c0e01c181598070604b201c184a180706055a01c1832980706014601c1805280706013e01c1856b8130a020702b90081c0f540207053f0081c115408bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x783158001e003a000786108001e0882000785848001e129e000785a68001e169e000783048001e004e000780038005602f2001580bd800560fce0015838b82f9a000f0c030003c1834000f0a490003c10bc000f046f0003c009c000f029f0003c10cc000f04690003c10e4000f043d0003c131c000f062b0003c02ec000f0c210003c1104000f03d30003c1a54000f028d0003c110c000f04350003c10c4000f0007000ac21bc002b006b000ac0cb4002b08fb000ac1894002b072b000ac045c002b02a3000ac182c002b0229000ac2a84002b061d000ac08fc1021000786018001e0c1a000785248001e085e000782378001e004e0007814f8001e0866000782348001e08720007821e8001e098e) (ReplayFast.packedGroup 2 0x1e1806000780048001e190a0007847f8001e088e000782218001e0c1a0007821a8001e0132000785248001e085e000784dc8001e08d6000782198001e08de0007814b8001e1406000780468001e0176000782348001e10c60007821c8001e087a000782638001e0f8e))))
def a2 : List (Nat × Nat) := [(3,0x3880f1072030015c09004001e4050011), (4,0x3880f1072030012008003c80a0040011), (15,0x7101fe0f106a028013e09a), (85,0x34487101e20e407082000f807903a80c005e02d), (122,0x1d58cbe5d02d3155038817807f03f41f00f1072038415e08003f81e407c030016808003e011), (129,0xeac70308003f41e20e405d81e40ea06a), (152,0x65f0bc04001e20ee07082c010007d03c81640ae038), (224,0xeac7030e204001fa0f107201fc0f2075027813405a00c), (225,0xcbe1c40bc03f81fa0f807883901c20a004001fc0f2074), (300,0xcbe17808003f81f00f1077038416008003c81d80e8037)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x241821980906085e024183ef809061272024182218090600e2024181be8090617620241805e80906088a0241847f809060f3a024185ac809060c5a024181cf8090605260241822480906088e024184f180906172a0241836b80906001e0241804a8090601ae0241808b8090610a6024184f7809060d82024184568090617de0241858380906091602418420809060a5605ba808bc23fc022f0443008bc0224022f0087008bc174c17a1000f805e8003e172a000f81be8003e10c6000f82218003e073e000f847f8003e0f06000f85fe8003e09c2000f81c88003e001e011782e68045e01120117852b8045e178e05ec8015c300c005704430015c001c0057039f0015c0a4c00570c850015c262c005708ff0015c111c005706010015c10dc0057043b0015c128400570c570015c119c0057086d0015c199c005703650015c3234005707ed0015c25440057043d0015c0f4c005704390015c11a4005704330015c10bc00570a2b0015c045c005702990015c263400570a6b0015c21640057038f0015c298c005706e10015c1324005708170015c139c005702310015c05bc005701770015c05e400570b190015c158c0057002b02b0408c6071e023181e9808c60886023181cf808c6089202318223808c6088a02318268808c617b202318063808c60326023185c3808c601b20710808bc300c022f0601008bc10dc022f043b008bc3214022f0667008bc10f4022f0439008bc11a4022f0433008bc10bc022f0a2b008bc262c022f0365008bc3234022f03d3008bc21b4022f0951008bc1284022f0467008bc18ac022f0c57008bc2654022f0443008bc001c022f039f008bc0a4c022f08ff008bc1124022f0447008bc0d24022f085b008bc19d4022f0863008bc2ccc022f0605008bc0024022f010f008bc07bc022f001d008bc0264022f01170118c0c040463028d0118c08c4048303170120c213c0483012f0120c0f9c048300d90120c2ae4048309110120c0a9c04830a9f01ac408c6180602318224808c608060231847f808c6088e02318300808c6086e0231821d808c603be0231800f808c6053e0231805d808c60c6e023181ac808c60312091080f7c218c03df017700f7c05ec18f9011786018045e000e011783008045e086e0117821d8045e0942011786428045e08ce011784c58045e06ca011784368045e12a2011783338045e087a0117821c8045e08d2011782198045e085e011785158045e0692011780878045e0886011781498045e0cea0117842d8045e064e011783ea8045e085a011786468045e07a60117862b8045e132a011782238045e0d860117804c8045e06020117808b807be062e01ef8011807be025e01ef804a807be012601ef840b807be0cc601ef838a807be18d201ef8045826a2025f0c030097c008c025f03650097c110c025f06c30097c199c025f043d0097c10e4025f04690097c10cc025f06010097c10dc025f043b0097c10bc025f0a2b0097c2ccc025f06050097c218c025f04a10097c119c025f062b0097c21b4025f08ff0097c111c025f04450097c132c025f00af0097c02d4025f06e70097c22ec025f08050097c23ac025f02ef0097c2e14025f0ab90097c1bbc025f03e70097c0d64025f02a70097c0a1c10f5011786018045e190a011783008045e086e0117821d8045e000e011784c58045e06ca011786468045e0cce0117821e8045e0872011782348045e0866011782178045e1456011781a48045e05260117842d8045e08860117833a8045e0132011781808045e0d86011782508045e08ce011784368045e12a2011780878045e1666011783028045e0c560117862b8045e132a0117849c8045e11fe011782248045e088e011782228045e0516011784c38045e03be011785f68045e147a011785ac8045e06a60117808b804be025e01ef804a807be01b201ef840b807be157201ef8488807be0f3a01ef8153807be06b201ef8140821ea025f08630097c044c0bb9011786018045e18ae011783f68045e132a011786468045e06ca011783338045e11fe011782698045e0892011782228045e0886011783008045e086e0117858580d7a022704a10089c119c0227062b0089c1394022701af0089c03940227074b0089c2f9410fd010f84318043e0326010f80cb831f2017701cb0590402660886009981cf8026607a600998431802660942009982338026610da009984a88026600120099800e802660d860099847f802660892009982238026616760099801d80266012a009980498026601b200998264802660cc6009982f5802660326051c801dc218c007703d3001dc128400770467001dc110c0077039f001dc24e4007708ff001dc111c00770445001dc1b7400770637001dc0e140077079d001dc23ac0077089f001dc1c3c00770391001dc065c0f05001d849c800760886001d80b4800760b2200ca8004c218c001300d10004c034c18f9000786018001e190a000784c58001e0886000783008001e086e0007821d8001e0942000780038002606ca0009822580026066a000983158002611960009851c8002610a20009848180026098e000981a080026127a000981a68002614820009821e80026087200098234800260866000982178002613fe000984df8002605e2000981d080026002a0009862280026169e000980048007605820a42800ac027c002b0bb7000ac02c4002b00af000ac02cc002b00ad05f1400261806000984c5800260c020009821b80026087600098250800260c8e0009849b80026089a0009819a8002610a2000981a0800261206000981a68002608960009831580026098e0009821e800260872000982348002608660009821780026137e000981788002613fe0009849e80026147200098223800260516000984b380026138200098648800260022000986448002612a600098645800261546000985a880026089e0009861f800260226035a8003c300c000f0c850003c1834000f04350003c0024000f0007000ac240c002b0331000ac11ac1491) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x31012dc025404b709a9012dc022c04b70c07012dc1b9c04b7099504f4400c6088600318038800c60046003181cf800c6017a003183bb800c6088e00318020800c610c6003183c1800c6179200318058800c60506003180188096e182e0c088070c300c01c304c70070c10f401c304390070c11a401c304330070c10bc01c306010070c10dc01c3043b0070c18bc01c300070070c110c01c300710070c02f401c308630070c00ac01c3039f0070c0a4c01c309390070c111401c3028b0070c1fbc01c309670070c2d3c01c30aff0070c270401c307df0070c28f401c3037d0070c2ec401c302410070c28e401c308330070c110401c3042d0070c236c01c307d50070c291401c300e103284090610c6) (ReplayFast.packedGroup 2 0xad8058802b6015e00ad8059802b6015a0be2812dc300c04b70469012dc10cc04b7042f012dc278c04b707d5012dc10b404b707dd012dc008c04b70443012dc01c404b700bd012dc218c04b7039f012dc262c04b70447012dc111404b70601012dc10dc04b7043b012dc19ec04b70b69012dc1ddc04b7))))
def a3 : List (Nat × Nat) := [(3,0xe203c41c80c00480200050011), (4,0xeac7032aa071026e0e403c80bc052011), (7,0x702357955038805601780a805202000e8064022008), (10,0x7403769740aa81c4070827407c03801800bc05a011), (14,0x38817809b02000f207402b80f8070026), (21,0xe203c41c80e00600240100011), (24,0xaa81c4060027813809904800bc054029010007c03a011), (29,0x35795503880e004001f40f2066030015806002f01500a403a011), (76,0x3579550388178072038010007d03c818006002f014809803a011), (86,0xba05540e204bc1c209d01f00e0060011), (93,0x1aa0cd05e02b413a09a), (112,0xe041c40bc03c41c80c0057027c12008003c80bc040011), (135,0xeac7032aa07102fa0e403c80bc052011), (137,0x6af0e205f025e0f107002000f206001f00c00540290130080032008), (139,0x2e8155038812904e026005202000e806802200a), (151,0x38817c0bc03f01f00e0060027410007d03000c005e02a014809803e011), (247,0xeac7032aa07102f20e403c80bc052011), (280,0x38817804001f40f206803280c005a029), (288,0xe046af31a155038817807f02b813809804001e405e0290100074022008), (301,0x32f1550388178078830013c09c04802000f807901780a4040011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf821c802be087a00af8263802be0d2200af8349802be0c5600af8432802be161200af85a7802be0c1200af857c802be104a0ae88013c300c004f00b10013c001c004f00bd0013c00ac004f060d0013c10d4004f04310013c009c015f0a490057c10bc015f04330057c11a4015f04390057c10f4015f04c70057c1a44015f06930057c0ab4015f062b0057c1f4c015f04410057c2d3c015f00af0070c1f5c01c308330070c01a401c3006b0070c118401c3097f041b402be017a00af821e802be055a00af8263802be0c5600af8220802be169a00af814f802be081200af85a7802be0d2a00af8524802be051a00af81e9802be088600af8038802be10c600af81cf802be11fe00af8224802be056e00af8218802be166600af8004802be021e00af8236802be003a00af8312802be122e00af8488802be0c0e00af8476802be132e00af811a82042004f0c030013c02c4004f02c10013c001c004f00bd0013c00ac004f04470013c1114004f04430013c02bc004f042f0013c10cc004f04690013c10e4004f043d0013c131c004f062b0013c2194004f0b090013c2d34004f0b4f0013c1824004f029f0013c009c01c300e10108c1f5c042308fd0108c022c042300b30108c221c161900e1860180386058200e1821e80386098e00e183158038610ca00e18584803860c1200e1801380386169a00e1814f80386089200e1822280386158600e185bd80386048e00e1815480386169e00e1834a80386088600e183618038607a600e1803880386017a00e1843180386073e00e1847f80386088e00e1815b80386001200e1808780386003a00e1831280386122e00e185ff803860aea00e18488803860dde00e18159803860c0e00e1804a80386012600e1811280386161a00e1835280386099200e1833180386011600e181c9803860efa00e18517803860a9e00e1813d80386062200e18108829ea015f00b10057c0b04015f00070057c110c015f00710057c02f4015f08630057c00ac015f09390057c23fc015f04490057c1114015f00af0070c1bec01c3062b0070c1f5401c30ac30070c219401c3042d0070c2dec01c30b090070c2d3401c30b4f0070c0aa401c3029f0070c1f7401c300230070c038406130adf0184c2b5406130ab10184c20cc06130c490184c2a24061309510184c0de40613078b0184c1e740fd500e183ee80386004600e181e98038610c600e1822380386088600e1817a80386087200e1821e803860c1200e1834a8038611fa00e180458038601660c7c8057c300c015f00b10057c0f4c015f02c10057c001c015f00bd0057c218c015f002b0057c110c015f039f0057c0a4c015f04490057c111c015f04450057c1804015f04370057c10ec015f04c70057c18bc015f00e10057c10f4015f07dd0057c10e4015f00230057c11a4015f02f50057c28e4015f0ad50057c20cc015f0ac30057c2194015f042d0057c2dec015f07d50057c0aa4015f09210057c02bc061300b30184c02d406130bef0184c1b440613097f03ed40bd6180602f5823480bd6086602f583ee80bd6004602f5822180bd600e202f5805e80bd610c602f581cf80bd613c602f583ea80bd6085a02f5817080bd6015e02f5805980bd6016a02f5805680bd60d8202f5845d80bd60cf602f584d480bd6006207de8170c112405c30b330170c181405c304030170c008c05c304430170c01c405c300bd0170c218c05c308ff0170c111c05c306d70170c132c05c306630170c0a5405c300d90170c31a405c309f50170c018c05c3008b0170c064405c309cf0170c2b8405c305750170c09ec05c302b3027a402c6180600b18003802c6017a00b18015802c6056e00b1805880b86149202e1821780b86086602e1823480b86087202e1821e80b8611b202ad815680b86036e02e180bd80b86113a0c2e8058c300c016300070058c110c016300710058c02f40163002b0058c0e7c016302930058c0adc016300b10170c05c405c301750170c06dc05c301770170c05ec05c306c10170c098405c304330170c11a405c304390170c10f405c308d90170c2274185d0261843180986088e0261836b809860886026182178098614be026184fa80986130a07dc8058c300c016300070058c02f40163002b0058c110c016302610058c1bec0163062b0058c10fc016309950058c1104016301650058c0ab40163043d0058c10e4016304690058c10cc0163042f0058c1f54016302e10058c10b4016307dd0058c02c405eb0759017ac0dec106502ad822180ab6143e02ad80b280ab610c602ad822380ab6088a02ad83d080ab6055a02f580d780bd6016a02f5836d82c3205c3002b0170c111405c307ef0170c2bfc05c3028b0170c18ac05c30ac30170c1bec05c300070170c02f405c307d50170c270405c307df0170c10b405c30b590170c0b8405eb00af017ac2e5405eb0b53041940b86180602e1831580b86132a02e1822080b86000e02e1805e80b86005602e1822180b86073e02e1814980b86089202e1822380b860c0202e1821b80b860f9202e1844580b860cda02e1815680b8608c602e184a980b860b2a02e1815780b86146a02e182d080b8612a201028156c110c055b04470156c1f24055b04450156c30bc055b0b0d0156c06ac11390261860180986000e026182218098600e20261805e8098610c602618015809860526026184c5809860c020261821b80986087602618263809860c5e0261821e80986087202618234809860866026182178098601c2026183ee8098601620261851c8098615be026184048098610660261856180986132a0261821680986180e02618220809860faa026184fa8098602ca026181c480986071a0261805a809861732026185d7809860e7e02618231809860cda026181578098612a605948058c300c016304690058c10cc0163042f0058c1f74016300bd0058c218c016304430058c0e7c016302930058c096c0163097f0058c1f7c016305f70058c2214016300ad0058c22f4016300650058c022c17dd) (ReplayFast.packedGroup 3 0xaf8374802be055e00af82ca802be056a00af836d802be034e00af80d2802be10ea00af82c482bca004f0c030013c00ac004f04430013c001c004f039f0013c111c004f060d0013c10d4004f04310013c218c004f00bd0013c01c4004f00b10013c0b04004f00270057c05c4015f01750057c05dc015f017b0057c1c54015f06c10057c02bc01c30a490070c10bc01c304330070c11a401c304390070c10f401c304c70070c1a4401c306930070c0ab401c3062b0070c110401c30b090070c2d3c01c306090070c2be401c308250574402be180600af805e802be088600af81cf802be00e200af8360802be10c600af8149802be088e00af8306802be086a00af8218802be04c200af8219802be08d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2930057c1114015f028b0057c1fbc015f09670057c2bfc015f09c10057c0bac015f08d70057c28f4015f0b590057c236c015f03430057c08a4015f00af0058c0224016300870058c06ac016301930058c28540163002f057a402be056e00af846c802be191e00af8221802be02ca00af84d0802be073e00af8149802be088e00af8222802be161a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b70057c17fc015f04690057c10e4015f043d0057c2364015f060d0057c11bc015f042f0057c2c9c015f04c70057c18ac015f0ac30057c20e4015f04430057c0e7c015f) (ReplayFast.packedGroup 0 0x57c300c015f))))))
def a4 : List (Nat × Nat) := [(19,0x3880f1072030015c09004001e405e011), (87,0x7102f00f1070830015c09f04802000f807901800b8052011), (304,0x17e038812e09404782300e105400e006002f0130080022004), (342,0x358871010007f03c80c005e029), (368,0x5f82e8155038812e04001f40e802f014808003e011), (378,0x1978ba05540e2038418009e04802000fa07401780a4040011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2b0043c30c4010f00870070c022401c300850070c029c01c300d10070c2c6c01c30b3f0070c182401c306630070c074401c302210070c02c401c306ff0070c2d6401c3078d0070c182c01c302a30070c2c5c175500b18223802c6167e00b184d0802c6098e00b18221802c6002200b183b5802c6096e00b18039802c612120ae28043c110c010f0a1f0043c10e4010f043d0043c1a54010f04c70043c1114010f08530043c219c010f090f0043c1e44010f0b1d0043c182c010f08150043c07b417e1001382218004e143e001380b28004e08720013821e8004e12ce001381458004e073e0013815b8004e1382001383ef8004e16b2001380018004e11b6001383058004e0026008780448021e010e00b180d5802c6032600b18466802c6005e0af48009c1f7c002700030009c0a2c002709c10009c10f4002709bb0009c1a54002704c70009c259c0027095b0009c1fec002704430009c0e7c002704490009c111c002704450009c214c002706e90009c1e44002702af0009c07b4002705a70009c181c002700130058c00fc0163027d0058c12ec016302090058c14f4016302830058c081401630a0d0058c16ac0c11003f81be800fe0006003f847f800fe088e003f82a4800fe0c2a003f801f802c600860bb88057c300c015f098d0057c0a64015f02930057c23fc015f04430057c11a4015f067b0057c10cc015f0a6b0057c10bc015f08590057c28f4015f038f0057c0044015f07df0057c1994015f037d0057c2e4c015f05890057c0224015f00850057c029c015f0afd0057c308c0a91002786018009e0056002782238009e08860027815b8009e0c1a00278013802be08de00af82ff802be085e00af8234802be164e00af821c802be087a00af8263802be0c5600af8057802c602ea00b1805880386058200e1843280386161200e185a680386169e00e181a380386053e00e1818780386004a08fc8058c300c016301b70058c05d4016301710058c17fc016304690058c10e40163043d0058c18340163046f0058c10bc01630b270058c2364016300b10070c0bec01c309c10070c25fc01c30bf70070c26cc05d500b18601802c60bfe00b18234802c6087200b1821e802c611b200b184d0802c6036e00b180ba802c602e600b18306802c608de00b18217802c6164e00b1841c802c6088e00b18221802c6190e00b18175802c6130a00b18187802c617ee00b1856b802c6150e073a8057c300c015f002b0057c1834015f00270057c11bc015f042f0057c2c9c015f05ff0057c11a4015f04390057c10f4015f04c70057c18ac015f0ac30057c110c015f00070057c0e7c015f02930057c3214015f08ff0057c111c015f02b70057c02bc0163029b0058c2164016300b10070c0b0401c303d30070c219401c30b090070c253c01c30b4d0070c2d3c01c303470070c0a7c01c3030f0070c009401c308fd0070c037c01c301910070c2f7401c301310070c189401c309170070c15d401c309110070c0acc01c303450070c08940a0100b18601802c60c1a00b18237802c6085e00b18593802c60bfe00b18234802c6087200b1821e802c6098e00b18315802c6158600b181a5802c612a200b1841c802c6088600b181cf802c6089200b18223802c6056e00b181a7802c6134200b1846c802c613f200b185a5802c604be00b180b2802c6068a00b1853c802c6054e00b1811e802c6048600b184a4802c605f600b18009802c6016200e181878038616c600e1802080386193600e1806e80386034e00e185128038609920a348058c300c016302a10058c110c016301650058c17fc016304690058c10e40163043d0058c111c016304450058c1fbc01630aff0058c0bac01630a830058c236c016303430058c183c016309b70058c0114016308c30058c291c01630bab01a3402be180600af8015802be0c1a00af8013802be08de00af8217802be164e00af82ff802be08d200af821c802be087a00af8263802be0c5600af8561802be069600af84a8802be000e00af847f802be088e00af8222802be088600af8057802c6058200b18361802c610ca00b18584802c6129e00b185a6802c6169e00b181a3802c6053e00b18187802c6004a00b1847e802c600c600b18045802c6032200b183b6802c60dce00b1854a802c6068600b183c8802c6056600b18114802c6049e05128057c300c015f00270057c17fc015f04690057c10e4015f043d0057c00ac015f060d0057c11bc015f042f0057c2c9c015f08390057c110c015f00070057c0e7c015f0c850057c111c015f02b70057c0d3c015f09a10057c2364015f09f90057c02bc0163030f0058c02c401c300890070c021c01c3008b0070c06ac01c300850070c2f8c01c30bf70070c0bec01c308910070c2a1c01c303ad02d9402c6180600b18221802c6143e00b180b2802c60bfe00b18234802c6087200b1821e802c6098e00b18306802c608de00b18217802c6164e00b181a5802c612a200b1841c802c6073e00b1847f802c6088e00b18222802c6056e00b18429802c6161a00b18487802c60f2200b18070802c612fe00b1817d802c6008200b18058807760d8201dd849f80776096e01dd827780776182e01dd804b80776084e01dd824d80776079a05ce8058c110c0163039f0058c1114016300730058c0314016100e1860180386088600e180b2803860bfe00e1823480386087200e1821e803860c1a00e1823780386085e00e1841c8038605d600e185b48038611b600e1817d803860d3e00e1820c80386034e00e180d280386035200e180d182f8a01630c030058c110c016301650058c18340163046f0058c10bc01630b270058c17fc016304690058c10e40163043d0058c131c0163062b0058c2b0c016308390058c262c016304470058c18040163097f0058c0bec016300410058c305c016304950058c326c016301450058c1a7c016301c30058c28d4016305d10058c0d1c0163066d0058c0a7c016301dd0058c0abc016303430058c254c016302170058c160c1525) (ReplayFast.packedGroup 3 0xb4b0043c0964010f046d0043c09f4010f06090043c09d4010f06070043c0f5c010f09bb0043c274c010f0a090043c042c010f0bd50043c06d40f69001386018004e08720013821e8004e098e001383158004e087e0013815b8004e11b2001382228004e0ff60013857f8004e12ce001384c68004e0532001381498004e1316001382218004e0c1a0013821a8004e0862001380098021e121a008784108021e010e00e183ec80386106e00e1800880386000600e185c98038611b600e18332803860f1a00e1804480386035600e180c98038602320af48043c10e4010f043d0043c131c010f062b0043c10fc010f02b70043c2364010f09a10043c259c010f04430043c0e7c010f04470043c1114010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98d0009c256c002707fb0009c00ac002700070009c262c002704490009c1114002704430009c0adc0027060d0009c10d4002709670009c2d3c00270aff0009c02bc002704390009c10f4002704c70009c2684002708d90009c18ac002701650009c287c00270ac30009c10fc002700130043c0a6c010f00bf0043c3154010f0c4f0043c211c010f) (ReplayFast.packedGroup 0 0x270c030009c009c0027))))
def a5 : List (Nat × Nat) := [(9,0xe205e01e20e4060027c12008003e01e4040011), (19,0x1c407883901800ae04802000f2011), (31,0x155038812801800a404001d00c804401c00c), (87,0x19783880f106002bc13809804800a4040011), (88,0x358955038813609604702200f803e01c006002d014808003a011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13834a8004e13420013846c8004e13f2001383158004e087e001381388004e03860013815c8004e07ae001380818004e0b52001382f48004e0122001383038004e1216001380d68004e01c6001385eb8004e17a6001383078251200070c030001c009c0007098d0001c256c000707fb0001c00ac000700070001c32140007098b0001c1124000704470001c1114000704430001c0adc0007060d0001c10d4000700130001c021c000704690001c10e40007043d0001c131c000706950001c2684000708d90001c27e40007062b0001c059400070ac30001c10fc000700030047c0a6c011f00bf0047c3154011f02590047c11b4011f030d0047c09f4011f03d70047c040c011f09bb0047c1a7c011f018b0047c023c012f0419004bc0be4012f01a9004bc25fc012f08dd02a84000e1806000380038000e0056000380138000e0026000380438000e08d20003821c8000e087a000382638000e0c560003821f8000e08860003815b8000e11b2000380b28000e190a000384fc8000e13420003814c8000e073e000382248000e088e000383068000e012e000384868000e000600a783eb8029e014e00f583ec803d612fe00f5841b803d6005a00f5846d803d60d3e00f58058803d601b200f5806b812520163043d0058c131c0163062b0058c2b0c016304430058c0594016306950058c247c016300b70058c1eb40af100a782218029e143e00a782238029e002200a780208029e014e00b18044802c60d6600b181c28296a014f04470053c1114014f04430053c214c014f0b0d0053c243c014f009103bd4000e1806000383068000e086a000380138000e131a000380038000e0526000380158000e0026000380438000e08d20003815b8000e08720003821e8000e13420003846c8000e190a000384fc8000e098e000383158000e087e0003804b8000e10420003814c8000e121a000382218000e143e000384ad8000e073e0003849c8000e11fe000386158000e187a000386188000e014e000384bf8000e000600b18174802c617ee00b181eb802c6112200b1851a802c6075e00b180a6802c608f200b1823d802c617e60b1c8001c10e40007043d0001c131c0007062b0001c2b0c000704470001c1114000704430001c2d64000700030058c1e340163060b0058c0a8c016307ad0058c08a40163086b0058c0aa4116100a786018029e000e00a780138029e088600a781cf8029e0c1a00a7814c8029e005600a780098029e010e00a782348029e056e00a7821c8029e087a00a784d08029e11b200a786428029e13f200a782638029e0c5600a7821f8029e012e00a784868029e186200a7861e8029e086a00a784c68029e052600a784108029e131600a780588029e002200a780428029e014e00f58578803d609f200f58174803d6193601c28058c300c016304c70058c18ac016306950058c110c0163039f0058c24e4016308ff0058c111c0163060d0058c10d4016304310058c1c0401630bf70058c0f5c016308910058c28d4016303af0058c1324016304790058c11ec0163047d0058c024401630c1d02b24029e180600a780038029e004e00a782218029e073e00a783068029e053200a780158029e002600a780438029e08d200a7815b8029e087200a7821e8029e134200a7846c8029e190a00a784fc8029e098e00a783158029e087e00a7804b8029e121a00a786188029e086a00a784c68029e052600a784108029e143e00a7834a8029e131600a782238029e088a00a780428029e10a600a785868029e121e00a7858e8029e012200a783bd803d2010b00890042c0214014f00a70058c0344016100f58601803d6005600f58110803d6004e00f584c6803d60ff600f58003803d6089200f58222803d6088600f58429803d610ce00f583c8803d6062200f580f6803d6049e00f5810b803d6047200f5851d82972012f0c03004bc110c012f0a1f004bc0594012f0439004bc10f4012f0695004bc1a4c012f098d004bc0e7c012f098b004bc24e4012f02b7004bc26ec012f07dd004bc1f54012f00f5004bc025c021702f90085c25fc021708dd0085c1f7c021708db0085c1a7c021700e10085c2fdc021704190085c155c021700cf0085c12ac121d00e180d380386034a00e180d48038603460be2804bc26ec012f08ff004bc111c012f0443004bc0104012f00970070c022401c3008b0070c1acc01c30ad70070c2a1c0e91009782238025e0082009784dd8025e08860097850f8025e02ca009781cf8025e11fe009782228025e10a6009785868025e121e009780478025e150e009782c78025e16e2009782a18025e01ba0a248047c111c011f00410047c110c011f06d50047c1a7c011f06250047c1064011f091f0047c224c011f01a90047c025c15ad008786018021e131a0087814c8021e0526008784c58021e0886008783008021e086e0087821d8021e0866008785358021e085e0087842c8021e1406008783ee8021e1006008780108021e1472008784048021e1066008784ca8021e085a008782208021e0faa008781c58021e010e008f83ed8023e12fe008f846e8023e0fbe008f845782a2a010f038d0043c0e3c010f04470043c0044010f0c0b0043c0104010f07470043c3104010f0751052240086086600218217800860fba002184018008605320021853580086071e0021814980086131a0021842c800860886002181cf8008611fe0021822480086088e002184f18008618560021861e800860042008783ed8021e12fe008782028021e013e0087846e8021e147a008785e58021e0fbe0087848c8021e0a8a008783fc8021e01ae008781408021e0aca0087813d823da00430c3d0010c278c004308030010c280c004307fb0010c110c0043039f0010c111c004304450010c004400430c830010c0dbc004300210043c26b4010f0b3f0043c023c010f0a110043c00cc010f00c50043c0324010f00a30043c029c010f077b0043c0ef4010f03cf0043c1edc010f07150043c296c010f03d10043c2a1c091d) (ReplayFast.packedGroup 4 0x4e1806001382218004e000e001380018004e0d86001381608004e004e001380158004e088e001382228004e0026002183ee800860042006382348018e08720063821e8018e098e0063834a8018e0c56006385618018e10ca006385848018e169a006383048018e053e006380128018e11fa006380318025e0116009780c88025e0d96009783738025e161a009782eb8025e0c16009783c88025e0566009781148025e049e04248010c300c004300070010c00ac004300270010c000c004300130010c1f74004308030010c0b04004302990010c110c0043039f0010c0a4c004304490010c1114004306010010c10dc0043043b0010c10cc00430a6b0010c0084012f0a03004bc28e4012f0833004bc2b0c012f0865004bc10b4012f0b09004bc2d34012f0b7b004bc1f54012f0325004bc0a7c012f02a9004bc1bec012f0025004bc023c012f07db004bc25fc012f08dd004bc28f4012f0551004bc022c0ca1008f80128023e1006008f82238023e18160aea8009c1fec002704450009c0a2c002709670009c2bfc002709c10009c02bc002707df0009c10e400270bbb021e4000e1806000380138000e131a0003814c8000e0056000380038000e0526000386428000e13160003847f8000e0892000382238000e08860003815b8000e0c1a0003821a8000e0006001381468004e1492001382178004e121a001382198004e017e001382348004e08720013821e8004e098e))
def a6 : List (Nat × Nat) := [(1,0x388178078839018009004001f00f2011), (9,0x2e807102f00f1072030012008003c80c0040011), (66,0x6b12aa07102520f803e01c006002d014808003a011), (67,0x18d038817807883841800af04f024010007c03c80a4040011), (71,0x1c08d5e5d00e203c415e05402780c005a029010007c03a011), (88,0xd121c40bc03f41e20e407082000fe07901f00e006002d015008003e019), (112,0xba05540e205fc1c209d01f00e0060011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1380038004e0526001384c58004e0006001382258004e0c56001382638004e087a0013821c8004e08d20013833a8004e069a0013849e8004e0056001382198004e085e001385938004e1472001381cf8004e0c020013821b8004e0876001384ca8004e00260025818d800960046002581788009616d20025846e80096060a0025844180096015a00258603827d200470c030011c0d340047031b0011c008c004b04430012c0a4c004b044b0012c18ac004b04c70012c10f4004b04390012c11a4004b06750012c24f4004b04330012c10bc004b0b270012c28e4004b039f0012c1804004b04370012c10ec004b097f0012c0c14004b00310012c1ddc004b0c0703d34004e1806001380018004e1316001384ca8004e06d6001380038004e08960013851c8004e069a001385998004e06820013812f8004e0056001381388004e0886001381498004e0c56001382638004e087a0013821c8004e08d20013833a8004e127a001382198004e085e001385938004e0892001382238004e088a001383008004e086e0013821d8004e0516001383f78004e12ce0013857f8004e1382001381788004e147a001381be8004e172a001383348004e11160013836b8004e001e001381b08004e01ae001384a98004e04420013808b8004e0a260013815782c1200070c030001c00ac000700070001c0a4c000704470001c110c000702b70001c1834000704350001c009c000702990001c1fec0007095b0001c2634000700030009c06dc002701770009c05e4002700130012c2924004b042f0012c2434004b08210012c10cc004b00bf0012c2cfc004b0a010012c11a4004b04390012c10f4004b04c70012c1a54004b00210012c30d4004b0bbd0012c2364004b04e704a040086180600218010800960fae002580348009600d6002583ec8009612fe08368010c300c004304450010c259c00430aff0010c1f640043006d041b4004e1806001380018004e036e001380ba8004e02e2001380b98004e004e001384c68004e12b6001383fd8004e0532001380158004e000e001382248004e088e001382228004e08860013815b8004e0c1a0013821a8004e00260021814d80086017e0021862a8008614d600218236800860646002181718008604fa00218234800860faa0021821c80086085a0021821e80086106600218263800860c5600218010800960fba002580128025e0582009784328025e1612009785a68025e067a0097814f823f2004b07dd0012c10f4004b029b0012c1124004b04470012c0adc004b0c510012c2364004b0b4b0012c181c004b0bf70012c26cc004b0a870012c1f7c004b097f04ec40086088a002181458008615fe002184e080086190e07de8009c300c002700030009c05e4002701770009c05bc002701750009c009c002707fb0009c0a640027002b0009c110c002700070009c0e7c002702930009c23fc002704470009c1834002700210009c0b04002700130012c10bc004b090d0012c10cc004b0b190012c11a4004b0a390012c018c004b04390012c2194004b07d70012c10f4004b0b090012c2d34004b06090012c0a7c004b0025047e4004e1806001380bc8004e02ee001380b78004e02ea001384c68004e0ff6001382218004e073e0013847f8004e088e001380098025e08720097821e8025e098e009784dd8025e0c560097858c8025e10ca009785848025e169a009785a78025e067a0097814f8025e0fba00978012823f200430c030010c05e4004301770010c05bc004301b70010c05d4004301710010c2634004307fb0010c0a64004304430010c0e7c004302930010c24e4004308ff0010c111c0043060d0010c10d400430021004bc10bc012f090d004bc2084012f0433004bc2c64012f0469004bc28e4012f0809004bc10e4012f0995004bc10f4012f0441004bc018c012f07d7004bc2fdc012f03d7004bc26cc012f0483004bc20dc012f0385004bc25fc0fb1006386018018e088a006383068018e12ce0063857f8018e0fb200638578820da0043016f0010c06dc004301750010c05c4004301730010c110c0043039f0010c23fc004304470010c0adc004300130010c10e40043043d0010c2684004308d90010c26ec00430be30010c1f6c00430c870010c1f7c004309850010c1f7400430bf70010c010400430ad70010c2a1c0c21001386018004e02f2001380bb8004e02de001380ba8004e02e2001380b98004e0ff60013814c8004e0886001381cf8004e05260013847f8004e088e001382228004e08d2001382198004e14d6001385018004e071e001385c68004e16320013859f8004e10ce001380578004e0fbe0013851e8004e14be0013851c8004e15be001384f58004e15620013857e8004e0fc6001384d78004e0232001383288004e0182001380628004e1586001384e08004e0452001385918004e023e04888001c300c000700270001c0a640007002b0001c001c000704470001c110c0007060d0001c000c002703d30009c1b0c002700130010c29240043042f0010c2434004304330010c02fc00430a630010c11a4004304390010c10f4004304c70010c1a54004306a50010c13240461001386018004e0006001381e98004e004e001384c68004e12b6001383fd8004e0532001380158004e0886001380038004e073e001382248004e088e001382228004e056e001383068004e086a001383428004e00260021814d80086017e002186268008618aa002185358008608da0021858480086169a0021813780086169e0021813e8008608d20021819e80086053e002183ee8008608720021840180086087a0021847e8008601be002180c88008617ba00218098800860c4a002182c38008612460021817c80086052a002182028240200270c030009c110c002700070009c000c002706c30009c0f4c002700270009c0a64002704470009c1834002700130010c10bc0043090d0010c10cc00430a630010c11a4004304390010c10f4004304c70010c1a54004306a50010c13240461) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x97f0008c0c14002300110013c320c004f0a5b0013c028c167d00258601800960ff6002582348009608660025821780096164e002582228009612ce0025857f802ba00270c030009c00ac0027098b0009c000c0027044b0009c18ac002704c70009c10f4002704390009c11a4002704330009c10bc00270b270009c28e4002704430009c001c0027039f0009c0a4c002704490009c111c002704450009c1804002704370009c10ec002704a10009c191c0027093d0009c0d34002706750009c004c004b03690012c2eb4004b0b090012c09bc004b0b4f0012c2dec004b03610012c0c6c004b02f50012c0aa4004b03d90012c1fcc004b075f0012c02cc004b00b50012c1b0417d5001386018004e0886) (ReplayFast.packedGroup 2 0x9e0be600278451817b200230c030008c262c0023044b0008c28e4002304430008c0e7c0023062b0008c131c0023043d0008c10e4002304690008c10cc0023042f0008c2c9c002302990008c29ac00230c2b0008c1fec002304470008c2a1c00230b8b0008c0bc40023))))
def a7 : List (Nat × Nat) := [(1,0xe203c41c80c004802000f2011), (8,0x7101e20e106002bc0f005501800a403e011), (9,0x38817807883901800ae0480200060011), (16,0x15543880e106002f8042011), (17,0x3880fe07c03841800ae04f026412008003c00c0052011), (18,0xcbc1c407883841800af04f8240052011), (19,0xe046af0e205f823c08003f815004001f), (49,0xba25550e204a01e20e106002f815009f01800b8040011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3806f8028e032200a385b78028e17ba00a3809881892012f0c03004bc000c012f0707004bc10e4012f043d004bc131c012f062b004bc001c012f0ac3004bc004c012f029b004bc0b34012f0903004bc0b44012f0b1f004bc111c012f0443004bc0adc012f060d004bc10d4012f0431004bc0b74012f08d9004bc3254012f02d7004bc025c014702cb0051c22fc0147089b0051c1c0c014700410051c25fc0591009786018025e0006009780038025e00260097814d8025e08920097816e8025e16960097816a8025e0e0e0097821c8025e087a009782638025e0c560097858f8025e08860097815b8025e11b2009780b28025e1586009783068025e086a009783f28025e1372009782238025e059a009784818025e05a2009780468025e088a009783f78025e12ce0097857f8025e0592009781638025e0036009786478325a000f0c030003c1834000f04350003c000c000f07e50003c26e4000f04470003c0b34000f09030003c0b44000f008d0003c218c000f04430003c1c1c000f04390003c10f4000f04c70003c18ac000f0b1f0003c0e8c000f02d90003c2544000f08ff0003c1124000f04450003c0adc000f04310003c315c000f06670003c0b0c000f094f0003c1fb4000f08d90003c0f4c000f006d0003c1c0c000f0007004bc0b2c012f006b004bc0a7c012f011b004bc04cc012f09db004bc27cc012f02bb004bc059c012f02af004bc139c012f092b004bc0aa4012f0143004bc271c012f02d7004bc09ac012f026d004bc250c012f0955004bc12f41289006d8221801b610e2006d81e9801b6098e006d849c801b611fe006d8222801b6024a006d844a801b602ce006d8273801b600da009783128025e0702009784078178200db08ff0036c111c00db09170036c04ac00db07730036c0eec1255001386018004e0c1a0013821a8004e0006001383f28004e1372001382238004e059a001384818004e05a2001380468004e10c6001383838004e08720013821e8004e098e001383158004e05b2001384a88004e088600138009801b600da009781658025e012e00a381608028e10ca00a385848028e169a00a3816b8028e053e00a382668028e11fa00a380528028e016600a3838b8028e0fd6054a804bc300c012f0003004bc01b4012f02cb004bc1c1c012f0439004bc10f4012f04c7004bc18ac012f0013004bc2b0c012f02ab004bc1834012f0435004bc1f94012f09b9004bc111c012f02cd004bc240c012f02d1004bc0234012f0863004bc2144012f0443004bc2c7c012f03a3004bc0af4012f02b7004bc10c4012f02dd004bc2364012f09f9004bc02ac012f00b1004bc0594012f0a35004bc070c012f0703004bc1744012f02af004bc07a4012f02d3004bc0b24012f0229004bc0104012f0a31004bc226c012f0ca5016b401b61806006d8009801b60c1a006d821a801b60006006d83f2801b61372006d8223801b6059a006d8481801b605a2006d8046801b60886006d8383801b60872006d821e801b6098e006d8315801b6163e006d81d1801b611fe006d8222801b60862006d83f7801b612ce006d85a7801b615fe006d8164801b611aa006d8220801b6058e006d8342801b602ca006d8055801b60af2006d83d6801b6008a006d8494801b613ce006d806e8150a00270c030009c1834002704350009c000c002707e50009c26e4002704470009c0b34002709030009c0b440027008d0009c218c002704430009c1c1c002704390009c10f4002704c70009c18ac00270b1f0009c0e8c00270b290009c24e4002708ff0009c0adc00270c570009c199c002702c30009c2364002703d30009c3174002700130036c0b2c00db002b0036c135400db03950036c01ac00db011b0036c04cc00db03870036c1bb400db03710337401ae0886006b8438801ae088e006b8312801ae134a006b80cd8248a005708630015c111c00570c6d03cd4004e18060013815b8004e0006001383838004e08720013821e8004e0cce001382638004e0c560013858f8004e18ae001381618004e11b20013862e8004e07a6001383f68004e132a001381668004e1206001381688004e10c60013815e8004e0fca0013847f8004e088a001382218004e0c1a001380038004e058e001380928004e17760013844a8004e05920013815d8004e018e001385148004e05ae001381248004e18de0013863d8004e0fd20013816a8004e05a60013815f8004e02220013809a81baa000f0c030003c110c000f00030003c1c1c000f04390003c10f4000f06670003c0adc000f0c570003c0b0c000f08d90003c21c4000f03d30003c1fb4000f060d0003c10d4000f07e50003c26e4000f04470003c0b34000f09030003c0b44000f008d0003c218c000f04450003c0ff4000f04d30003c1124000f01d50003c2c4c000f02c90003c1b74000f0c710003c1894000f02bb0003c0a7c000f02070003c252c000f09550003c09ac138d000386018000e11fe000382238000e0886000384c58000e000e000381cf8000e0056000380018004e0896001383158004e1472001382638004e087a0013821c8004e08d2001382198004e085e001385938004e00d200138009801ae02e2006b80ba801ae02de006b80bb801ae02f2006b80bd801ae00d6006d814c801b60ff6006d858c829aa00d70c030035c112c00d7062b0035c131c00d7043d0035c10e400d704690035c10cc00d7042f0035c2c9c00d704430035c0e7c00d702930035c0d3400d706750035c1b0404c10069805e801a6017e0a6a8009c300c0027002b0009c262c002700030009c112c0027062b0009c131c0027043d0009c10e4002704690009c10cc0027042f0009c2c9c00270a390009c110c002700070009c0e7c002704470009c1804002704370009c10ec0027036d0009c004c00d302990034c29ac00d30c3d0034c30c400d300250034c0c6c00d300110034c200c00d300270034c0dac00d30b090034c2d3400d303610034c102400d3040b0034c2c0400d3091d0034c116c08c9) (ReplayFast.packedGroup 3 0x4390009c10f4002706670009c131c0027062b0009c2c7c00270c570009c0b0c002708d90009c1674002702d30009c31fc00270c5d0009c1b0c002702bd0009c0b64002709510009c111c002704450009c2c34002706e70009c0254002707910009c1774002702670009c31ec05ad000786018001e0886000780018001e0e0e0007821c8001e087a000782638001e0c560007858f8001e0746000783f28001e088e0007815b8001e0c1a0007821a8001e059a000784dc8001e1206000781688001e10c6000780468001e00260007814d8001e000e009785618025e012e00a381608028e07a600a384328028e161200a384a78028e169a00a385a78028e05ae00a3814f8028e059600a382668028e11fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19b0051c025c014706250051c0a94014700450051c1b3c014708ef0051c2abc014703990051c0a04014704c90051c14240147027902b44025e0886009781d18025e12720097847f8025e13e6009781c28025e00fe04808009c300c002700070009c110c0027060d0009c000c002707e50009c2434002700710009c0adc00270a6d0009c1c1c0027) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4390051c10f401470c7f0051c0f4c014703a30051c131c014702d90051c2544014708ff0051c111c014704450051c0ffc014701d50051c2c4c014702c90051c299c0147) (ReplayFast.packedGroup 0 0x51c300c014704430051c01c40147059d0051c0b4c014708710051c1c1c0147))))))
def a8 : List (Nat × Nat) := [(1,0x7101e20e40600240100011), (3,0x1c40bc03c41c80c00480200050020), (9,0xe205e01e20e4070030013e09004000c0058020), (21,0x6b10e204b810007d03c818406002f016808003e00e), (52,0xc681c407880c4052011), (53,0xd621c40bc01f40f206102a00f805401f), (54,0xeac6b10e205e010007d03c81c00c203e01680a8040019), (75,0x7102fa17804001e40e806102a80c405201d), (81,0x388178072030017c09f04c824010007d03c818407c03101780a4040010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1650044c287c011300890054c0b2c015300b30054c0efc015307910054c02a4017b029b005ec02c4017b0091005ec02e4017b091f005ec11bc017b07fb005ec256c017b01ed005ec0964017b0515005ec0ae4017b03d7005ec082c017b060f005ec25240a4100b18601802c6088e00b1815b802c6000600b18383802c6087200b1821e802c611b200b180c5802c6088600b180b2802c6134200b183f2802c60c1a00b18486802c6014600b18038802c60f4200b1804a802c6044200b182bb802c605ae00b180d78272201530c030054c000c015302d90054c2544015307070054c10e40153043d0054c131c0153062b0054c2c7c015300070054c004c01530ac30054c0b74015300b30054c0224015302cb0054c0adc015308d90054c2684015304430054c0e8c015307e50054c111c0153060d0054c10d4015304310054c0ab40153090d0054c0244015300b10054c02a4017b0703005ec0104017b097f0164402ce088600b381d1802ce0c5600b38224802ce020600b38264828d201530c030054c001c0153060d0054c000c015307e50054c1c1c015304390054c10f4015304c70054c18ac01530b1f0054c0adc015308d90054c0ab40153090d0054c0e3c0153042f0054c11bc015300890054c0b2c015304430054c287c015301650054c2684015302dd0054c004c01530ac30054c0e8c015302d90054c2544015304470054c02dc01530a350054c1744015302af0054c0534015302d30054c1fdc0153090f0054c0acc094900898601802260006008983838022608720089821e80226098e0089831580226163e0089822180226056e0089846c8022602ca0089816e8022600260089856180226000e008981d18022605b2008984a8802260fca008982178022608920089822380226088a00898306802260fde008984b38022615fe0089816480226058e008985418022605a600898114802260146008981c780226011200a9814d802a6017200a985a5802a608de00a9816a802a612b600a98627802a6003600a98511802a6114a02d68044c300c011300030044c1c1c011304390044c10f4011304c70044c18ac01130b1f0044c001c011300130044c2b0c011304450044c1fbc01130aff0044c0b1c01130a830044c0b4c011302290044c028c011302970044c0adc011308d90044c259c011302c90044c323c011302dd0044c0a4c011307e50044c10bc011308ff0044c1124011304470044c110c0113060d0044c10d4011304310044c0ab40113046f0044c256c011300a70044c0b540113090b0044c006c011300d70044c024401130a170044c0224161900a782d38029e049e099c8051c300c014704490051c000c014702dd0051c101c014702b70051c1c1c014704390051c10f4014708d90051c1f940147060d0051c0b3c0147090d0051c097c014702ad0051c0a6c014705010051c2bec0a05001386018004e000e001381498004e0006001383838004e08720013821e8004e098e001383158004e163e0013815e8004e0fca001382178004e0892001382238004e088a001382218004e056e001383068004e086a001382188004e18ae001383338004e0586001384ca8004e129e001383f68004e11b2001381e98004e18fe001384388004e0b3a001381698004e002600a381658028e100600a380518029e052e00a781c78029e010600a7814d8029e017200a782378029e18aa00a7813e8029e18f200a7815d8029e019200a7840e8029e0c4a00a7814f8029e174200a785ab8029e0b3200a7847c8029e0aa200a783818029e161e00a781548029e0b3600a784e38029e04da0bfa8051c300c014700030051c004c014702cb0051c200c014707070051c10e40147043d0051c199c014700070051c131c0147062b0051c2c7c014702b70051c315c014702c30051c23640147059d0051c0b4c01470c5d0051c110c014706c30051c0f4c014707ed0051c0e8c014702d90051c2544014707e50051c23fc014704470051c1834014702cf0051c24340147098d0051c01c4014700a30053c0294014f029f0053c046c014f01330053c276c014f09f30053c0aec014f02af0053c054c014f04c90053c243c014f07910053c0254014f06eb0053c2724014f029d0053c0b5c014f09890053c085c014f0c6704e640296100600a582218029610e200a5822380296134a00a58035802960c4a00a580c880296015206208051c300c014700070051c110c014700710051c000c014700130051c0b2c014708030051c1c1c014704390051c10f4014706670051c131c0147062b0051c2c7c014702b70051c315c014702c30051c23640147059d0051c0b4c01470c7f0051c31740147094f0051c111c014704450051c2c34014706e70051c0254014709c90051c132c0147006b0051c0b5c0147027d0051c0a7c0147094d0051c087c12f9001386018004e0006001383838004e08720013821e8004e0cce001380038004e098e001383158004e163e0013815b8004e18ae001381618004e11b2001382ce8004e05a60013863f8004e0886001383618004e07a6001383f68004e129e001381d18004e05b2001384a88004e0fca001382178004e088e001382228004e0c1a001380098028e09ce00a380418028e053600a3805c8028e08de00a3850e8028e108e00a3816b8028e190200a380828028e014600a5816380296024a00a5844a802960f6600a5826480296018600a58048801b201470c030051c23fc014704450051c0ffc014701d50051c2c4c014706550051c0b24014702a30051c04e41255008381e98020e088e008382228020e08860083853182c3200270c030009c000c002707070009c10e40027043d0009c131c0027062b0009c2c7c002704430009c001c002702b70009c315c002702c30009c2364002706c30009c1fb4002706670009c0e8c002707e50009c23fc0027060d0009c243400270a6d0009c004c010700a30041c0b1c010701250041c1ecc010700830052c054c014b077f0052c243c014b018d0052c1a2c1349) (ReplayFast.packedGroup 4 0x1e1806000780018001e0e0e0007821c8001e087a000782638001e0c560007816c8001e12a2000783f28001e085e0007847f8001e0892000782238001e088a000782218001e056e000783068001e163e000781d18001e000e0013800980226011200a98160802a607a600a98361802a610ca00a98584802a6129e00a985a6802a6169e00a983f6802a605ae00a9814f802a6059600a98054802fe08de00bf8486802fe09ce00bf805e802fe053600bf862a802fe04fa00bf847e802fe032200bf835f802fe0aea00bf8257802fe099200bf848b8244a017b0443005ec1b0c017b03d3005ec131c017b0447005ec298c017b04c9005ec08c40d4900a98601802a6059600a98401802a60e0e00a9821c802a6087a00a98263802a60c5600a9858f802a607a600a98561802a6088600a981d1802a611fe00a98223802a6088a00a9815b802a600e200a98266802a611fa00a98045802a6019e00a9806f802a6032200a9800e802a60c4a00a9848b802a617fe00a982ba802a6122200a98557802a6056600a9816a802a6161a00a98112802a6053605008044c300c011300030044c1c1c011304390044c10f4011304c70044c18ac011300130044c2b0c011302ab0044c001c01130b1f0044c0af4011302d90044c2544011307e50044c10bc011304490044c111c011304450044c110c011302b70044c1834011302dd0044c2364011309f90044c101c0113))
def a9 : List (Nat × Nat) := [(3,0xe205e01e20e40600240100020), (65,0xd621c40bc04a010007d03c80c005a029), (81,0xe204001e20e4068030012008003e01e4058029), (82,0x1ac438817803e81e40c205401880bc04001f), (83,0x3f41e20ee07083341920bb), (88,0x7102000f1072038418009004001f00f206b03200b005201f), (89,0x75638187102f010007e83c41c80e104001e40d4029), (94,0x1d58d621c40bc039010007d03c80c005a029)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x710060c0e8c018304470060c1114018300bf0060c2724018301530060c1344018307b90060c0324018306250060c0124018309230060c037c0aa500bf8221802fe074600bf8223802fe01a600bf8072802fe113200bf85b78189200b30443002cc01c400b303d3002cc0e8c00b302bd002cc131c00b3062b002cc24e400b308ff002cc111c00b30441002cc2aec00b30165002cc061400b30a1f002cc132400b307a1002cc025400b3049b002cc0164093900398601800e6011200398221800e60c1a00398001800e60fca00398486800e600e20039815b800e614da00398054800e607a6003981d1800e6057a0039801e800e6000e00398383800e608720039821e800e6098e00398315800e6127200398223800e6088a003983f7800e6169e0039857f800e608820039851f800e6058e003980b2800e6030a0039850f800e6007200bf83d081272016f0443005bc0e8c016f0447005bc1774016f00d3005bc0394016f0899005bc2dbc0c4900a98601802a6011200a98149802a6057a00a9801e802a6055600a98003802a6051a00a98001802a60e0e00a9821c802a6087a00a98263802a605b200a984a8802a60fca00a98217802a611fe00a98224802a6088e00a98222802a6088600a9815b802a60c1a00a9821a802a605ba00a9846c802a613f200a98138802a6080e00a98059802a6143e00a980e1802a6077e00a980c5802a6073600a9815c802a607ae00a983c8802a60b5200a9816a802a6015200b78048802de02b200b78058802de08de00b783fd802de12b600b780f6802de016e00bf814d802fe0a2a00bf8105802fe0a4200bf8121802fe129200bf8164802fe0c1e00bf800d802fe125200bf80718159a016f07fb005bc0a5c016f039b005bc09c4016f02b7005bc10f4016f08d9005bc2684016f04c7005bc18ac016f07e5005bc23fc016f0447005bc10c4016f090b005bc02dc017f04a5005fc06b4017f0705005fc0a1c017f0b1d005fc2f5c017f01d104ac402c6017202ac8054c300c015302bd0054c000c015302dd0054c00f4015302b70054c1c1c015304390054c10f4015308d90054c001c0153028d0054c0aac015309f90054c070c015302b90054c110c015300890054c287c015302d90054c2544015304c70054c09c4015300b30054c18ac015304490054c111c015304450054c1834015304350054c10c4015302cf0054c028c015300b10054c097c015304cf0054c1c14015307ab0054c25240153024b0054c1fbc0153020d0054c076c082d0089860180226007a0089800380226051a00898001802260e0e0089821c80226087a008983f280226088e00898221802260c1a0089821a80226059a008984dc802261206008981688022610c60089804680226011200a98054802fe053600bf805f80306059600c180608030e161200c385a68030e05ae00c3814f8030e0f3200c382668030e018600c58163803160d7600c5801a803160c4a00c5802480316124600c5806f8154a01870c030061c0f4c018709030061c0b44018708630061c110c018703a30061c1c1c018704390061c10f4018704470061c25fc01870a9d0061c0b24018702d30061c1b74018705d10061c05a40c4900c186018030607a600c184818030605a200c1843180306057a00c1838380306087200c1821e80306098e00c1831580306088e00c1822180306088200c1851f803060e1200c1816980306153a00c181638030611b600c183d6803060d3e00c1849180306036608b0805fc300c017f0089005fc0f4c017f060d005fc10d4017f0003005fc1f94017f09b9005fc111c017f02cd005fc240c017f02d1005fc0234017f0863005fc0af4017f003d005fc1c1c017f0439005fc10f4017f04c7005fc18ac017f0445005fc110c017f07ef005fc259c017f0b4f005fc2bfc017f02c9005fc28fc017f02c7005fc1b740f5900a98601802a6011200a981e9802a6000600a98166802a6120600a98168802a60c1a00a9821a802a60fca00a984dc802a6088600a981d1802a6007a00a98003802a6051a00a98383802a6087200a9821e802a6098e00a9816c802a612a200a98218802a6184200a9816f802a6161200a985a6802a6169e00a9816b802a6053e00a98165802a6099a00a98196802a60c4a00a9835d802a602d200a98395802a60e0600a982e8802a6054600a981f5802a6109a02d28044c300c011300030044c0b34011309030044c0b44011308630044c1834011304350044c1f94011309b90044c0af40113003d0044c0aac011300070044c0a34011307070044c10e40113043d0044c131c011302d90044c2544011304490044c111c011304430044c0adc011302dd0044c2364011309f90044c09c4011301650044c070c011302b90044c0f54011300ab0044c040c011305a90044c1e840113029b0044c062c011302d50044c15dc01130c950044c2d7c05ad003d8601800f6000e003d8146800f60006003d8383800f60872003d821e800f6098e003d816c800f612a2003d8594800f611fe003d8224800f6088e003d8222800f60886003d815b800f60c1a003d821a800f60862003d862b800f60cce003d8161800f612d2003d8527800f618a6003d846c800f605b6003d8382800f61876003d8202800f6130e003d80ef800f607a6003d8438800f60746003d801e80226112a0089800f802260b5a008983d9802260186008980648022602ce0089814f8022607de0089831d80226055e008984d2802260c4a00898299802260a720089852a80226031a008980ca802260336008980ce8022602560089813d80226081e00898206802260d4600898009802260526008982ce80226099200898169802260bea0089807b802260d32008982bd802260ab6008982c08022606e60089814e80226096e008982858022604ee008981f0813da00270c030009c1f94002708ff0009c134c002704470009c11140027060d0009c10d4002702cd0009c26e4002709030009c0ff4002702d10009c0fec0027008d0009c0a3c0acd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c70060c18ac018309390060c23fc018304470060c11140183060d0060c10d4018304310060c259c01830b4f0060c2bfc018304410060c235401830481039a400e6180600398054800e6011200398221800e607460039801e800e6000e00398146800e6000600398383800e608720039821e800e6098e0039816c800e612a2003983f2800e611fe00398224800e6088e00398222800e6056e00398306800e6121a00398536800e6007200c181658030600b200c1858480306169a00c1816b80306053e00c183cc80306099a00c180608030e012a00c3806c8030e01ae00c382648030e144200c382688030e054600c380648030e132e00c382a98030e05aa00c380c882442018307990060c110c0183) (ReplayFast.packedGroup 2 0x1870c030061c0f4c018704d10061c1744018702af0061c0b4c01870229027f401f61006007d81e9801f6057a007d8223801f60886007d8220801f61576007d80b2801f6030a007d839a801f600fa00c380dc8030e033200c3820c8030e00be0a8a8060c300c018300030060c1c1c018304390060c10f40183))))
def a10 : List (Nat × Nat) := [(9,0xe204b01e80f106002f012809003600a002000c), (28,0x1c40bc03c41c80c004802000f202c), (30,0xe205e01e20e40700300120080), (44,0xeac6b10e205e01fc0e404001f40f203e01780a404201f), (62,0x3b587102f00fe04001f40f206c01880a404201f), (68,0x1c40bc03c41c80c004802000f2028), (84,0x1c40bc03c41c80c004802000f8079), (88,0x358871010007f03c80bc05a029), (91,0x35887100fa07902a013c07c03001780a804c01f), (95,0xd621c409781f40f205401f00a804c01f), (96,0x3880f107203841800be04f824010007d03a01b0070024), (97,0x2f010007883b81c20c0058024010007d03c81d8070010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39b007bc0ae401ef03d9007bc0f6c01ef014d007bc1e8401ef069f007bc1c0c01ef0555007bc08ec01ef00e3007bc06ac01ef0849007bc0abc01ef0569007bc081401ef027902834013e1806004f80018013e05b2004f84a88013e0e0e004f821c8013e087a004f82638013e0c56004f801c8013e05b6004f84b48013e0882004f815b8013e1086004f80628013e116e004f81678013e0886004f80388013e073e004f801e8013e000e004f849c8013e11fe004f82248013e088a004f83068013e086a004f82188013e0fde004f85978013e15fe004f81638013e11aa004f80828013e0536004f80a68013e009e00f78129803de12c200f78169803de056200f7826b803de000a00f780a7803de051e00f7823c810aa009f0c030027c000c009f07070027c10e4009f043d0027c001c009f003d0027c00e4009f02db0027c0adc009f08430027c0314009f04450027c1fbc009f0aff0027c0b1c009f014d0027c0414009f029b0027c2cbc009f060d0027c10d4009f04310027c2354009f02c90027c0b64009f09510027c131c009f062b0027c25a4009f04410027c22dc009f02cf0027c110c009f00710027c0e7c009f04470027c0614009f00e90027c09cc009f04010027c0a34009f09390027c23fc009f010b0027c03dc009f0a970027c255c009f027d0027c2d0c009f02d30027c0014009f004f00aac039402ab009500aac053c02ab039300aac11e40855014f82638053e1272014f847f8053e0892014f82238053e0886014f822f8053e0d4a014f822a8053e0db2014f826b8053e051e04768072c23fc01cb04470072c109c01cb00e504154013e11fe004f82248013e088e004f806b8013e009e014f84158053e032e057280a6c110c029b007100a6c0e7c029b044700a6c131c029b062b00a6c25a4029b044100a6c0614029b00e900a6c09cc029b044500a6c1004029b093900a6c0e6c029b02b900a6c0f64029b03db00a6c1e84029b066b00a6c1894029b02a500a6c251c029b084900a6c13f4029b02bb00a6c0abc029b057700a6c1274029b01ab00a6c00dc0ad10105860180416165e0105830680416086a0105821880416088a010583f78041615fe0105846a80416058e010581648041608860105803880416073e01058223804160e0e0105821c80416087a01058263804160c56010584b4804160882010580c28041601d2010581398041608020105849c8041611fe0105808280536029a014f83218053e0216014f815d8053e055e014f81298053e0de6014f81698053e0726014f80028053e0f42014f828e8053e0356057680a6c300c029b070700a6c10e4029b043d00a6c09cc029b04c700a6c18ac029b096900a6c1104029b0b2f00a6c0b24029b044500a6c1fbc029b0aff00a6c0b1c029b010500a6c1834029b043500a6c10c4029b08d500a6c110c029b007100a6c111c029b018500a6c03a4029b028d00a6c23fc029b0a9700a6c255c029b027d00a6c2d0c029b02d300a6c0014029b011900a6c1e24029b013100a6c1e84029b06a500a6c053c14ed01318221804c6073e0131849c804c611fe013181c9804c602aa06f2808cc23fc02330449008cc111c02330443008cc035c0233004f008cc132c0233019702b94042e0466010b820a813f2020b04430082c01c4020b04470082c0614020b04450082c1004020b08ff0082c0e6c020b02b90082c0f64020b03db0082c1e84020b066b0082c1894020b02a50082c0114020b09470082c1e24020b04fd0082c1a94020b02af0082c1b64020b01ab03a040316180600c58001803160e0e00c5821c80316087a00c5815b80316007200c5842180316088e00c58263803160c5600c5816d8031612d200c5822080316030a00c582218031601d200c5801e8031604e600c5800380316051a00c5816c8031612a200c583f2803160c1a00c5821a80316086200c5816680316137200c584818031604aa00c5816880316011a00c5805480316018a010581658041601a60105814d8041601120105807180416058e0105801a8041601ee010581d08041601ea01058398804160aaa010582738041600ba0772807bc300c01ef02b5007bc058c01ef063f016b403d6088e00f580c2803d611fe00f580d8803d6037200f58440803d609ce05748071c08ec0c69008982228022608020089815c80226011200e3827e8038e047607028069c111c01a7008d0069c061401a704c70069c305401a707cf0069c017401a7005b0069c1e840d6100c5860180316088e00c5804680316030a00c582218031601d200c58146803160e0e00c5821c80316087a00c582638031605b200c584a880316127200c5847f80316088a00c5830680316086a00c58218803160fde00c585978031615fe00c5816480316058e00c5846a80316074200c5802680316053600c580448031612ae00c5806180316082e00c5814380316084e00c583b9803160136047e8061c1114018704010061c110c018702050061c08040187041f0292402a604e600a98119802a6082a0b348044c111c011301850044c1114011304010044c131c011304430044c0ae4011303d90044c0f6c011305250044c13f401130a2d0044c1e84011302650044c08cc011307910044c17f401130077033540136088e004d80c280136182a004d83b180136009a008980278022609ce008984fd80226032a0616801cc300c0073003d001cc001c00730003001cc1c1c00730439001cc10f4007304c7001cc18ac007302d9001cc2544007307e5001cc10bc007308ff001cc112400730447001cc111400730443001cc1834007303a3001cc0224007300a9001cc0f4c007306c3001cc00e40187038f0061c02f4018704e70061c0a6c018700b90061c11bc018707fb0061c256c01870c550061c09f4018700c10061c0b2c018708030061c01f401870b090061c2d340187026f0061c0b5c0187029f0061c1e64018700c30062c0aec018b00c90062c05a4018b05230062c1894018b02bf0062c0124018b05750062c06440aa5) (ReplayFast.packedGroup 3 0xef8223803be098e00ef8315803be12d200ef8220803be030a00ef8139803be051a00ef816c803be12a200ef8594803be11fe00ef84bf803be01c600ef8164803be055e00ef8129803be049a00ef8025803be05a600ef8077804c60262014f82ed8053e00a6014f80c9815ca01df04430077c01c401df039f0077c111c01df01850077c03a401df04c70077c23fc01df07a10077c1e4401df04990077c1b6401df016b0077c170c01df00930077c06ac01df00ef00a7c178c096d0105822280416080201058221804160c8601058102829ca01ef0443007bc01c401ef039f007bc111c01ef04c7007bc18ac01ef0969007bc110401ef0185007bc03a401ef0273007bc111401ef0401007bc0a3401ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x449002dc035c00b70047002dc017400b7005b005ac132c016b06af005ac1a64016b0639005ac02d402630b750256403be180600ef8306803be086a00ef8218803be000600ef8383803be087200ef821e803be000e00ef801e803be007200ef816d803be056e00ef8421803be018a00ef8027803be059600ef807b803be088600ef8038803be073e) (ReplayFast.packedGroup 0 0xb70035002dc110c00b70071002dc0e7c00b70447002dc03a400b7))))
def a11 : List (Nat × Nat) := [(28,0xe205e01e20e40600240100079), (38,0x1d58e061c404001fc0fa03001780b404201d), (39,0x1c40bc03c41c80c004f824010002f), (45,0xeac7032aa071010007f03e80c005e029010807c036019), (68,0x756358974838810007c83a01c80e1054824010007f03e81d405e010), (84,0xf907883841aa0a9), (97,0x7102000f907402c0152097), (98,0xe205e01e20e40600240100028), (105,0x1d58d621c404001fc0fa03001780b404201f), (113,0x7102000f90740384140099), (114,0x1c403d01b807c02f01500a403400e), (119,0x3881780788390180099048020006002f), (122,0x3ab1c0c38817f04001fc0fa07401c00bc05a016), (123,0x1ac4ba41c407c83c41c209004001f40ea02f014808403e010), (130,0x7102000f90708354140099), (133,0x2000f907403841aa0b8), (140,0x1c404001f40f407401f00c005e029010807403600e), (166,0x35887101f20f107082000fa07501780a4042019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf6801ec300c007b0707001ec10e4007b043d001ec0b1c007b07ad001ec110c007b03a3001ec05c4007b0173001ec2ca4007b0939001ec23fc007b0447001ec1834007b0435001ec10c4007b02c9001ec2354007b06ab001ec1c8c007b0a37001ec1894007b04b7001ec0f5c007b03950241400e6180600398306800e6086a00398001800e60fca003984dc800e6088e00398166800e6120600398168800e6011a0039816e800e6132a0039862b800e604e20039815b800e60e0e0039821c800e6087a0039846c800e6134200398003800e602fe003980bd800e602ea003980b9800e616520039847f800e612fe003984c2800e6059200398165800e60082003982cf800e6113600398213800e609aa0039816b800e6137a0039814d83252000f0c030003c000c000f07070003c10e4000f043d0003c131c000f062b0003c0b64000f09510003c1f94000f09390003c23fc000f04490003c111c000f04450003c110c000f02b70003c1834000f0007001cc00f4007300390027c0b6c009f08430027c25a4009f09750027c09cc009f04410027c03a4009f01850027c0314009f039f0027c013c00eb08e1003ac243400eb07fb003ac256c00eb098d003ac0e3c00eb00b5003ac0b1c00eb00750060c0a6c01830c550060c1c6c01830b830060c282c0183027d0060c0b4c018302d50060c250c018300050060c057c0183067f0060c07cc018305150060c0a44018302030060c030401a302cb0068c00d401a3069f0068c034401df06c50077c064401df01b90077c1dbc0aa500d1822180346073e00d182238034601d200d1822280346080200d1815c8034607b200d18292803460f2200d18157803460d5a00d18068815a201830c030060c000c018307070060c10e40183043d0060c0adc018300390060c210c0183060d0060c1f940183004f0060c2434018302db0060c00f4018308e10060c256c018300750060c0a6c01830b830060c0b540183015f0060c1c6c018302d30060c25d40183098d0060c09cc01830a0b0060c001c018300c50060c02d4018302c70060c0e3c018307fb0060c110c0183039f0060c131c0183062b0060c25a4018304410060c0b64018309510060c313c018300c10077c0b5c01df03d90077c1a840f2100758601801d6000600758003801d6007a0075801c801d605b600758383801d608720075821e801d6056e00758421801d6018a00758027801d611c200758306801d60fca00758486801d612b60075805a801d6058e007581c7801d6131a00758223801d6098e00758315801d612d200758220801d6030a00758221801d601d200758139801d6051a0075816c801d612a200758594801d6088a0075821a801d601de00758165801d6006a00758039801d607b200758098801d6049a007583c8801d600ea014e8039c0e3c00e702930039c111c00e701850039c110c00e700e90039c01cc02ab014f00aac139c02ab073500aac1a5c02ab019300aac1a640cf1014f82218053e073e014f82238053e01d2014f849c8053e02d6014f83788053e0792049c8039c0e3c00e704430039c0e7c00e704470039c061400e700e90039c24e400e708ff0039c01cc029f007500a7c139c029f073500a7c1a5c029f048100a7c0dfc096d01318601804c6080201318383804c608720131821e804c6098e0131816c804c612a20131815c804c607b2013181ed804c60a4a0131827e804c60d3e0131815d804c604c60131811b804c60832013183c8804c605a6013180d581cba01df0c030077c09cc01df0b2f0077c0b2401df0b890077c0b5401df02250077c25ec01df095f0077c255c01df023303ae402d6180600b581c7802d60ff600b58221802d6073e00b58223802d60e0e00b5821c802d6087a00b58263802d60c5600b584b4802d6088200b580c2802d604e600b58222802d6080200b58146802d611fe00b58224802d612fe00b584b2802d6047600b58071802d6059200b58165802d6055e00b584b0802d6009600b580f9802d6011600b5816a802d60ffa00b585c4802d6003600b580a0802d6031e00b580c9802d6053600b58498802d6052205148045c09cc0117022505aa4013e1806004f82218013e018a004f81cf8013e0526004f80018013e0e0e004f821c8013e087a004f815b8013e0072004f84218013e088e004f82638013e0c56004f816d8013e12d2004f82208013e030a004f801e8013e000e004f81468013e05b2004f84a88013e0892004f83068013e086a004f82188013e00e2004f845b8013e059e004f80278022e0596008b807b8022e011600b5814d802d601ae00b58163802d6102200b5801a802d6016a00ef8157803be04a600ef84b0803be05a600ef80f8803be04ba00ef826b803be000a00ef8467803be051e00ef82b4803be039600ef80c9803be0d8a02d4806bc09cc01af0449006bc111401af023b006bc038c01af0253006bc258401af04d7006bc0fd401af03f105034022e1806008b83068022e086a008b82188022e0006008b83838022e0872008b821e8022e000e008b801e8022e0072008b816d8022e056e008b84218022e018a008b80278022e0596008b807b8022e05b2008b84a88022e098e008b83158022e12d2008b82208022e116e008b81678022e0886008b80388022e073e008b82238022e030a008b80748022e051a008b85948022e1272008b847f8022e088a008b80778022e058e008b84088022e006a008b802d8022e0f12008b802e8022e0726008b805a8022e055e008b82ed8022e0de6008b80458035e070200d781bf8035e0d3e00d7826a8154a016b0c03005ac110c016b0447005ac1c1c016b0439005ac10f4016b04c7005ac18ac016b0969005ac1104016b00e9005ac09cc016b0445005ac1004016b0939005ac1124016b00b5006bc127401af02bb006bc237c01af0525006bc251c01af03f90309402d6180600b5815a802d602c600b582d7802d6044202d6802ec110c00bb0447002ec03a400bb0939002ec1e8400bb06a5002ec05ac0939) (ReplayFast.packedGroup 3 0x9fd001ec110c007b08d9001ec0594007b09a1001ec001c007b017f001ec05ec007b0179001ec06dc007b08ff001ec25fc007b0985001ec0b24007b02cb001ec012c007b0427001ec0afc007b06fd001ec0b54007b001b001ec307c007b029b001ec3254007b02d7001ec0514109500398601800e6000e003980db800e6056e00398001800e60e0e0039821c800e6087a0039846c800e6098e00398272800e605b2003984fe800e602fe00398223800e608860039847f800e60c1a0039821a800e60fca003984dc800e6059a00398481800e605a200398046800e617a60039816e800e6132a0039862b800e602ca003980ba800e602e20039801c800f6058e003d801e8013e12ce004f81658013e0f4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b847f8012e0156004b860f8012e113a004b860c8012e0bca004b82418012e001606cc801ec300c007b0039001ec1834007b0435001ec000c007b07e5001ec26e4007b0447001ec0b34007b0903001ec0b44007b008d001ec0b74007b0995001ec315c007b0271001ec1c1c007b0439001ec10f4007b04c7001ec1394007b02b7001ec0b64007b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b80468012e087a004b82638012e09ca004b815b8012e13fa004b82218012e11b2004b80b28012e0746004b84d08012e02fa004b80bd8012e02f2004b80db8012e1272) (ReplayFast.packedGroup 0 0x12e088e))))))
def a12 : List (Nat × Nat) := [(3,0x7102f00f10720300120080), (28,0x1c4078839018009004001f0050020), (30,0x1c4078839018009904802000f8028), (37,0x6890e205e41f00f1072038410007c03900c005e02d00e805002400e), (46,0x1ac438808003f81e80d406401c00bc04c016), (57,0x75638197e8ba25540e202b010007f03e81d006002d014807c032016), (69,0x1f20f10708334140099), (90,0x7101f20f107703841800af04c824010007d01680a4042010), (107,0x3880f907883841600ad0540280132090)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a1001cc315c00730969001cc0b6c00730b3d001cc0f4c00730443001cc0e8c007307ed001cc253c0073017d001cc060c00730175001cc05cc007304c7001cc0b6400730951001cc1f94007308ff001cc11240073060d001cc10d400730431001cc0b34007309b9001cc240c007306bf001cc21e4007302d1001cc0b5400730863001cc00e400eb02cb003ac293c00eb0a51003ac101400eb004f003ac189400eb029f003ac046c00eb0133003ac178400eb068b003ac275400eb056d003ac1f0400eb015d003ac0afc00eb029d003ac0aa400eb02d7003ac117c00eb098f003ac115400eb07f5003ac086417f1004f85278013e10c6004f847f8013e0892004f82238013e0886004f80198013e0be2004f83468013e01b6004f827381a2200730c03001cc000c00730005001cc1c1c00730439001cc10f400730667001cc001c007301a1001cc315c00730969001cc0b6c0073060d001cc10d4007307e5001cc26e400730879001cc0b5400730449001cc00e4009f028d0027c314c009f063b0027c077c003d00398601800e600060039862b800e612d20039816d800e60e0e0039821c800e6087a00398333800e6000e00398002800e60fda00398306800e6086a003983f2800e6137200398166800e6120600398168800e6006a00398163800e6024a00398223800e6011a003980d0800e610f20039816a800e6167a00398221800e60746003980be800e602f2003980c1800e602e2003980b9800e6098e0039816c800e612a20039847f800e608920039801c8013e0592004f82028013e03be004f86378013e05ae004f83e08013e054e004f80998013e0c4a004f80178013e0f9a004f83468013e0732004f81408013e09ce004f829b8013e04f60566801cc049400730443001cc31dc0bcd00358601800d6088e003580d0800d6167a003581e9800d60886003581d1800d602fa003580c1800d602e600358383800d608720035821e800d6098e0035816c800d612a20035849c800d611fe00358222800d6130600358589800d6051a00358164800d60f0e0035809c800d618ee00358241800d6095e003581c2800d609ce0035834681892000b0c030002c001c000b017f0002c06dc000b01750002c05c4000b00030002c1c1c000b04390002c10f4000b04c70002c18ac000b04e50002c0b64000b09510002c1f94000b09390002c23fc000b04490002c111c000b04430002c0adc000b060d0002c0b74000b09fd0002c2684000b08d90002c2654000b04070002c0e8c000b0c570002c09c4000b00350002c0014007302cb001cc00e4009f090d0027c0e3c009f003d0027c0b24009f097f0027c0b1c009f004b0027c0a34009f0bd70027c27dc009f09450027c013c00eb0483003ac0e0400eb069f003ac22c40c1d004f82638013e11fe004f82248013e088e004f81eb8013e0206004f83078013e0122085e8025c110c009707a505fb400f604e2003d8221800f602ca003d81d1800f602fe003d80bc800f6036e003d80ba800f6098e003d849c800f611fe003d8224800f6088e003d8020800f613c2003d8081800f60906003d81c2800f617ee003d834f800f600a2003d820c800f61162003d815f800f601b2003d8307800f60ace003d84a4800f6056604f0801cc300c00730003001cc0014007302cb001cc00d4007302dd001cc265400730c57001cc09c4007302b7001cc1c1c00730439001cc10f4007308d9001cc131c007304e5001cc0b64007309fd001cc001c007301b7001cc110c007300b1001cc028c00730221001cc0b5c0073014504254001618060005801a8001600060005816e80016132a0005862b8001604e2000583838001608720005821e80016098e0005827280016056e0005816c8001613fa000582218001611b2000580b2800160746000584d080016000e000580bc80016036e000584a8800160fca0005849c8001611fe0005822480016088e00058222800160c1a0005821a800160862000583f78001612ce0005857f8001605920005846a80016058e00058002800e6121a003981c7800e609060039815c800e60206003982d4800e601220039836f800e605aa0039800d8159a000b0c030002c00d4000b00030002c0b74000b09950002c315c000b02710002c0adc000b07070002c10e4000b043d0002c2364000b09a10002c131c000b04e50002c0b64000b09fd0002c001c000b01810002c06dc000b04430002c02c4000b00a30002c0a74000b02210002c08a4000b02250002c0b5c000b02d30002c0b54000b01630002c2744000b01570002c049c000b0005001cc03ac0afd00358601800d600060035816e800d6132a0035862b800d604e200358221800d60e0e0035821c800d6087a00358263800d609ca0035815b800d605b2003584fe800d6074600358224800d6080e003584bc800d611b2003584d0800d6000e003580bf800d602fa003580db800d602e200358315800d60fca0035849c800d611fe00358223800d6088a00358306800d6086a00358218800d6059a003584dc800d610a200358481800d607fa00358168800d6011a003585e9800d6007200358146800d617ae0035801e800d6058e003583d6800d6009600358165800d610220035801a8013e13ee004f85718013e128a004f81488013e0c1e004f81eb8013e0702004f82418013e0b02004f81478013e04f20a848025c300c0097003d0025c000c009707070025c10e40097043d0025c131c0097062b0025c0adc009709a10025c001c009701b70025c0b74009709950025c315c009700390025c0a3400970bd70025c0b34009709030025c0b440097060d0025c10d4009707e50025c26e4009702710025c25e4009708d90025c1394009702d90025c27f4009701730025c0b14009708ff0025c1124009704470025c110c009704310025c259c00970a970025c0b24009708d50025c09f40097004b0027c0a6c009f0b4b0027c3254009f02d50027c0b5c009f001b0027c058c009f08150027c2744009f00db0027c04f40ae1) (ReplayFast.packedGroup 3 0x7b849d801ee071e007b835f801ee10f2007b822a801ee0906007b816a801ee08be007b81c0801ee12c6007b8388801ee0c4a007b8146801ee01b2007b806a801ee09da007b803a801ee00f607168048c0494012304470048c068401230b3d0048c0f4c012304430048c0e8c0123017d0048c05ec012301710048c24e4012308ff0048c1124012304450048c218c012300710048c01d4012306250048c0a7c0123068b0048c0e0401230b9d0048c252c0123001f0048c0364012304830048c238c0123028d0048c1ccc0123027d0265401d60886007581d1801d61272007580b4801d6005e00ca801cc300c00730005001cc000c00730707001cc10e40073043d001cc199c00730447001cc001c0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b84b4801ee05b6007b8383801ee0872007b821e801ee0cce007b801c801ee14ce007b8164801ee080a007b8223801ee167a007b81e9801ee0886007b81d1801ee02fa007b80bc801ee02e2007b8263801ee05b2007b84a8801ee0fca007b8217801ee1272007b847f801ee0c1a007b8145801ee03be007b861d801ee0122007b8237801ee121a) (ReplayFast.packedGroup 0 0x1ee1806007b8224801ee0006007b8003801ee0342007b8002801ee18ae))))
def a13 : List (Nat × Nat) := [(2,0x7101e20e4060024010007c), (26,0x38817906002f813e09904802000fa07903080bc05a010), (28,0xe203c41c80e00600240100028), (30,0x3ab1ac438817907e83c41c80e104001fc0f203e016809003e01d), (37,0x1ac438817e08f046010007f03c808003e019), (39,0xeac7030e205f026c11e03e81d00c205701c00bc05a01f), (58,0x71026c07902b80f804c019), (61,0xe203c41c80e0060027c120080), (72,0xd621c40bc83fc1e209f04d02000fa07903080bc052019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4470029c110c00a701850029c169400a706c50029c1ca400a709b50029c014c01a303b1025440316180600c5822180316073e00c580ba8031602e200c5838380316087200c5821e80316098e00c5831580316165200c5849c8031611fe00c5822480316088e00c58222803160c1a00c5821a80316086200c585618031610ca00c585bd80316161200c581548031605ae00c585f580316093e00c5844b80316059200c584bf81c0a01830c030060c0224018300030060c01ec018302cb0060c00e4018300050060c0b04018300070060c0684018301750060c1c1c018304390060c10f4018304c70060c18ac018302d90060c2544018308ff0060c1124018304470060c1834018304350060c10c4018300ab0060c0a34018300c10062c0b6c018b09690062c09cc018b00f70062c1104018b01850062c1b14018b08b70062c15cc018b02d50062c0b3c018b02a70062c0894018b008b0062c1434018b08110062c08bc11d900c1860180306000600c180038030602ea00c1800280306058200c1801c8030600f600c1805580306051a00c1804480306088600c1803880306073e00c181658030602fa00c180db803060e0e00c1821c80306087a00c18263803060c5600c1844c8030600be00c185a680306053e00c1831280306018200c5806280b3a00bf02bd002fc200c00bf0441002fc2a2c00bf005f050240316180600c580028031607a600c580018031600f600c5816580316100600c5801c80316000e00c580d080316036e00c5838380316087200c5821e8031611fe00c5822480316088e00c5815b80316122e00c582c38031616ca00c5848880316059200c585028031605aa00c5816f8031611da00c5820482d3201130c030044c00e4011300050044c001c011301a10044c06dc011300030044c1c1c011304390044c10f4011304c70044c18ac011302d90044c2544011307e50044c111c011304430044c1834011304350044c10c4011302cd0044c26e4011309030044c0b44011300c50044c0b6c011309690044c09cc011302550044c1104011300890068c1b6401a304e7039a40316180600c5800180316000e00c580ba80316000a00c5816080316007200c5803d80316059a00c584818031605a200c58055803160c1a00c5821a803160fca00c584dc80316059600c580d080316036e00c5838380316087200c5821e80316098e00c583158031605b200c584a880316088e00c582218031607a600c5806080316053e00c585a680316088200c5836c8031609ce07348060c300c018301a10060c111c018306bf0060c0f4c018304430060c0e8c0183028d0060c200c0183017f0060c023401830b6f0060c05f4018301790060c1c1c018304390060c10f4018304c70060c0b64018309510060c24e4018308ff0060c11240183060f0060c1894018300330060c1a34018304e70060c12b4018304af0060c0e5c018304830060c159c018300530060c09ec0183096f0164402ae180600ab8165802ae0e0e00ab821c802ae087a00ab8263802ae0c5600ab8223802ae088600ab8432802ae161200ab85a6802ae05ae00ab814f802ae099a08fc803dc300c00f70039003dc0aac00f70005003dc0b0400f70007003dc068400f7017f003dc06dc00f70003003dc1c1c00f70439003dc10f400f704c7003dc18ac00f707e5003dc24e400f708ff003dc111c00f70445003dc110c00f7060d003dc10d400f70431003dc0a2c00f707ef003dc259c00f70b4f003dc2bfc00f702c9003dc235400f70441003dc219400f702c7003dc03a400f70185003dc0a3400f703a1003dc1c3c00f7007b0055c028c0157090d0055c0e3c015707fd0055c1c44015704830055c0b5401570bc10055c0f4c015702d70055c0b6c0157027304bd4028e180600a380db8028e02fe00a380d08028e055600a3803d8028e088e00a380c28028e0e1e00a382218028e074200a380748028e02fa00a383838028e087200a3821e8028e058a00a3816c8028e127200a3847f8028e00e200a38051802ae05b600ab80a6802ae0b0e00ab8241802ae0c4a00ab81c9802ae0f42082e8051c111c014701850051c110c014700e90051c169401470a050051c2054014700750051c26d40c99007b8601801ee088e007b80c2801ee0e1e007b8221801ee01d2007b8383801ee0872007b821e801ee058a007b83f2801ee0c1a007b821a801ee059a007b84dc801ee1206007b8388801ee05a2007b83d0801ee1782007b8046801ee125208c6801cc300c00730005001cc001c007301a1001cc05f400730183001cc05dc00730175001cc05c400730003001cc1c1c00730439001cc10f4007304c7001cc0b6400730951001cc1f940073042f001cc24e4007308ff001cc112400730447001cc111400730443001cc183400730c57001cc199c00730969001cc1fb4007302db001cc0e8c007303d3001cc2cf400730039003dc01ec014702cb0051c293c014700a30055c11bc0157090d0055c0e3c015706bf0055c21e4015704830055c0b54015700ab0060c18940183011b0060c04cc018305e10060c1a2c018306270060c1f040183015d0060c0afc018302a90060c0b5c0183045f0060c2dec018309c70060c1154018301f30635402ae149e00ab8401802ae07a600ab847f802ae089200ab8223802ae088600ab8019802ae0be200ab83ad802ae01b600ab827381a2201470c030051c293c014702db0051c299c014702c90051c111c01470b3d0051c110c014703a30051c1fb4014702c10051c1c1c014704390051c10f4014704c70051c0b64014709510051c23fc014704490051c11140147060d0051c10d4014704310051c01c4014708990051c18940147029f0051c046c014701330051c17840147068b0051c1c64014705990051c1f04014702b30051c0afc014701870051c1c0c01470b0f0051c0b5c014704c90051c0a3c014709890051c1c4c014707410051c09a4014702670051c0b3c0147029b0051c2514014709430051c25ac014701f50051c086c0b09) (ReplayFast.packedGroup 4 0x386018000e11fe000382238000e088a000382218000e0c1a00038001800160e0e000583f28001605b20005821c80016085e000584a880016087a00058263800160c56000580038001602fa000580d080016000a0039801c8014e00f6005381658014e1006005380448014e073e005380608014e08de005384868014e12b600538029802d605b600b5857b802d612d200b58200802d604e600b5805a80316088200c5816380316030a00c58016803160e2200c58356803160f2200c5827380316049a00c58131803160aea00c5815c8149200a70c030029c022400a7060d0029c000c00a707e50029c030400a7090d0029c0e3c00a704430029c0e7c00a7007b0029c0b2c00a708030029c00e400a702ab0029c001400a702c10029c001c00a701a10029c06dc00a701750029c1c1c00a704390029c10f400a702c50029c2ca400a702d90029c24e400a708ff0029c112400a703d30029c120c00a702810029c031400a7028d0029c014c01a302df0068c2c2401a30b4d0068c0b5c01a3029f0068c1e6401a300d1006ac25fc01ab0405006ac08fc01ab0539006ac0b1c01ab0287006ac00b401ab037f006ac267c0aa500d18601803460e0e00d1821c80346087a00d1816580346053e00d183cc80346051a00d1840180346165200d1822380346088a00d1830680346086a00d1821880346059200d1840880346008200d181c18034614e600d184cf80346050605528029c0f4c00a7))
def a14 : List (Nat × Nat) := [(1,0x3880f10720300120080), (47,0xed61c40bf04d81fc07d03c809804201f), (81,0xe205e41e20e1060024010007f03e80bc04201e00e8064028010), (85,0xe204781f80f1072038418009e04800bc040010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338401800ce087e00338315800ce14fe0033835a800ce06d2003381b3800ce088600338300800ce086e0033821d800ce179a003384f6800ce0066005380928014e10460053806f8014e02960053848d815b200670c030019c07ec0067031d0019c200c0067043f0019c18ac006706b50019c0da4006708090019c111c006704450019c110c006706010019c10dc0067043b0019c292c006700330029c0e0c00a7012d0029c231400a704d50029c052c00a708b90029c15b400a7001b0029c048400a7035d0029c2e9406ad0005860180016056e000581618001611b20005821e800160872000582348001608660005856d800161866000584ca80016066e0005818e8001610060005821f800160c560005853f80016085e00058221800160d6a000581b4800160746000584048001606ce00058224800160c020005821b800160876000581ce8001607ae000584f68001600660005809280016005a000580028014e0e5a005384698014e0c7a005383ed8014e00ca005380a38014e050e0053814e8014e080a005384628014e171e005382b68014e04ea005380148014e054e0053807f8014e08c6005383548014e06ba005381f782afa00670c030019c07ec0067031d0019c200c006704430019c1ad4006703690019c0e8c006706010019c10dc0067043b0019c10fc006708cb0019c18ac006708090019c23fc006704470019c1114006704a10019c292c006702f30019c0104006701bd0019c005c006705ed0019c04b4006706c90019c019c006700dd0019c052400670abd0019c2abc0067056d0019c03240067099b0019c0a8c006703570019c095c0e99001782238005e0082001784018005e1272001782218005e0066001784928005e083a001780678005e00160017800b8014e174e04b6801cc300c007302b7001cc315c007302c3001cc23640073043d001cc10e400730469001cc10cc0073042f001cc26540073043f001cc18ac00730809001cc0d9c00730003001cc09fc00730601001cc10dc0073043b001cc0a2c00730c0f001cc309400730977001cc17fc007300390029c014c00f70173003dc05c41789005386018014e00a6007b862b801ee132a007b815b801ee0586007b846c801ee087a007b821c801ee0006007b84b6801ee06ce007b84c8801ee14e2007b835a801ee06d2007b813f801ee08d2007b8219801ee085e007b8612801ee181e007b82ff801ee0072007b8541801ee06ae007b8221801ee00e2007b821f801ee0c56007b8145801ee12ee007b8404801ee0c02007b821b801ee0876007b85d9801ee10c6007b81be801ee024a007b81d1801ee1272007b847f801ee088e007b8222801ee0af2007b82af801ee0576007b8064801ee02ce007b80a9801ee18f6007b82a3801ee0c82007b81b1801ee08e6007b804a801ee00fe05dc8029c300c00a702b70029c315c00a702c30029c236400a7043d0029c10e400a704690029c000c00a70c0f0029c17fc00a704430029c00e400a700710029c218c00a7027f0029c10cc00a7042f0029c309400a7028b0029c25dc00a7037d0029c265400a706b50029c0da400a703670029c049400a7096d0029c264400a70a710029c10fc00a7062b0029c202400a709390029c111c00a706010029c10dc00a7043b0029c0e6c00a702b90029c0f5c00a70053003dc19c400f70605003dc001c00f700b9003dc17b400f70aa3003dc1a641761005386018014e00060053862b8014e132a0053815b8014e05860053846c8014e087a0053821c8014e12da005381b38014e1322005385388014e0d6a005381b48014e04fe005382348014e0866005382178014e184a005386078014e0bfe0053801c8014e1506005381ab8014e0456005381458014e12ee0053821f8014e0c56005383008014e086e0053821d8014e1012005384968014e024a005384a78014e09a6005382248014e088a005382218014e16fe005382018014e06ba0053809b8014e0f82005382b68014e08c6005381548014e18f6005380e78014e03fe005381028014e12fa005384ef82e6a00730c03001cc218c0073027f001cc0adc007302c3001cc23640073043d001cc10e400730469001cc10cc0073042f001cc30940073028b001cc25dc0073037d001cc2654007306b5001cc0da400730367001cc04940073096d001cc264400730a71001cc110c007303a3001cc10fc0073062b001cc0b9400730939001cc23fc00730447001cc180400730437001cc10ec00730adb001cc023400730007001cc00e400a701730029c05c400a706ab0029c163400a707af0029c218400a705ed0029c0f5c090500398601800e6132a003981b3800e604fe0039815b800e605860039846c800e6087a0039821c800e608d200398219800e6085e00398612800e60516003984bb800e612da003984c8800e614e20039835a800e606d200398092800e610c600398223800e615b600398046800e6000e00398221800e607460039821f800e60c56003983f6800e6089200398222800e60c020039821b800e6087600398002800e6179a003982bc800e6053e0039815d800e6173a003984a5800e60972003981068271a000b0c030002c2654000b06b50002c0da4000b01250002c218c000b04470002c0adc000b02c30002c2364000b043d0002c10e4000b04690002c10cc000b0adb0002c0234000b00070002c10fc000b062b0002c1804000b04370002c10ec000b039b0002c0f5c000b000502f64001e11fe000782238001e025a000780228001e10e60007806e8001e0292000782138001e0772056c8002c300c000b04470002c0adc000b02c30002c2364000b043d0002c10e4000b04690002c10cc000b0adb0002c0234000b09950002c0cdc000b01fb0002c0df4000b06b50002c0da4000b01250002c110c000b03a30002c2024000b08ff0002c05a4000b058d0002c28dc000b051b0002c015c000b00a10002c0abc000b0b370002c1aac000b035d0002c12dc000b02270002c005c000b0a690002c0acc0acd) (ReplayFast.packedGroup 3 0x582198001615b60005861980016132a0005819b80016087e000583158001600060005801c8001614fe0005818e80016085e00058221800160d6a000581b4800160746000581b380016129e00058222800160c020005821b80016087600058002800ce0066005384d38014e13e6005380b38014e055e00538029801ee124e007b8147801ee0786007b8621801ee056206408029c300c00a708030029c0ca400a707d50029c10b400a704430029c1ad400a703690029c0e8c00a7043f0029c18ac00a708090029c24e400a708ff0029c111c00a706010029c10dc00a7043b0029c292c00a702f30029c12d400a703850029c304c00a70b910029c0a3c08e100338601800ce088e00338046800ce063a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x469003dc10cc00f7027f003dc24e400f708ff003dc111c00f7085d003dc00cc00f70483003dc0dfc14b1005386018014e088e005382218014e0c020053821b8014e0876005381ce8014e07ae005384628014e00660053852c8014e104607848019c01040b3d0005860180016056e0005862b8001605860005846c80016087a0005821c8001608d2) (ReplayFast.packedGroup 0 0xf70c03003dc05cc00f7))))
def a15 : List (Nat × Nat) := [(2,0x1c40bc03c41c80e006002000f8028), (3,0x388080030816c0b003e015008003a019), (11,0x2aa07100f206102f015c05e02d010007c03a014), (25,0x47007602d010007c03a005), (28,0xe203c41c80e0060027c10007c), (41,0x3811978aa81c408f04702300c003c81d40c202f016808003e010), (61,0x32f155038817906002440e8038016808003e005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4580388011616fe004580fc80116031e004580cc801160336004580d0801160c0e0045800e801160b3a00458361801160c4a00458305801160d4600458152801160d9e00458022803460dba00d1855780346101a00d180df8034611de00d1828c80346073200d1814080346052a00d1826480346095a00d1813d80346159200d182e0803460f2e00d182628034607ee053a8062c300c018b042f0062c10cc018b04690062c10e4018b043d0062c0014018b03d30062c218c018b0c570062c000c018b06b50062c111c018b060d0062c10d4018b04310062c2644018b06ff0062c04e4018b00b50062c031401a3008d0068c014c01a306dd031240316087200c5821e803160d2a00c582638031607a600c5822180316074600c584318031611fe00c5822380316137200c582368031614ce00c580388031618fe00c580fc80316031e00c580cc80316033600c580d080316003a00c582ce803160d8600c58312803160c1600c5836780316008a00c5855780316101a00c5811580316073200c5826480316095a00c5813d803160ad200c583cf8031604f20516805ac04e4016b03d3005ac110c016b03a3005ac1fb4016b0995005ac1124016b0447005ac1114016b029f005ac046c016b0385005ac2e74016b094b005ac2154016b04b9005ac1f04016b01e3005ac0834016b0609005ac2514016b026903f44014e0d2a005382638014e07a6005382218014e07460053847f8014e10e2005383bc8014e02fa005380d08014e076e005382578014e0d1a04e6801cc30940fb9000586018001618ae000583f680016129e000584ca80016058600058001800160d6a0005849c8001611fe0005822480016088e000582228001608860005815b800160c020005821b800160876000581b38001611b20005821f800161012000581b480016087a000583158001607460005821c8001608d20005821980016085e0005801c80016063a0005853f800161006000580028014e00a600b582ff802d614d600b58434802d603ee00b5849a802d6071e00b5813a802d618aa00b581b1802d604fa00b580a1802d6119200b58033802d600ca00b58067802d601be00b580a5802d602ea00b5803f802d608ea00b58140802d60c4e00b585e6802d6009200b58572802d6016a00c5801680316126600c583ad8031602a60640805ac300c016b0363005ac050c016b0445005ac292c016b02f3005ac2e04016b012d005ac0ffc016b01bb005ac0d74016b041b005ac1f04016b0227005ac0434016b02a3005ac0d5c016b0509005ac084c016b01d7054c401fe1006007f8221801fe073a007f803f802d6024a072c803fc0f5c00ff039d003fc24e400ff0447003fc110c00ff0a4b003fc2b3400ff06c9003fc002c00ff05ed003fc12dc00ff016905d44014e1806005380028014e18ae005384ca8014e087e005383158014e00060053801c8014e14fe0053818e8014e056e005381618014e11b20053821e8014e0872005382348014e0866005382218014e0d6a005381b48014e0746005384048014e06ce005384a78014e04fe005383008014e086e0053821d8014e0112005383028014e16fe00538029801fe06ba007f805a801fe024a007f83c7801fe018a007f83d2801fe124e007f80b8801fe00fe055e8062c0494018b04430062c0e8c018b09ed0062c241c018b01690062c17b4018b08230062c04a4018b014b02b640306088600c1801680306100600c1822380306155a00c182748030600ca080a805ac300c016b0c57005ac2654016b0003005ac253c016b02b7005ac0b0c016b08d9005ac10f4016b0439005ac11a4016b0433005ac09fc016b0367005ac2024016b043f005ac18ac016b0039005ac0c74016b0a7f005ac0014016b0089005ac1814016b0b7f005ac0d74016b0053005ac1124016b0403005ac10bc016b0443005ac1ad4016b0369005ac0e8c016b08ff005ac134c016b0445005ac1804016b0437005ac10ec016b0a4b005ac0bcc016b0137005ac0ffc016b0be1005ac22d4016b0111005ac0424016b0357005ac118c016b00b50060c0a7c018305990060c1adc132500b580df802d6088a00b581ff802d603f200b58224802d6088600b584f6802d60bda00b58152802d611de00b58050802d6050200b58284802d6164a00b58102802d6040200b58540802d60b5600b5812e8250a014308030050c24e4014308ff0050c111c014308190050c1f14014304710050c217409a9008986018022610060089830080226086e0089821d80226017200898609802260f1e0a588029c300c00a706010029c10dc00a7043b0029c315c00a709950029c00e400a7031d0029c10fc00a7062b0029c000c00a706b50029c0da400a703d70029c27b400a7039d0029c29fc00a704430029c0e8c00a703670029c253c00a70b7f0029c0d7400a700530044c04940113002d0044c18f40113072d0044c03fc0113014702b64014e18060053862b8014e132a005380018014e129e005385bf8014e06ba005380fc8014e0c020053821b8014e08760053801c8014e063a0053821f8014e0c560053835a8014e06d2005381eb8014e13da005381ce8014e10060053853f8014e056e005381618014e11b20053821e8014e0872005382348014e0866005382178014e1012005381b38014e11fe005382238014e088a005385258014e05e6005381448014e10320053809b8014e0292005385f08014e0ada005383e28014e08420053814e8014e0222005381518014e04fa005382318014e06ae005382498014e14a6005381f582f3a000b0c030002c315c000b09950002c10fc000b062b0002c000c000b00390002c29fc000b031d0002c0adc000b02c30002c2364000b043d0002c10e4000b04690002c10cc000b04430002c1ad4000b03690002c0e8c000b08090002c0d9c000b027f0002c111c000b06010002c10dc000b043b0002c30cc000b0adb0002c001400a701730029c05c400a701750029c014c0113007b0044c2314011304b50044c1e9414b1) (ReplayFast.packedGroup 3 0xe9814b803a601aa00e984ed803a613e600e9815d803a6055e00e984e3803a6057e00e98135803a604da00e9844f803a6128600e984a2803a6104200e980f5812f201ab03d3006ac110c01ab03a3006ac24e401ab08ff006ac05cc01ab01a1006ac1e1c090500d181c280346023600d1809c8034607a600d1847f80346137200d182368034614ce00d185bf80346031e00d182df80346142606068022c04e4008b04390022c10f4008b03d30022c218c008b04470022c011401a3008d0068c014c01a306dd03124011608720045821e801160d2a004582638011607a6004582218011607460045843180116129e004584ca8011611fe0045822480116088e00458222801161372004582368011614ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc582198031608d200c5821c80316087a00c5861d80316000a00c581e980316088600c581d18031618ae00c583f680316129e00c5849c80316089200c58222803160c1a00c5821a80316018a00d1861c8034605d200d1809c80346008a00d1814f80346023600d181c28034610aa00d18576803460da600d183e080346055200d183048034601a2) (ReplayFast.packedGroup 1 0x316180600c580018031604fe00c5801c80316085e00c582198031608d200c5821c80316087a00c5833380316180600c580018031604fe00c5801c80316085e))))
def a16 : List (Nat × Nat) := [(2,0x7101e20e4070030010007c), (28,0xba01c40600078030010), (34,0x197cbf45d10e203fc1e20e4070027013209104001f40f206102a00bc04001d), (41,0x1ac438808003e81e40c205c02b80bc05a020), (63,0xe046af2e8155038813608e046013c09103c81d40c202d014808003e004), (68,0x3811978aa81c4060018405e02d014808003e010), (80,0xbf05540e202440e805e02e013407002f010007c03a014), (90,0x6890e203fc1f00f1070030013e09c04c02000fa079030815404001d), (96,0x3811abc388079030807c03a019), (98,0x7101e20e40700300100079017808003c018), (106,0x1c40bc82000fa079030808003a014)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f0005c111c001704450005c110c0017060d0005c10d40017000b0022c2964008b0a4b0022c10e4008b043d0022c0114009f08b50027c1894009f0b3d0027c270c009f01930027c066c009f01a10027c248c009f00a50027c0234009f0b0d04dc40116087a0045834a80116098e004581e9801160886004581d18011602560045809a801160c4a004583038011610e2004585bf8011602ea004580be80116034200458027811b200170c030005c0314001700050005c0f4c001708630005c315c001700030005c111c001704430005c1834001704350005c0a24001701390005c22d40017000b0022c10bc008b04330022c11a4008b04390022c011401d3043d0074c20dc01d306250074c1b3c01d307390074c1b7401d3038303d34002e1806000b82218002e018a000b80028002e07a6000b809c8002e116a000b81d18002e10c6000b862b8002e129e000b80018002e11fe000b82238002e0c02000b821b8002e0876000b83ef8002e01d6000b821e8002e0872000b82348002e0866000b80748002e011a000b836e8002e0bda000b837d8002e01de000b80b98002e02f6000b80be8002e0342000b80198002e0e7a000b826d8002e095e000b800580486013a012184a88048609ce0121854781a3a01df0c030077c110c01df03d30077c04e401df08b50077c180401df04370077c10ec01df08630077c111c01df008d0077c1b7401df05ed0077c1bec01df07d50077c10b401df00eb0077c10f401df04390077c11a401df04330077c23fc01df00ef0090c0de4024303830090c20cc024304d50090c03fc02430a670090c03dc024301fb0301403fe051600ff8223803fe088600ff80c7803fe032200ff839e803fe158e00ff800582a2201ef0c03007bc0a5c01ef03d3007bc0e8c01ef04db007bc12bc01ef0951007bc0acc01ef04e7007bc19f401ef0167007bc089c01ef0a69007bc0abc0ab900ef8221803be07a600ef809c803be116a00ef821d803be10c600ef8223803be011a00ef836e803be0bda00ef8075803be051600ef81d1803be11fe00ef8560803be0cee00ef8033803be031e00ef81e8803be154a00ef8533803be095e00ef84a8803be08c600ef8301803be056600ef8273803be044600ef80fd803be0a2200ef80b3803be055e055c8075c218c01d704470075c26ec01d706250075c1b3c01d707390075c1b7401d7038303d3403a6180600e9809c803a6051200e98145803a610c600e984a7803a6088e00e98300803a6086e00e9821d803a615b600e98302803a614ce00e985bf803a6031e00e980c8803a6034200e9839e803a60b6600e98552803a60b3a00e9813d803a6070600e98074803ae137600eb83d3801aa01d30c030074c112401d304030074c07e401d304450074c0ffc01d308630074c134c01d304470074c180401d304370074c10f401d30ad30074c113c01d302230074c2b3c01d304930074c097401d308350074c250c01d30a91035b40316180600c580028031607a600c5862b803160fda00c5800180316127200c5847f80316089200c5822380316088a00c58221803160c0200c5821b80316087600c58062803a6050a00e98074803ae062e00eb84b6803ae060200eb81be803ae0f9a00eb8367803ae0c6e00eb843f803ae053e00eb8407803ae173a00eb84a5803ae0e1e00eb825c803ae057e00eb80f1803ae138e00eb81348251201d30c030074c031401d300050074c0f4c01d30c570074c1fb401d309950074c000c01d306b50074c09fc01d309390074c23fc01d304490074c111401d304430074c183401d301250074c034401d309770074c10bc01d304330074c03ac01d304690074c0c6401d302f70074c10e401d309510074c10f401d300e90077c0a7c01df03a50077c0e9c01df01330077c2db401df03810077c15b401df07c10077c15ac01df080f0077c0aa401df06090077c178401df068b0077c0afc01df07e90077c0aec01df02690077c2b1401df09450077c171401df01e10077c03ec01df0c010303403a6087a00e98263803a607a600e98221803a6074600e98431803a6053200e984a7803a6088e00e98222803a6056e00e9821a803a601d200ef8046803be00da00ef80b8803be02fa00ef80d0803be167a00ef82d8803be0d7a00ef8312803be0c0e00ef8017803be0f9a00ef803a803be00a600ef8276803be044e00ef80e4803be0d1a00ef81cc803be052200ef8339803be054e00ef813c803be09ce00ef8256803be03f600ef81fe803be11a200ef84ae803be159600ef8157803be0a5e00ef82628172a01d70c030075c001401d700d10075c049401d702850075c315c01d707ed0075c265401d700030075c1ad401d704490075c111c01d704450075c110c01d7096d0075c19ec01d704390075c03ac01df029f0077c04cc01df0b6d0077c2e7401df094b0077c1f0401df04b90077c182401df01e30077c083401df09450077c09a40fd100eb8601803ae000600eb84b6803ae000a00eb8068803ae0cf600eb821c803ae087a00eb8263803ae060600eb84a8803ae07a600eb8221803ae074600eb8431803ae053200eb862b803ae11fe00eb8223803ae056e00eb8306803ae086a00eb8074803ae011a00eb8036803ae02e200eb80bc803ae02fa00eb80d0803ae167a00eb82d8803ae0d7a00eb8312803ae05fa00eb8017803ae0f9a00eb803a803ae09da00eb8113803ae0d1a00eb81cc803ae0ce600eb813c803ae09ce00eb8256803ae0ace00eb80fd803ae0f3e00eb813d8145a01d3043d0074c049401d308630074c253c01d304470074c110c01d309b90074c11b401d300710074c2dfc01d306070074c04d401d300e90075c05f401d701a10075c01d401d70b3d0312403a6098e00e98221803a6074600e98431803a611fe00e98223803a6134a00e98438803a60f6600e980cf803a6033600e98312803a6099200e982b6803a607760aae8068c049401a304430068c0e8c01a304450068c0df401a30bb50068c151c01a300d50068c03241025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6184e3801860c120061815f8018604d600618136801860ee6006184a180186128a00618030803a6097a00e98015803a603d600e9805c811aa009f02b70027c10e4009f043d0027c3174009f04c70027c218c009f07ed0027c253c009f04470027c26e4009f046d0027c1674009f04c90027c054c009f0b7f0027c182c009f00950027c1e44009f09c90027c08ac009f06090027c2624009f021704e6401160266004581d480116074e004581d2801160886004581d180116088e00458340801160bbe00458275801160eaa004581c480116078a004580b980116030e004585f48011611d6004580b38269a00170c030005c0314001700050005c0f4c001708630005c315c0017094f0005c000c0017) (ReplayFast.packedGroup 2 0x4f815b8013e0872004f821e8013e18ba004f82638013e0752004f84a88013e0266004f808d8013e053e004f81e98013e0886004f81d18013e10c6004f83f68013e129e004f847f8013e0892004f82238013e088a004f84d38013e13e6004f815d8013e018e004f80b38013e055e004f802780186011a0061827380186125600618154801860286))))
def a17 : List (Nat × Nat) := [(5,0xe203c41c80e006002000f206102a00bc040018), (34,0xd5e1c404001f40f206102a808003e01d), (39,0x65f2fd174438817807f83c41c809104001f40f206102a80bc04001f), (98,0x3880f1072038018008003c80bc04001e), (104,0xe202000fa079030808003a019), (117,0x358974038808003e81d00ac054017808003e01d), (123,0x3819ac02f817807f83c41800b004882000fa07902e00f006e02d), (127,0xba057e0e205f412205c01f00b404001f00e806001c004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4370027c10ec009f06670027c10f4009f04390027c11a4009f04330027c10bc009f0a2b0027c0f4c009f04430027c0e8c009f08630027c24e4009f04470027c013c01730175005cc05f40173017f005cc2224017300b90063c0234018f007b0063c2dbc018f04b70063c2e9c0c6d00b98601802e602fa00b98333802e6087a00b9821c802e608d200b98219802e60c0200b9821b802e6087600b98436802e612a200b98250802e608ce00b98221802e6005a00b981e9802e6074600b98431802e6067e00b9856d802e616fe00b98038802e60eb600b981ac802e6113200b983228206a009f0c030027c110c009f002d0027c218c009f04470027c1804009f04370027c10ec009f06bb0027c18dc009f01890027c0124009f004f005cc023401730b6f005cc037c0173019b005cc2d940845004f86018013e0c02004f821b8013e0876004f83338013e087a004f821c8013e08d2004f82198013e085e004f85158013e10da004f84a88013e0942004f82338013e07a6004f84318013e11fe004f82238013e0886004f819f8013e15b6004f85bf8013e0d86004f81ac8013e0c8a004f84888013e125e004f83b98013e031a004f844b81e9a000300c50000c110c0003000b0000c00b4000300050000c0f4c000303a30000c000c0003027f0000c23fc000304470000c0adc000301250000c0004009f03a90027c04cc009f07a50027c249c009f0b6d0027c0e04009f09d50027c1f04009f01710027c0634009f05bd0027c0e24009f08b30027c1784009f068b0027c20b4009f06e30027c059c009f00fb0027c061c009f048d02be40006000a000182238000610c6000180628000608860001800580006005a000181e980006103a0001806880006024a000181d18000618ae00018001800060d6a0001813f80006056e000180278000602e2000180ba800060306000180be800060342000182ec800060a8e000183258000606fe00018000802e60d2600b984e5802e60c4a00b98639802e60ada00b9855a802e602d200b98014802e6094600b9809a802e60b9200b98078815f200030c030000c09e4000308890000c253c000304490000c1114000304430000c1804000304370000c10ec0003043d0000c10e4000304690000c19ec000304330000c10bc00030001005cc2b6c01730603005cc21e4017301fb005cc0ff401730457005cc089c017301c9005cc2e940173095d005cc2b2c01730517005cc113c01730511005cc09f401730b6b005cc0944017307ff005cc118c01730943005cc0aa401730b61005cc08640f290001822180006074600018038800060d3200018000802e6113200b98558802e60bda00b9837d81222009f0c030027c0014009f04470027c218c009f00c50027c110c009f000b0027c00b4009f03d30027c2074009f01250027c0e8c009f0c570027c1fb4009f00030027c23fc009f04490027c1114009f06010027c10dc009f043b0027c21c4009f08950027c2f34009f09f10027c1ecc009f06250027c0aec009f01670027c2544009f02af0027c10f4009f04390027c11a4009f04330027c0064009f04e70027c0184009f06030027c07ec009f004f005cc115c01730135005cc16c40173092b005cc0634017302a9005cc1764017309c7005cc09e40173026b05bc4018607a6006181c78018601720061827181322009f02270027c0abc009f094f0027c2654009f08ff0027c111c009f04450027c07ec009f03fd0027c2e94009f095d0027c29a4009f044f0027c2b2c009f01510027c09e4009f0a950027c06340efd0019837d80066085e001983ea80066085a001984a78006611fe001982238006608860019821d8006615b600198302800660992001985bf80066030e0019822b800661222001980c6800660322001982ec8006617860019844481a6200170c030005c0314001700050005c315c001707ed0005c000c001704470005c1114001704430005c1804001704370005c10ec001704a10005c002c00330667000cc119c0033086d000cc0bbc0033043d000cc2544003308f1000cc0ffc00330439000cc0c0400330775000cc11a400330359000cc10cc003300190027c177c009f07550027c05cc009f015f0027c1914009f06c3056d4006618060019830080066086e0019821d800660cce0019821e8006608720019823480066086600198217800661456001981778006611e200198180800660fda001982228006607fe001983ba8006606b2001980a08006610c60019849c80066088e0019822180066009e001980b98006602fa001980d0800660eae0019839e800660c6e0019800c80186001a006185d3812da009f0c030027c1804009f04370027c10ec009f06670027c10f4009f04390027c11a4009f04330027c10bc009f0a2b0027c0bbc009f08f10027c0c04009f07ed0027c1114009f03ff0027c1dd4009f03590027c0504009f04a10027c119c009f028b0027c23fc009f04430027c013c00c303310030c2b6c00c301fb0030c006c00c300f70030c063c15a1004f80a08013e088e004f80208013e10da004f84a88013e0942004f82338013e07a6004f82218013e0746004f84318013e11fe004f80388013e0d86004f83228013e095e004f834d8013e031e004f80cc8013e094e004f839e8013e0c6e004f800c8013e0f4e06dc8005c300c001700c50005c001400170c570005c1fb40017094f0005c2654001700030005c1ad40017027f0005c23fc001704490005c1114001704430005c0adc001706010005c10dc0017043b0005c1834001704350005c002c009f029f0027c046c009f01330027c0114009f0a590027c292c009f04390027c10f4009f0c5d0027c013c00c301830030c068400c3056d0030c275400c307c10030c178400c3068b0030c0aa400c3029d0030c182400c302b30030c0afc00c307e90030c09a400c302670030c080c00c309450030c250c00c3021b0030c161400c307950030c087400c301f10030c2cc400c3027d0030c11b400c3046b0030c02e40055) (ReplayFast.packedGroup 4 0x5c300c001700010005c000c001700190005c01540017027f0005c00e40017042f0005c10cc001704690005c10e40017043d0005c0a34001700050005c0f4c001708630005c315c0017094f0005c111c001704430005c0adc0017060d0005c10d4001708710005c2694001706250005c064c001709170005c1b740017008d0005c0254001709b90005c11b4001700710005c1674001706c30005c2dfc001701f90005c182c001706070005c08ac0017083d0005c1a8c0015001986018006604fe0019861d800660c1a0019821a8006608620019855580066132202e68005c300c001704430005c1b0c0017027f0005c00e40017042f0005c10cc001704690005c10e40017043d0005c1a54001704c70005c0f4c001703a30005c24e4001708ff0005c1114001706a50005c13240017079f0005c0e4c00170a210005c15a4001702e90005c1a74001702a30005c09e4001703ff0005c0a0409f50001860180006000a000181e9800060886000181d18000618ae000184a780006132a000180018000612720001847f80006088e0001830080006086e0001821d8000609420001806280006001600018016800060002001983338006608ce0019843680066087a001984a8800660872001982348006608660019802780066023e001983d2800660702001980b880066031a001984598006608e6001983d98006602ce001984cc80066003200b9827382a52009f0c030027c1804009f))
def a18 : List (Nat × Nat) := [(0,0x1c407883901c00c004001e405e020), (5,0x1c40bc03c41c80e006002000f206102a00bc03c018), (12,0x3880c00488078038018), (48,0x1d58e060e404001f40f206901d80bc05a029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8221800360746000d862b800360fda000d84ca800360d6a000d813f800361272000d847f800360892000d822380036088a000d81778003614b2000d84788003607fe000d83ba8003606b2000d80a0800360086000d814f80036070a000d82cc80036001a0037838f800de170a003780ad800de0cfa0037801b8013e08be004f82418013e08aa004f814781a0a001b0c030006c1114001b03ff0006c11a4001b04330006c24e4001b08ff0006c134c001b04490006c063c001b04810006c1754001b028f0006c2174001b001b0006c0034009f0a8d0027c07e4009f04030027c168c009f06b702284010e0282004385278010e10da004384a88010e07a6004382218010e07460043847f8010e088e004380218013e02fa004f80d08013e0b0e004f82578013e0c6e004f83228013e00ee08988021c050400870a4f0021c21b4008709510021c0f4c008708ff0021c111c008700370021c12bc0087018f0021c0654008700430027c2b6c009f008d0027c006c009f05d50027c0e640acd004381e98010e11fe004382578010e0336004380cc8010e0326004380c78010e088e004380208010e088a004381ff8010e149e004384368010e12a2004382218010e0746004384318010e1272004380388010e0d860043844c8010e0c6e004380c48010e155e004384028010e0992004384cc8010e0f660043834e8010e054600438028824c2006f0443001bc1914006f015f001bc1b0c15b5000b86018002e0002000b81468002e000a000b862b8002e0fda000b80018002e0892000b82238002e088a000b83008002e086e000b821d8002e001600378333800de062e0037821e800de12da003784c8800de087200378180800de05de00378234800de086600378217800de006e0043814f8010e13020043800f8010e03c6004381068010e128a004381348271a006f042f001bc28ac006f037d001bc0f4c006f0443001bc0e8c006f0863001bc24e4006f08ff001bc111c006f00370021c05f40087017f0021c0684008704830021c161c008709990021c2174008706370021c00bc00870ba70021c1a34008704b70021c205c0087004304d8400de06fa00378436800de094200378233800de07a600378221800de074600378431800de12720037847f800de088e0037835d800de0c6e003782c3800de0dba00378240800de011a0037804a800de13320037856d800de0d8608048005c300c001700010005c0a34001700050005c0f4c001704430005c0e8c001708630005c000c001709390005c23fc001704490005c111c001702b70005c1834001704350005c002c006f08e7001bc0494006f042f001bc10cc006f0469001bc10e4006f043d001bc131c006f0695001bc3174006f004f001bc04cc006f0381001bc01bc006f0177001bc05f4006f01a1001bc120c006f05c5001bc1784006f068b001bc0a3c006f03c7001bc061c006f08eb001bc117c006f0167001bc01dc006f0455001bc032c006f0683001bc00dc0137046d004dc20840137070d004dc21e40137009b005cc07ec01730607005cc28a401730b390304401be0702006f8092801be07a6006f8221801be0746006f849c801be11fe006f8222801be112a006f83d9801be0192006f80b3801be055e006f802a801be1372006f8235801be09ce006f80fd801be07fa006f82f0801be031a006f8240801be0b02006f8147801be04f20530802ac110c00ab03d3002ac225400ab0167002ac111400ab00c9002ac0e8c00ab0125002ac1ecc00ab0381002ac24e400ab08ff002ac111c00ab0153002ac23ac00ab068b002ac063400ab0481002ac02040b01004f86018013e0002004f84738013e085e004f82198013e08d2004f821c8013e087a004f80378013e051a004f84318013e0532004f80028013e18ae004f80018013e0892004f82238013e0886004f83068013e086a004f80278015602fa005580d080156167a00558312801560c1e0055803a8015600e2005583398015613720055843c801560c0e0055841d8015612e20b728027c10e4009f043d0027c1a54009f04c70027c0494009f04430027c0e8c009f08630027c1fb4009f094f0027c23fc009f04d30027c1124009f04470027c1114009f02b70027c21c4009f09a50027c1ecc009f06250027c067c009f019b0027c0abc009f09170027c04ac009f004f002ac0a5c00ab008d002ac018400ab0427002ac11ac00ab0287002ac0eec00ab01fb002ac0ff400ab07bb002ac0a7400ab0511002ac015401730607005cc283c01730111005cc09ac01730413005cc182c0173020f005cc0fcc168d005580fd801560872005585d28015616720055830580156021a06088027c04ac009f04430027c0e8c009f01250027c1ecc009f02af0027c0f4c009f08950027c059c009f04390027c10f4009f06950027c131c009f08630027c253c009f08ff0027c111c009f09b90027c11b4009f059d0027c054c009f04c90027c2dfc009f01f90027c182c009f07910027c2abc009f06070027c08ac009f083d0027c0eec009f07bb0027c0424009f06090027c085c009f01cd0027c268c009f083f02944002e1806000b80008002e051a000b80028002e07a6000b82218002e0746000b84318002e0006000b813f8002e1272000b847f8002e088e000b82228002e0c1a000b821a8002e0072000b82178002e0866000b82348002e0872000b821e8002e098e000b800c8002e00aa000b80278002e0336000b80d08002e001600b981c2802e6134e00b984f9802e6090200b980b3802e6078600b98147802e611d600b98352802e6056200b9804a802e6188600b98213802e608d600b98410802e60b3a00b9804b802e603f200b98305802e6023200b98115802e604fa083c8027c300c009f00190027c09fc009f00390027c10bc009f04330027c11a4009f04390027c0f4c009f08ff0027c1114009f04430027c1834009f04350027c299c009f04af0027c26e4009f046b0027c057c009f06070027c089c009f083b0027c2e7c05d1) (ReplayFast.packedGroup 3 0x43814a8010e011a004380498010e0ce20043856d8010e0d32004380fc8010e038e004380388010e0992004382b48010e051e0796801bc300c006f0447001bc0624006f0667001bc10f4006f0439001bc11a4006f0601001bc10dc006f043b001bc21b4006f0951001bc0f4c006f0443001bc0e8c006f0863001bc0a64006f0939001bc23fc006f0911001bc15d4006f0359001bc2dfc006f033f001bc19c4006f04e7001bc2dbc006f0167001bc01dc006f00e70065400361806000d830080036086e000d821d800360002000d800580036149e000d833380036087a000d821c8003608d2000d821980036085e000d85158003610da000d84a8800360006000d81458003614fe000d80028003607a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378234800de086600378217800de051600378006800de050a00378537800de088600378016800de0c020037821b800de087600378515800de10da003784a8800de00060037853f800de074600378431800de053200378002800de18ae003784a7800de11fe00378224800de088e00378024800de006e004380c98010e0336004384918010e155e) (ReplayFast.packedGroup 0 0xde180600378000800de001600378527800de0cce0037821e800de0872))))
def a19 : List (Nat × Nat) := [(5,0x1c407883901c00c004001e405e01e), (6,0x1c407883901c00c004001e405e018), (27,0x1c407883901c00c004001e40b602f), (42,0xe061c40bc02000fa0790308154052019), (55,0xeac7032fd1744388178078824410007d03c81840aa019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ed0014c00bc0053058d0014c015c005300cd0014c29840053068d032e400361806000d8002800360006000d835a800360002000d81b28003604fe000d8225800360c56000d826380036087a000d821c8003608d2000d821980036085e000d84bb800360272000d84b9800360636000d80058003611ce000d8142800361472000d830080036086e000d821d800361196000d84318003618ae000d84a78003611fe000d822480036088e000d8222800360886000d8250800360682000d856d8003616fe000d80fc8003600e2000d84968003606b6000d8006800a6054a002980c4800a60c9200298393800a610fa00298450800a60d4e0029802b800a605660029814a800a601260029822e800a610ee002985e8800a6150200298229800a606aa0029813a800a607be002980ec800a604d600298296800a6173604908006c0df4001b01390006c110c001b03a10006c24e4001b05ed0006c1964001b01150006c1634001b056d0006c0334001b03b500654002e1806000b80018002e0d6a000b80008002e0896000b83158002e098e000b821e8002e0872000b82348002e0866000b82178002e1472000b81b28002e000a000b813f8002e088e000b82218002e0c02000b821b8002e0876000b801c8002e14b2000b85278002e0272000b80068002e0016002980c7800a60322002982d9800a6070608c48006c300c001b04470006c000c001b027f0006c1ad4001b00010006c112c001b062b0006c131c001b043d0006c10e4001b04690006c10cc001b042f0006c00e4001b0a590006c0104001b03650006c293c001b0a390006c218c001b00050006c315c001b07ed0006c253c001b04490006c1114001b04430006c0a7c001b05df0006c13ac001b07550006c019c001b02bf0006c0acc001b0aa70006c0d84001b02230006c2534001b09890006c09a4001b02670006c080c001b09450006c250c001b021b0006c1e54001b05850006c2cc4001b01f10006c180c001b008901a04002e1806000b80028002e0006000b835a8002e0002000b81b28002e04fe000b82258002e0c56000b82638002e087a000b821c8002e14b2000b809c8002e08d2000b82198002e085e000b801c8002e149e000b86128002e1472000b84318002e0532000b82238002e0c02000b821b8002e0876000b8005800360682000d8338800361826000d8006800a615a20029804e82982001b09ed0006c111c001b00670006c0374001b01490006c2af4001b0b6f032c4002e1806000b83008002e086e000b821d8002e0006000b813f8002e0d6a000b80008002e0896000b83158002e098e000b821e8002e0872000b82348002e0866000b82178002e0072000b84f68002e000a000b81b28002e14b2000b809c8002e149e000b851c8002e10c6000b862b8002e129e000b847f8002e088e000b82218002e16fe000b80fc8002e06b6000b800580036073a000d81c1800360e4a000d82578003609aa000d8462800360bda000d845c800360296000d807e8162a00170c030005c111c0017027f0005c1ad40017044b0005c18ac001704c70005c10f4001704390005c11a4001704330005c10bc001700390005c2964001700410005c0d94001701390005c293c001702f10005c23c400170c250005c1114001704f30005c218c00170c570005c2b04001707c50005c2efc001700670005c05240017027d0005c00a40017029d0005c044400170abd0005c15b4001703610005c124c00170a750005c0d54001702830005c0a8c00170a530005c074c001703eb02844000618060001843180006000a000180018000612720001847f80006088e00018221800060c020001821b800060876000181d18000607a6000180008002e051a000b8005800360516000d85278003614fe000d83338003610da000d821e8003612a2000d821c8003608d2000d821980036085e000d8006800de050a00378016800de14de0037801b8010e0086004f831b8013e0702004f80278014602fa005180d0801460906005181478014613320051822f8014600a20077819f801de0d7a0077840b801de02ce0077803b8032a00a30a27055b4013e1806004f80068013e0002004f80058013e149e004f83008013e086e004f821d8013e006e004f80018013e000a004f81468013e0516004f853f8013e0886004f80168013e0cce004f821e8013e0872004f82348013e0866004f82178013e050a004f85378013e0086004f831b8013e0702004f843f8013e10da004f81e98013e0746004f849c8013e11fe004f82228013e0f66004f82bc8013e0796004f802780146031a00518240801460b02005181478014613320051804080146100a005181988014605620c428027c300c009f04430027c0e8c009f00050027c0f4c009f000d0027c1804009f04370027c10ec009f00370027c21fc009f05790027c1ecc009f03cb0027c0004009f000b0027c293c009f00030027c0a34009f028b0027c29fc009f002d0027c199c009f043d0027c10e4009f04690027c10cc009f042f0027c0a14009f0a6f0027c010c009f06370027c21b4009f09510027c315c009f094f0027c2654009f08ff0027c111c009f04450027c013c00a304e70028c018400a306870028c2a5400a303310028c0d6400a301510028c07ec00a30ba501a94013e1806004f83338013e087a004f821c8013e08d2004f82198013e0c02004f821b8013e0876004f84368013e12a2004f80028013e18ae004f84a78013e0006004f82238013e151a004f856d8013e16fe004f82648013e170a03588021c300c008706010021c10dc0087043b0021c199c0087043d0021c10e4008704690021c10cc0087042f0021c28ac0087086d0021c2544008704430021c0e8c008708630021c24e4008708ff0021c1124008704470021c0a84008706bb0021c05a4008709710021c05e40087017d0021c0684008700cb0021c0d640087068d0021c2e9c008700710021c2444008706450021c23ac00870adb0021c0364008709990021c30dc0acd) (ReplayFast.packedGroup 3 0x9450014c09a4138d000d8601800360006000d813f800360d6a000d8000800360896000d831580036098e000d821e800360872000d8234800360866000d82178003612ee000d81b2800360016000d847380036000a000d8223800360886000d830080036086e000d821d80036001a002980c7800a6031a002980cf800a610e60029832c81e02001b0c030006c002c001b00030006c09fc001b06b50006c0004001b044b0006c18ac001b04c70006c10f4001b04390006c11a4001b04330006c10bc001b09770006c0df4001b00050006c0d94001b01390006c110c001b03a10006c239c001b06010006c10dc001b043b0006c232c001b08630006c111c001b04a10006c00340053008d0014c22840053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc030006c000c001b06b50006c0004001b03650006c112c001b062b0006c131c001b043d0006c10e4001b04690006c10cc001b042f0006c002c001b08e70006c0a14001b0c570006c1fb4001b027f0006c1124001b04470006c1114001b04430006c0c6c001b09730006c00340053029f0014c260400530b9d0014c12e4005301e30014c08340053) (ReplayFast.packedGroup 0 0x1b))))
def a20 : List (Nat × Nat) := [(0,0xe203c41c80e006002000f202f), (5,0xe203c41c80e0060020005e018), (6,0xe203c41c80e0060020005e01e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4384c68010e126a004384788010e098e004384f68010e04ea0043819a8010e0682004382318010e060a004385f58010e073e0043809c8010e0e720043834d8010e019e004382f68010e0cba004385968195a00530c030014c002c00530a4f0014c0004005300050014c315c005307ed0014c253c005300030014c1124005304470014c1114005304430014c1834005300290021c10bc008704330021c11bc008704690021c07dc008709350021c10e400870c550021c18240087043d0021c09f4008708fd0021c05d40087019104d2400a600060029862b800a6129e002983f6800a6000a00298000800a60016002980148010e0df6004381e98010e149e004384018010e0516004382238010e0886004385258010e0faa0043809c8010e0082004382168010e116a0043801b8010e031e004380c88010e0342004385608010e0706004380218012608720049821e801261396004985738012600d6004982a78012606ee0a8e8021c300c00870a4b0021c0a2c0087018f0021c2b04008703830021c200c0087027f0021c1124008704450021c11a400870a650021c17fc008700ff0021c07dc0087027d062a400de180600378223800de167a00378533800de0c4a00378619800de087a0037821c811a200530c030014c09fc005304490014c1114005306010014c10dc0053043b0014c131c0053043d0014c10e4005304690014c2964005305ff0014c30cc00530a670014c07dc005301910014c31540053027d05c74002e1806000b80008002e000a000b862b8002e0006000b835a8002e1272000b847f8002e0886000b83068002e086a000b8005800a6074200298006800a608d20029821c800a6087a00298263800a60d2a00298315800a60896002981e9800a60052003781c0800de006e004384738010e085e004384868010e00de004382378010e052e004382418010e12060820801bc04cc006f06b5001bc10f4006f04c7001bc18ac006f044b001bc0494006f027f001bc0344006f0b6d001bc25dc006f07c1001bc10bc006f0609001bc301408dd0029835a800a608720029821e800a6098e00298315800a60896002983f6800a6129e002984ca800a6089200298223800a6088a00298221800a6086a00298218800a6005200378146800de11ce00378217800de121a00378237800de10d2003780fb800de126a00378607800de18aa00378304800de0f860037835c800de080a003781f6800de038a00378454800de0a6a00378299800de0c0e00378122800de041a00378104800de120a003782cc800de0a2a003781f1800de03fa08f48014c1ad4005304390014c10f4005304c70014c18ac0053044b0014c0494005303d30014c1a54005304430014c0e840053027f0014c23fc005304490014c10d4005304310014c0344005309770014c10bc0053090d0014c11bc005308690014c07dc005309350014c303c005303dd0014c2794005306090014c1c0400530a830014c1ae4005308070014c0fb4005301c50014c182c005306070014c196c0053022b0014c084c005307a30014c0a9c0053092b0014c12c4005301670273400360866000d82ff80036085e000d860781f7200170c030005c1ad40017027f0005c24e4001708ff0005c1114001704430005c1834001704350005c00e4001700190005c10bc0017090d0005c10cc0017046f0005c0a5c001704690005c21a4001701f70005c240c001709350005c303c001704390005c2794001708210005c0c6c001702e90005c10f40017039f0005c299c001703d30005c0684001704810005c21c40017059d0005c0e14001706250005c182c001702a50005c08ac001708ef0005c2fec001704090005c085415310001860180006000a00018001800060d6a00018221800060c020001821b800060876000180008002e06ca000b82258002e0c56000b851c8002e098e000b821e8002e0872000b82348002e0866000b82178002e0016000d847380036001a00298016800a60052003781ed800de023a003782f7800de16ae00378032800de031a0037842e800de09aa09dc8014c300c0053000d0014c000c005306b50014c0004005303650014c112c0053062b0014c131c0053043d0014c10e4005304690014c10cc0053042f0014c002c005308e70014c28e4005304430014c1804005304370014c10ec00530029001bc0634006f0191001bc208c006f08c5001bc0dfc0f0900298601800a60c020029821b800a6087600298006800a600060029835a800a6000200298225800a60c56002984f6800a6001600298221800a6005a002981d0800a606ca00298263800a6087a0029821c800a608d200298219800a6085e00298473800a6147200298431800a6000a0029862b800a6129e0029813f800a6088e00298222800a60052003781ad800de16fe00378113800de068200378044800de066a003780fd800de174a00378227800de024600378414800de060a003780e4800de006e004382f68010e0e4a004380248010e073a08d2801bc300c006f0443001bc111c006f0829001bc0c14006f0123001bc1804006f0437001bc10ec006f044b001bc18ac006f0a39001bc131c006f043d001bc10e4006f0469001bc10cc006f042f001bc00a4006f035b001bc00b4006f03a1001bc239c006f08cb001bc218c006f08ff001bc1124006f04a1001bc00bc006f065d001bc00dc008703990021c0e740087037f0021c1af4008706890021c1354008708c50021c1904008700db0021c1dc4008704290021c2304008700f302dc400de180600378224800de080a00378221800de0ece003783b4800de111e00378143800de021a0037813e800de1642003785d180d82005f04430017c05b4005f068d0017c03b40b8d00298221800a6005a00298473800a610c600298223800a6026a00298014800be0bda002f80c4800be0092002f8411800be0e4e002f830f800be01f205b68014c110c0053002d0014c0e84005308e70014c0454005307450014c051c0053014b0014c23a4171d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49847880126098e0049862a8012608c6004981828012604fa004980a180126070a07c48021c300c008700290021c0eac0087000b0021c293c008700010021c001400870c570021c000c0087027f0021c111c008704430021c0adc008706010021c10dc0087043b0021c011400870a590021c271400870a4d0021c10e4008708690021c07dc008709350021c10f4008706090021c09d400870ba10021c050c17d500298601800a6001600298527800a6100600298000800a6000a0029862b800a600060029835a800a6127200298223800a6088600298300800a6086e0029821d800a60942002980148010e0896004381a68010e05e2004383158010e11960043851c8010e10d2004380fb8010e1206) (ReplayFast.packedGroup 2 0xa6180600298005800a6149e00298401800a6000200298002800a618ae002983f6800a6129e00298001800a60d6a00298224800a6088e00298222800a60c020029821b800a60052004380998010e00860049822580126069a00498178801260c56004980fb80126126a))))
def a21 : List (Nat × Nat) := [(0,0x7101e20e4070030010002f), (5,0xe203c41c80e006002000c201e), (6,0x18d03880f1072024405c01e), (20,0xe203c41c80e006002000c2018), (23,0x1c403381780b005702480e005e016), (27,0x7102f80f106001f40f206102b015005c01d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x298481800a606620029813a800a6000a0029835a800a606ca002981e9800a61692002980148011e051a004785a28011e0a3e004781ac8011e0cfa004781418011e0f7a004780c88154a005304430014c0e8c0053086d0014c2544005304a10014c119c005304470014c2324005301750014c0644005307390014c1afc005306370014c13240f71000b86018002e0002000b80028002e18ae000b83f68002e0006000b835a8002e11fe000b82248002e088e000b82228002e0886000b8005800a6100600298527800a60052004780168011e008e0049809980126023a004982f78012600ca004980a38012602e2004980c6801260ada004983458012605520049815f8012601b6004984e38012613560049815d8012604fa0049840980126172e034c8023c300c008f00290023c002c008f0a4f0023c200c008f00010023c0014008f0c570023c1fb4008f094f0023c000c008f06b50023c1124008f04450023c1804008f04370023c10ec008f00470024c112c0093034d0024c18ac00930a390024c21a4009301f70024c240c009309350024c27b4009303dd0024c09d400930c550024c0cd4009303610024c09f400930bdf0024c019c009300650024c052c00930bc50024c1e4c009305930024c0c140093029d0024c0424009303550024c1014009301c50024c0fb40093035b0024c20fc009302130024c14140093065b0024c1e8c009302a70024c07940093056d0024c24ec009302a30024c250c0093024f02854011e0016004782218011e0052004780168011e0742004785278011e1006004780008011e000a0047862b8011e0fda004780018011e088e004781e98011e024a0047840e8011e00860047837d8011e00920047821e8011e0d22004784e58011e0c4a004784388011e02d2004783e68011e02e2004780ba8011e02fa004782cb8011e18ea004782e48011e06fe004782ec8011e0be2004783638011e06ea0047848a8011e01e2004780238013e0202004f82428149a00930c030024c002c00930a4f0024c0014009304470024c200c009304430024c00a40093002d0024c0f4c0093081d0024c0344009301250024c000400930c570024c1fb40093094f0024c000c0093027f0024c1124009304450024c1804009304370024c10e4009304690024c29940093067b0024c17fc00930c330024c21a4009301f70024c24d400930a830024c071400930c550024c113c0093027d0024c08ac009300490027c272c009f06250027c1b1c009f017504384012607ba00498527801260892004982238012608c6004980a180126100e004983638012608ae004980a580126165600498109801260f820049815381e8a00870c030021c293c008708030021c24e4008704430021c1804008704370021c10ec008704c70021c27b4008705ed0021c2f340087043d0021c05a4008701750021c05f4008704390021c165c008700cb0021c172400870b8f0021c11a4008702910021c0404008705ff0021c137c08c5) (ReplayFast.packedGroup 4 0x298481800a6131a0029849a800a6181e0029821c800a618aa00298198800a6067e002981af800a6062e00298234800a604fa002981c7800a6100600298219800a6085e00298014800b6005a004783ad8011e09ce004780238012615520049808f801260702004982408012609060049835f80126099207b28023c110c008f002d0023c0a14008f0a2b0023c200c008f02750023c0f4c008f08ff0023c1124008f00410023c0a34008f0a6f0023c1014008f01c50023c0fb4008f05330023c14d4008f02870023c0a9c008f05530023c0644095d00418223801060886004184978232200530c030014c002c005300010014c0d24005309030014c0cc40053098d0014c0cfc0053038f0014c199c0053043d0014c10e4005300030014c07dc005300050014c1ad4005303650014c0f4c005304430014c0e8c005306010014c10dc0053043b0014c1284005304670014c315c0053027f0014c24e4005308ff0014c2964005300290020c04fc008303850020c120400830483007b400a6180600298223800a6001600298001800a60002002981a4800a6181e0029818b800a604fe00298333800a6087a0029821c800a614b200298020800a618ae00298434800a605de002981f4800a6037600298222800a607fe00298300800a6086e0029821d800a608d200298219800a6085e00298515800a61006002984a7800a60fda00298224800a603ee0029862a800a604fa0029849a800a606be002984c6800a6067e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19000dc08b4003706b5000dc112400370445000dc110c0037060d000dc10d400370005000dc2d2c00370607000dc002c0037046d000dc02c40037001b0014c11ac00530b7d0014c2acc00530c950014c0ba4005302b50014c0bb4005301e70014c0704005301c30014c06dc13a1000b82038002e04be000b82808002e15f605028002c0a6c000b01fb0002c0ab408d5000186018000600060001835a8000612720001847f8000608920001822380006088a00018221800060c020001821b800060876000182508000618ae000184a7800060fda00018002800060002000b8005800a60cce00298233800a610da002981b2800a606920029821e800a612a2002981d1800a607a600298434800a603ee) (ReplayFast.packedGroup 1 0xdc09fc00370039000dc10bc00370433000dc11a400370439000dc10f400370695000dc131c0037))))
def a22 : List (Nat × Nat) := [(0,0x3880f10720380180080), (2,0x1ac4bf45d10e203c416209104001fc0f202f), (5,0x8003f41e20e406802ec1600ad), (13,0x38810007f03f41e20e4070830012208003f81e40a804001f00bc03c018), (32,0x1abcaa81c407002000fa07903601800bc02000f806401c004), (33,0xe041c407883801800be04882000f207403081680b005401c00b803e016)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1621 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1621 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1621 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1621 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1621 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1621 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1621 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1621 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1621 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1621 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1621 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1621 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1621 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1621 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1621 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1621 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1621 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1621 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1621 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1621 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1621 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1621 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1621 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1621 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1621 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1621 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1621 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1621 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1621 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1621 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1621 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1621 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1621 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1621 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1621 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1621 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1621 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1621 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1621 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1621 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1621 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1621 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1621 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1621 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1621 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1621 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1621 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1621 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1621 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1621 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1621 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1621 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1621 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1621 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1621 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1621 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1621 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1621 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1621 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1621 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1621 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1621 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1621 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1621 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1621 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1621 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1621 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1621 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1621 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1621 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1621 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1621 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1621 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1621 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1621 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1621 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1621 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1621 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1621 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1621 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1621 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1621 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1621 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1621 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1621 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1621 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1621 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1621 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1621 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1621 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1621 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1621 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1621 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1621 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1621 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1621 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1621 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1621 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1621 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1621 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1621 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1621 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1621 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1621 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1621 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1621 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1621 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1621 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1621 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1621 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1621 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1621 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1621 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1621 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1621 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1621 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1621 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1621 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1621 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1621 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1621 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1621 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1621 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1621 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1621 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1621 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1621 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1621 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1621 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1621 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1621 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1621 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1621 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1621 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1621 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1621 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1621 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1621 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1621 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1621 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1621 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1621 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1621 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1621 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1621 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1621 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1621 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1621 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1621 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1621 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1621 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1621 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1621 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1621 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1621 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1621 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 6, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1621 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9990) : outRef i%2≠0 → outRef i/2<1621 ∧ newAt (outRef i/2)=i := by
  by_cases he0_78 : i<4992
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
    · by_cases he39_58 : i<3712
      · by_cases he39_48 : i<3072
        · by_cases he39_43 : i<2752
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
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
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
        · by_cases he48_53 : i<3392
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · by_cases he56_57 : i<3648
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
      · by_cases he58_68 : i<4352
        · by_cases he58_63 : i<4032
          · by_cases he58_60 : i<3840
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
        · by_cases he68_73 : i<4672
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
  · by_cases he78_117 : i<7488
    · by_cases he78_97 : i<6208
      · by_cases he78_87 : i<5568
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
          · by_cases he82_84 : i<5376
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
      · by_cases he97_107 : i<6848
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
        · by_cases he107_112 : i<7168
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
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
    · by_cases he117_137 : i<8768
      · by_cases he117_127 : i<8128
        · by_cases he117_122 : i<7808
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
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
        · by_cases he127_132 : i<8448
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
      · by_cases he137_147 : i<9408
        · by_cases he137_142 : i<9088
          · by_cases he137_139 : i<8896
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9990 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9990 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9990 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9990 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9990 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9990 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9990 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9990 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9990 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9990 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9990 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9990 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9990 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9990 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9990 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9990 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9990 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9990 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9990 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9990 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9990 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9990 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9990 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9990 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9990 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 21, newAt (1600+i.val)<9990 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1621) : newAt i<9990 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
