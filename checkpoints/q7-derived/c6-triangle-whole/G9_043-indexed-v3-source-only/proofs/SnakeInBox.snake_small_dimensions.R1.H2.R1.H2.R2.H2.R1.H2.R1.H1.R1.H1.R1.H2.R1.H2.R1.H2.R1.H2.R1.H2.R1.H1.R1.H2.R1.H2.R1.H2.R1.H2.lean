import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x16542930a1c4d90a305300a48561133c52b0a24dfa3744dbd36f05311194148051c146118045f04244fc04144fb36ec4da11740bb02e80b91144070123406e12304661178dba0e902c20ca410003fc3210c800fc0b040640adc2b60184296086405701580f603d4205050c13e02c80ab else 0x1d047181bac29a0a746e40a7c6e61c4cdd7370ce341c5814d1bd06e903046bb38a0e0837f4dee37503990e785660e583a015a03a215a85f70e746360d2c5360d1853518d034914d0e070cb83310cb05b5140c33214145b30c104de0bf84dd17c430013702c90b105b20b285b00b1c5af) else (if page < 3 then 0x3974e39383c64e207063a18f07b618ec7b518f47b82058e5c38e0e0e1eac61c1ea880a389c60018086031e807ff3940e4b390ce373834e0237ccdd9371474d164458c163c58e1634756208c57c1d247fc204ce3014e45401c7453f1c6c81113804e71bc04e51bb87f90eac3af1cfc3b1 else 0x2c4cc002ff8c922bb4beb2b98c7b2ba8be82b24bc92800bac27fcbaa2ea49fe2ea0ba727309ca2fdcbf62e909922e88b9d253094a2ef44752718b03251498027d89fb27d49f327c89b426b89ad261c984260c927248c68b1a308441a348452118e633988e5e394ce4e38e8e103770dc8)) else (if page < 6 then (if page < 5 then 0xc3c2d00a9422805481150310cd93368d823684cbe3250d983264daa3070b752dccb743578d4935c0d712ce0b3334d8b3635a4d343580af42bc0d163550d142a7caa22a74aa43438d2e299ca6933fcd2427589d534949d23474954254cd0033e4cf83240cb92cc0c182ca8ca32cb8c15 else 0x12d44b412c84ad12b04a80dcc3720dc036d0db036a0d983650d903630d7c35c0d6824b0928249091c2450908241090023c08ec23908d822e31345a8000044f228c89a223088a21e0829207881720348001f247ad1e8476a1d2c700194463e1878604169054214284e8127c3b50d50337) else (if page < 7 then 0x1f4478f1e3878d1e247281c9c7261c8c7201c207071c187041c087011b646d81b5c6d31b446d01b3862c18ac62a18986221884620187c5eb17a85e8178c5dd176c5da17645551550553154054f153854b1528548151c51d146c518145c5151450512143c50d142c4c113004bf12ec4b9 else 0x2b80ab82628add273c9be26cc9b026b094424e092a24a092124086ff141c6fd20486c912706c71fe847311c84710cd83331bf03351ed06fb0cd02cf0b306c60b3879c1b142cd1e306b31e207871e1442a05103240ae80b4040c10103dc0e801a00660154e7c39dc88d21f887c1f507d3))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x28e876823605892df8bde1bc46a404b800f2d902eb033098b0ba079432cc98c2c08b8e035012f1754079181c8a428b4c7f31bc8c53010c0734acc0634a8d9d3014d992f44d063648bd03634d902c68d282c64d6b349cb1835a8ad02b38d562e44b3127f0b262c20b072bb8990263cae2 else 0x21bcda931386df1cbcce80500a710ee03ba0f002ed162068123389d914f021a1388ad2003820f18bc7390e68964317cb7c150c84912d84c90ba4c8c39e43740d6c8ca15709de086c5de39f8cb62c348c8231c70f23e0d3f2d64b5835448df23848eb235cc6321a820c08205e42388028) else (if page < 11 then 0x13b0485120c47f022085f21788601f8880f1f847f722388a01f903560d60428109c33e0cfc2f40bd489639fc7971e0c7af39e86e11c40e751c44e7617b863139d063039cc544170854517044c639c052339bce6b39b0da51f607d91e087301cc46e017bc5c3096c25c1e10e6900cc0d6 else 0x115000428f49e616a4957247ca2f027cbd727b89582564b7913d84f5302cbb92abc96c258cb662d9cb6b3238cb435149df2be467c2b58bdb3354d7d2b54ad4303c9a631d8b01309cb213284c9d359cbf5103c41c10542d3003077e1dec7731e0000a009401a0064015005001113cc4f0)) else (if page < 14 then (if page < 13 then 0x27028e04388da2a9caa823d86732a480c9032c367025460a18343ce08f40cf16f46230f4c64219107c3079847a04981d007f865808003130ce018f061008201ec09906202a6195465604a8118178051316f88f42848c0d2ac4a3928f89ab2be8b1d2c78b1c19e467b00b0b0027a8ce4 else 0x5dc1bb07b873807bc871069868a06583ad063816319481f106841f00eb08e821a48e90f083d206e41e91660648162879505f0169059c17d225488618581ba12883c905d06670a0c176079018c04341c801708c309384c222b08af09602be22acc0a068c32a00348b522fc8d6317853e) else (if page < 15 then 0xf045f6257c635258097819d020207804d6077c1e2134c4a6128463f07c86400750a8507544a708d01aa12a876912a484c066c7e30edc3bb05a81db0a844d7067415306bc1b20570197135019c06544d5077854105e47f4069c52e06e087b0f101b715ac45314b43bf36c02a405881bc else (if page < 16 then 0xe003820e2419a06f821c1d383840e28a830e0437d0f50217068058606a01d705842070df03830e183d5305c38712ac4b80f40764164058709109710df88412a6c17e29fc16c28a81a406a4a7929e0a842a60b5528acb620580b4d09989e70590193099425e25c0a0e28347430ed018a else 0x3a082160678199)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x24348ba18805460e2cceb18846110f5c001176c1c30f641f006cc3af10b41d1097c3ea06d026306703e816a01bc07a893933809e124681d208581fc0ad41c205e05b60f801a72fb82e3067461f083c6df0ffc1cb32803ed06d43d807183ee09702360fb044f095c26507cc18106e41c1 else 0xe94a7d302457c15f47c63cb8c6607a01c707c41e938506d6167cb220b883be27f88ab0f1c6db0f9cf2e109015f07bc3d6054c1a42a147c814703a82b307ef1fc8b350ad0254099c558099051806dc3a90ee03e10700635256c3b12ac015d094c3881088612145cb1a06f42550f88441) else (if page < 3 then 0x3cb8f2e3cb85c60ea86d408b0f2e0e9c1c43cb8f2e3cb8f2e3cb81af1f64f2e3cb8f2e10c425e0f74f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e0eccf2e3cb861d3cb82863cb8f2e3cb81dd3cb8f2e3cb8f2e3cb862d3cb8f2e3cb8f2e0740f2e3cb87f00ee4f2e1684a1d1064f2e2a4cf2e else 0x3cb8f2e3cb8f2e3cb80003cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e06ac1be3cb8f2e3cb82613cb8f2e3cb8f2e3cb8f2e3cb81993cb8f2e3cb8f2e3cb83e305acf2e3cb8f2e0834f2e1070f2e07c8f2e3cb83173cb8f2e10985453cb8f2e3cb830d2354f2e3cb8f2e3cb8f2e3cb8f2e)) else (if page < 6 then (if page < 5 then 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e1820f2e3cb81ec3cb8f2e3cb8f2e195cf2e2e84f2e3cb8f2e3cb88993cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e088c41805702dd3cb8f2e3cb86fd3cb8f2e3cb8f2e3cb8f2e07b8f2e3cb8f2e2cf4f2e3cb8f2e else 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e2f1cf2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb81ed3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb86323cb8f2e3cb8f2e3cb8f2e3cb8f2e) else (if page < 7 then 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3004f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb841a3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb81eb3cb8f2e3cb81d93cb8f2e3cb8f2e3cb81a53cb8f2e else 0x3cb8f2e242cf2e3cb8f2e3cb8f2e3cb81e63cb82623cb8f2e3cb8f2e3cb8f2e1448f2e300cf2e3cb8f2e3cb8f2e08701a63cb8f2e3cb8f2e3010f2e3cb8f2e3cb8f2e3cb82373cb87003cb8f2e3cb8f2e24e01b006c8f2e3cb81ad3cb8f2e3cb8d852ffcf2e3cb8f2e3cb8f2e3cb8f2e))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3cb81b13cb8f2e3cb8f2e3cb8f2e06d8f2e3cb8f2e3cb81bf3cb818c3cb8f2e3cb8f2e0638f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e2438f2e1b68f2e3cb8f2e3cb821b3cb8f2e3cb8f2e0688f2e3cb8f2e else 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e) else (if page < 11 then 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e else 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e0f70f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb81ac3cb8f2e3cb83e63cb8f2e3cb8f2e)) else (if page < 14 then (if page < 13 then 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb81ba3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e else 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e) else (if page < 15 then 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e else (if page < 16 then 0x3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e3cb8f2e else 0x3cb8f2e3cb8f2e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x810388104063c4082031008f101880a4023c4082031014f101880b4023c4082031016f101880bc023c4082031017f101880bc053c406202f016e202f01680465e12d97847e5e111968447881b406202dda03d0168097d016809401b880b404a00db4056025006fa02d0158097101680ac04bac05e02b005eb01780b4057780b405600bec05e02d015ca4223c40d2031014e901c80a404bc80a404a009c4052025004d202701280279014809c04bb80bc04e007ce02f014809ef014809c00fb80bc052027a503280b404b4a06501480963e111fe05f01f807ef80fc03e017b603b00f806ed807c03600bec03e01b005db00f8074037d807c03a01bf807403600bae03700f805f700f805c00f5c03e01900bee01f00c805fe01900b801f881440620119e02f00f803e7807c01e007bc03e00f003cf00f803c0177807c01e00bbc03e011007cd016807401b3405a011006c9014804401348064022009,0xad80aa90a7b0a4d0a1f09f109c3099509670939090b08de08c808b2089c08860858082a07fd07d007a307760749071b06ed06c00693067d064f062105f405c7059a056d0540051204e504b80489045a0444041603e803ba038c035f0331030402d802aa027d024f022201f601c8019a016c013f011100e400b70089005b002d0000) else (0x1fc0be05b027fd02e816c09be40b2057024f10288124023c40a204d008f10288134093c40a204f008f1028813c093c40a204f026d3c23f4f088d34283c40da051026dd026811401b6c09e04d025f1034814409364092047004d7027812408f4109dd0425f41096d042534108fff01f80bc03ffc07e03700fff01f80dc05ff80dc05e01ffe03f01d807ff80fc07602ffe04101f807ff810407e02ffe04101f80de080fc06e01ffe04101f80efe810407a01dfa04101e80b6080f405a01dfa03d01d80b7e810407a03b8203d01d8076080f407602d9d84bfd80ec05601bf603b019806fb01980ac037ec07e03b019fe03b01980afd80f407601bf603d01d80aff01e80ec067e408203900cf902080e40530407202900cf901c80dc053e408203901bc101c80dc03304072037014f701b80cc02fb80cc04e017ee03f01b80cfb80e406e017ee03901b80cf901b80cc02ff80e406e033,0xaa10a730a450a1709e909bb098d095f0931090308ed08d708c1089308650837080907db07ad07970781076b0755073f071106e306b50688065a062c05fe05d005a205740546051804ea04bc048e04600432040403ee03c0039203650337030a02dc02ae02810253022501f701c9019b016d013f011100e400b60088005a002d0000)) else (if page < 3 then (0x2fa171be8506fa12ffa07b03680f7e81ec0ea06dfe07b02d80eff81ec0d603bfe07b035816fe81ec0d603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2141bc84be040f207502cf903b81d4073e40ee07502cf903b81d40d37709cff03b815c06ffc0ee06701bff03c81dc06ffc0f207702bff03c81dc0cf710a7dc429b710a4dc428371097dc425b71094dc423f71088dc01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187103681a40a30207f03881bff81c40de02ffe071037813ff81c40de067fe07103781aeda13de206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067fe05f027807ff817c0ae01ffe05f02b813ff817c0b601f,0xb2e0b180b020aec0abe0a900a620a340a0609d809aa097c094e0920090a08f408de08af088108530825080f07e107b3078507570729071306fd06e706d106bb06a5068f0679066305ff059b053704d3046f040b03dd03ae03800352032402f602e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0xfb05d82cc137f60bb05982aef41760b3055c041f20c105cfc8304172099f906082e4153820b90548267e41820b905be082e416e099c105c82dc153ee0b7059825ee416e0b3053de82b414a08ded05882b414b620ad0528236f41620ad052f682b41560a5ad055829411b7a0ad0558296c415a0ab052dd82bc15608bbb05682ac117d60af05682aeec15e0ad055f482c41520a5b10548294113720b10548296c41520a7052db82bc14e087b7054829c10f6e0af054829eb41520a5012ed82ec13608bbb04f8274137ae0b704b821f4412208d044e8833412208dcd056827411b9a0ad04882373413a091046d6827412208dcd05682341175a091046822e7412208d045e482a4122089c904c824411352099048822724132089043d482441120878103c81c40830207d0388106040fa079038c081fc0e20418103f81e40e30207f03e81c6fe17dbf85e6fe171bf853efe14dbf8506fe12fbf847efe111,0xae00ab10a820a530a2309f409c5099609670938090908da08ab087c084d081e07ef07c0079107620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870358032902fa02cb029c026d023e020f01e001b101820153012400f500c600b0009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x9900ccb805e440231e00f8d006c5802e240130107c83841830107e83841830107e83e41c30107e83d41dbfa0fb07a82f7e41ea0d905cc041f20f5074fc83dc1ea0b98083e41ee0f5fd076833415b010708344143c20d90688287841ba0d1050c041c20dd06cc041c20df068c041c20df06ec041fa0e106efe83841ba09de106e833413bfa0e106e8337841ba0db04efe83841ba0dbe106e836c19b0107c83841b3f20e106c8267841b20c904cfc83841b20c9f907083641afc20d906b8327841a20c9048f0834419a091d10668324123c20d10678247841a20cf064f0834419e0cdef067832c11fde0d1067823fbc1a20cf063f7834419e0cbeb067832c117b60cf065822fac1b60cf065e7833419608bdb0678334197ce0cf063821f5c19e0c7043f3835c19e0c7e7067832418fae0cf064831e020c105e82e6020fd06082f7f41820bd04efe830417a0adc105e82b413bfa0c105e82ef0417a0bb04ee082f41760ad,0xb180b030aee0ad90ac40aaf0a9a0a850a550a2509f509c5099609670937090808d808a90879084a081b07eb07bb078b075b072c06fd06ce069f06700641061105e205b305840555052604f704c80499046a043b040c03dd03ae037f0350032102f202c3029402650236020701d801a9017a014a011a00eb00bc008d005e002f0000) else (0x6702a009c028cc0540130051900a802400a2e815003a0145b02a006c028ae05400b8051fc09e03f007bf013c07c00f7c02780f001ee004f018003d3c05500f67027809c01ecc04f013003d9009e024007ae813c03a00f5b027806c01eae04f00b803d5809e016007aa013c02800f7f02400fc010fc04801f0021f009003c0043801200600084801540219c09002700433012004c008640240090010ba04800e80216c09001b0042b812002e0085402400500109e0480078021b30596cc065a505269404901040fe81f7ec0f7f2079f703bf781bfb40dbd606be9034f3819f7c0bfb2059d702be881473c09f9604bbd01edd80eee40736e037b1018d680b6ac05752029a7013cf807e7403b3601b,0x86b083c080d07de07af07800751072206f306c4069506730644061505e605b705880559052a04fb04cc049d046e043f041d03ee03bf039003610332030302d402a5028f02790263024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0xf807001e00c1fc07e02afe01f00abf007802af001800abfc0ce03f013bf019c07c0277c03380f004ee0067018009d9c0550277f03300fc04cfc06601f0099f00cc03c0133801980600266601540999c0cc0270133f819007e0247e03200f8048f806401e0091c00c80300123200aa048ce0640138091980c80260123f817407e01d7e02e80f803af805d01e0075c00ba03000eae80aa03ace05d0138075980ba02600eb2017404801d7f02d80fc036fc05b01f006df00b603c00db8016c06001b5b015406d9c0b602700db3016c04c01b6402d8090036fe05701f805df80ae03e00bbe015c0780177002b80c002eae02a80bb3815c04e0176602b809802ec8057012005d740ae01d00bad815c0360177e02b00f802cf805601e0059c00ac03000b2b00aa02cce0560138059980ac02600b3201580480165d02b007402cb605600d80595c0ac01700b3f815007e0147e02a00f8028f805401e0051c00a803000a2a00aa028,0xb240af50ad30ab10a8f0a6d0a3e0a0f09e009b1098f09600931090208d308b108820853082407f507c607a407750746071706e806b9068a06680639060a05db05ac057d054e051f04fd04ce049f04700441041203e303b4039203630334030502d602a702780249021a01f801c9019a016b013c010d00de00af0080005100220000) else (0x2e4142099b904c825e6412e0899d04ce582ac1179608f045d582341173608d045c782341174e097043d3823c10f8e089043d3822410f1e089043d28217d81ac097b40d602bda06b025fb03681afb819c08fa40ce027d2067023f7034819fa819404bb40ca025d2065012fb02d806ed812c037ec0b604bbe05b00dfb02f816ef816c097740b601bee05700bd7023805fb815c08f7c0ae017ee05f02bdf02b811ec815c02fd40ab5408b740ab6c0ab5c0ab2808fd00e8037d00e806f900c805f2017004cb00d802eb00d802eb007802f600d005c700b801e700b801ee00f003f02377eb034eff03f00fc07cfe07c01f80f1f80f803e01e3f81c007e0307e03800f8060,0x80e07ec07ca07a807930771074f072d070b06e906c706a506830661063f062a060905e805c705a60585056405430522050104e004bf049e047d045c043b041a03f903d803b70396037503540333031202f102dd02c902b502a1028d027a025a023a021a01fb01da01ba019a017b015a013a011b010300eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xe1068033c1940c6047700338198071028f082d01420910425c01e008003f81c40d605002680c3bc1c80cf057828b4a0ad054fc02a00e2069024e94182041a601ec0d805b028013c09a00ce406a033019004400a0034001c20dc06b83401413803c00e406c03401400623405a01d007003600ad604f025c1136a0afe01c00c57f02ac001fa0f407603701797c0b805b82c814c09e04c02272c13c09c04df503981c80a2d4066032015409c04b00553019806c02a8140019a501ad380dc05e028013c094007bc02000f206802a80e2881140860425f02c015e0aa053023b660bb05be9416b5e0a2048823c109d60cb055fd83ac157f60eb065f783ac157de0eb065fd83bc1d7da0eb055f783b41d7de0e7053f7839c18fee0ef073f4839c14fde0e9073f5839fec1b609bfb06d832f7c1b609bfb06f836f7c1b60cbdd06d826fec1ba0dbf706b825f641ae097db06bd2828f7417a09dbd04e8236f414209ddd04e826ef413a09bd905c826764132089b904c822764142099,0xbb80b6f0b330af70a860a4a0a2709eb09c80964090f08c5086e082407f507c307ab076106fe06cf06a0064b060105eb0594054a051b04d204af0499045d043b041903f703d503b30391036f034d032b030902e702c502a3028e026c024a0228020601e401c201a0017e015c01470132011000ee00cc00aa00880066004400220000) else (0x6c834a074d906941e9740b605a02cebf83200915fc19c04ee40640317f81980ac03f004401be00c005882b81216982800c004000f80760300148083c018008003c81c40dc05001f00c0052020b4c140060020007c03701800b40416a0afe0c005600f40317007803901920c60440210100071037014409a048018600102d014209f0488213401520a5050024411c08cb803c010007103701a00a002daa802f00f803ee00f004001c40dc06c02800a74a09c04c5a02b0088014006aa804f008803ebf82e8075c0090038814409ffc0ba01f80bc03ff20e105c02801320960444041ea0e40708304169a507203041620af0515c01e00ae04001fc0e206e028013406002efe0700300102071ec06802b415009104601c40a204f01462205400a2d300700310007c83d81d00d805c6ee358cf020403d7f04f01fc0fa071037014009a030014807b3c15e0a20478212bf82b805da00c10578288140091046554027807c01f6c05a02b00dba01c0e000fd07d03d01d80bc8003841b60d0050026f3c14409f0478212bc14409f0478212bf8330099fa0e106e8364168084e106f833f841be09fdf067827f681ad6809c04c0213041680a104f8213841820b40508213041680a10488213f01f00f507202d3e01ea0e405a01d2aa00bc02200faa801f008803f4a0b6035019806dc20b4050827c109550014006,0xfab0f880f650f360f110eec0eca0e810e450dd20d480cd50c890bd70bc20b860b300acc0a9a0a360a1309d809a609810945090908b30869081f0794075806db06b606910647062f060d05820546052104cb0499046a0452040803be03820346032102d802b602940272025d022e01f201b6017a013e010200d0009e006100250000)) else (if page < 11 then (0x9783a80f406e03601ac09402abf83980ec06e034019c08c026b883980ec06e034019c08c0269783980ec06e034019c08c0268882600b0038010006402c008ed474103976839f81cba181cba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb483f81f807e03e76b07f01fb8b1bb41c8064ba45a7051027804401eba00a204f008803d748b520a20115d02d382880456a0afe09c00e5a604e0072d415fc130018b4c09800c76b07e01f39f1c5f771b141ac056d620da02d0153771b141b405add86c5d3867306401232f8330099a70cbfa70ce60cc02669a339e5e31082d806d88c17403acbc623cbc62105d00eb391886fc82d015c0340175fb05a00d31102d015c0340176222fc82d00697e8ba20a80145fa2e9dfa2e882b00597e0ba36a0ad7698affa407870237683800c1bbc1c0060d620d602b0153581a6c19c04ed3a0ce02765f06401231182d806d880168034ad45550480042bf0240021b10d36054afc555aa8086042001aaa022810800a,0xbd80b740b100aac0a4809e409bf099a09820936090408b808860847082207f007a407650733070106cf06aa06780653062e061605e405b2058005680536051104f904c704af047d04580440040e03f603b703920353032102ef02d702a5028d0275025d0247021501f001be018c01670142011d00f800c600a1007c006400320000) else (0x92019006802c0140096100480140060012006ee06f034019e0c60477602f01600ad05502326407201d00d8068033b0050024411c08c04463029812c08e044021fb817c0af055029811d900a8048022410c008f007483981c80c80547603701a00cd0650233401400910470230111a00b00488238118088e405a02b01500a50517502e81580ab04500aba815c0ac0558228055e00ed07503901980acee05f02c015e0aa0537b02f81700b7053025ba01700b00548298111b00b8050026412c088e106f03701b00d00504001c20dc06c03401410007083781b80d80504001f20f607a03a01710007e83e81d80dc05e4001c20de06e03601a1b80bc050027413408cfa05f02ec1640aa04d40017c0bc0580280081f00c005c82d0150098f807803a41cc0e40544041fc0fc07c03c01810107f03f01f00f00707c02e416c0b40540263001720b605a02a0131f80f007683a81c80acea05d02b815608afe07b83981ac0b6da05d027813809bfe07803bc19c0aefc06e836819809cfe07e03ec1d40bafe07d83a81b40bafe07e03ec1d40dacb05d02b0157c80d406603201680ac0540115440e406a03301900453303901a80cc0640117202d01580a803400e0063901680ac054011002800d7503901680ac054af81c80b405602a4cc0e405a02b0152f607202d01580a95006802200e0060014006ba80880140069980880140069580880140068d80880140068b8088014006848088014006bf83a80f406e03601ac09402ab883a80f406e03601ac09402a,0x1178112e10e4109b105210080fbf0f760f2d0ee40e9b0e520e090dc00d770d2e0ce50c9c0c530c0a0bc10b780b2f0ae50a9b0a510a0709bd0974092b08e10898084f080507bb0772072906e006a40668062c05f005b40578053c050004d1046f042503db0386033102f402b7027a023d01e801b801880158012800f800c800640000))) else (if page < 14 then (if page < 13 then (0x290079034015c0a004f0248022e00f004001c40dc04d01680469c06e02f014009e046005f202d01620af0528244109c20c905c02a414009904b6c03241820a9050026412df20e106f03401820b404240017c0bc0548294140040d283f41c20c105f02b41235808e036011006002e00af605602a00e803801b0055780c005f02d015809c01e9401a007003001480980117804001e40ec06802c00e2f008003c81d80e806801c50018008001f00e0060020a801800a204e02601200212a03500e805802b011002ae807c03c01d40e406401a5e81f407c03d81a80b403aa0030010003e01e00c00417c04001f40f406c02e00f2f808003e81e80e806c01e5f810007f03d01d80dc05e9701b807c03001780a801d2e03700f806002f015009a5806c01e00c005a02a0064b80dc03e01800bc04c00ea701b80bc050027811801d7e04001fc0f407603700fa9c06e02f014009e04a0074e80f403e01e00ec05401a9e01f007a03a01a00b00391e02f00f804001f00d003a3c03e010007c0340160074400a0030010004401c0088800c004001100700300114803401600a004902200223c05e01f008003e0160074780bc03e010007c034016bf02000fe076037017807d7e04001fc0f406e02f00fa9806c02e01340940440064400a0030010004401c00cbb03d80f0077033015806d6c03e01b40d406402600b2e80f403c01d40e406401a72033c1960c70538213b81c20cf063024411de00ef07683901980acf606f03601ae0c604b6f034019e0ca063023bb81bc0d0067832811d940aa04d023811808bfa05f02f01760aa04d7e02f41740b40560273f01800bd05a02b0139800bd05d02d015809cbe05e02e01600a002040017c0b805802800811602b00d80300170037d03781b80db065026bb01a00cd0650310119d80dc06803341940c4,0x14e61482141e13c71371131b12c5126f121811c1116c111710c0106910120fbb0f640f0d0eb60e5f0e080db10d5a0d030cac0c550bfe0ba70b500af90aa20a4b09f4099d094608ef0898084107ea0793073c06e5068e063705e00589053204db04920449040003b7036e032502dc0293024a020101b8016f012500db009200490000) else (0x5540b881b80a003e01800bc0400110075041e009004001c40dc06c03480f806002f016808001da509702d80dc06901f00c005e02d0076942000de05002400e2051027f030a083c010007103700f806002f016803ba083d40f807803aeb10bf047810007f037015007c02000f803bf81ea08103a81c4083a50a003d418008003f81d40dc03e01d00d806002c014008003e00e9281fc0e405f02a007e000fe076037017807c02000f806801d69822004101e80e406002d012808002200ed6217e04001fc0ec06e02a013c07dd00e2e55409701b807c03001780b401d69825e0c0040017807c030010007c01dc0caa81a509702100e206e01f00c005e02d0076ee362817c09e01f8003e41c20de06802d0140084d281ce000fd07083781a00b40500213c018008003e81c40dc05001f00c005a020b4c14006002000f203e01d80c0041e00c004001c40dc05001f00c005e02d010003bc0100071037014007c03d01800bc05a00eae05601c4082031ba05601f408203db803c010007903881b00ce04f0185a602ae942200ac0388124060020008803a2007102480c0052020008803b4a11006402a00e2030014008002200eb4c1100388124060020008803ba083f00f9d041f0078ba21a505b02a0082039f006002000e206e03400f806002f016808001da503901a80cc06401600a2d3050018008003e80f806e0300105a62aa04400a0030016808002200e8003f41f20d805e82d01580a9051028010807c03c0102aa02b815006e034012407c03801780a404c011aa811f04801b80a003e01800bc0400110075702000fe07a037017808202f01680a801d3c071037017808202f015008003e01a0074e825c0ae03d01b807c03c01d80c005e00ba703380e406e02f015009e04d024808801d9c09003701780a004f018008002e011003f083401920b005682881320910478213901a00b405782941400910470210021dc0e806082dc1600af054823c108028be05b82bc15a0a5048823811a084e406802d01600a5050024411c084d005a02c015a0a2050024411c010aa814e03701780ae04f00f806c02ff20e106c83441780b404d0230109f80fa06f036c1940bd05d02d01597f037016c0a004f01f008003e00ebf03f8174080037016c07c01f00dff03b81a80c805a02a0088014006d2837817c0a2050027c11c084ee06f034019e0c90510238109a00b405782b41440a00488213661a507e83e81d80dc05e02d3a11c0c1680a504201a80cc02d,0x1c3b1bbb1b091a8b1a27199a195b18ce188517ac176216e5165815e5156514e5144b140c13a81392132e12a41231119a111010d410981027100f0f9e0f3a0ebc0e560e310e0c0dc00d290cd20c5f0bec0b3a0aa00a13098908ff087407e9075f06e2066505e8057805080498042503b5034502d4026301f40190012d00ca00660000)) else (if page < 15 then (0xe80717362830010007f037017807c03b01800b4041d00e2e6c50bf02000fe06e02f00f806ffc0f007202ec1700b705802bc15208e04474038b9b142fc08003f81b80bc03e01dff03c01c80be05c02dc1600af0548238111d00e406c032418c0888002f81700ad0528280081a50a703901c00ce04f01b80da06603201800a000ed9869425c0e403700f806002f014803ae00fc07c03c01c808003881b80a0030014e9425c0e405d01b807c03001780a401da5088038013c09003881800a00290075c01ea0f0072032010007503881b80a0030014dd10d280b0051a502a80b00517c04001f40d805501e6cc2f812e07802000fa07103701540a002f016803af808003e81b00be05b01e5540d285380dc06402f01500a004f01600a001da508003841bc0c90500246aa05c029c0f004001f40e206e02f01500a004f01600a001d88834a02c01469412002c0140042aa04b80dc03701800bc05a01f0075c01f00f004001f40e206e02800c0051a741c00ce0388146e00f807802b010007d03881b80a003001478030015c08f038e941800ae04001fc0dc03001700a404001f00774238183900fe07103781934a14006002b810003e01800b8052020b4c14006002000fa03e01800a4041c0cb4c554078039010007d03881b80a0030014808002200ed284b81c80ce037013807c03001780a401d0007f03f41f20e106f01f80e2051008f410b804041e00e104001fc0f607103701ac060029fe078033818008003881b807c02f014808003e00ed621a5072024010007f03700f806002f014808003e0100075a6060024010006e01f00c005e029012808001d8008003700f806e03001780a404000ed2833c1800a804001fc0e206e02880f806002c014008003e0110076941800a804001fc0dc03e01d00d806002c014008003e00ee0617007a83c01c808003a81c40dc05001800a6bf86942800c004001b80bc03e01800bc05202000f803aaa01b80bc05002780f8056027010007c01dc0c2e00f007202000fa0710370140060029e847032aa04b81c806e03200f806002f014803b8186940fe07103780b6d303c018008003881b00d005001f00c004001100774038b81a80cdac428208003f81b80a803e010007c01dc0c2e00f004001fc0fa07b03b81c40dc030016f400d2839018009e04001b809e03e01800bc05a02000774108083840f8078d2850018008003c81a407c03001680834a0fe0670278100071037013807c03001780b404000efe04f010407e02fd982b007a03901600ac04e025e0617007802000f2071037014006002dd986942800c004001e407c03601800b4041b20d283f41f3c00ce03881440235502e206e02800c005e02d012808002200ef0072037819e0c005f02b012008103881b807c03001780b404000e,0x1fa41efd1e7d1df31d731ce91ca01c491ba41b261a9b1a1d199f190718d518a5185b17b6175f16c5166e15ad157b153e14cb144d140e1383134712af125611d8116510a410190f9b0ef40e500d8f0cf50c780b9f0ae00a4609920905087807de079206eb06b90639059f04eb04ac042e037c034002dc025c01d101a1016500d80000) else (if page < 16 then (0x1fc0f0072038419c0c005d02c015209104701b80bc050018008003ffc0f0077839019c0c005f02400c005e018008003ffc0f007203381800be05d82bc12006e02f008003fa506002a012008003f81b80a003e01800a004001f00770307803901800ba05402400fe07d03701780a003e018008001d5a819c09000f803f3812007102a8147f81e00e40670300152090037017806002000fff03c01de0e406f830017c060010007f4a0ef072037c17c0bd05d82bc1500a0048ff03c01de0e406603201800be05e82ec15e0a902f014006002000fff03c019c0cc064030015206e02f014007c03c018008003f7f07803301900c005481fc0dc05001f00c0041a506702b005801f007ff03c019c0cc064030015206e02f014007c030010007c01d7007803301900a904001fc0dc05001e80c35885c410007f037015007c02000f803b5803c019c0cc06402000dc05e02800c005000e8f830010005001f00c0052025010004401d9c01f008803ff81e00e4067030012006e02f014007c03c018008003f0107f03c01c80e106703001740a804801b80bc030010007f4a0fe067033019007e037017807c02000ff6b08003e81c20ce06002f01740ad04801fc0e206e02f014407c0300104001fa0fa07083341780adf0072038419c0c005e82e816209003f81b80bc03e010007f8185c01e008003d81dc0dc05001800a33815009003881440518008003f81f40dc05e01f00ec060020ce06602400e2051e06170078032015808003c81b80a0030f004001fc0f206e03381780a003e01867032012007102880434a0fd070837c1ba0b80446ee078033812005e01f00c004001ff00386942000e406082f8178091c441a50880140060020008803b4a0de05f027c12369822005001800a404001100777039017c0b005782a414a08eddc6c52d3047809e03e010007c01dbb8d8a5a608f017807c02000f803bf81e00e4070030417c0b0057828013e099048ff03c01c80e006082f81600af050027c130091d283901c20cf0580280123a50720304162091d2833c1820be04ff7039017c0b005782b414a08ed283d41c80e106f03401820a0aa811f03700f805e029012808002200ed283841820af04feee362955023c05e01f008003e01d008fe83ac1760b00568232d305002200c004000f806002d012808002200eddc6c52aa04780bc03e010007c03a00eddc6c52aa030010007f01f00b404001f00e8047771b14b4c0c004001fc07c030016809404001f00c8046000fe07c83901b00c905c02d8152088d283901760b705782a413e09a048823b4a0be05b82a413e099048823b771b140fe05f027eee36281fc0be01fddc6c52aa04780bc03e010007c03200e,0x1ea91dd11d2d1c891bd71b091aca1a8e19f7197a18ef1817175916c1167715b9152e14ae14141389135a12a911ea115f107710200f620ee20e990e1c0de00d600ce30c9a0c430bd00bbb0b640afe0ac10a5b09f809850912087b07e4078d0750071306b0064c05cc058f050f04c6042c03ac0312025e01e0016200fe00bf00800000) else (0x34a0fe07803bc1c80de0670300174091030017806002000fe9419c0a8014007c01f4007f03c01800ba03f81b80bc05001800a404001f0077803381980c805402000fe06e02f014007c030014008003e00e,0x28601c7017d00cb0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1028 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3714 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000004001801040004001040000000002000000000001400000000001000180000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3715 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3715 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3715 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3715 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3715 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3715 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3715 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3715 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3715 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3715 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3715 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3715 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3715 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3715 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3715 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3715 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 4, refAt (1024+i.val)<3715 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1028) : refAt i<3715 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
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
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3715, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1028) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3715, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1028
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f81d28027e0cae009f83308027e013e01b38282806ce0a3e01b38269806ce0ab601b3805781492013f051d004fc0a24013f00bf004fc1504013f038b004fc12ec013f038d004fc0ae4013f02bb004fc0704013f07b9004fc065c013f00c5004fc111c013f0453004fc14bc013f0413004fc0e94013f009f00d9c18cc0367063d00d9c1bcc0367039f00d9c0e840367018500d9c12fc036701af00d9c156c0367053900d9c02bc0a49009f828e8027e0512009f805f8027e0a82009f81c58027e0976009f81c68027e0572009f815d8027e0382009f83dc8027e032e009f80628027e050a009f80338027e0306009f83168027e035e009f829c8027e015e009f80508027e013e01b3835480c2a035f07b900d7c1474035f02bb00d7c0f8c035f045300d7c111c035f052d00d7c1b840ea900bf8223802fe08a600bf8286802fe0a6e00bf829a802fe015e0754803fc139400ff02ad003fc1ee400ff051d003fc0aec00ff0413003fc0f8c00ff02b9003fc0e9400ff06db003fc111c00ff05af003fc06ac00ff00bf003fc0a3c00ff007f00d7c01e4035f007500d7c01f4035f076300d7c1d94035f075300d7c1d54035f055b00d7c1114035f053700d7c147c035f054100d7c1414035f038b00d7c144c035f04af00d7c12ec035f038d00d7c1464035f04ab00d7c11ec035f057500d7c1a64035f056500d7c08d4035f023700d7c0314035f054300d7c1444035f06a500d7c03b4035f018b0379406ae088e01ab8229806ae0a1a01ab8299806ae0a7a01ab836d806ae020e01ab82b2806ae06fa01ab81ba806ae0aea01ab8283806ae095601ab81c681b7a020f010700d5c04040357010500d5c0db40357051500d5c145c0357041502a5402fe0b5e00bf83f7802fe09ca00bf8156802fe0f7200bf828e802fe057600bf8209802fe07c600bf815c802fe074a00bf836d802fe08a600bf8223802fe0ffa00bf833c802fe088a00bf8403802fe035600bf8062802fe017e01af82b2806be06fa01af81c1806be06ea01af81a0806be0aea01af823d806be089201af8255806be0d3201af827e806be09fe01af81c6806be053a01af811a806be046e01af8378806be097601af81b5806be06be01af81c5806be0a8201af829b806be0a5601af8291806be0ab601af828f806be0a0a01af8257806be0fba01af8352806be0296076680d5c1fbc035707fd00d5c201c0357051d00d5c0aec0357041300d5c0f8c035705af00d5c11140357044700d5c19e4035704e500d5c0ab4035707b900d5c114c0357050d00d5c14cc0357053d00d5c0ae4035703a500d5c16240357019700d5c11bc035705e500d5c07440357044b00d5c10cc0357045900d5c0aa40357043900d5c10d4035701ab00d7c0dbc035f037700d7c1464035f030300d7c141c035f04bb00d7c0e2c035f054100d7c14dc035f052b00d7c148c035f055b00d7c147c035f050500d7c12bc035f07ad00d7c034c035f065700d7c1644035f029700d7c11f4035f01b302fc406ae0a3a01ab8223806ae057601ab8209806ae0bca01ab80e8806ae0f7201ab8272806ae032e01ab81f1806ae088a01ab833c806ae08f601ab834c806ae053a01ab811a806ae046e01ab830e806ae100a01ab8276806ae035601af80a2806be026201af8089806be06aa01af827c806be0a0a04ae80d5c0aec035703e300d5c111c0357047b00d5c104c0357044500d5c112c035704e500d5c195c0357066100d5c0a5c0357029300d5c023c035705f900d5c06bc035701ab00dcc06e407db069b01f6c136407db044d01f6c0cf407db03ed0266418760f72061d827281876032e061d828e818760572061d81d2818760db6061d815d818761002061d8019818760b22061d806981876028a061d80c3818760c66061d831e818760262061d8316818760c5e061d81de818760796061d8086818760226061d81ab8168a0b2307b902c8c14740b2302b902c8c195c0b23066102c8c0a5c0b23004702c8c184c0b23013102c8c0a040b23013d031e416260576058981f181626088e058981c18162608f60589834c81626046a0589811b81f4a08df051d0237c0ae408df02bb0237c070408df07ef0237c1ff408df08070237c16bc08df04e50237c0ab408df07b90237c111c08df04530237c143408df05330237c14f408df04130237c0e9408df01970237c179c08df046f02c4c0dbc0b13037702c4c14640b13031902c4c141c0b1304bb02c4c0e2c0b13054102c4c14dc0b13052b02c4c148c0b13055b02c4c147c0b13050502c4c12bc0b1307ad02c4c034c0b13013d02c4c195c0b13005f0099411be0f72046f8272811be032e046f828e811be0572046f815d811be0382046f814a811be0826046f81f1811be0b5e046f8222811be088e046f833c811be055a046f8229811be0a1a046f8299811be0a7a046f81d2811be08f6046f834c811be046a046f811b811be0c3a046f83f3811be0fd6046f83f1811be0fd2046f83f0811be0c5a046f83f2811be016e046f802e811be00be046f805c811be0292046f809e811be028a046f8159811be0cc2046f8233811be0a26046f828a811be06e6046f82a0811be0976046f829b811be071a046f8295811be0956046f8291811be0ab6046f825f811be0aae046f804d811be049e046f838a8173208cf04550233c0ae408cf03a50233c114c08cf04af0233c004408cf000d0233c141408cf05890233c164408cf04a10233c0e7c08cf046f0233c119c0c6105e7828e8179e057205e7815d8179e038205e782098179e07c605e782228179e088e05e7833c8179e04f605e782728179e0f7205e782298179e0a1a05e782998179e0a7a05e781d28179e053a05e7834f8179e08f605e781b78179e06ee05e7828c8179e08fa05e7818c8179e0e9a05e780788179e0a0e05e782a08179e06b205e7829b8179e034e05e782958179e0bce0791829181e460362079182ad81e460aae0791828f81e46016e0791828281e460cae0791825781e4601a607908403c201c0a39) (ReplayFast.packedGroup 3 0x19700d9c03140367051d00d9c0b0c0367072f03fc40026015600098282800260a1600098004812ca015704dd0055c121c0589009f828e8027e0572009f815d8027e0382009f83dc8027e09ca009f80cb8027e050a009f804f802ae075e00ab818b802ae065200ab81a4802ae09fe00ab8026802ae057a00ab8354802ae015206aa804fc1ee4013f04e5004fc065c013f00c5004fc1474013f0447004fc114c013f050d004fc027c015700d30055c0364015701870055c1c6c0157063d0055c18b40157038b0055c1504015705370055c14d40157052d0055c02ac0c9d009f828e8027e0572009f815d8027e0382009f83dc8027e09ca009f80cb8027e018a009f82238027e08a6009f82978027e0826))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b981d2806e6088e01b98229806e60a5e01b98293806e60aba01b98290806e6001201b983dc806e609ca01b980cb806e6018a01b9804f806e60bca01b98146806e6036601b983a3806e60e6601b983b5806e60ab601b98033806e6030a01b98291806e60c7a01b98316806e60a5601b9829c806e601b201b980508195a036707b900d9c13940367) (ReplayFast.packedGroup 0 0x1b9828e806e6057601b98209806e60572))))
def a0 : List (Nat × Nat) := [(4,0x56a057024003e00f), (63,0x1fc0f0077839019c0c005f018004001f), (79,0x7803001740ae05481fc0dc05e018008003e00e), (85,0x554057024003e00f), (95,0xcbc1a505d010407a028), (131,0x69b06701fc0be01f), (213,0x1a507f03380be01f), (215,0x1c0cc4455409703c015c06e01f00c005000e), (217,0xf0067830015009003f81b806002c014008003e00e), (220,0xf0072033c1800ba05702400fe06e02f00c004001f), (563,0x1a50a6047819807b03601780a004f01f00e807202000f807001e00c), (708,0x34a0fe072033816009104701f80dc06002f00f804001f), (712,0x14007d03c01800be05d82a810006e02f014007c030014808003e00e), (755,0x3c01c80ce06002bc15209104001800bc05101f00c004001f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a1836c80e860e2a03a180a680e86029e03a1834080e8602e204d681cfc0abc073f051d01cfc0ae4073f02bb01cfc0704073f07b901cfc0f8c073f045301cfc111c073f032901cfc14b4073f032b01cfc0c2c073f053701cfc11ec073f023101cfc1504073f07a501cfc0e2c073f01c901cfc072c073f04bb01cfc0e34073f04ab01cfc1c64073f06bf01cfc1b64073f025101cfc1c54073f05d501cfc0544073f014f01cfc0c7c073f051701cfc105c0bb501798272805e6057601798209805e60572017981d2805e6088e01798229805e60a5e01798293805e60aba0179836d805e60cae01798330805e602f2039f826e80e7e001e039f800580e7e0a0a039f82c680e7e0b1e039f828f80e7e09d2039f82ad80e7e0136039f804880e7e0a4a039f82fb80e7e006a039f805c80e7e057a039f832d813fa02f3030b00bcc02dc02f300b901d14048605720121815d8048603820121827280486018a012182238048608a601218297804860826012181d2804860242017980c3805e60c5a01798317805e602f2039f826e80e7e001e039f800580e7e0a0a039f823080e7e0a3e039f826980e7e0ab6039f80ba80e7e02e6039f829280e7e006a068a80bcc111c02f3045300bcc143402f3053300bcc14f402f306db00bcc15c402f302bb00bcc0f8c02f302b900bcc0ca402f3052d00bcc0cac02f3032100bcc0c2c02f3050700bcc14dc02f3047b00bcc08c402f307c700bcc05cc02f3003500bcc151c02f3054100bcc0cbc02f3056300bcc0e2c02f306d900bcc1dfc02f304bb00bcc1c5402f3038d00bcc05340d010121815c804860576012180e080486051201218272804860826012181d280486088e01218229804860a5e01218293804860aba012181f1804860cae01218330804860d9a0121805f804860a82012181c5804860976012181c6804860a32012182558048608f601218118804860d7e0121836c804860e2a0121804d8048609d2012182828048609ba0121819080486015e030a8043c06e4010f07b90043c1394010f01970043c0314010f051d0043c0aec010f04130043c114c010f04470043c0ae4010f061d0043c195c010f06610043c021c024305e50090c0a34024301570090c0e7c024302950090c11a4024300330090c011c0243003f0090c1924024300670090c050c024301850090c18f4024301310090c04dc0243062d0090c0e84024300e70090c0f6c024301790090c189402430121031f411a609ca04698062811a60cc204698223811a608a604698297811a6057604698209811a607c60469815c811a6074a04698294811a6060604698396811a60ab60469823d811a604620469835a811a6012604698183811a6060a0469813681b62073f04e501cfc0314073f07b901cfc065c073f066101cfc195c073f051d01cfc1b6c073f02b901cfc0e7c08d300470234c1dac08d300670234c050c08d301850234c18cc08d3063d0234c04dc08d3062d0234c18bc08d3068d0234c0f6c08d302b30234c05e408d300a10234c0ef408d306590234c0d240b25039f822380e7e08a6039f829780e7e0576039f820980e7e07c6039f815c80e7e074a039f817c80e7e0a52039f818180e7e0f8e039f82ad80e7e08f6039f811880e7e060e039f836a80e7e0db2039f813680c1202af0743017a4021e09ca008780628021e0f72008780cb8021e0a3a0087830e8021e0cc20087832b8021e08a60087815c8021e05120087804f8021e052a0087823e8021e016e0087802b8021e0172008781d18021e0d72008783278021e0e26008780338021e030a008783198021e0c5e008781cf8021e055e008781de8021e010e015781e98055e08d2015780ab8189a074702bb01d1c104c074703e301d1c0ae4074703a501d1c114c0747044701d1c14c40747032b01d1c0cbc0747052301d1c11ec0747023101d1c156c074706d901d1c12fc0747026d01d1c026c065901b983dc806e609ca01b980cb806e6018a01b9828e806e6057601b98209806e6057201b981d2806e6088e01b98229806e60a5e01b98293806e60aba01b98290806e60db601b98004806e6037203a3830e80e8e0cae03a3833080e8e010603a382f280e8e051a03a380d980e8e0e8e03a3802280e8e007e03a3804b80e8e0e6603a3839480e8e0c9203a382ad80e8e0a1203a3803380e8e00ca03a380c280e8e0d7603a3831b80e8e0c6603a3831e80e8e0c5a03a3831780e8e089203a381d181aa6079606a981de81aa609fe06a981d7816720c3b02b9030ec0e940c3b00d3030ec03640c3b0187030ec18cc0c3b063d030ec18b40c3b062f030ec0f2c0c3b03bd030ec11bc0c3b064f030ec19240c3b0399030ec0e4409ad046f8229811be088e046f8194811be0a5a046f838d811be0a6e046f81c58150207db07b901f6c1ae407db06d301f6c04b40df90083814a8020e0576008382098020e0572008381d28020e088e008382298020e0a5e008382938020e0aba008382908020e0012008382728020e018a0083832b8020e0cc20083823e8020e07da008382378020e0c66008381d78020e09fe0083815e8020e08920083804180ce208fb04e5023ec031408fb0661023ec195c08fb02b9023ec0aec08fb01c1023ec0a2408fb0447023ec114c08fb052f023ec104c08fb03a5023ec0c2c08fb0525023ec1d5408fb055b023ec14dc08fb06e3023ec150408fb064f023ec192408fb038b023ec1c3408fb04bb023ec13f408fb04ff023ec0e3408fb06ef023ec12ac08fb06b5023ec024c0de9046f815d811be0826046f815c811be074a046f8223811be08a6046f8297811be0a4e046f82ae811be0a42046f8004811be018a046f805b811be00ae046f81f6811be0c66046f81cf811be097e046f82ad811be0a46046f8295811be0a62046f829b811be0c9e046f82a0811be030a046f837980e2a07db02b901f6c015c07db02bb01f6c104c07db03a501f6c114c07db044701f6c00c407db006701f6c193c07db053101f6c0b1407db052301f6c156c0dd1) (ReplayFast.packedGroup 3 0x1570058c13740163000f0058c002c016305050058c163c0163051f0058c156c016305290058c1aec016300330058c025c016300990058c118c016300b100bcc02ec02f304d300bcc196c02f30449027f404860372012183dc8048609ca012180cb80486018a0121828e804860db6012182b880486088e01218229804860a5e0121815d804860826012181f1804860572012181d280486038201218090805e6052a017980bc80e7e028a039f80c380e7e0c5a039f831780e7e073e03a1826e80e86001e03a1800580e860a0a03a1828f80e860ab603a1829180e860a4a03a1829580e860a6e03a182a080e86071603a1825d80e86071a03a1828c80e86095603a1838c80e8608f603a1811880e860d7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1798283805e60a6e0179823d805e60462017983e3805e602ea01798019805e60a8e017982a0805e6065e017982b1805e607160179836c805e60ef2017982a5805e60e2a0179820a805e6029e05168058c1394016302bb0058c104c016302b90058c0e94016304470058c114c0163052f0058c149c0163055d0058c1b6c016306570058c19840163) (ReplayFast.packedGroup 1 0x5e60c5e01798316805e6088e01798229805e60a1a01798299805e60a7a0179815d805e607c60179815c805e6065201798296805e6065601798190805e605ea))))
def a1 : List (Nat × Nat) := [(65,0x34a14006002ec15c0a904802000fe06e02f00c004001f), (67,0x3f81e00e406f033c1800ae03f81b80c005e018008003e00e), (88,0x6942800c005702a010003e018008003e00f), (144,0x7803901bc0cf06002f815c0a903f81b80c005e018008003e00f), (171,0x34a14006002b815008001f00c005c020), (188,0x6942fc0e406f033c1800ba05702a012208003f81b80c005e01f00c005c020), (220,0x78039019e0c005702400fe06e02f00c004001f), (502,0xa083c018009004001b807c03001780b404000e), (564,0x34a14006f033c1800a804882000fe06e03000e806002c014008003e00e), (567,0x6942820ae04001fc0dc03e017008003e00e), (574,0x6942800c005702a410007f0370178074030016008003e00e), (782,0xd2850415c08003f81b80bc03e018008003e00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f826b800fe075e003f80298168a001f051d0007c111c001f02bb0007c104c001f05e50007c0a34001f02b90007c0e94001f01010007c0414001f04770007c05e4001f000b0007c1ee4001f04e50007c065c001f00c50007c01c4001f02ad0007c0f8c001f04530007c195c001f06610007c003c007f003f0074c0ebc01d306c90074c0c0401d303770074c13fc01d3055b0074c026401d3047b0074c08c401d305230074c1aec01d303790074c14ac01d306dd0074c09b401d304490074c14e401d300b301bd400fe09ca003f8062800fe0cc2003f832b800fe020a003f8080800fe088e003f8229800fe0a1a003f8299800fe0a7a003f815d800fe07c6003f836d800fe0a0e003f83c1800fe071a003f828c800fe0956003f823d800fe0462003f801f803a6012e00e9804c803a60b3a00e9835e803a6017600e9838a81b72007f0519001fc08c4007f02bb001fc0f8c007f0447001fc11ec007f038d001fc12ac007f04e5001fc0314007f0657001fc114c007f052f001fc104c007f02b9001fc0e94007f0529001fc11a4007f055b001fc02cc007f06d5001fc0c1c007f0715036c4003e09ca000f828e8003e0576000f82098003e08ee000f80388003e018a000f83dc8003e032e000f832b8003e052e000f83308003e088e000f82f28003e051a000f815c8003e074a000f80bc8003e0016000f83a48003e055a000f82298003e09e2000f80d98003e007e000f83998003e0e62000f80228003e008e000f83248003e0ab6000f82568003e00ce000f80328003e0286000f80c28003e0a46000f80988003e026e000f82958003e053a000f81558003e01ce000f829b8003e0a86000f82a08003e0716000f825d8003e0e6a000f83798003e0a32000f831b8003e075e000f813b8003e09fe000f82fc8003e0892000f821e8003e08b2000f82da8003e0862000f810e811fa0017000f0005c002c09ad00598082801660202005983dc8016609ca005980cb80166018a0059828e80166088e00598229801660a1a00598299801660a7a0059815c80166074a0059836d801660576005981cf80166006a0059835c8016606ae0059837b8016607da005983698016601c2005980968016601d20059806c80166071a0059813d801660c9e00598324801660f060059802880166009e0059802c80e3e07ae038f828380e3e08ae038f82d080e3e0756038f81d680e3e0c56065e81abc1ee406af06b901abc147406af02bb01abc0ae406af003501abc139406af03e301abc111c06af065701abc198406af06d101abc02bc06af00b701abc02e406af00e101abc1c4c06af009101abc0ddc06af034901abc0dec06af037901abc0d5c071f038f01d0c09b40743047b03ac40e7e0a3a039f815c80e7e0576039f80e080e7e0512039f83dc80e7e0db6039f822980e7e062e039f83aa80e7e0dda039f829b80e7e0bfe039f82a080e7e079a039f81e780e7e0716039f83ef804da071f029501c7c1984071f029301c7c195c071f04e501c7c1ee4071f051d01c7c0aec071f02b901c7c00d4071f06d101c7c1ae4071f00b701c7c015c071f005d01c7c02e4071f00e101c7c1c4c071f064f01c7c0194071f009101c7c0ebc071f02d101c7c0ddc071f037b01c7c0de4071f035701c7c13fc071f063701c7c09b4071f023d01c7c1124071f027303c5402460db600918229802460b2a009182cc802460b3a0091832d802460122038f827f80e3e0bee02bc80bcc114c02f3044700bcc0ca402f3052d00bcc14dc02f3054100bcc0e2c02f3054b00bcc10540a2d007183dc801c60a3a0071803c801c600e201798367805e608ea02f48090c1474024302bb0090c104c0243007f0090c11dc024304e50090c0a14024302ad0090c1ee4024304470090c114c0243050d0090c14cc0243053d0090c0ae4024303a50090c1b6c0243012100bcc0cc402f3056500bcc0df402f3070f00bcc15d402f3050700bcc12ac02f3054700bcc0e3402f304bb00bcc0e2c02f3054100bcc14dc02f3052b00bcc148c02f3055b00bcc147c02f3050500bcc137402f307ab00bcc019c02f300d300bcc192402f3017300bcc1d5402f3076f00bcc00fc02f304fd00bcc13fc02f306f10330405ce057601738209805ce0572017381d2805ce088e01738229805ce0956017381c6805ce0976017381c5805ce0a820173829b805ce0a5601738291805ce0ab60173828f805ce0a0a0173801a805ce0dca05628090c1ee40243051d0090c0aec024304130090c01fc024304770090c1d24024307ef0090c1394024302ad0090c111c024304530090c14bc024303e30090c0ae4024303a50090c1b6c024300c50090c065c024301b90090c021c0243012100b9c179402e7028d00b9c02c402e700d300b9c036402e7018700b9c18b402e7062f00b9c0acc02e7017300bcc0a5402f3017901c7c1374071f000f01c7c002c071f050501c7c162c071f051f01c7c156c071f052301c7c14a4071f052b01c7c00cc071f053701c7c1504071f038b01c7c12ec071f051901c7c11ec071f07a501c7c0764071f01e101c7c184c071f028101c7c18c4071f03bd01c7c135c071f017101c7c11b4071f065d01c7c00ec0c9901798159805e6088e0179815d805e60826017982f2805e608ee0179836d805e60ae2017981f1805e608a60179815c805e6065201798259805e60a5a01798195805e605ea01798282805e60a6e0179823d805e6046201798019805e60a82017983d2805e60716017980ec805e603c6017980f0805e60976017982f4805e60c26017981c6805e6050201798318805e6071e017981de805e60a060179828b805e607d20179820a805e608fe017982a5805e60876017980b8815ba02e704e500b9c031402e700b100b9c061c02e7062f00b9c18b402e7044700b9c114c02e7052f00b9c0aec02e7041300b9c0ae402e703a500b9c05e402e704dd00b9c003c02e7000b00b9c141402e7046100b9c147c02e704d300b9c156c02e7017500b9c05cc073f052901cfc00cc0d15) (ReplayFast.packedGroup 3 0x4490383403a60a3a00e9836d803a60aca00e982ba803a6095600e981c6803a6097600e981c5803a60a8200e9829b803a6051200e983aa803a6057200e9815d803a6038200e98272803a60f7200e981f1803a6088e00e9815b803a6033a00e98380803a6070e00e9823d803a6046206dc8007c1394001f051d0007c0aec001f04130007c11dc001f00710007c0a6c001f02ad0007c1ee4001f02b90007c0e94001f00c50007c065c001f01010007c0414001f01790007c002c001f00590007c003c01d300d90074c00fc01d304c10074c0c0401d305370074c1c6c01d3038b02a0400fe0c92003f8327800fe0572003f81d2800fe0db6003f815d800fe0066003f83b7800fe0072003f801d800fe09fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38b0074c150401d305370074c14ac01d305230074c156c01d3050d0074c14cc01d3053d0074c0df401d305070074c151c01d304e50074c1ee401d302890074c1d5401d300350074c05cc01d305630074c036401d3054f0074c15cc01d300e90096c1ae4025b06570096c13ac025b07130096c02e4025b00bf0096c0d04025b03870096c159c025b) (ReplayFast.packedGroup 1 0x74c147401d302bb0074c104c01d302b90074c0e9401d304470074c114c01d306db0074c159401d305750074c12ac01d3038d0074c12ec01d3))))
def a2 : List (Nat × Nat) := [(5,0xb4056017808803e00f), (7,0x7f03c01de0e406f033c18007f030017c04001f), (31,0x69425c0e403701680ac03e01800bc05200e), (44,0x7f03c01c80de06002a40fe06e030017c09c030017808003e00e), (56,0x7802b8082031), (72,0x6940f807803201680ac05402080e807201c), (116,0x7f03c01c80e106f033c1800be05481f80dc03e01800bc04000e), (144,0x3f81e00ef072030017c06002f00c004001f), (185,0x1d00dda1a509703900dc03e01800bc05a00e), (188,0x1a505701680ac02e), (463,0x7802a410007f037017c07c030016008003e00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a500c7c1b6c031f025500c7c094c031f018f01d8c0ec407b7013d01edc063407b7063d01edc18b407b7062f01edc1a3407b7016701edc05340b4503b1828e80ec6057603b1820980ec6099203b1823880ec6075a03b1822380ec6077e03b1824680ec609fa03b1815f80ec607ae03b1812980ec604aa03b183dc80ec6095603b1835e80ec6022203b1815c80ec6006603b1835f80ec608ee03b1815680ec60db603b182b880ec60eda03b1809b80ec60f8a03b1815580ec6022a03b182b780ec6087603b182f580ec603ce03b180da80ec60c1603b180f781362031f07b900c7c1eec031f038d00c7c12ac031f06bd00c7c0444031f051d00c7c0aec031f029f00c7c053c031f049700c7c18bc031f041f00c7c063c0763018301d8c06340763063301d8c1db40763013701d8c0ec407b707c501edc0aac07b7066501edc17ac07b7029301edc079c0c1503d7823880f5e088e03d782e280f5e0c1203d7810080f5e040e03d7827d80f5e03de04d881e4c1ee4079307c901e4c13040793030101e4c1d3c0793053701e4c1f7c0793038b02a040efe08e203bf813880efe0b8a03bf830480efe040e03bf80fb81362075b026f01d6c08240b8903a3828e80e8e08e203a383dc80e8e056e03a380c980e8e032a03a382e280e8e0c1203a3810480e8e040e03a381c280e8e03ee04d88154c1474055302bb0154c104c055304770154c0484055304c90154c0a14055302ad0154c1ee4055304470154c114c0553050d0154c14cc0553053d0154c0f8c055302b90154c0e94055301c10154c0674055302a901d1c0dbc0747037701d1c14640747031901d1c141c074704bb01d1c1eec0747003501d1c0e2c0747027b01d1c11140747054101d1c1a7c0747053701d1c0a740747052b01d1c148c0747055b01d1c1eac074700ed01d1c04f40747064701d1c04cc0747013101d1c0f540ee102a9828e80aa6057602a9820980aa6099202a980ce80aa6057202a980e080aa6051202a9823b80aa608e202a9815680aa60db602a982b880aa607c602a9822380aa6043a02a981ab80aa6055203a3813d80e8e088a03a3834f80e8e053a03a3811a80e8e046e03a383ee80e8e097603a381c680e8e095603a3835e80e8e0d7e03a383e080e8e0f8603a380c680e8e0fbe03a3831680e8e062e03a380b381a020553051d0154c111c0553048d0154c13f4055302b90154c0aec055301c10154c0a24055304130154c11dc055302ad0154c1ee4055307bb0154c0e34055304ab0154c1afc055302a901d1c0c5c0747031501d1c1d540747075301d1c14dc074700f301d1c15040747074f01d1c1f7c071502a9828e80aa6057602a9820980aa608ee02a983dd80aa6071a02a9825580aa60d7a02a9815f80aa6057202a980e080aa6051202a9815680aa60f7202a9808e80aa6074602a9822480aa6075602a9802b80aa6095a02a9801080aa602a202a983f980aa60c5e02a980c6804ca00af07b9002bc047400af051d002bc1b6c00af0571002bc0aec00af03e3002bc111c00af02b9002bc05a400af062d002bc060c00af0191002bc063400af063d002bc04dc00af03bf002bc0f2400af0109002bc195400af0681002bc015c055302a902c1400860572002181d2800860db60021822980086095a002180a8800860c5e00218375800860306002183198008600320021800e800860b3a002180108166a075707bb01d5c0e34075704ab01d5c1af4075707b901d5c053c0757062f01d5c060c0757018d01d5c18cc0757074b01d5c007c0757033701d5c03cc058d03a383dc80e8e023a03a3828e80e8e057603a3815c80e8e006a03a3815680e8e074a03a3836d80e8e088e03a3827d80e8e03da03a380e180e8e074203a3831680e8e0c5e03a380b580e8e02d203a380b380e8e029a03a380a780e8e069205a281d0c0ab4074307b901d0c1474074306db01d0c15c40743018301d0c06340743063301d0c04dc0743027d01d0c0424074305db01d0c10bc0ad5038f823880e3e0576038f81f180e3e088e038f833880e3e0c12038f80f680e3e03e6038f827d80e3e0406049481abc11c406af02bb01abc09bc06af067101abc182406af020b01abc07cc09b1021d81388087603ea060880cec1ee4033b051d00cec0adc033b019300cec065400fd0121828e804860576012181f180486088e012182478048609220121828c81eea00ff0471003fc0aec00ff03e3003fc111c00ff0671003fc182400ff01f5003fc07cc00ff0385003fc082c0929005381428014e055a0053828e8014e088e005382298014e0a1a005382998014e0a7a0053815d8014e08260053815c8014e074a0053836d8014e09ca005383f78014e00fe0053823b8014e00e2005380908014e001e005381988014e0aca005381be8014e0706005383878014e0aea005382838014e0956005382a38014e071a0053825d8014e0716005382a08014e0a6e005382958014e0a46005382ad8014e0a3e005382828014e09ba005380748014e0612005380198014e0ac6005382a78014e0ae6005380968014e0e62005381a08014e03360053806c8014e0c9e005383248014e00720053801d8014e09020053802981c72033702bb00cdc104c033702b900cdc0e940337044700cdc114c033706db00cdc15940337057500cdc12ac0337038d00cdc12ec0337038b00cdc15040337053700cdc14ac0337052300cdc156c033704e500cdc13bc0337074100cdc19840337035100cdc159c0337009900cdc11240337070701c3404b60a3a012d836d804b6088e012d8229804b60a1a012d8299804b60a7a012d81be804b60a0e012d82a3804b60576012d815c804b60066012d82b1804b60a9e012d82b9804b60f72012d81f1804b6056e012d80ce804b60336012d81c3804b60ace012d8383804b60ede012d8032804b6025a021d816c8087608f6021d811881b62025b051d0096c1b6c025b05650096c15d4025b04ab0096c0e34025b04bb0096c0e2c025b05410096c14dc025b07b90096c1cec0f69) (ReplayFast.packedGroup 3 0x207824b8081e053e020780d08081e041e020780f78081e0bf2020780da812520343027d00d0c11c4034303ad00d0c111c034303bf00d0c1234034304fd00d0c0afc034303d700d0c0aec0343041300d0c0f8c034302b900d0c0e940343060b00d0c079c0343020700d0c17ac0343060300d0c13640343025700d0c13d40343027f00d0c175c034301a101d8c11340763027501d8c19b40763057d01d8c0e440763058703034094e048a060480c7c1474031f047100c7c0aec031f041300c7c1324031f03ad00c7c111c031f03bf00c7c1234031f04fd00c7c0afc031f04fb00c7c0ae4031f003300c7c11dc031f07bb00c7c0e34031f04ab00c7c1af4031f06bf00c7c0f5c031f03a300c7c0ab4031f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20782388081e075a0207835f8081e088e020782468081e09fa0207815f8081e07ae020781d18081e055a0207836d8081e0ae2020781f18081e0eda0207809b8081e053a020783e28081e05560207808a8081e0ade020782148081e08720207821d8081e087a020782b58081e029a020783178081e0dd6020780c18081e0502020783198081e04a6) (ReplayFast.packedGroup 1 0x81e0522020783dc8081e0a3a0207815d8081e08260207823b8081e0f76020781c68081e0956020782648081e077e0207835e8081e02220207815c8081e0066))))
def a3 : List (Nat × Nat) := [(16,0x34a0b604001fc0f206e02f01680ac05401f008003e00e), (41,0xfe07803bc1c80c005f018004001f), (43,0x1c0c1e008003f81f40f206e02f016c07c030016808003e00e), (63,0x1a5080030417c0b005482800f8078), (144,0x1e00ce06082840c005e01f00c004001f), (150,0x7f03c01c80e106f033c10207e037010407c03001780a404000e), (199,0x1fc0f007783901c20df06082f81740af056828012007f02f015007c030014808003e00e), (205,0x3b486942800fe06002dc10007e01f00c0052020), (206,0x78030417c0b0054828010207f), (208,0x34a17f07603981c80e106803341940c105f02e01600ad05001d80dc068033815806c017), (259,0x17007803bc1c80e106f030417c0b705782b414009003f817807c030014808003e00e), (270,0x7c83841820be05802a4140040), (297,0x3e81c20de06d833419409a), (340,0x3c01de0e406082f815e0a903f81800bc03e018008003e00e), (427,0xd283f41c20c105f02c01520a0), (455,0xd284001820be05982c01520a0), (464,0x1c0c2fe0f0077839017c0b805b829810007903601900bc03e018008003e00e), (465,0x78030417c0b0056828010207f), (469,0x1f00f006702d815809004001fc0fa06e02f015c07c030014008003e00e), (470,0x7e83841820be05802b4140040), (479,0xd283e41c20c105f02c015a0a0), (484,0x3e01e00ce054024010007f03e81b807c030014008003e00e), (491,0xd284001820be05982c015a0a0)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e900a9c112402a703fb00a9c05a402a7016700a9c107c02a7015100a9c055402a701530227c0de40b45041f828e8107e067a041f83e08121207f7033f01fdc0544070903e9828e80fa6057203e9815d80fa6038203e981f180fa6088e03e9820980fa6074a03e9822980fa60a5e03e9829380fa60aba03e9829080fa608ee03e983fa80fa6091e03e9813c80fa6099203e9823880fa6050a03e9827d80fa603da03e980e180fa60eee03e9830580fa6089603e982ed80fa60c2203e9814580fa6087a03e982f180fa604fa03e9823280fa6050603e9813a80fa60c6203e9814f80fa6015203e981a4819aa07b707b901edc04cc07b7074f01edc047c06d10121828e804860576012182098048608ee012180298048609920121823880486050a01218156804860f72012182238048608a601218286804860a660121829e8048607c60121809080f6e019203db806780f6e041a03db82f280f6e04ca03db81b780f6e06ee03db818180f6e069603db819d80f6e0a0e03db810080f6e03a203db822480f6e0a8e03db827e80f6e09fe03db828d80f6e095603db80c780f6e079603db824780f6e088a03db83db80f6e0c1603db834d80f6e03f203db82fc80f6e04d6048c81e5c14740797044701e5c114c0797050d01e5c14cc0797053d01e5c0ddc0797050701e5c151c0797051b01e5c1ee4079704d101e5c1da40797013b0395409960a3a0265822380996057602658209809960bca026582648099608e2026583dc8099607c60265815c80996074a0265836d809960922026581d680996077e026581d180996091a0265827e8099604c20265834280996053a0265811a80996046e0265813280f2e089203cb817b80f2e067203cb819b80f2e066a03cb819980f2e0eda03cb80a581a9204cb07b90132c147404cb02f90132c0ec404cb014b03b6409860f720261828e80986041e026182248098605ee0261819e80986058e0261819b809860a1e026180888098601e6026183da80986027601308107c1ee4041f051d0107c0d34041f02f90107c14e4041f02c90107c0d1c041f01110107c03cc041f07b50107c04ec0261020d828e808360576020d8209808360992020d8238808360572020d80e080836041e020d80ce808360796020d81a5808360676020d80f6808360386020d8224808360c12020d83058083609fa020d8106809860406026182de8098609b2026181328098604c203db82ec80f6e07f605da81e5c1474079702b901e5c0aec079701c101e5c0a240797041301e5c13240797047101e5c1ee4079703e301e5c0e94079706db01e5c111c0797021d01e5c0d5c0797048d01e5c13f40797025701e5c0c640797027b01e5c11140797069f01e5c0a740797023501e5c08dc0797074b01e5c052c079703b101e5c11240797033901e5c0cdc0797033501e5c1a94066503b1815c80ec6074a03b1836d80ec6069203b181a380ec6068a03b1835280d0a063307b9018cc1474063302a9018cc11240633030d018cc0b1c06330337018cc143c0633011d018cc03cc06330133018cc04ec0f6902a983dc80aa60a3a02a9818780aa60a7202a9816480aa6068e02a9808e80aa601e602a9809980aa6027607b4812bc0d3c04af0449019f4083e0f72020f828e8083e088e020f82298083e0a1a020f82998083e0a7a020f815d8083e07c6020f82478083e0922020f81698083e06ee020f828c8083e0632020f81a58083e0676020f83828083e0a0e020f825d8083e0892020f82a38083e0716020f827e8083e09fe020f828d8083e0a82020f82558083e0a6e020f83da8083e0276020f80c78083e0e16020f80998083e023a06f480c7c064c031f0195037a404860a3a0121815d8048608260121823b8048600a60121826480486050a01218156804860f72012182238048608a601218286804860a660121829e8048607c60121815c80486074a012180908063e0552018f82f28063e0746018f80c78083e06de020f81bb8083e0a32020f81818083e0a0e020f825d8083e0f76020f80198083e0716020f83428083e0a82020f814e8083e0a6e020f82958083e0a46020f82ad8083e0f56020f80768083e027a020f83238083e0266020f80988083e07aa077080c7c1474031f02bb00c7c104c031f04c900c7c111c031f05e500c7c0e8c031f047700c7c11c4031f02ad00c7c1ee4031f03e300c7c1b6c031f045300c7c0eb4031f03bf00c7c1234031f04fd00c7c0af4031f018f0107c1a14041f029d0107c08d4041f02370107c2004041f076d0107c04f4041f018d0107c18cc041f063d0107c18b4041f062f0107c0ef4041f00a90107c0f2c041f008d0107c12b4041f05f70107c1124041f034902ca4063e0a3a018f815d8063e0826018f82648063e088e018f82f28063e077e018f82388063e075a018f81d18063e08ee018f81568063e0f72018f815c8063e0f76018f81c68063e0956018f835f8063e0d7a018f81e48063e0222018f80c78083e0fe6020f81688083e0eda020f80b28083e0276020f82278083e008a063880c7c1ee4031f051d00c7c0aec031f041300c7c11dc031f07bb00c7c0e34031f04ab00c7c1324031f03bf00c7c1af4031f011100c7c0ae4031f003300c7c11c4031f03ad00c7c1afc031f044700c7c1234031f04fd00c7c0e8c031f02ad00c7c063c041f04490107c0804041f01d10107c081c041f062d0107c18bc041f01690107c053c0041020781568081e0f720207828e8081e0db6020782b88081e0306020780c68081e0c7a0207809b8081e05020207808a8081e0c260207821c815ba031f051d00c7c0aec031f02b900c7c00cc031f041300c7c11dc031f07bb00c7c0e34031f04ab00c7c1324031f03bf00c7c1af4031f047100c7c0eb4031f06bf00c7c111c031f048d00c7c13f4031f02bf00c7c0e8c031f02ad00c7c0e94031f06db00c7c13ec031f018f0103c081c041f013d0107c0634041f06330107c18f4041f062d0107c18bc041f03bd0107c1a34041f01670107c05340b45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f500a9c123c02a704c900a9c11c402a706db00a9c087402a7035700a9c123402a704fd00a9c0af402a7015301f4c032407d300cf01f4c17dc07d3015501f4c112407d3033701f4c004407d3000d02c640556068e01558269805560a0a04ae80a9c0ab402a7051d00a9c0aec02a7041300a9c0ae402a703a500a9c111c02a7045300a9c14bc02a7052700a9c157402a7052100a9c11dc02a707f500a9c1f6402a703e300a9c09e402a7048f00a9c1a7c02a7029d00a9c0a2402a704c900a9c067402a701c100a9c1f9402a7047100a9c087402a7035700a9c08d402a703db00a9c063402a7013d00a9c123402a704fd00a9c0afc02a702bd00a9c00d402a706db00a9c18bc02a7062d00a9c0abc02a7) (ReplayFast.packedGroup 2 0xfa6057603e9820980fa6057203e981d280fa608a603e9822380fa606de03e9828c80fa6095e03e9825d80fa60a0a03e981c580fa60a3e03e982a080fa60ab603e9829b80fa60a56052280a9c147402a702bb00a9c0f8c02a7044700a9c104c02a702b900a9c0e9402a7045300a9c14bc02a7052700a9c157402a7052100a9c11dc02a7))))
def a4 : List (Nat × Nat) := [(144,0xfe07803bc1c80be05781fc0c005e018008003e00e), (169,0x3f81e00ef07203841820be05782a40fe05e018008003e00f), (170,0xce05d00e803e00f), (199,0xe820f504081fc0ea071), (259,0x1c0c2fe0f0077839017c0bc05d82a810007d03401900bc03e018008003e00e), (262,0xfe078039019c0c105f02bc15207f03701800bc03a01b00c004000e), (263,0x7c03c019c0ba054024010006e01d00c004000e), (299,0x1b307e01f0074036), (304,0x1b307c03c019c0a804802000dc03a01b00c004000e), (306,0x7803901c20ce06082f815e0a803f81b80bc03a01b00c004000e), (340,0x7803381740ac04802000fa06e01d00c004000e), (396,0x1b3078033815809004001f40dc03a01b00c004000e), (472,0x34a14e06703301900ba037017807400e), (485,0x1ea0f0072038013c09004001d40dc06002780c005200e), (493,0x5c01f80f8078033010006e02800c005a028), (500,0x34a0e0067018003e00f), (509,0x1f80f805b01fc0f8077), (527,0x7c03c016c08003f81b80d405e02800f806c030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50d00c8c0b34032303a100c8c064406230311020dc14d408370349020dc1f7c0837038b02a040e86061603a1818780e8602d603a1831680e86030603a180c280e860c7a03a180538193a062302910188c0ab4062307b90188c1474062302b90188c0e94062306db0188c114c062302bb0188c00d40623011d0188c04dc062301090188c0644062303210188c17dc0623059f0188c059c062300510188c18b4062301850327406460f720191808e806460a3a0191815d8064605720191801a80646055a019182238064608a601918286806460a660191829e806460826019181d28064602d60191805a806460c5a019180c180646030a019180c880c4607420311831e80c460ec2031181c680c46014e0311828380c460f560311832780c460ab6031182988148a059b04470166c114c059b050d0166c14cc059b053d0166c0aec059b02b90166c0cbc059b031d0166c1afc059b037b0166c0d3c059b00350166c141c059b004d0166c151c059b064f0166c158c059b018503bc407d6088e01f58229807d60a1a01f58299807d60a7a01f5815d807d6057201f58196807d6063601f5835e807d606f201f58068807d6006a01f58255807d60a0e01f581c6807d60a8e01f5825d807d602e601f582b1807d6071601f580c2807d60efa01f582a0807d60ef201f5829d807d6089205348003c1474000f02b90003c0aec000f01c10003c0a24000f049d0003c111c000f03e30003c1244000f04710003c1ee4000f04130003c0e94000f04530003c14bc000f05270003c1574000f026f0003c0d5c000f06d90003c19c4000f07a30003c0a74000f022d0003c08bc000f02970003c082c000f02050003c07d4000f00050003c1424000f02c50003c1d4c000f02cb0003c0b24000f02cd0003c1564000f010f0003c0134000f011f0003c001c062304df0188c05040c95000583dc800160a3a0005811280016027600058363800160c520005818880016000a03528112c1ee4044b01310112c043c044b03110112c19f406a501f583dc807d60a3a01f5818d807d605aa01f581b3807d606b601f5833e807d6027606c680f5c147403d702b900f5c0aec03d701c100f5c16bc03d7049d00f5c111c03d703e300f5c124403d7047100f5c0ab403d7041300f5c0ac403d7027100f5c07d403d7021d00f5c19cc03d7067100f5c1e8c03d701cd00f5c073c03d7022d00f5c089403d7044f00f5c0ad403d7045700f5c080c03d704d900f5c090403d704cd00f5c174403d704bd00f5c106403d705ad00f5c10bc03d705b300f5c106c03d7041d00f5c116403d701eb0232c10f40b8d04618319811860306062e822bc184408af0411022bc174408af023b022bc125c08af0691022bc10e40b550069828e801a605720069815d801a603820069824e801a6088e006981f1801a6092200698238801a60f7200698229801a60a1a00698299801a60a7a0069815b801a60326006980ca801a6033a00698338801a60f460069814b801a6089e00698196801a60636006981c2801a60d7a006981bc801a605aa00698068801a60db200698102801a60a0e00698116801a6069a006982a3801a606ce00698026801a602e600698002801a6023e006980348192a089f051d0227c0ae4089f02bb0227c0704089f049d0227c1ee4089f04470227c114c089f050d0227c14cc089f053d0227c0f8c089f06730227c08bc089f041f0227c0cbc089f031d0227c1afc089f037b0227c0b5c089f035d0227c0344089f05070227c1b1c089f05470227c019402e5041f815c8107e0576041f80e08107e088e041f81f18107e0922041f82388107e0826041f81058107e0d62041f8120813620243051d0090c014c024304710090c0ab4024307b90090c0aec024304130090c0f8c024302b90090c0e94024306db0090c114c024304470090c1324024304770090c0484083f0565020fc0df4083f0383020fc0dd4083f0575020fc1244083f04ab020fc0e34083f04bb020fc0e2c083f0541020fc14dc083f052b020fc148c083f055b020fc147c083f0505020fc12bc083f01a7020fc1794083f0309020fc0eb4083f03bf020fc0e24083f0387020fc0664083f01b7020fc0b64083f0685020fc0a74083f0235020fc08dc083f076d020fc0dac083f035f020fc052c0d4901b783dc806de0a3a01b78079806de0f6a01b7809d81db2034f051d00d3c1b6c034f056500d3c15d4034f04ab00d3c0e34034f04bb00d3c0e2c034f054100d3c14dc034f044700d3c0aec034f03e300d3c1244034f037500d3c104c034f04c900d3c11c4034f07b900d3c0a24034f021d00d3c0d5c034f038700d3c0e24034f019900d3c107c034f02d900d3c1114034f01a700dbc1a7c036f01b70227c0a74089f023703ee4069e0a3a01a7815d8069e082601a781f18069e088a01a781448069e088e01a782488069e0bea01a782588069e034e044f814e8113e046a07dc820fc1ee4083f051d020fc03cc083f07b5020fc04ec0e9d0153828e8054e0db6015382b28054e0aea015382558054e071a0153815d8054e0826015381f18054e0f7601538222816220243051d0090c0aec024304130090c11dc024300530090c1324024304710090c0ab4024307b90090c0ae4024303a50090c111c024304530090c14bc024305270090c1574024305210090c0f8c024306db0090c048402a7027900a9c1f6402a707f500a9c123c02a7069f00a9c0a7402a703e900a9c054c083f05e5020fc2014083f03a3020fc0eb4083f03bf020fc1234083f076d020fc13f4083f013d020fc0634083f02bd020fc107c089f00c90227c033c089f01550227c17dc089f04490227c0cdc089f00110227c00340b19041f815e8107e0a3a041f83178107e0c5a041f81598107e02ea041f80aa8107e0402041f80e88107e0892041f83098107e07f6041f81408107e02ce041f83188107e011a041e80bac0ae402eb03a500bac1b6c02eb016b00bac05d4089f037b0227c0dcc089f03850227c0044089f000d0227c053c0b35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x46583dc8119606220465820d811960306046580c281196031a04658319811960e9e0465822b811960616046581868119601160648822bc09f408af07b9022bc147408af02bb022bc104c08af02b9022bc0e9408af0453022bc111c08af011d022bc04dc08af00e1022bc1bec08af0531022bc0c7c08af0323022bc148c08af0019022bc19dc08af055b02a94106e0c5e041b83168106e029e041b80a88106e02d204ac8188c111c062304530188c1434062305330188c14f40623032f0188c0c74062306bf0188c0dec062303fb0188c141c0623062f0188c151c0623018500b9406460a3a019182238064609f6019180c880c46099e0311806480c82032302ad00c8c14740323044700c8c114c0323) (ReplayFast.packedGroup 2 0x8d3051d0234c0ab408d302b90234c0aec08d301c10234c111c08d3048d0234c13f408d301f50234c0afc08d302bd0234c072408d301cb0234c064408d304490232c119408d300cf0234c0344063d0465828e8119605720465815d8119603820465822381196091a0465827e8119603ea0465815e811960512))))
def a5 : List (Nat × Nat) := [(2,0x7803301900ac04001e40dc050018008002200e), (3,0x3f41f00f0072038419e0c105f02b815208003700c004000e), (52,0x3c01c80e1067830417c0ae05482040fe06e018008003e00e), (144,0x3f81e00ef07202f815e06002f00c004001f), (169,0x1fc0f007203381600af03f01b80c005e01f00c004001f), (186,0x34a0fc07c03380fe07b03b80ec03e00f), (200,0xfe07e03c01de0e405f02e81700b305702b014c08003f81e40bc033018008003e00e), (211,0x3f81e00e407083381820be05782a40fc06e02f00c004000e), (219,0x62207e03e01e00e404001b809e030014808002200e), (245,0x3f81f20f007783901c20c105f02b815207f018008003e00e), (250,0x3661a507c039015c0ac04001fc0f006e02f00c003e00e), (274,0x5c01e00cc06402b01000790370140060011), (358,0x34a0fc07202e815c0ac04001fc0f806e02f00f806000e), (392,0x6941f80f807202d815c0ac04001fc0f806e02f00f806000e), (464,0x2e815c0ac04001fc0fa06e02f00f8066030016008003e00e), (525,0x17e05b02000fe07d03c81b80bc03e), (527,0x34a10007e83e41c20c105e82a40f8078), (551,0x4001f20f0072038419e0c105e82b815209003f81f00f006e018008003e00e), (555,0x5c025c0f007082e016c0ae054828010007d037014407c030016807c02e00e), (560,0x10007f03b01b80bc03e010007c02c00e), (562,0x1f80f807803901c20b805b02b81520a004001fc0dc05e018008003e00e), (564,0x3f81f80f807803bc1c80e105f02c415c0a905002000fe05e018008003e00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e30070c111c01c304910070c038403ab05e500eac00e403ab022700eac0cb403ab07a500eac0eb403ab048d00eac13f403ab01d500eec032403bb00cf00eec034403bb032100eec1124063d01d5828e80756088e01d582468075609fa01d5815e80756057601d58209807560bca01d5823880756055a01d581f180756060a01d581cc80756040201d58224807560c1601d5810380756082201d582dd80756087a01d580ea8077603be01dd80ee808a60806022981fe808a6080e0229822c808a6089a02298219808a6086202298215808a60eea022982f9808a609ea02298115808a6045204698301811a604c6046983b7811a600ce046980c2811a60c6604698317811a608360469804680cf204c707b90131c0b1404c702630234c03dc0649032d811380cb6055a032d801c80cb60a3a032d822380cb60576032d820980cb60bca032d824e80cb607c6032d824880cb60f46032d80ec80cb603c2032d819f80cb60f3a032d827e80cb607220207810380cb60192032d806780cb601a2032d819080cb60892031e8103c0af4040f02ad0103c1474040f03050103c0e64040f04490103c1044040f02070196c1dbc065b00670196c0614065b06330196c18bc065b041b0196c023406790207828e8081e05760207815c8081e0066020781568081e0f72020782238081e08a6020782868081e0a660207829e8081e0826020781d28081e0652020782988081e065a020782838081e0a46020780888081e0836020782ad8081e030602078103811a6071a07aa8208c0cbc082303fb0208c1dbc08230185031740e66057a0399822380e6608a60399828680e6607320411800d810460ede041180538104600ce041180c2810460a6a041181a4810460de6041181c581502003702bb000dc104c003702b9000dc0e9400370453000dc111c00370531000dc0c8400370523000dc05ac0037055b000dc18b400370183000dc18cc0037063d000dc00ac00370023000dc05e40037001b025f40e6605760399815c80e6600660399822380e6608a60399828680e660a660399829e80e66065e0399835f80e6606f6039981a780e660ede0399828380e66030a039982a380e660ef205628182c0af4060b04c10182c0bd4060b03070182c0c14073300a701ccc14e40733044901ccc0bdc0733041b01ccc05440733018501ccc11840733008b03244029e02d600a783168029e030600a780c28029e0c7a00a780538193a0723044701c8c0aec072303e301c8c12440723026f036c40cfe0f72033f828e80cfe053a033f811680cfe045e033f813180cfe01a2033f812480cfe0262033f809e80cfe0276033f80a180cfe031a033f831e80cfe0622033f83b580cfe0c5a033f814080cfe056606128124c11cc049302fb0124c044406b5022781568089e00720227828e8089e088e0227815d8089e0826022782f28089e093a022781f18089e0922022782388089e04e2022781df8089e0ce6022783b98089e0f46022780f28089e03c20227814e8089e045a022781178089e044e024980fb80926059a0249824a8092604c602498133809260276024980a180926062202498068809260ede02488188c1ee40623051d0188c1b0c0585026783dc8099e0266026780988099e02360267817e8099e022603528131c1ee404c702c50131c0c8c04c702f50131c0c9404c706c50131c04ec098d024983dc809260a3a0249827e8092609fe024981318092604ce024982e88092604920311824b80c460c360311813e80c460c660311809e80c4603060311809980c4602ee062c801cc147400730447001cc0aec00730413001cc17940073049d001cc0f8c00730491001cc11c4007307b9001cc0ae4007303a5001cc1b6c007302b7001cc064c00730195001cc0e8c00730773001cc1e8c007301e5001cc078400730293001cc0b3400730305001cc0cb400730385001cc0b5400730033001cc0344007306d9001cc0a740073022f001cc0d6c007306c5001cc000c00730113001cc00c40073004b001cc01940073013b001cc199c0073063d001cc193c00730135001cc00e40623003b0188c0e64062303df023640b36093a02cd828e80b36088e02cd815d80b3607c602cd824880b360f7202cd833980b3603e202cd80fb80b36045e02cd824a80b36059602cd818380b36065e02cd816b80b36067e02cd81ae80b3601a202cd801b80b360d8a02cd8032819220597024f0165c174405970267022f403860a3a00e1822380386057600e181f180386092200e182d780386055a00e1815c80386038200e180348038603d600e1800380386091a00e1827e8038601c202cb814a80b2e089202cb823280b2e03e602cb824a80b2e050601c580e280b2e019e02cb806880c7a038b044700e2c1234038b04fd00e2c07d4038b02bd00e2c0ae4038b03a500e2c1b6c038b045300e2c0c44038b041b00e2c060c038b018500e2c18cc038b063d00e2c0644038b064f00e2c1924038b039900e2c022c038b039100e2c16340bed0191815d8064608260191815c80646074a0191822980646088e0191829880646063e01918291806460032019182ad812fa01c3051d0070c111c01c302bb0070c0f8c01c304910070c16bc01c302ad0070c01a401c301eb0070c001c01c304690070c1e9401c302b90070c070401c3048d0070c13f401c301f50070c0afc01c302bd0070c0a2401c3049d0070c11c401c304130070c13ec01c301ed0070c182c01c301910070c184401c302870070c10cc01c301c50070c104401c3040f0070c102401c304590070c113401c304390070c10ec01c304350070c10f401c306910070c185401c304970070c08a401c3029f0070c175401c305eb0070c08e401c300e10165c133c059700c90190403860a3a00e1822380386091a00e1827e80386057a00e183dc80386059a00e181d080386023a00e1807080b2e027a02cb80a180b2e031a02cb831e80b2e0c9202cb8346805e201c307b90070c1d3c01c301370070c0384059703530165c03dc0595) (ReplayFast.packedGroup 4 0x18e0a3a006382238018e08a6006382868018e0a660063829e8018e06fa006382838018e0a8e0063815d8018e05720063836d8018e0aca006382ba8018e0956006381c68018e0976006381c58018e0a820063829b8018e0512006383aa8018e006a006382b18018e0382006382098018e074a006382958018e0a46006382ad8018e0a3e006382828018e093a006381f18018e0922006382388018e0f720063810e8018e0ce6006383d18018e053a006381168018e045e0063816c8018e0d66006383818018e06d6006381af8018e09e60063803180776023e01dd809a807760c9601dd80858077600a2071c80eac0aec03ab041300eac0ae403ab03a500eac111c03ab045300eac14bc03ab052700eac157403ab052100eac0f8c03ab000900eac123c03ab07a300eac1e9403ab032b00eac146403ab04dd00eac12ec03ab050500eac0e2c03ab051f00eac150403ab055b00eac14dc03ab052b029140386024200e1802980386055a00e1828e80386088e00e18229803860a1a00e18299803860a7a00e1836d803860ae200e1815d80386082600e1815c80386074a00e1807080756065601d581bb807560a3201d58068807560a0e01d5825d807560a8e01d581c5807560a3601d582a0807560a6e01d58295807560a4601d582ad807560a3e01d583d5807560a0a01d5803380756035e01d5801981c8a01c305af0070c147401c304710070c0ab401c302bb0070c104c01c3))
def a6 : List (Nat × Nat) := [(13,0x1a505d02b810007f03e81b80bc03e017008003e00e), (28,0x7803901c20cf06082f815c0a804081fc0dc05e018008003e00e), (49,0x7f03e41e00e4070833c1820be05481f80dc03c01800bc04000e), (83,0x8003f81f40dc05e01f00ec066030017808003e00e), (112,0x7f03c01de0e405f01fc0c005e018008003e00e), (200,0x69416c0ae017007c038017), (226,0x1a507e03e01c80b605702b010007f0370178074030010007c03800e), (234,0xd2839019e0c1057018003e00f), (292,0xf806402a00e2069), (305,0xf0066032015c0a804802000fe06e01800b804000e), (307,0x2e00f0066032015008003e81b80a0030), (357,0x2000fd07c83b01c20de05e02e414009d), (358,0x4001f20f0076038419e0c105e02e415c0a804801fc0f806e018008003e00e), (386,0x6cc1f80f805702a010007f037017807c030014008003e00e), (392,0x110078032015009001800a004000e), (415,0x7c03c01c80e1068833c17c0bc05702a815009004001fc0dc05e018008003e00e), (456,0x34a0fd07083781a00c1), (460,0xd986941f80e405d02b810007f037017807c030014808003e00e), (520,0xd986941f80f807202d815c08003f81f00dc05e01f00c005200e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38d0017c12ac005f02bb0017c104c005f01ab0017c11dc005f01010017c0414005f01790017c00bc012b02a3004ac0ab4012b07b9004ac111c012b0453004ac1434012b0533004ac14f4012b06db004ac15c4012b03e3004ac0ae4012b0491004ac081c012b01eb004ac1794012b028d004ac0d24012b03fd004ac1af4012b0403004ac1e74012b0391004ac13f4012b0229004ac0af4012b02bf004ac101c012b0033004ac00fc012b0111004ac0584012b0143004ac0614012b0137004ac0454012b056f004ac10a4012b056b004ac0534012b0645004ac05ac012b0177004ac0a44012b0663004ac1124012b009502564101e005e040783dc8101e0a3a0407836d8101e08a60407815c8101e0982040781808101e0a6e040783768101e0a82040782ff8101e0716040781e68101e079e040783ef804da080707b90201c14740807029d0201c08bc080702490201c04c40807013b0201c050c0807003f018840ff60a3a03fd822380ff6057603fd820980ff60bca03fd810380ff607c603fd824880ff602f203fd823880ff604e203fd81df80ff60ce603fd83b980ff603ca03fd80f080ff6053a03fd811680ff6045e03fd816680ff604ce03fd809d80ff6028603fd801f80c420693051d01a4c111c069302bb01a4c0f8c0693049101a4c11c4069307b901a4c0adc0693019301a4c0654069303a301a4c1dcc069306bd01a4c0794069301e10166407ae0a3a01eb8196807ae071a01eb815d807ae082601eb80d5807ae08ee01eb8080807ae020a01eb80bc807ae005e01eb8156807ae0f7201eb8223807ae08a601eb8286807ae0a6601eb829e807ae057201eb81d2807ae00d201eb80f580d26073e0349800380d26091a0349811480d2609fa0349808e80d2604560349815e80d26057e0349814880d2608920349825680d26007a034980a180d26030a03498027804da065b04470196c114c065b050d0196c14cc065b053d0196c0aec065b04130196c0ae4065b03a50196c12ec065b07830196c0e2c065b05070196c1504065b06c90196c14dc065b055b0196c14ac0a45004f83dc8013e0a3a004f836d8013e0ae2004f815d8013e07c6004f82238013e0956004f835e8013e02a2004f80848013e0c8a004f80b381a02007b064f001ec1924007b004f001ec00f409ad0291822380a4609f60291814880482045707b90115c04740457051d0115c0aec045702b90115c00d4045706db0115c114c0457004d0115c193c045701430115c05ec045701850115c05ac045700b50115c04dc045706450115c194c045707610115c0564045705990311408a60d7e022981bd808a6095602298283808a6071a07828090c1b6c024304530090c17dc0243034902ca4038600a600e18156803860f7200e1828e80386088e00e18229803860a1a00e18299803860a7a00e1815d80386082600e181f180386057200e181d2803860db600e18090803860b5e00e180ea8038601c202298198808a60aca022981be808a60706022982ba808a60a0e02298248808a6093a02298255808a6071a0229825d808a60716022982a0808a60a6e02298295808a60a46022982ad808a60006022980ee808a60bca02298184808a603be022981c3808a6022202298103808a605b202298113808a6099e02298065808a6068202298224808a609fa022983ce808a6053a022983d8808a6027601308113c147c044f05050113c1e6c0f55020782238081e0576020781f18081e0922020783d181e9203bf044700efc0aec03bf03e300efc124403bf047100efc09c403bf01df03b940776066201dd8001807760a3a01dd836d807760aca01dd82ba80776095601dd81c680776097601dd81c5807760a8201dd829b80776088e01dd8229807760a1a01dd8299807760a7a01dd81be807760a0e01dd8144807760eaa01dd802580776000e01dd82468077609fa01dd803180776099e01dd806580776089203408031c0aec00c704130031c0ae400c703a50031c111c00c704530031c12ac00c7038d0031c12ec00c7038b0031c150400c705370031c14ac00c705230031c156c00c705470031c1eac00c7006700b94012e0a3a004b82238012e0576004b81f18012e0922004b82388012e04e2004b80318012e052e06708001c1474000706db0001c1594000705750001c12ac0007038d0001c12ec0007038b0001c1504000705370001c111c000704530001c1434000705330001c14f40007037d0001c141c000705470001c1274000702bb0001c0f8c000704910001c11c4000707b90001c104c000702b90001c0adc000701dd0001c1794000703090001c1dcc000700330001c0a4c000705630001c153c000705730001c077c000703870001c0444000701990001c159c0007066f0001c1b64000702d90001c0a740007022d0001c08bc000707b50001c0dac0007035f0001c012c0007013b0001c000c040f01350103c199c040f01170103c00ec0e3901df815d8077e082601df815c8077e074a01df82238077e08a601df836d8077e0aca01df82ba8077e095601df81c68077e097601df81c58077e0a8201df829b8077e0a5601df82918077e0ab601df828f8077e0a0a01df81f18077e092201df82868077e0a6601df829e8077e06fa01df82838077e077e01df80f88077e03ee01df83d18077e068201df82a98077e05b201df80658077e0f36078080eec0adc03bb051d00eec0aec03bb041300eec0ae403bb03a500eec111c03bb045300eec1b6c03bb056500eec15d403bb04ab00eec0e3403bb04bb00eec0e2c03bb054100eec14dc03bb052b00eec148c03bb055b00eec147c03bb050500eec143403bb053300eec14f403bb037d00eec141c03bb054700eec127403bb03e300eec124403bb047100eec1ee403bb028900eec19c403bb075500eec0a5c03bb003500eec158c03bb054f00eec15cc03bb006300eec0e1c03bb019900eec159c03bb035700eec1b6403bb020b00eec081403bb07a300eec0a7403bb055700eec133c03bb02d900eec1ab40f2d) (ReplayFast.packedGroup 3 0x64100b0c152402c3029900b0c0a0404a50095828e802560db6009582238025608a600958286802560a660095829e8025606fa00958283802560a8e0095815d802560572009582b2802560aea0095825580256071a0095825d802560716009582a0802560a6e00958144802560eaa0095801a802560ac6009582a7802560ae60095820980256074a00958295802560a46009582ad802560a3e009582828025607c6009582488025608e2009583dc80256056e009580cc802560ce2009582b3802560db20095810280256053a00958267802560d6600958032805ca005f051d0017c014c005f02bb0017c104c005f00e10017c06ac005f04770017c0754005f032d0017c1464005f051d0017c0cb4005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16182488058605460161820a80586048a0161810d805860a9a016182ea805860bd60161830c80586076e0161811f8058607de0161831d80586092a016182f0805860a0201618140805860406016181cd805860c2601618159815fa015b017b0056c02b402c3038900b0c0a8c02c3035100b0c16ac02c300b500b0c05bc02c3075d00b0c15fc02c3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x161815d8058608260161815c80586074a016182238058608a60161825d805860716016182a0805860a6e01618295805860a46016182ad805860a3e016182828058607c6) (ReplayFast.packedGroup 0 0x58600ce))))))
def a7 : List (Nat × Nat) := [(1,0x7f03c01c80e1067830417c08103f01b80bc030017808003e00e), (23,0x1fc0f0077839017c07f03000c004001f), (30,0x4b80dc05a02b00f806e03001780b404400e), (37,0x3f81f20f0072038419e0c105f02a40fc06e01800bc04000e), (39,0x38185f81f00f004001fc0fa06e03480f806e02d), (49,0x74036286941c806e02f00f806002f016808003e00e), (74,0x1fc0f007203841bc0c105f02a410207e03c81b806002f010007c02200e), (86,0xddc6c509783f81f80ea070833417408003f01b80d806b02f80f805a02a), (112,0x1fc0f0077839017c06002f00c004001f), (144,0x69417405a02b00e806c033), (176,0x1bb8d8a1a509783b01d40e106d834019e0cd06483181820be05d82b815806e03601ac0be03e015008003e00e), (238,0x7f03c01c80e1067830417c0ae05481f80dc05e018008003e00e), (239,0xd283f81f20e4070830417c0ad03f01b80bc02f014808003e00e), (259,0x34a0e4070833c182091), (275,0x6ee36296980dc05e01f00bc052025010007c02200e), (276,0xd360fc03f81f00be01f), (277,0x1e80f004001fc0fa06e02d015807c03b01800bc05a00e), (328,0x6941740b302d0158074033), (406,0x6ee0d281fc0be01f), (420,0x741078038419e0c105f02b815a0a804802040fe06e018008003e00e), (513,0xf807803901c20d106782a012008003701680ac03e01800bc04000e), (515,0x7802a010007f037017c06002c014008003e00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x135819e804d6006a01358283804d60d4a013582a3804d60316013583be8158a01ef02ad007bc0aec01ef0413007bc111c01ef04fb007bc07b401ef01c3007bc112c01ef043d007bc116401ef042f007bc176c01ef027d007bc18cc01ef00ed007bc060c01ef03b1007bc05ac0c59002983dc800a60a3a0029815c800a6074a0029836d800a606e60029818e800a606f6002981c2800a606d2002981ae800a600c200298352800a6021e002980a5804e2003b02bf000ec0aec003b0413000ec0ae4003b03a5000ec111c003b0453000ec14bc003b0527000ec1574003b0521000ec0b3c003b0509000ec142c003b02d1000ec0b54003b02d7000ec147c003b055b000ec148c003b052b000ec03dc003b0449000ec106c003b050f000ec060c003b018b000ec18cc003b063d000ec1a54003b001d0014c0084005300290240403de088e00f78229803de057600f78209803de057200f781d2803de0a3e00f782ad803de0a4600f78295803de038200f78238803de0a5e00f78293803de0aba00f7827d803de0a7200f780f6803de02d600f78305803de0c5a00f78308803de030600f780c5803de07f200f78319803de0c7a00f782aa803de0d2a00f78015803de004e00f7800b8135a01c302bb0070c104c01c303e30070c111c01c30445034c4032e0f7200cb828e8032e088e00cb82298032e0a5e00cb815d8032e082600cb815c8032e074a00cb803b8032e002a00cb82928032e062e00cb818a8032e0eaa00cb818e8032e0ab600cb829b8032e0a3e00cb82a08032e0a0a00cb81c58032e0fbe00cb83ab8032e01da00cb80c581bca005f00530017c0ab4005f07b90017c1474005f02bb0017c104c005f03e30017c0ae4005f03a50017c1b6c005f04530017c111c005f00e10017c0a8c005f01ab0017c11dc005f01d50017c00bc019703310065c1594019703830065c15d4019704910065c081c019704ab0065c0b640197038d0065c12ec0197038b0065c1504019705370065c14ac019705230065c156c0197016d0065c0c24019700010065c03dc019704cf0065c032c026b0341009ac1124026b04fd009ac13fc026b079d009ac0a74026b022f009ac1ec4026b013b03b3403de055a00f7828e803de057600f78209803de035600f7823b803de02da00f78000803de088e00f78229803de0a1a00f78299803de0a7a00f781be803de0a0e00f782a3803de057200f78184803de006600f782b1803de0bca00f781d2803de0db600f782b2803de0aea00f78255803de071a00f7825d803de071600f782a0803de0a6e00f78295803de0a4600f782ad803de0a3e00f78282803de040e00f7816c803de07c600f78248803de066200f78151803de0f7200f783cd803de005a00f781c3803de022200f7801b803de053a00f7807b804d601f2013583ce804d60722013581b5804d606be0135827e804d60712013583b7804d602860135809b804d6022a013582b6804d60e3a01358214804d608720135821d804d60076013582e0804d6022e0135824b804d60a9201358108804d604720135830c804d60eea013581f2804d60a060135809a8057e078a063a809ac09f4026b061b009ac0e4c026b02af02bc4045e05460117820a8045e04a6011782a68045e0502011781db818ea006f07b9001bc1bfc0261002d828e800b6088e002d815d800b607c6002d8248800b608e2002d8138800b6006e07728000c1474000304470000c114c0003050d0000c14cc0003053d0000c0df4000305070000c151c000302bb0000c0ae4000303090000c00cc000305630000c104c000305e50000c0e94000306db0000c1594000305750000c12ac0003038d0000c12ec0003038b0000c1504000305370000c14ac000305230000c156c000301ab0000c081c000302d90000c0f8c000304910000c0cc4000302a30000c11c4000302b70000c1dcc000302930000c045c0003002d0000c133c000300cb0000c0d04000304490000c07c4000301ef0000c13f4000304ff0000c0e1c000305530000c1e740003015f0000c0004026b029d009ac15dc0c71011781498045e056e0117828e8045e0db6011782a78045e0ae6011781848045e0576011782098045e0572011781d28045e088e011782298045e0aca011782ba8045e0956011781c68045e0976011781c58045e0a820117829b8045e0a56011782918045e0ab60117828f8045e0a0a011781f18045e0922011781988045e0f720117801b8045e070e011780888045e0332011782b38045e0db20117814e8045e045a011781178045e0dfe011781b58045e06be0117809a8045e0d5e0117808b805be0076071c801bc0a4c006f0309001bc1474006f02bb001bc104c006f02b9001bc0e94006f0447001bc114c006f06db001bc1594006f0575001bc12ac006f038d001bc12ec006f038b001bc1504006f0537001bc14ac006f0523001bc156c006f051f001bc1414006f0331001bc1ee4006f03e3001bc19cc006f01f1001bc08bc006f0341001bc0d7c006f003700b7c044c0d5d016d828e805b60356016d8103805b605b2016d815d805b60826016d823b805b60662016d8151805b6055a016d8223805b60096016d81c3805b6012a016d8003805b6091a016d827e805b602da016f8267805be0196016f822480d0202db07b900b6c147402db06db00b6c159402db057500b6c12ac02db038d00b6c12ec02db038b00b6c150402db053700b6c0a2402db075500b6c0ab402db02bb00b6c104c02db01ab00b6c11dc02db033100b6c012c02db02a300b6c081c02db02d900b6c0e1c02db009500b6c001c02db038900b6c047402db044700b6c114c02db050d00b6c14cc02db053d00b6c0df402db050700b6c151c02db02b900b6c00d402db056300b6c070402db017300b6c019402db014300b6c1b1c02db07b500b6c04dc02db067d00b6c0d7c02db029d00b6c042402db036b00b6c15a402db071d00b6c10a402db043100b6c014402db05b700b6c02b402db016100b6c152402db016d00b7c0f040afd) (ReplayFast.packedGroup 4 0x29828e800a6088e0029815d800a607c600298248800a6051e00298238800a6055a002983dc800a60572002981d2800a60db6002980e0800a6043a002981ab800a6033a00298246800a609fa00298014805b60192016d8067805b601ee016d8030805b600ee016d809a805b601c2016d814e805b6046a016d811b805b602da016f8224805be066e016f819e805be0672016f819a805be0666016f8352805be021e016f80a5804e202db07b900b6c147402db03b100b6c0d3402db034300b6c052c02db010f026f404d605920135822480b1a01ef030f007bc112406190029828e800a608e200298147800a6088e0029815d800a607c600298248800a6043a002981ab800a6091a0029827e800a6057e002980ce800a60572002980e0800a6051200298156800a60826002981d2800a601960029800e800a6088a00298070800a6053a0029811a800a6046e00298014803de01ee01358224804d6026a016d820d805b60306016d80c6805b60316016d8319805b60c7a016d80af805b60a26016d8347805b60c8e016d8321805b60776016d81c9805b6073604d680afc1ee402bf051d00afc111c02bf045300afc143402bf053300afc14fc02bf054500afc046c02bf010f009c404d6088e01358229804d60a1a01358299804d60a7a0135815c804d6074a0135836d804d60576013581b8804d606360135835e804d606f2013581b3804d606b6))
def a8 : List (Nat × Nat) := [(0,0x7f03c01c80e106082f815c0a804081f80dc05f018008003e00e), (14,0xd986941f80f8067030417c0b0054828012008003f81b80bc03e010007c02000e), (20,0x3c01de0e407083381820be05782a40fe05e018808003e00e), (22,0x3f81f20f0070837819e0c105f02b815a0a803f01b807c011), (23,0xfe07803bc1c80be03000c004001f), (27,0x2aa03c010006e034014007c030017808002200e), (101,0x3f01e00ce05602000fe06e02f00f8062028010007c02200e), (112,0x6941c80d005802bc140091), (123,0x1b305600e806c02c), (139,0x6ee36284781f40e106d833419405f01f008003e00e), (154,0x1b304800e806c010), (175,0xd38170078033019008003e81e40dc050)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f8224805be02de017780bb806260a0a01898257806260a26018981b8806260836018980c68057a02ef07b900bbc147402ef02bb00bbc104c02ef02b900bbc0e9402ef045300bbc111c02ef051f00bbc13e402ef055b00bbc148c02ef052b00bbc14dc02ef054100bbc0e2c02ef04bb00bbc0e3402ef04ab00bbc1af402ef041b00bbc043c02ef018d026f405be0f72016f81c2805be07f6016f81ae805be0c5e016f8087805be031a04de8015c1474005704470015c1234005704fd0015c0afc005702b90015c0aec005701c10015c1f94005703e30015c104c005703a50015c114c0057052f0015c149c0057055d0015c1484005707f50015c123c0057019d0015c16bc005700e10015c0a74005702790015c11c4005702ad0015c1434005705330015c14f4005701550015c13ec005701ed0015c070c0057060b0015c112c0057043d0015c1694005705e30015c1164005705ab0015c09d4005702a50015c10bc005706910015c176c005704970015c09f40057029f0015c05bc0057016b0015c18b4005701890015c060c005704550015c18c40057002b00bbc152c02ef04d700bbc00440a29016f828e805be0576016f815c805be006a016f83dc805be074a016f836d805be06e6016f81bd805be070a016f81b4805be06ba016f8008805be021e016f82cd805be08da016f826f805be02e2016f8071816020047002f0011c014c004707b90011c1474004702bb0011c104c0047002300b7c146402df04bb00b7c0e2c02df054100b7c14dc02df016f00bbc11dc02ef032b00bbc01bc02ef006d03aa405be00a6016f8017805be0046016f828c805be06ee016f8147805be0a3a016f8238805be055a016f83dc805be0576016f8209805be07c6016f8223805be0572016f82d7805be06de016f80b6805be0bca016f8181805be0066016f803d805be05a6016f8247805be088a016f8342805be0746016f814e805be01da016f8064805be019e016f81a5805be0676016f8100805be03a2016f8224805be0d36016f83db805be0c16016f82fc805be09fa016f80fc805be04d6048c80b6c146402db04bb00b6c0e2c02db054100b6c14dc02db037700b6c0a3c02db051d00b6c11c402db028500b6c1ee402db02bb00b6c104c02db03e300b6c111c02db02b900b6c0a2402db075500b6c00d402db007700b6c0b4c02db048f00b6c111402db00e100b6c067402db029d00b6c03b402db00c900b6c033c02db034b00b6c0cec02db01ed00b6c070c02db077b00b6c182c02db044b00b6c068c02db01fb022e403b6057600ed8209803b6057200ed81d2803b6088e00ed8229803b6097600ed81c5803b60a8200ed829b803b60a5600ed8291803b60ab600ed8286803b60a6600ed829e803b60a0e00ed836d803b60f5600ed8076805b60306016d8323805b60c86016d8317805b60c5a016d81ec805b60772016d81e3805b607c205a28011c1ee40047051d0011c0aec004704130011c008c02db047700b6c081c02db007300b6c01ac02db02c500b6c01ec05e9006b83dc801ae00de006a809cc0cbc0273006f0183401ce0f720073828e801ce05760073815c801ce0512007380e0801ce00d600738162801ce00ee030a8035c1ee400d7051d0035c01cc00d7006d03a9400a6063a00298197800a600d602d68011c1474004704470011c0aec004703e30011c12440047028f0011c11c4004702ad0011c1ee4004704130011c0ae4004703a50011c1b6c004705af0011c00a4004705e50011c0eb4004703bf0011c0e8c0047048d0011c13f400470023009cc0324027300cf009cc095c027300a9009cc01ec02730049009cc04d402730685009cc0a7402730235009cc08dc0273013900b6c112402db033700b6c0ce402db033500b6c0ccc02db011b00b6c1a9402db014b026d404e60f720139828e804e60762013981a2804e602960139808d804e2015302f90054c112405ed0023828e8008e051e002382238008e0576002381f18008e0922002382098008e0052002382f28008e077e002382388008e075a002382468008e09fa0023815e8008e0746002381468008e055a002383dc8008e002a0023800f8008e088a002383428008e053a0023811a8008e046e002381248008e004600a98100802a603a200a98224802a6089600a98219802a608b200a9821c802a60c2600a98140802a60c7a00a98375802a6027a00a980c1802a607f600a9809c802a6083600a9808d80d9a004707b90011c1474004700230054c009c0153016d0054c046c015304db0054c04f40153014b0054c06340153063d0054c0ec4015300a90316405b606c2016d81a2805b60942016d81b1805b60a0a00168013c1ee4004f051d0013c0ae4004f03a50013c1b6c004f02ff0013c0c04004f02fd0013c0bec004f011b0013c1a94004f014b009c4008e088e002382298008e0a1a002382998008e0a7a0023815c8008e074a0023836d8008e0576002381b98008e0d7e002381bd8008e060e002381b48008e06ba002381a78008e0a0e002380198008e0d4a002382a38008e0316002383bc8158a003f0471000fc0aec003f0413000fc0ae4003f03a5000fc111c003f0453000fc14bc003f0527000fc1574003f0521000fc0b3c003f0509000fc142c003f02d1000fc0b54003f02d7000fc147c003f055b000fc148c003f052b000fc005c003f0539000fc04d4003f0201000fc1124003f0151000fc182c003f05bb000fc1bac003f0461000fc0fe4003f001f0011c15640047002500104005e0572001781d28005e0db6001782298005e02d6001783168005e0306001780c58005e0c660017831e8005e0d2a001780158005e004e001780118005e09ae0017800b81672002b07b9000ac1474002b0447000ac114c002b052f000ac0aec002b0413000ac0ae4002b03a5000ac01ec002b001500b6c0bfc02db04c100b6c14a402db030100b6c0c1c02db053700b6c156c02db054100b6c147c02db038b00b6c141402db07df00b6c1d5c02db00ed00b6c062c0de5) (ReplayFast.packedGroup 3 0x3a50015c111c005704530015c14bc005705270015c1574005705210015c1fd40057028f0015c0f8c0057048f0015c16bc005700e10015c08dc005702350015c11c4005707b90015c1b6c005701c10015c0874005703570015c1f940057048d0015c01840057005b0015c0154005704fd0015c0af4005702bf0015c0e3c005702550015c00ac02df00c900b7c033c02df015500b7c17dc02df044900b7c0cdc02df001100b7c00340b19002b828e800ae088e002b8246800ae09fa002b815c800ae0576002b80e0800ae0fca002b81f1800ae0826002b81d2800ae08a6002b8297800ae0a4e002b82ae800ae0a42002b83fa800ae091e002b80ce800ae0b5e002b8070800ae053a002b8156800ae0056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5582578015609560055828280156071a0055828f801560976005582ad80156071600558291801560a820055829b814aa0057051d0015c0aec005704130015c0ae40057) (ReplayFast.packedGroup 0 0x55815d8015608260055815c80156074a0055822980156088e005581b9801560d7e))))
def a9 : List (Nat × Nat) := [(10,0x3f01e00ce05402000fe06e02f00f806202c010007c02200e), (11,0xaa81a504001fc0fa06e02f015009e03e01d808003e00e), (15,0x1b30d283f01f00ce06082f81600ad054028012008003f81b80bc03e010007c02000e), (17,0x3f81e00ef07202f80fe06002f008003e00e), (19,0xf006703301900a804001f40dc06802f014005000e), (20,0x1f80ae05602400f8031), (21,0x3f81e00ef072038419c0c105f02a40fe05e018808003e00f), (42,0x34a0fc06701f003e00f), (53,0x78024006202f), (57,0xf005702a4120031), (84,0x1b305400e806c028), (118,0xddc1a504001fc0dc06402f01500a004f01f008003e00e), (156,0x1f80ae05401f00e2031), (182,0xfe07803901c00c105f02bc15207f03701800bc04f018808003e00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1758081805d601fe0175828b805d6082a054a8071c139401c7051d0071c0aec01c704130071c0ae401c703a50071c00bc01c7055f0071c023401c704470071c114c01c705230071c14ac01c705370071c150401c7038b0071c14bc01c705270071c158401c7051f0071c141401c702eb0071c0ba401c707b90071c065c01c702ad0071c0f8c01c700530071c09e401c704d50071c142401c706790071c11ec01c700e10071c0a7401c702350071c08dc01c702e70071c0b9401c701750071c179401c702db0071c044c01c701310071c051401c7014b0071c05dc01c702f10071c1d0401c700bd0071c030401c702e30071c0b8401c701d10071c1a6c01c7044b0071c10cc01c701c70071c116401c7044d0071c140c01c7043b0071c185401c704510071c06fc01c700e302a5405de0a3a01778223805de057601778209805de0bca017781f1805de0cf2017783dc805de09ca017780cb805de055a017780bb80626017a018980608062605c6018981708062603a20189834d806260896018983ca806260866045880bbc0b6c02ef04e500bbc147402ef02bb00bbc104c02ef02b900bbc0e9402ef055f00bbc023402ef044700bbc114c02ef052f00bbc149c02ef056100bbc1ee402ef04ed00bbc13bc02ef066100bbc0bbc02ef02e300bbc1aec02ef04490383405d60a3a0175815d805d607c601758223805d60cf201758272805d608260175815c805d6074a017582af805d6011a01758229805d60a4601758295805d60a6e017582a0805d6071601758297805d60a4e017582b0805d60a3e01758282805d60f72017580cb805d6055a01758144805d60eca0175808f805d60266017580a2805d602960175806e805d60dae017580b780bc201bb02eb006ec0ab401bb0413006ec0f8c01bb00bd006ec030401bb02e3006ec0b8401bb01c3006ec112c01bb043d006ec075c01bb0459006ec113401bb0501006ec10c401bb019f006ec19ec01bb05f3006ec037402eb01bb028b405be0576016f8209805be088e016f8229805be0a5e016f8293805be0572016f81d2805be0ac2016f8272805be0cae016f8330805be09d6016f8057805be016e016f8170805be05c6016f825f805be0892016f804d805be0e0e02ee8046c1ee4011b051d0046c01e4011b007503b24014e05d6005381748014e0f720053828e8014e0576005381f18014e0572005381d28014e0db6005382238014e00560053833c8014e08f6005380708014e053a0053811a8014e046e005381738014e05ca005383528014e0296005380998014e02620053823c8014e079e0053808f8014e02260053808581ada0057051d0015c111c005704530015c0aec005704130015c0ae4005703a50015c157c005705230015c14ac005705370015c15040057038b0015c12ec0057038d0015c14bc005705270015c1584005702e90015c1ee4005706db0015c15c4005702c10015c00ac00a700f30029c0a3400a707650029c00cc00a707b10029c03ac00a7013b0029c190c00a701330029c04c400a703dd0029c043400a7056f0029c10a40ad5002f815d800be0826002f81f1800be088e002f8241800be0936002f825181a22005707b90015c1474005704470015c114c0057052f0015c149c005706db0015c15c4005702bb0015c104c005703e30015c0ae4005703a50015c157c005702e90015c0b04005705610015c0b74005705230015c03cc0057051f0015c14ac005705050015c14dc005706b30015c1504005700eb0015c04ec0057038b0015c191c005701330015c04c4005704bb0015c0464005703d50015c1a040719000d828e800360576000d8209800360db6000d822980036088e000d802980036005e000d8006800ae0aca002b81c1800ae0aea002b8255800ae071a002b825d800ae0716002b82a0800ae0a6e002b8011800ae08ee002b8103800ae00d6052c8011c1474004702bb0011c104c004702b90011c0e94004704470011c114c004706db0011c1594004705750011c12ac0047038d0011c12ec0047038b0011c1504004705370011c14ac004705230011c156c0047051f0011c1414004703e30011c12440047037d0011c0a3c004704710011c0ab4004707b90011c16bc004701ab0011c0dd4004704af0011c0044004705e50011c0c24004703ad0011c0efc0047007b0011c0e24004703870011c0b64004701990011c03840047029d0011c08d4004702370011c0dac0047035f0011c057c0047014b03524004606ea0011828e800460db6001182b2800460aea0011825580046071a0011825d800460716001182a0800460a6e00118223800460576001181f1800460922001181be80046051e00118238800460f720011815c80046074a0011814480046043a001181ab800460eaa001181c38004607120011803b8004603320011816c8004601c20011814e80046046a0011811b8004606d6001181af8004602be001180a581a92001b002f0006c014c001b051d0006c0aec001b04130006c0034002301ab0008c0404002301050008c0cb4002304770008c05e4002305190008c081c00d5000d8029800360a3a000d815d800360826000d801180036001a0011823b80752001b00230006c00bc001b028f0006c1474001b00530006c11c4001b02ad0006c1ee4001b02bb0006c104c001b02b90006c0e94001b04470006c114c001b052f0006c149c001b055d0006c1484001b03e30006c1b6c001b05af0006c1fd4001b03e90006c123c001b00e10006c0a74001b02350006c00ac001b05e50006c2014001b03ad0006c0efc001b03a30006c1234001b04fd0006c0af4001b00550006c016c001b011b0006c136c001b013d0006c0634001b008d0006c0324001b00cf0006c0554001b05f70006c1124001b03370006c0044001b000d02c64023600aa008d815e802360c5e008d8316802360566008d80ba8023602aa008d81008023603a2008d8224802360c26008d820d802360502008d819e80236011a0630802dc0d8400b704a1002dc1414095d) (ReplayFast.packedGroup 4 0x189828e806260576018981f180626088e0189833c8062609c60189807080626053a0189828c806260976018981c5806260a820189829b8062608a601898286806260a660189829e8062606ee01898283806260f0a01898209806260946018983dc80626032e0189815c806260512018983aa80626006a01898085806260296018980c6806260c8e018983218062602ea0189805e806260182018981a5806260676018983c4806260f0e018980de8125202eb02b900bac0e9402eb06db00bac18bc02eb062d00bac0ee402eb03d900bac0f8402eb03c702d14042e053a010b828e8042e088e010b82298042e0a1a010b82998042e0a7a010b81bb8042e0a0e010b82a38042e0a36010b83dc8042e0db6010b82b88042e0576010b81f18042e0266010b80988042e023e010b808c8042e06ca010b83408042e0466010b808580d6201d705190075c12ec01d7038b0075c150401d705370075c147401d704470075c114c01d7050d0075c14cc01d7053d0075c0ddc01d705070075c151c01d7051b0075c1ee401d706db0075c15c401d702b90075c0b4c01d704d10075c1ed401d700eb00bac04ec02eb064700bac190c02eb013300bac04c402eb03d500bac0f3c02eb03dd00bac15ac02eb042902b74038e0a3a00e3815d8038e082600e3815c8038e074a00e382298038e088e00e380178038e0abe00e381748038e05d600e382918038e0a5600e3829b8038e0a8200e381c58038e01c6))
def a10 : List (Nat × Nat) := [(6,0x7f03c01de0e405f018004001f), (8,0x1fc0f0072038419c0c105f02bc15207e037017806200e), (17,0x3f81e00ef072038419c0c105f01f806201f), (21,0x78039019c09e04802000dc05e018008003c00e), (23,0x1a507082f815e09f), (41,0x1e00e4070833815e09e04001fc0dc05e018008003c00e), (45,0xce066013003e00f), (70,0x2e883c0082031), (110,0x6b12aa05381de0e405f02c015e0a9052827812208e03f81780a004f024810407e01e), (113,0x3c01de0e407083381800be05781fc04001e), (117,0x7803901c009004001b80c005e02780c004000e), (133,0x2e00f00700344122080037018006002d), (183,0x6942800fd060027810003e01800b404001e), (186,0x6942fc08003f81b80c805e02a012c08e03e), (187,0xa003f41e00ef072030017c0af054027812208e03f814004001e), (196,0x3c01c80e005f02bc15209f04881fc0dc060027810406000e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8182f2802060cde008181df8020605e2008182468020605de0081808d8020609fa0081826d80206057a008180a38020602fe008180c6802060cfe00818072802060a2e0081804e80206082a00818171802060a96008182248020602d20081817080206011206508030c0bac00c3051d0030c111c00c304530030c0aec00c304130030c0ae400c303a50030c157c00c305230030c14ac00c305370030c150400c3038b0030c030400c304b90030c0f8c00c304910030c11c400c307b90030c14bc00c305290030c1d9400c3021d0030c0d5c00c300610040c0bbc010302f10040c12340103010f0040c13f4010304df0040c0af4010301650040c05fc0103018d0040c03940103009d0040c0b8c010304490040c0b84010300890040c020401f70651007dc199401f70169007dc03ec01fb054b007ec10540a2d00e5815e80396018200e58373803960c5a00e5820d8039602a200e580a78039602d200e580b58039608920120806fc1ee401bf051d006fc01ec01bf007703b2402960a3a00a582d7802960f3200a581748029605d600a582238029608a600a5815d80296082600a5815c80296074a00a582af802960a4600a58295802960a6e00a582a080296071600a5806080296097600a581c6802960a5e00a58293802960ac200a5828f802960a0a00a5825c8029607c600a5824880296099200a5823880296055a00a583dc802960db600a582b88029600a600a5813c8029609aa00a582848029601c200a5814e80296046a00a5811b8029605ce00a5817280296014600a582f28029605b600a5833780296077e00a5801980296022600a58178802960eda00a582468029605de00a5808d80296096e00a580b28029602fe00a5809f8029609fa00a5815e8029601ca00a5804e8029605c600a581008029603a200a58224802960c1600a582258029605c200a5814980296050e00a5821980296011200a58333802960ad600a582bd8029601be0664804ec0294013b009d007ec194401fb0655007ec053c01fb00fd007fc145c01ff041502a540396018200e5828e80396057200e581d2803960db600e58373803960c5a00e583e080396029e00e580b48039602ce05a28051c1474014707990051c0b9c014704470051c114c014702bb0051c104c014702b90051c0e940147055f0051c148c0147052b0051c14dc014705410051c0e2c014704bb0051c0e34014702eb0051c12e4014703e30051c1244014704c90051c11c4014707b90051c0a240147021d0051c0d5c014707650051c0bbc014702f10051c0f6c0147048d0051c043c014701650051c051c0147017f0051c05040147018d0051c13f4014702bd0051c0afc014700e30051c028c01cb04490072c0b8401cb00890072c020401cb06510072c199401cb01690072c03ec01cb054b0072c10540a2d00a3825c8028e0a3a00a382238028e08a600a3815d8028e082600a3815c8028e074a00a382af8028e0a4600a382958028e0a6e00a382a08028e071600a3825d8028e071a00a381448028e0eca00a380718028e0f7200a380878028e023e00a382648028e05c600a3827d8028e014a00a3805180396013a00e580f6803960ca200e58329803960caa00e58325803960eee00e580ad8039601ca00ff8139818d201c7051d0071c1b6c01c705710071c0aec01c703e30071c111c01c7062d0071c1f0401c70167034040306020600c1807f803060a2e00c1820a8152a017b07b9005ec1474017b04e5005ec038c017b02ed005ec1464017b036f005ec12ec017b038b005ec1504017b0537005ec02f4018300790060c01d40ea900bd828e802f6057600bd8209802f6057200bd81d2802f6088e00bd8229802f60a3200bd825d802f6071600bd82a0802f60a6e00bd8295802f60a4600bd82ad802f60a3e00bd8282802f607c600bd8251802f60f7200bd8272802f6032e00bd8156802f6031200bd826a802f605a600bd8271802f60f6600bd833c802f601c200bd814e802f6033e00bd82f2802f6060600bd80cc802f6028a00bd8047802f6017a00c180608068e069601a3819d8068e03a201a383f68068e0d3601a382258068e0bf201a382198068e086a04588047c1474011f02bb0047c104c011f02b90047c0e94011f04470047c114c011f05190047c12ec011f038b0047c1504011f05370047c14ac011f05230047c156c011f04e50047c1ee4011f07410047c13b4011f04ef0047c1984011f03810047c0dfc011f034b0047c023c0347070700d1c11240675019f828e8067e0576019f81f18067e088e019f833c8067e09c6019f80708067e0a32019f825d8067e0716019f82a08067e0a6e019f82098067e0946019f83dc8067e09ca019f80cb8067e0512019f83aa8067e0216019f80a28067e033e01a3805e8068e018201a381a58068e067601a383c48068e0f0e01a380de81252033f051900cfc12ec033f038b00cfc1504033f053700cfc0a24033f075500cfc0aec033f041300cfc0ae4033f03a500cfc111c033f045300cfc14ac033f052300cfc156c033f03e300cfc128c033f04e500cfc195c033f04eb00cfc02dc033f00bf00cfc0cec033f055700cfc06f40f110189828e80626088e01898229806260a1a01898299806260a7a018981bb806260a0e0189828c806260f0a0189815d8062607c601898209806260946018983dc80626032e01898156806260572018980758062609c6018983d9806260cf20189807080626053a018980c48067e0bca019f81818067e0066019f80cc8067e0296019f80c68067e0c8e019f83218067e02ea019f805e8067e0182019f81a58067e0676019f80e88067e0fda019f834d8067e0896019f82fc8067e0866019f821a811620333051d00ccc0aec033302b900ccc00cc0333029d00ccc111c0333045300ccc14340333053300ccc14f40333037700ccc141c0333054700ccc146c033307b900ccc1b6c0333057100ccc04c40333010d00ccc044c0333056b00ccc0d640333042900ccc08cc0333056f00ccc11e406c9) (ReplayFast.packedGroup 3 0x81815c80206074a008182238020608a60081828c802060976008181c5802060a820081829b802060a5600818291802060ab60081828f802060a0a008181698020609aa00ea8024c1474009302bb0024c104c009304470024c0e8c0093019d02f24010e0b5e0043828e8010e0576004382098010e0992004381568010e0f72004382238010e08a6004382978010e0a4e004381f18010e0572004381d28010e0922004383cc8010e0abe004381748010e0972004381758010e0ac2004382918010e0a3e004382958010e0a6e004382a08010e0716004380608010e014a0043806f8010e0a12004380708010e053a0043811a8010e046e004381738010e05ca004380308010e0512004380248010e0086))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4382298010e0a1a004382998010e0a7a0043815d8010e0826004381f18010e017a004382648010e008600a581768029606ee00a5828c8029606de00a58249802960a0e00a5825d802960f0a00a581c5802960a8200a5829b80296009200a580448029605a600a580408029600f600a5803b81d52011307a903d3402060a3a0081815d802060826) (ReplayFast.packedGroup 0 0x4382d78010e001a004381568010e0f720043828e8010e088e))))
def a11 : List (Nat × Nat) := [(33,0xfe07803bc1c80ce05f01fc0c0020), (36,0x7803901820be058028010207f), (48,0x7803901c20c105f02c013c07f037014009e04d02480c405001e), (64,0x3c01c80e004802000dc06002f013c060020), (68,0x3f81e00e4070030417c0b0057828013e091), (71,0xa003c01c00c004001b80c005001f00c0052020), (78,0x1ac42fc17c04001fc0fa07903701b00bc05402680fc076033), (81,0xfe07803901c20cc06082f815e0a904701fc0dc05e028012406001e), (96,0x6b103f817c0a804f), (111,0x2e883c0062011), (113,0x7030bf03c010007f03e81e40dc05e02800f806002d), (114,0x35886cc34a17e04001fc0fa079037015009e03e), (204,0xb803c01c80e0068824410007f0370180060029)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4470026c157c009b02df0026c0bac009b05230026c1c3c009b052b0026c14dc009b05410026c0e2c009b04bb0026c0e34009b00a50026c11ec009b02310026c1e94009b00fd0026c0134016702890059c00cc016700ff0059c1794016701630059c0364016700d50059c036c016701450059c05f4016701870059c0794016701d90059c078c016701e10059c17a4016700990059c0ad4016707250059c035c016706450059c0ed4016705170059c1054016700e70059c03ec016700b300a0c184c0283040b00a0c1364028305ad00a0c116c028301a500a0c13d40c0500fb8235803ee0baa00fb8121816fa01cf043902d3402ce0a3a00b38223802ce08a600b3815d802ce082600b3815c802ce074a00b382af802ce0a4600b38295802ce0a6e00b382a0802ce071600b38175802ce0a9600b381e2802ce097600b381c6802ce0a5e00b38293802ce0ac200b3828f802ce0a0a00b3816f802ce00e200b38156802ce0f7200b3836d802ce0ae200b381f1802ce05c600b380598039e0c8200e783538039e0eba00e781ef8039e0a0200e78073803ee0ade00fb8173803ee087600fb8126803ee0b620614806bc0ad401af051d006bc111c01af0453006bc0aec01af0413006bc0ae401af03a5006bc157c01af0523006bc14ac01af0537006bc150401af038b006bc0bac01af02b3006bc0f0c01af016b006bc152c01af02e3006bc184c01af04a7006bc107401af05bf006bc090c0ba9009981398026605120099828e80266088e0099822980266057600998209802660572009981d2802660abe00998291802660a560099829b802660a82009981c5802660976009981c6802660956009983dc8026609ca009980cb8026607c600998178802660db20099838a8026604a2009981368026602220099804c8035e0baa00d783338035e054200d782028035e050e00d783328035e0b8600fa8026c1474009b02ad0026c1ee4009b04e50026c065c009b02bb0026c104c009b04770026c01c4009b02df0026c0294009b03e30026c111c009b047b0026c1e94009b02310026c114c009b02b90026c0e94009b055f0026c148c009b052b0026c14dc009b05410026c0e2c009b04bb0026c0e34009b052f0026c149c009b05610026c147c009b05050026c1d24009b06db0026c15c4009b05290026c1d94009b01c10026c1384009b01cd0026c0724009b01cb0026c00d4009b00bd0026c09dc009b00d70026c0514009b01870026c1bdc009b013f0026c0ad4009b00b90026c0474009b064b0026c0a2c009b03970026c01340283005100a0c1404028302e300a0c15bc028303f100a0c06a40283043900a0c183c0c25013f828e804fe0576013f815c804fe006a013f8118804fe07c6013f8223804fe08f6013f8229804fe0826013f81d2804fe0abe013f8291804fe0a56013f829b804fe0a82013f81c5804fe0976013f81c6804fe0956013f8175804fe08ee013f8272804fe00e2013f83dc804fe032e013f83a4804fe093a013f8156804fe05e2013f807d804fe0db2013f8322804fe0e2a013f8128804fe0786013f8385804fe0a96013f8087804fe05ce013f810d804fe0206013f823f804fe086a013f821881162021f051d0087c111c021f04530087c0aec021f04130087c0ae4021f03a50087c157c021f05230087c14ac021f05370087c1504021f038b0087c12ec021f038d0087c1ee4021f06db0087c15c4021f03e30087c03d4021f00e70087c0b94021f01370087c139c021f01090087c084c0ad50103824e8040e0576010381f18040e088e0103823d8040e0462010382ea8040e03620103810d8040e09b2010383008040e047e04f4807ec1ee401fb04e5007ec065c01fb051d007ec0aec01fb0413007ec111c01fb00fd0081c0a24020705e50081c0764020701e10081c03fc020701870081c18bc0207062d0081c043c0207014500814043e0566010f828e8043e088e010f82298043e0576010f82098043e0572010f81d28043e0abe010f82918043e0a56010f829b8043e0a82010f81c58043e05d6010f83dc8043e09ca010f80cb8043e056a010f83e38043e02d2010f81718043e0a96010f83098043e083a010f82538043e0baa010f8121816fa0207051d0081c0aec020702b90081c00cc020704470081c114c020704130081c0e940207055f0081c148c0207052b0081c14dc020705410081c0e2c020704bb0081c0e34020704ab0081c1ee4020706db0081c15c4020703e30081c0bc4020706d90081c1c54020707390081c05340207056f0081c10a40ad500ff8223803fe08a600ff815d803fe082600ff815c803fe074a00ff82af803fe0a4600ff8295803fe0a6e00ff82a0803fe071600ff825d803fe071a00ff8255803fe0a5e00ff8293803fe0ac200ff8272803fe07c600ff83a0803fe0cc200ff8178803fe013200ff838a81b6201fb051d007ec111c01fb0453007ec0aec01fb0413007ec0ae401fb03a5007ec157c01fb0523007ec14ac01fb0537007ec150401fb038b007ec12ec01fb038d007ec1ee401fb04e5007ec065c01fb052f007ec14a401fb0765007ec072401fb01cb007ec02f401fb0187007ec18bc01fb062d007ec03ec01fb0145038c403ee055e00fb8223803ee08a600fb815d803ee082600fb815c803ee074a00fb82af803ee0a4600fb8295803ee0a6e00fb82a0803ee071600fb825d803ee071a00fb8255803ee05d600fb81f1803ee05e200fb836c803ee0e2a00fb8128803ee02a200fb80a7803ee0baa00fb8170803ee0a2e00fb820b8176a017b04e5005ec195c017b016f005ec02e405e100a5828e80296088e00a5822980296057600a5820980296057200a581d2802960abe00a58291802960a5600a5829b802960a8200a581c580296097600a581c6802960a5e00a58293802960ac200a5828f802960a0a00a583dc8029607c600a5816080296091200a58399802960eca00a581f6802960dc200a5803281e4a0087000d0021c1474008705af0021c010c014b03830052c00bc05e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b81d2800ee0abe003b8291800ee0a56003b829b800ee0a82003b81c5800ee0976003b81c6800ee0a5e003b8293800ee0ac2003b828f800ee0a0a003b8244800ee05d6003b825c800ee0f72003b836d800ee0ae2003b81f1800ee0166003b83b2800ee0066003b8391800ee00ca003b80a1800ee030a003b83d8800ee053a003b8339800ee0722003b8177800ee05e2003b8088800ee026e003b808a800ee0ade003b8214800ee0ad6003b801d802d6029a00b58317802d60c8a00b582bc802d6078600b581d9802d60b2e06688059c1474016704470059c114c016702bb0059c104c016702b90059c0e940167055f0059c148c0167052b0059c14dc016705410059c0e2c016704bb0059c0e340167052f0059c149c016705610059c147c016705050059c1224016704b90059c0f8c016704910059c1ee4016706db0059c15c4016706e10059c0194016701430059c05ec016701850059c1acc0167029d0059c19cc0167079d0059c0e44016702ef0059c13f4016702f10059c0474016701370059c013c016701090059c0b84016706810059c1124016701670059c0b8c016706450059c02d401670159032940136093a004d828e801360576004d82098013608ee004d83dc8013607c6004d8223801360e92004d8026802ce090606888026c1474009b02bb0026c104c009b04770026c1394009b00710026c1ee4009b01970026c1d24009b049d0026c0ab4009b03e30026c0ae4009b03a50026c114c009b) (ReplayFast.packedGroup 0 0x3b828e800ee088e003b8229800ee0576003b8209800ee0572))))
def a12 : List (Nat × Nat) := [(29,0x7803901c20de06082780fe06e030013807c030017808003c011), (33,0x7f03c01de0e406702f80c0020), (38,0x3f81e00ef072038419e0c005f01fc04001e), (76,0xbc04a01e00e106f03401800be050027811207f03e00c005201e), (82,0x3c018009e04802000dc03e01800bc04001e), (89,0x3c01c80e106f030413c07f03700f806002f016808003c011), (94,0x34a140060027810003e01800b404001e), (107,0x7f03c01c20de068030017c0bc055028013c07f03e81ec0be01e), (115,0xfe07e03ec1de0da), (125,0x1fc0fc07803841bc0dc06b83401800a0), (127,0x34a14007083781a00c0050027810003e01800a404001e), (129,0x34a0ec07203841b80db067833412208d), (135,0x2e00f0072033c13c08804001e40dc064028813406001e), (159,0x17e0b803c01de0e4070833c1800be05c029813c09104682200fe07c02f80f805a01e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d835e801f6091a007d81e4801f60222007d827e801f60066007d800f801f600fa00c383e08030e0e4a00c382b58030e031a00c382148030e0c5a00c380b3815ba00fb051d003ec0aec00fb079f003ec02d400fb07bb003ec0e3400fb0413003ec0ae400fb03a5003ec111c00fb0453003ec14bc00fb0527003ec157400fb0521003ec1fd400fb07b9003ec143400fb0533003ec14f400fb06db003ec15c400fb03e3003ec1fcc00fb00f3003ec13dc00fb0515003ec141400fb07df003ec04dc00fb0115003ec15bc00fb0429003ec074c00fb056b003ec177400fb014d003ec0a1c00fb03eb003ec18bc00fb0461003ec15f400fb03930281401e60a3a0079815d801e6082600798264801e600ea0079805a801e60f76007981c6801e609560079835f801e6088e007981f1801e6092200798024801e608e20079815c801e6074a00798229801e60a5e00798293801e60aba00798290801e60fea007983dc801e60512007983d7801e6043a0079835e801e6091a0079827e801e6003a0079803c801f60e9e007d809e801f6031a007d8319801f60c5e007d820d801f604fa007d8157801f60386007d80f68176a00f307bb003cc0e3400f304ab003cc1af400f3051d003cc0ae400f302bb003cc070400f30289003cc104c00f303a5003cc111c00f30453003cc14bc00f30527003cc157400f30521003cc1fd400f307b9003cc143400f30533003cc14f400f303e3003cc1fcc00f300f3003cc145400f30315003cc1f7c00f3011d003cc015c00f30137003cc152c00f302a7003cc105400f3069d003cc0eac0a2d00758223801d60576007581f1801d6092200758238801d60826007581ab801d6075a05e48026c1474009b00b50026c1ee4009b04e50026c013400eb0079003ac01d400fb007d03a94013609ca004d8062801360a3a004d805a801360356004d83dc801360db6004d82b8801360576004d815c801360f76004d80268030e071a00c380938030e0e4200c383a28030e062a00c380198030e08ea02fe805ac0aec016b0413005ac0f8c016b0447005ac19e4016b0445005ac1ebc016b079f02f24013609ca004d8062801360a3a004d80d5801360f72004d815d801360826004d815c80136074a004d82238013608a6004d8297801360a4e004d82ae801360a42004d81f1801360db6004d83f8801360fea004d83fd801360f76004d82f2801360faa004d81c6801360956004d82ba8013600ca004d835f801360142004d83e2801360496004d814e80136009a00b5836c802d60f7200b583e2802d6049600b5812f802d60a3a00b5815d802d607c600b58223802d60b9600b58200802d6092a00b58206802d6036a00b48050c1474014301ab0050c1394014300c50050c1eec0143038d0050c12ac014307f10050c0aec014304130050c0ae4014303a50050c111c014304530050c14bc014305270050c1574014305210050c1fd4014300650050c1afc014300430050c1ee4014301970050c1f5c014308030050c13b4014300d30050c061c014306bd0050c18f4014306330050c18bc0143062d0050c1c1c0143068d0050c0ef4014300a10061c0af401870291015f402d60f8a00b583e8802d6049600b582f5802d6087e00b58212816a200cb07b90032c139400cb01970032c1f1c00cb07f70032c0d1c00cb00f30164401360a3a004d80d5801360fe2004d8021801360db6004d827280136018a004d83dd80136071a004d8255801360aea004d83fd801360faa004d8223801360576004d8209801360bca004d815c80136074a004d8229801360a5e004d8293801360aba004d8290801360fea004d83dc80136032e004d8026801960f3e00658032802d60fae00b58401802d609da00b5814b802d6028a00b580c3802d60d7a00b58099802d60c5a00b58383802d6055600b5815981a0a00cb07b90032c147400cb02bb0032c104c00cb03e30032c1f1400cb025f0032c0194016b07d1005ac1084016b05a9005ac1104016b05dd005ac17e4016b03eb005ac06b40899006582098019607c6006580f38019603b6006582f5801960bba006581fa8019607d6044c8026c1474009b01ab0026c1fc4009b00430026c1f54009b04470026c0aec009b04130026c1794009b02b90026c0e94009b04530026c14bc009b05270026c1574009b05210026c1fd4009b07b90026c1394009b01970026c0314009b07cd0026c0794009b01e30026c1734009b02b30026c1084009b05a90026c18b4009b043f0026c061c009b05eb0026c1f1410050043828e8010e0576004382098010e0572004381d28010e088e004382298010e0a5e004382938010e0aba004382908010e0fea004383dc8010e09ca004380cb8010e018a004383e481fe2001b051d0006c0aec001b04130006c0f8c001b04470006c0034008700430026c013400cb03830032c0bcc00cb049d0032c120c00cb04a50344401360a3a004d815d801360826004d80218013608ee004d800680136055a004d83dc80136088e004d8229801360a1a004d8299801360a7a004d815c80136074a004d80268019605da006581bb801960a3200658195801960932006583d0801960f6600658283801960976006580358019609ca006582628019605a6006582a380196071600658061801960a36006582a0801960a6e00658295801960a46006582ad801960a3e006582828019609120065839980196035e006583aa8019600ca00b5806c81e4a009b051d0026c0aec009b04130026c010c009b04770026c0a6c009b000d0026c0ab4009b07b90026c111c009b04530026c14bc009b05270026c0f8c009b02b90026c0e94009b049d0026c0134016b0491005ac1e84016b0207005ac157c016b04b9005ac0b7c016b0561005ac0b04016b006b005ac147c016b0505005ac1224016b003b005ac031c016b00cd005ac0b8c016b02e1005ac1124016b04fd005ac13fc016b079d005ac0a74016b022d005ac08bc016b02e7005ac0b94016b06c1005ac04ec016b067d005ac1d9c0ec9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d829e801f60db6007d82b8801f60576007d815c801f6024e007d8289801f60a2a007d82a0801f60976007d829b801f6071a007d83a2801f60e42007d801981d5200f3000d003cc013400f3051d003cc0aec00f30413003cc0ae400f303a5003cc111c00f30453003cc14bc00f30527003cc157400f30521003cc02d400f307f5003cc06ac00f30079003ec032400fb00cf003ec083404c90079828e801e6057600798209801e609920079803a801e6088e007981f1801e6092200798024801e60572007981d2801e608a600798297801e60a4e007982ae801e60a420079805a801e60fea007983dc801e60db6007982b8801e60f76007981c6801e609560079835f801e600f2007d82f2801f6077e) (ReplayFast.packedGroup 2 0x3b051d000ec01d4003b0447000ec0aec003b03e3000ec1244003b0049000ec11c4003b0413000ec0ae4003b03a5000ec114c003b052f000ec149c003b055d000ec1484003b07f5000ec01f4003b0289000ec0704003b021d000ec032c003b048d000ec007409f9007d83dc801f60a3a007d8223801f608a6007d8286801f60a66))))
def a13 : List (Nat × Nat) := [(6,0x3f81e00ef07202f80c0020), (14,0x3c01c80e1067030417c0b005482400fe05e01f00c404001f), (33,0x3c019c0c005402400fe06e01800a004001f), (38,0x7f03c01dc0e407083381800be05781fc04001f), (50,0x38183c01c80ce06002e815009003f81f40dc05e01f00c004000e), (58,0x6941fa0e4070830417c0b0), (60,0xfe07803901c20ce05f02bc0fe06e03000c004001f), (62,0xf007203380fe06f), (80,0xfe078039019c0c005d02400fe06e02800c004001f), (90,0x34a0ee07202f815e091)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a50061c18bc0187062d0061c053c018701510061c1f2c0187013d0061c052c0187063d0061c18cc018706470061c190c0187039b0336402e6053a00b983e2802e6049600b982e9802e6047e00b783df802de01f200b7807980d520087026f0021c0ad40087041f035e4007e015e001f803e8007e0a3a001f815d8007e0826001f81f18007e088e001f800f8010e008600b7823d802de00ba05e48057c004c015f04b30057c0c9c015f050502574004e002600af826e802be09ee0504803cc12ac00f3051d003cc0aec00f302b9003cc00cc00f307b9003cc1b6c00f30571003cc1c5400f30739003cc053400f3056f003cc10a40ad5005d813d8017609ca005d8038801760f72005d80cb80176018a005d83a4801760a3a005d80d580176088e005d8229801760a5e005d815d801760826005d815c80176074a005d830e8017602ae005d839b801760a52005d817f801760ab6005d828f801760dc6005d8282801760c9e005d8324801760e4e005d814e801760d2e005d80f28017603c604c28021c1394008700710021c1ee4008701970021c03140087007d0021c1474008701ab0021c0aec008702b90021c070400870043002ec017400f307e5003cc031c00f30055003cc12ec00f300b9003cc0e3400f30657003cc051400f30187003cc18bc00f3071903164017609ca005d8038801760f72005d80cb80176018a005d803e80176050a005d828e801760c3a005d804f801760cae005d814a8017608fa005d805c80176065e005d835f801760e2e03728021c1474008702b90021c0aec008701c10021c0f8c008704470021c007c0087047b0021c1394008700710021c1ee4008701970021c0314008707490021c01f4008701ab0021c010c00bb0699002ec0a7400bb0235002ec08dc00bb004d002ec1ffc00bb0085002ec016c00bb07e7002ec1fa400bb07e1002ec1f9400bb0295002ec1c1c00bb011f002ec18b400bb00b7002ec017400f30149003cc04f400f30145003cc198400f3005f003cc119c06e10043815a8010e0a3a0043815c8010e0576004380e08010e07c6004382238010e003e0043823d8010e09ca004380388010e018a004383dc8010e0e920043803e8010e0356004380e68010e03960043803c8010e0fca004380638010e0976004381c68010e0956004380498010e0d7a0043838a8010e0e0e004380618010e010a004382708010e0dba004383de8010e0ba6004381208010e047a0043824a8010e081e004380d88010e008600af83f4802be015e01548042c0af4010b051d0042c0ae4010b02bb0042c0704010b07e50042c1ee4010b04e50042c065c010b00c50042c06ac010b02350042c08dc010b005b0042c1f9c010b07e90042c1f84010b011f0042c18bc010b062d0042c02bc010b00b70042c0174010b01490042c04f4010b01450042c0554010b06610042c1124010b00850065c119c066d00c3828e8030e057600c381f18030e088e00c3823d8030e053a00c3806181382012704e50049c01c4012707b90049c065c012700c50049c1474012706db0049c15c4012702bb0049c0f8c012702b90049c0e94012704470049c017c012701870049c18bc0127062d0049c053c0127014d0049c1a04012701710049c002c02f1005f83dc8017e09ca005f80cb8017e0a3a005f815c8017e0cae005f83308017e0e26005f802f8024e012600cb809b8032e0e1200cb80c68032e09fe00cb80ae818ba018f04470063c114c018f050d0063c14cc018f053d0063c0e2c018f05150063c1504018f00130063c14dc0a5900c3814e8030e0a3a00c3815d8030e07c600c382238030e08f600c383dc8030e04da00c3836e8030e0f7a00c382e98030e048200c3811e8030e092a00c380d88030e00b600c380778030e01ea0354803cc147400f302bb003cc0f8c00f30447003cc007c00f3047b003cc139400f30071003cc1ee400f30197003cc031400f30749003cc01f400f301ab003cc114c00f3061d003cc027c00f30657003cc0a5400f30297003cc11f400f300b7003cc013400f304e1003cc010c00f300790061c0e2c018700770061c1504018706d30061c14dc0a5900798272801e600e200798062801e60f72007980cb801e60cae0079828e801e605720079802f801e60976007981c6801e609560079835e801e60e260079835c801e6026e0079819481f7a00ef07b9003bc147400ef0447003bc114c00ef050d003bc14cc00ef053d003bc0aec00ef0413003bc0ae400ef03a5003bc0e2c00ef0515003bc150400ef00ef003bc14dc00ef053f003bc14ac00ef01b1003bc148c00ef055b02ab401360a3a004d80d580136053a004d811a80136046e07e28021c09b40087051d0021c0aec008701cb0021c0734008702b90021c0704008703e30021c111c0087047b0021c1384008706dd0021c1ef40087046b0021c174c008704970021c0904008704210021c108c008704950021c1734008706130021c06c40087043702ef4007e09ca001f80388007e0f72001f80cb8007e018a001f803e8007e0a3a001f80d58007e0576001f82098007e0572001f81d28007e088e001f82298007e0a5e001f82938007e0aba001f82908007e0fea001f83f88007e0c3a001f80218007e0e6e0156800ec01f4003b051d000ec06ac003b000d000ec1ee4003b02bb000ec104c003b03e3000ec111c003b00b5000ec0134003b04c9000ec1244003b0075000ec01e4003b0015000ec0324003b00cf000ec0074003f05e5000fc0efc003f048d000fc13f4003f00a9000fc01ec0269001d828e8007600ea001d8223800760576001d81f1800760922001d8238800760f72001d815c800760382001d810e80076091a001d827e8007601ee001d803b804d2002b051d000ac01d4002b0447000ac0aec002b03e3000ac1244002b0049000ac104c002b02b9000ac0e94002b0453000ac14bc002b0527000ac1574002b0521000ac1fd4002b007d000ac0074002b05e5000ac0a34002b03bf000ac0054003f048d000fc007c09f9) (ReplayFast.packedGroup 3 0x2c50063c142c018f07530063c1b84018f01430063c0614018f062f0063c1c640c5900c3828e8030e088e00c3815d8030e07c600c382488030e08e200c381378030e06ae00c383388030e039600c381028030e018600c780648031e01a203208061c1ee40187051d0061c111c018702bb0061c0f8c018704910061c09bc0187020b0061c1364018700b90061c09fc018700730061c0ae4018701c10061c0a24018700af0061c06ac018702850061c1eec0187038d0061c12ac018700430061c0654018700c70061c030c019703270065c1c44062900c7828e8031e057200c7815d8031e038200c780c18031e031a00c783198031e0f8600c7813e819da018707b90061c06540187051d0061c0ae40187))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2890066c0e94019b013d0066c04ec019b063d0066c18cc019b06290066c18e4019b06c70066c1a8c019b03950066c0e74019b058502fe4032e0f7200cb828e8032e064e00cb838880c52018f07b90063c064c018f051d0063c0aec018f04130063c0ae4018f03a50063c111c018f04530063c14bc018f05270063c1574018f05210063c0f8c018f) (ReplayFast.packedGroup 0 0x19b07b90066c03cc019b051d0066c0ae4019b02bb0066c0704019b))))
def a14 : List (Nat × Nat) := [(9,0x6700bc03e00f), (10,0x1e00e407083381820be05802400fe05e01f00c404001f), (14,0x3f81e00e4070833817c0af03f818004001f), (15,0x3f81e00e407083381800be05701fc04001f), (33,0x3a086941fa0e106082f4152078), (38,0x1fc0f0070834419c0c005482440dc03e018008003e00e), (46,0x1fc0f0067030015c0ad054028012207f037008003e00e), (47,0x5001e00c003f81e40dc05e01f00c005a020), (59,0x1ac01e00ce04882340a201c), (60,0xe0617008083c01c80e104001fc0f807b03b81b8060029), (66,0xd983f81e00e106883381800a904881fc0dc050018008003e00f), (73,0x38183c01800ae03f81e40dc05e016808003e00f), (87,0x6702b803e00f), (91,0xce06402400e2051), (92,0x10007e838419c0a004c82400e2051), (97,0x1fc0fd078038419c0c105f02b815209003f81b804001f), (99,0x70307802b812007f03e81b80bc03e01800a002000e), (101,0xfe078033815c0ac04f02000dc04e01f00c004000e), (102,0x2e20f006702a412006e02f013c07c030010007c02200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf98229803e60a5e00f9815d803e6082600f9815c803e6074a00f98294803e6058600f98180803e601f2011582ad80456079a0115828f804560a0a00368088c0a74022307c50088c02dc0223024d0088c08f40ba5010983dc804260a3a0109815d8042608260109815c80426074a0109822980426088e01098259804260a62010981628042605ea01098282804260a4601098079804260ab6073e807ec147401fb0447007ec0aec01fb0413007ec179401fb07b9007ec064c01fb03a3007ec1afc01fb0139007ec1e8c01fb04ab007ec0e340f7500db828e8036e088e00db815d8036e082600db82f28036e07c600db82488036e08e200db80578036e00fa00db83dc8036e08a600db82868036e0a6600db829e8036e057200db81378036e0cde00db81d68036e041200db83b98036e051e00db80f28036e03c600db83dd8036e071a00db82558036e018600db835e8036e032a00db806d803f606da00fd827b803f60a2a00fd8193803f6059e00fd817f803f60a0a00fd839e803f60f3600fd80c281bca01b707b9006dc1eec01b7038d006dc12ac01b706bd006dc065401b7051d006dc111c01b702bb006dc104c01b705e5006dc082401b7026f006dc0a3401b703e3006dc124401b700af006dc01f401b702b9006dc036c01fb048b007ec0ebc01fb03d1007ec03bc01fb00f5007ec03e401fb072b007ec052c01fb018d007ec191c01fb01750321403e6088e00f98229803e60a5e00f9815d803e6082600f9815c803e6074a00f98294803e6058600f98260803e60ab600f9829b803e60a3e00f982a0803e60a0a00f981c5803e60d5a00f983ad803e6031606f2807ac1ee401eb051d007ac0a7401eb07c5007ac1be401eb024b007ac1f3c01eb046b007ac1084092d00ef83dc803be0a3a00ef815d803be082600ef815c803be074a00ef8229803be088e00ef8298803be058a00ef817a803be0a4600ef8079803be0ab600ef8395803be027607b0806dc1ee401b70195006dc147401b70447006dc0aec01b70413006dc179401b70209006dc09bc01b700af006dc01f401b7045f006dc12a401b7024b006dc093c01b70247006dc0acc01b707c5006dc136401b70497006dc18b401b7068f006dc07bc01b7029f006dc061401b70179006dc00fc01b7030100104030e04de00c382238030e057600c381f18030e092200c380f88030e0e0e00c380fb8030e057e00c3824a8030e09f600c381278030e0b9200c380ff8173200db051d0036c111c00db02bb0036c0f8c00db001f0036c124400db04710036c01f400db00c30036c1e8c00db00490036c01d400db021d0036c123400db04fd0036c014400db00c90036c033c00db00d10036c0c7c00db04490190401460a3a0051822380146091a0051827e801460512005180578014600fa005180d58014600a2006d8045801b60a6e006d82a0801b60716006d825d801b6071a006d8255801b60d7e006d835e801b60a26006d828e801b601aa006d80c1801b60c66006d813e801b60c7a006d80c5801b6031a006d8144801b60116006d829b801b60a82006d81c5801b60572006d815d801b60382006d8223801b607c6006d8248801b60f72006d8229801b60a5e006d8209801b6074a006d8012801b600da00db818b8036e0a4a00db82ad8036e0a3e00db82828036e0eae00db800b8036e0d2a00db80788036e01ee00db828b8036e0a2200db800c8036e047200db833a8154a004b00d50012c060c004b06330012c18f4004b018b0012c0ca4004b04b30012c006c004b05050012c1124004b06950012c0644004b0025001040356057e00d5815e803560c5e00d5831680356083600d580a78035602d200d580b580356089202908045c1ee40117051d0045c114c011704470045c14b40117006d03aa401460a3a0051822380146091a0051827e80146057a0051815c801460576005180e0801460512005180578014600fa005180d580146050a00518229801460a1a00518299801460a7a0051820980146074a005180fa801460196005180288022e0716008b82a08022e0a6e008b82958022e0a5a008b83aa8022e0a46008b82ad8022e0a3e008b83648022e0a0a008b82838022e00c6008b835f8022e014e008b829a8022e0892008b820d8022e0a76008b80c281d4200a3051d0028c111c00a3048d0028c13f400a302b90028c0aec00a301c10028c07d400a302bf0028c0af400a304bb0028c0e3400a304ab0028c1afc00a300510045c0634011707df0045c18b40117041b0045c0e9c011703a90045c05ac011704490148401460976005181c68014609560051835f801460a3a0051822380146091a0051827e8014605720051815d801460382005180fa80146057a0051806a801460306005180c2801460c66005180288022e0616008b80538022e0c92008b8045803da00a304ab0028c1afc00a3051d0028c111c00a3048d0028c13f400a302b90028c0aec00a301c10028c07d400a303e30028c124400a307b90028c1b6c00a305710028c047400a301370028c1b2c00a306810028c036c00a304650028c112400a3001b0028c01440c9d00db815d8036e07c600db82238036e03da00db80f98036e0df600db824a8036e05060190806ac12ec01ab038d006ac1ee401ab051d006ac18bc01ab062d006ac039401ab0719018b4030e0a3a00c3815c8030e057600c380e08030e015e00c383dc8030e082600c381d28030e08a600c382238030e00e600c380618035601a600d5806880356096600d5829880356064e00d5816280356061600d58197803560a0a00d582918035601e600d5808e80356032600d582ad80356026600d5809d81aca01a700730069c147401a702b90069c0aec01a701c10069c0a2401a700af0069c06ac01a702850069c1ee401a706db0069c1eec01a7038d0069c12ac01a706bf0069c064c01a700c70069c032c01a700f30069c033401a701330069c04c401a703cf0069c047401a701150069c1adc01a703d30069c0f5401a7062f0069c062c0c8d) (ReplayFast.packedGroup 3 0x53d0079c0ae401e7028f0079c076401e701e10079c1eec01e7038d0079c12ac01e706bf0079c03cc01f3036d007cc13dc01f30515007cc0c9c01f302cf007cc0bfc01f30505007cc1cf401f3079b007cc06140de500f383dd803ce071a00f38057803ce00fa00f383dc803ce0a3a00f3815d803ce082600f3815c803ce074a00f38229803ce088e00f38084803ce01f200f383e4803ce01e601158284804560e6a0115828f804560716011582ad804560a8201158291804560a6e052a807cc147401f30447007cc0aec01f30413007cc179401f3028d007cc1ee401f300f9008ac1c94022b013d008ac050c022b018d008ac18f4022b076b008ac18b4022b0281008ac0acc0c2500f9828e803e6088e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158209800560bca001580578005600fa0015807980056077e0015800a803e6091a00f983dd803e609fa00f981c6803e6060a00f981cc803e6089200f98255803e6082200f9835e803e601aa00f980c2803e60ede00f9801280c9a01e7051d0079c111c01e702bb0079c104c01e705e50079c02bc01e7007d0079c114c01e7050d0079c14cc01e7) (ReplayFast.packedGroup 0 0x560a3a00158223800560576001581f18005609220015806d8005601fa))))
def a15 : List (Nat × Nat) := [(10,0x1e00e407083381820be05702a012007f02f00f804001f), (18,0x6cc34a0ae04001fc0fa079037017809e03e017008003e00e), (40,0x3f81f80f807803901c20ce06082b815208003f80f804001f), (54,0x3f81e00e4070833817c0ae05481fc04001f), (69,0x62207802b8062028), (97,0x1a507e83e41d80e106082f017208c), (105,0x7f03f01e00ce05702a412007f03700f804001f), (106,0x3661a50bf02000fe07d03c81b80bc03e), (109,0x1fa0f0072038419c0c105f02b815007f02f00f804001f), (119,0x1c0c1ea0f007202b815009004001d40dc04f01800b804000e), (122,0x4001fa0f007083381780ad05002400a204f), (126,0x3f01e00e4067030417c0ae054028010207f02f00f804001f), (136,0x10007c838419c0a004e82400e2051)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3110086c147c021b05050243403ce056a00f38117803ce021200f38078803ce045a00f3814e803ce095600f3828e803ce088e00f3815d803ce082600f382f2803ce051a00f383dc803ce09ca00f380cb803ce018a00f3824e803ce0db600f382b8803ce057200f38064803ce006600f38276803ce019e00f3835e803ce0e2a00f38383803ce057e00f380798043601fa010d806d804360526010d833080436028a010d809880436021a01158089804560ad6011581a98045608520115823c815ba021302730084c0f9c0bdd00fd815d803f607c600fd8223803f60ba200fd82e6803f6047600fd8349803f6084e04968079c096401e7025b0079c173401e702b30079c191401e702af0079c12f401e703ff0079c07a40b7100f18216817b2019f07b90067c1474019f02b90067c061c019f018d0067c1984019f00470098403260a3a00c982238032608a600c9829780326057600c9820980326057200c981d2803260a5200c9816180326036600c982ad80326090e00c9828f81412013705fb004dc18840c2d006d83dc801b609ca006d80cb801b6018a006d828e801b6088e006d8229801b60a1a006d8299801b60a7a006d815d801b60826006d81f1801b60572006d81d2801b60976006d8196801b60032006d81c5801b60a82006d829b801b60a56006d8291801b60ab6006d828f801b60d92006d8282801b60a12006d8283801b6090e006d83d5801b60062006d83ed801b60d8a006d814e801b60d0e0544800ec1474003b02bb000ec104c003b03e3000ec12d4003b00b5000ec1ee4003b04e5000ec065c003b00c5000ec1274003b02b9000ec0a24003b01c1000ec1ebc003b028f000ec0734003b01c9000ec073c003b01cb000ec17c4003b0019000ec0e34003b04ab000ec007400db029d0036c08b400db022f0036c007c00db006f0036c1f9c00db00c90036c1afc00db006d004dc026c019f06bd0067c1c54019d009b82728026e0a3a009b815d8026e0826009b815c8026e074a009b82238026e08a6009b82978026e0a4e009b82ae8026e0f86009b80a28026e0cae009b83308026e013600f18274803c60a0a00f18284803c6090e00048067c0aec019f03e30067c111c019f07070067c0afc019f00db0067c1744019f00cf0078c090401e3023b0078c07ec01e304950078c125c01e305a50078c102401e306050078c0acc01e302690078c191401e302af02e7400d60f720035828e800d60db6003582b8800d605760035815c800d6006a00f1808c815ba01b702bb006dc0f8c01b70447006dc093c01b70247006dc127c01b704d9006dc125c01b704bd006dc1064099900cf83838033e057e00cf81458033e057600cf81f18033e088e00cf82e88033e0d0600cf811d8033e088200cf80fe8033e092e00cf82f18033e084e00cf81f981a4a00db029d0036c097400db02590036c096c00d900c983dc8032609ca00c980cb80326018a00c9828e80326088e00c98229803260a5e00c9815d80326082600c9815c80326074a00c9836b80326062e00c98292803260eaa00c983a980326062600c982ad803260a6e00c9808d803260a3e00c982a080326026600c9828280326071600c9824381f7a00df051d0037c1ee400df04e50037c065c00df00190037c0e3400df00c50037c1b6c00df05710037c111c00df04530037c14bc00df02bb0037c104c00df02b90037c0e9400df07450037c1c8400df03cd0037c0f3c00df05250037c1d4c00df055b0037c147c00df071f0037c1414090d006d828e801b60572006d815d801b60382006d800f801b60956006d83dc801b609ca006d80cb801b6088e006d83f3801b6004a006d835e801b60f86006d80a2801b60cae006d8330801b6052e006d82e6801b608be006d8159801b60916006d80ae81912004b04470012c1c1c004b04bd0012c0afc004b02af0012c1914004b02b30012c1a0c004b040d0012c07ec0c19001f821b8177a003b0413000ec0f8c003b05fb000ec185c003b0443000ec0fdc003b0459000ec086408990019827280066018a001982238006608a600198286800660a660019829e80066057600198209800660572001981d2800660976001981c5800660a820019829b800660a56001983aa800660a46001982ad800660a3e00198364800660a0a00198284800660a0e001983c7800660f1a04be800ac1ee4002b051d000ac0aec002b0413000ac0f8c002b0453000ac111c002b01ab000ac01f4002b001d000ac02bc002b001f000ac11c4002b0491000ac01b4002b05e5000ac0054003300c9000cc033c003300d1000cc0c840033052d000cc0c9c0033031f000cc080400330537000cc112400330541000cc13f4003304ff000cc0e2c003304cb000cc12ec003305c5000cc1edc0033038d000cc0a3c003304ab000cc063c01dd0015828e80056088e0015815d800560826001582f280056051a001581f1800560922001580578005600fa001583dc8005608a600158297800560572001581d28005601b60015807e80056002a0019813d800660f46001981df80066091a0019827e8006601e60019809c8006601f20019829b800660a82001981c5800660a260019825d80066071a00198255800660d7a0019806a80066004a001980c180066031a001980c58006600de00198319800660a5200198180800660ab60019828f800660a0a0019800b800660eae0019805480066053a001980788006600320109834b8042605f6010983508154a01f307b9007cc147401f30453007cc111c01f3052d007cc01bc0ea900f38223803ce091a00f3827e803ce015e00f38182803ce073200f38224803ce082200f38033803ce071a00f38255803ce0d7a00f3806a803ce030a00f383b7803ce004a03268033c02bc00cf04470033c114c00cf050d0033c14cc00cf053d0033c0aec00cf04130033c0ae400cf03a50033c12ec00cf038b0033c145400cf05410033c14dc00cf052b0033c14b400cf05230033c1dbc00cf055b0033c019c01e706c90079c1eb40a0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d815c80076074a001d82238007608a6001d8297800760a4e001d82ae800760db6001d82b88007607c6001d805a80076096a001d800e801160bca00458146801160f3e004581478011603ca004580ec8011603c6004580f0801160be20045803680116071a004582558011601360045814e80116045a00458117801160066004583a280116019200458079801160d7e00458133801160276004580a2801160cae00458330801160176004580228025e012e010d8231804360a0a010d828480436090e06388019c1ee40067051d0019c111c006704530019c14bc006702bb0019c104c006702b90019c0e94006703cd0019c00cc021b03cf0086c04bc021b05290086c0b0c021b013b0086c156c021b) (ReplayFast.packedGroup 2 0x25e093a009782098025e07c6009781188025e0c3e0097830b8025e008a009782268025e0446009781108025e08b20097810a8125a008b02170022c0864008b04970022c087c08b1001d83dc8007609ca001d80cb80076018a001d824e800760a3a001d815d800760826))))
def a16 : List (Nat × Nat) := [(10,0x1fc0f0072038419c0be03f818004001f), (12,0xddc1a5060024010007f01800a004001f), (14,0x3c01dc0e4070833c1800be05781fc04001f), (15,0x1e00ed07203301580ab), (18,0x34a17e08003f41f20ec07403701b00c005c02b01560a104001fc0dc03e), (25,0x1e00c8054024010006502800c004001f), (26,0xe060f007503900da02d), (34,0x1c80cf065831c144087), (51,0x37706cc34a0e406702b80dc03e01800a404001f), (54,0x37703c01dc0de067830012008e03f80c004001f), (55,0x7803901800ac04801fc0de05001800a004001f), (75,0x3b81c80e1067829412208e), (77,0x7703901bc0d0067829c11c084), (100,0x78033c1800a804801fc0dc03001600a004001f), (103,0x2fe0f006002000dc05001f00c0052020), (109,0x34a10007e83e41d00e106e82e0140088), (120,0x1e00e907203201500a7), (124,0x62207802b806202c), (126,0xd284001fa0f907603841bc0dc06882f014008c), (132,0xc8054029c120089)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x10d82a0804360de6038a8079c1ee401e7051d0079c111c01e704530079c143401e705330079c0aec01e704130079c0ae401e703a50079c12ec01e700c50079c0e2c01e705410079c151401e705370079c044c01e7052b0079c04c401e705230079c04ec01e7055b0079c1b1401e7051f0284400e60a3a00398223800e6057600398209800e60bca00398103800e6007200f381a4803ce065a00f3825580e3200db07b90036c147400db06db0036c15c400db02bb0036c0f8c00db04530036c111c00db02b90036c070400db006d0079c04a401e701230079c049401e7052d0079c0c2c01e706810079c14dc01e7038d0079c150401e704bb01c5401b60a3a006d8103801b600e6006d815c801b60576006d80e0801b6045e006d8116801b6053a006d83dc801b600d2006d8036803ce01e6010d806880436058a010d8192804360646010d826380436027606c68079c01cc01e7051d0079c0ae401e702bb0079c070401e702890079c1ee401e700c50079c0e3401e704ab0079c1afc01e700d90079c04cc01e7013b0079c050c01e7017f0079c03cc021b038b0086c1f7c021b03af0086c0c5c021b03290086c1d7c09fd00f38039803ce0a3a00f3815c803ce057600f380e0803ce051200f383dc803ce082600f381d2803ce088e00f38229803ce0a5e00f38293803ce0aba00f38290803ce0a1a00f38299803ce0a8200f382a2803ce0a6e00f38363803ce0a1601ae806cc047401b3011b0189403160f7200c5828e80316088e00c58229803160a1a00c58299803160a7a00c5815d80316082600c5815c80316074a00c5825d80316065a00c581c5803160a8200c5829f803160a6e00c58295803160eaa00c5829180316023e00c582ad80316026600c5836480316027a00c583d58141a00db051d0036c081c00db00730036c01a400db04470036c0aec00db03e30036c124400db04710036c0ad400db026f0036c001c00db06710036c0ac4089d0047815d8011e0826004781f18011e088e0047825a8011e0992004783d78011e0f3e05e4800ec0054003b049d000ec0034003b07b9000ec1474003b02bb000ec104c003b02b9000ec0e94003b0447000ec114c003b052f000ec149c003b055d000ec1484003b06db000ec15c4003b04e5000ec0314003b0197000ec0074008f07490023c01c4008f00970023c0024008f006d0023c0e34008f00bb0023c0a74008f022d0023c08bc008f00590023c00cc008f05e50023c1d14008f028d0023c06e4008f02630023c06cc008f01010023c0414008f003f0023c0364008f01430023c1984008f00470098401660a3a0059815d8016608260059815c80166074a005982238016608a600598297801660a4e005982ae801660a42005980048016609ca0059803880166053600598144801660382005980378016603720059808080166020a0059802c805e201770413005dc0f8c017705fb005dc185c01770045005dc113401770223005dc088401770459005dc0854092d) (ReplayFast.packedGroup 3 0x41815c80106074a004182238010608a600418297801060a4e004182ae801060a420041836d801060ae20041801c801060066004181318010601a20041807980106071a00418255801060aea00418018801060202004182a88010604ce0041809d80106028600418324801060e4600418020804160c72050a8080c08b40203006d0080c1474020302070080c08bc020300390080c098c020300d10080c111c020302bb0080c104c020305e50080c0f8c020304910080c11c4020302b50080c09bc020303ad0080c0824020307730080c0794020301d90080c0b340203033f0080c0404020b01050201400c60f720031828e800c6058600318260800c6060200318361800c60a6e00318018804360302))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4183dc801060db6004182b88010608a60041822380106053a004181178010600da0041803d80106008200f38094803ce025600f38296803ce006600f3829b803ce0e8a00f382a0803ce071a00f3825d80e2a00f707b9003dc01ac00f702c5003dc01ec05e90041803680106045e0041811680106053a0041828e80106040e0041815d801060826) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5410036c14dc00db052b0036c14b400db07550036c148c00db00d10036c156c00db06c90036c141c00db00630036c1eac00db06bf0036c060c01a90041828e80106040e) (ReplayFast.packedGroup 0 0xdb))))))
def a17 : List (Nat × Nat) := [(14,0x1fc0f007203841800be03f818004001f), (24,0xf006402a012008003f81b807c030014008003e00e), (28,0x3c01c80e1067830417c0ae05402040fe06e018008003e00e), (32,0x7803901c20d1067830417c0ae03f808003e00e), (35,0x6941dc0e4067830417c0af), (44,0x1fc0f0072037819e0c005702a412007f030014004001f), (54,0xddc69c34d86cc34a0fc07202d015c0a204001fc0f206e02f00d0060028011008003e00e), (61,0xf005702a0120031), (93,0x3b81c80de068033c14a08e), (98,0x6ee078033010007f037014007c030014008003e00e), (108,0xcc05601f40e206d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s18 := by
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
  exact h18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1028 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1028 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1028 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1028 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1028 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1028 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1028 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1028 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1028 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1028 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1028 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1028 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1028 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1028 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1028 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1028 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1028 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1028 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1028 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1028 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1028 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1028 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1028 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1028 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1028 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1028 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1028 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1028 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1028 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1028 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1028 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1028 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1028 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1028 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1028 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1028 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1028 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1028 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1028 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1028 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1028 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1028 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1028 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1028 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1028 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1028 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1028 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1028 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1028 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1028 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1028 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1028 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1028 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1028 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1028 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1028 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1028 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1028 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1028 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1028 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 46, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1028 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3886) : outRef i%2≠0 → outRef i/2<1028 ∧ newAt (outRef i/2)=i := by
  by_cases he0_30 : i<1920
  · by_cases he0_15 : i<960
    · by_cases he0_7 : i<448
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := routePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := routePg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := routePg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
          · by_cases he7_8 : i<512
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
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
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
    · by_cases he15_22 : i<1408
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
      · by_cases he22_26 : i<1664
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
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
  · by_cases he30_45 : i<2880
    · by_cases he30_37 : i<2368
      · by_cases he30_33 : i<2112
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
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
    · by_cases he45_53 : i<3392
      · by_cases he45_49 : i<3136
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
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
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
      · by_cases he53_57 : i<3648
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
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
        · by_cases he57_59 : i<3776
          · by_cases he57_58 : i<3712
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
          · by_cases he59_60 : i<3840
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3886 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3886 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3886 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3886 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3886 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3886 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3886 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3886 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3886 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3886 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3886 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3886 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3886 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3886 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3886 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3886 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 4, newAt (1024+i.val)<3886 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1028) : newAt i<3886 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_8 : i<512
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
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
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
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
