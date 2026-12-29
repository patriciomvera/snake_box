import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x151c2870ffc28207f03d507d042b3098bec11c815a059c15d056c37804403770dd43730fe80dc036c3f60fd4bea0f7006d024436f023c36e0da039b014439d0dc81df0794be92f54131085813303440d02f9c0670890226010805c01740eb01880b602c0087020c08200a0025009001f else (if page < 2 then 0xc706f50a986590aa465733382711b6826a099461c09a06c51868ccd086c213083420c1860210083c655185061308482111a0020b185861508386531948cc632f0c6d30b0bf22f245db05d817403d80e6039462e18ac62a30a8bf001bc0720160057015405417945e40bb42f711b82ea else 0x1ee054a15306ea15346ec1d60cbf1b2c6cd1cf4d053404cf43348cbe31ccbf71a50485122048712184a41aa849d1d2c49f128c6a91dc447b11f447811f847a11f0cb51d8440f10d843d197843b197075333cccd10fb83e20fa06200f9861e3340396333cc6f30bcbf51a4c31b0c7831d)) else (if page < 5 then (if page < 4 then 0x27c089327bca0e283c86b281c86928108230d989ee248c2d10b582d40b4829425e097722d894d253886225081d107481d3075c1d523588db23608d7229c8a602bc88a221c888221484f2128849212001c1c6c71e1c7c7921c807933430cf73354c7630d0bfa1bec56715985651bd8764 else 0x23288c92318b162c5460b2bcc87321c8afc2bd4af42ba89b029709aa2a609ae29685582654a4b28f898528f096b28a4a9b13d44f313c04f22554a1329f49532844a7a24b4a2024ac92e116c45c117845d108c9f723909f6238c9f328e43f30fc48c328e88c228d48bf28d03ce0f28894) else (if page < 6 then 0x2e5075d1d6ca50293ca55294cb2f1d40b8a1cfca2d28c8b1328c07341c487151c507132cecb3c2d949a22674b2d26806e225cc96f2c3c9712d28b0d1b08b411a6869724fc93924e0b0b24f093b24d893e24f4b3324dcb082c1c93a2c98b2519d067719d86752be8646191c6491920b1e else 0xa3826c08f821404700e8026805a20088002dccb742dd8b9d2ddcb9e2e947fb1fe87f81fd87f51f94ac62b1caca2e58b952dacb972e9cabc2af8abd2afcb632e48aa31f407cd1f3c7ce2a7caa12a78aa02a887b91e1c78a1e2479e1e6c7981e747a42d1c7a01e8876c1daca612998b3a))) else (if page < 10 then (if page < 8 then 0x2b8d1a360401b3464593164458d1620586160857e15f4527111840a0ae05970df4d143448b9f1ed4b9b1e3cada29d44aa27a436720147fd1fa87dd1f087751d947591d3c73e1c847021be86ed1b806ce1ab4692198063618885f415ec5641494508129448010143e90eb833b0c302ac else (if page < 9 then 0x9e008d096008a08a8229089c25d09480bc014c02d1ff0dc01fa4dbf1f4cd6636ecdba3584db81d44d5d36d47353568db136bc71a1b8cdab1b0cd52369c67d369464f368cd471698d433674d9c1504d41366cd9a1314d9636504273648d2f0d18d8d0b78d8a0a58250360c1db346cd82 else 0x7f8b8027a0da13614a412c90a432c8cb912e34b032860b022e18b812e10b7b2de098d2628b212630b20262cb5d256cb4d2bfcafe2d3062818945dd177c99b238899226408df25f08de25e4275224489022388c522f08ae22a4850214c40418d46331d505f30eac7360a3463208f45f0)) else (if page < 12 then (if page < 11 then 0x34540010620184049407a2078010062c8f710e87322e9881700747820af485423e08781dc09cf1e0077f120c9d3275438927741cf1424a1e277c9dc0f488a42750d16175083101cc1d826f488c051c2df34b8149198c7a627784a701648f135b0d6b35a4d67201c8f40c681772a64d13 else 0x66c16618283cb1ccc47f1f2082f20a09db211446f204c7e320b881a207c7a520ac1951a28d2d36c8981345c16d26dc6ff1a24d2700d882c1990b3526d8d3226d47ed3560d2620849bc3520d503538d4b35506c035586af1b486d41b446f22d20d22347cb360c2c6f02db081b2a087af) else (if page < 13 then 0x50c12f04fc710048c16f05a40bd1fd0473037c16e11d420215c45260f9099f04d017007b81552ac48ce1b5c5dc0bc02e60308b7f21488f323d83181e508cc0bfc80605e43d106f070c0f4c1ad1aac70d09080200100aa41cc414d0c1016219088142334a85205412736a48190fb0acf else 0xdc1202c246078c2e80bf844515fc1ec11c42070bb8672053c58710e0299234012e19b01941660154169009b11d077a052c9d90c6477c16002890f6442c04981eb05e808104e414004782031a4014401909d8053813b058406104ac12c05902080fa8163056030a0bac14a2a0c120))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x3718dc63718dc60fe4dc637188103718dc63718dc60c34812371806415e01613718dc63718dc6118480a1604809157080f2034dc63718dc60f3cdc60f3830e2a2800007801fb0ee066d23e813f115c66810948d40b1481120382fe1aa876416141430af05762050663078c5a00ea85a2 else (if page < 2 then 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6371815a3718dc60c2cdc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6 else 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc60aacdc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6)) else (if page < 5 then (if page < 4 then 0x88dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc637182c93718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc607e8dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6 else 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc62758dc63718dc63718dc63718dc63718dc6) else (if page < 6 then 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc60aecdc637188133718dc60ae8dc63718dc63718dc63718dc63718dc6 else 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6 else 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6) else (if page < 10 then 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6371880c3718dc63718dc6 else 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6)) else (if page < 13 then (if page < 12 then 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6 else 0x3718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6) else (if page < 14 then 0x818dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc63718dc6 else 0xdc63718dc6))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x7f03d80fc077ec07603300dfb01d80cc057d80cc05601be20310168047880c405e029c405e029008f101880bc05b2f08fcbc223fc0de03f017cb815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b815c06e01f00bc0540260076d01880b404b880b404a00df406202d012ed01680ac04b880b4056025fc07602f015eb01780ac017d80bc05600bd602f01680afb01780b405729088f103480c40532805401a00700300148098011a4052025004e901880a404b880a404a009e4062029012e20290138097101780a404f9c05e027003e701780a404f4a065014809708084032011c202100e80463e1118f842e3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f803e01a00b003ad807c03600bec03e01b005c642231804c016007002000c80580110807c032017ae01f00c805fe01900b801e20090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100700226804401a00b85022809402a00d003801800b92029008802648064022009a4032011004c900c802400f48044012007c804401200783021808c02600b0038010007,0xe070dd90dab0d7d0d500d220cf40cc70c990c830c6d0c3f0bdb0b770b130aaf0a810a540a2709f909cc099f09710944091608e908d308a50841081307e507b8078b075e0731070306d506a60678064a0634061e05ba055604f204c404970481041d03f003c20396033202ce026a020601d801740146011800eb00bd009000640000) else (if page < 2 then (0x5801c008003081700b00500104081f40c205dc205d0268077e81840ba04dc205d02d8077081740b604dad853eb40da03d01780b805b025006a040f206102cf90308164033840b204900cf90308164093840b205700cf903081640af840b2057024d5c29f5606b01d80bc05802b811802dc40c2051008f10288124023840a2049008f10308144093c40a204d008e10288134023c40c2051026f10288134093840a204d024f1028813c023840a204f008f1030814409f4409e049008f1028813c093840a204f024d10278134023c40a204f026e1028813c09b4f0a6d3c2934f097d3c23f4f088d3c20f4e06701b80bc050027812808d4e06701b80bc050027812801d4e06701b80bc050027811801d4c06601b00b80500268128019ac09e04b005db027812c017ac0b604f025eb02781340976c09e04d025d2423f49088d20190068028012408c04400452019006802c014009204600467027811c00f5c09e047003d7024811c00f3c092047003e7027812408f5c09e049023ff01f80bc03ffc07e03b00fff01f80ec05ff80ec05e01f,0xc770c130be40bb60b880b5a0b2c0b160ab20a830a550a2709f909cb099d096f095908f508c70899086b083d080f07e107b307850757072906fb06cd069f06710643061505e705b905a3058d05770561054b053504d1046d040903a503770349031b02ed02bf02a90293022f01cb019d016f0141011300e500b70089005b002d0000) else (0x2040fa07b03aff03d816c077fc0f606b01dff03d81ac0b7fc0fa07b01dff03e81ec0b7fc0fa07b035de4293fc0ee06702bff03c81dc0affc0f2077033dc42d7710b3dc42c3710a7dc429371097dc42237007802000e206e03601a00a17007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e208103880c7c4102071028f881c40d2031f104081c40d30207103680c7c40e206f018f881c40de051f104081c40dffc0de067017ff03781ac05fc40de04f017ff03881bc05fc40de067017f103781ac05f6d0a2c081f40e206db603b00f806d035019009802ce206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137e81c40da06bb58586d614fb503a80f406e03601ac09402ae206902480a7c81c40d2029f20710348127881a40ce029e20690338126ce14fb303980ec06e034019c08c026b0853ec212fb0847ec2111b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020,0xc920c630c350c070bd90bab0b7d0b4f0b390b0b0add0aaf0a990a830a6d0a570a410a2b0a1509b1094d08e90885082107f207c3079407650736070706d806a9067b064d061f05f105c30595057f055004ec04be049004620434040603d803c203ac0348031a02ec02be02900262024c01e801d201bc01a60190012c00c800640000))) else (if page < 5 then (if page < 4 then (0x7482c41520a5b10548294113720b10548296fc16e0af053f382dc15e0a7b7057829c10fce0b7054829edc1520a7043db82bc1520a7e405a02b01500a50510213901680ac0528288108024e505682a414b4209f04e82477814009f04d025811c01ede05f028013e09a047007b7817c0a004f825811c01ede05f027c134096047007b701780a004e826811801cdb04f82741377609f04e826e7c13a09b045df82dc13e097d705b827c12f6e09f04b821edc13e09904bd8028012208e0460220021a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c014009104702200214209d04882373415a091046e6827412208dad04e824411b5a091046822e7412208d045e502a813408e046022c015a20c90488226c4152091044e482a4122089c904c8244113920a9044821f24122089043d4824411208799048822410f8c0a604b02381100870034081e40e20618103e81e40c30207f03c8186040fe079038c081fc0fa0618103f81f40e37f0b8dfc2c37f0a7dfc25f7f08fdfc2237e07f02000fe07a03b01b80bd7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807df40ea06d02ec081f40ea06d,0xe1f0df00dc10d920d630d340d050cd60ca70c780c220bcc0b9d0b6e0b180ac20a6c0a1609c0099109620933090408d508a60877082107cb0775071f06c9069a066b063c060d05de05af0559052a04fb04cc049d046e043f041003e1038b035c032d02fe02cf02a00271025b0245022f0219020301ed0189012500c1005d002f0000) else (0x1d60cf065822f6c19e0cb045e7833419608beb0678334197b60cf066832fa01b00d00648310110048d1067832418fce0cf063821f5c19e0c7043f3835c19e0c7e7067832418fae0cf064831f9419a0c9062ff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb05bdf82ec16e09fbf05d82dc15ff80c005e82e81680ac01e7e82f415a09dfd05e82ec15bf60bb05982aef41760b304dde82ec1660abf905c82dc133f20b905b82a7fc1ee0bf05bfb02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b82dc166097f705b82cc14fee0bf05b82cee416e0b304bdc82dc1660a7bf05c82dc167e20b10548247c41620af054d882bc152091b105782b41237c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc14c08e0177702f815e0aa053023805dd80bc05802b415408c0167682c415a0a5b1056829411b7a0b10568296b41560a5046d882b41560a5bf05d82bc157d40ba05702b01560a20157502e81580ab0510228055d60af055822fac1760af055dd82bc15608beb05782b41575e0ad055822eec15e0ad055f402e01600a90530290051d00b805802a414c0880145c82a414a089,0xe090dda0dab0d7c0d4d0d1e0cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a0f09e009b109820953092408f508c60897084107eb0795073f071006e106b206830654062505f605c705980569051304bd0467041103bb038c035d032e02ff02d002a1024b01f501c6019701680139010a00db0085002f0000)) else (if page < 6 then (0x2020fd07883b7f01e00ed075039015806cfc07683a81c80cc05601b3f41da0cd056f883b419a0adfd07883b415be20ed07582b7c41da0eb066fd03b81d80eb06502a80d50107c83c41d3e00e907303901900a80347883a41920a9f907883a4153f20f10748327c41d20e7054fb03b81d00e706302980cdc20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841ba0d9068f0837c1b20d18083f41c20ddfd070837413bc20dd0668277f41c20dd066f083741b609dfa06f03701b60ca04d016be41c20d904cf08364192099f90708364193c20d906b8267e41c20d906bf083641ae0c9f606f03601ae0c604b015a020f10708347c01c00d10670330190050f007003441980c80480143c41c20d1048f88344192091e10688324123e20e10688327c41a20cd048f0834419a091d10668324123e20d10678247841a20cf048f883841a20cfd10678324123e20d10678327841a20cf064e8833c19a091f1068833c19bc20d10678337b81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013bbc19e0cb063ee034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c0267783ac19e0cb,0xefa0eca0e740e1e0def0dc00d910d620d330cdd0cad0c570c280bf90bca0b9b0b450aef0a980a4109ea09bb098c095c092d08fe08cf08a0084a081b07ec07bd078e075f073006da06aa065405fe05cf05a005710542051304e404b504860457042803f903ca039b036c033d030e02b80262020c01b60187013100db0085002f0000) else (0x4d806e640332e01791008c680362c0171200987003c041fc0fc07c03c01800808083f81f80f007003001010107e83c41c30107f83c41c30107f83e41c30107f83e41e30107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4001fa0fa076037017807cfd07a837417b0107e837417b0107e83b417b0107e83d41dbfa0fb07a83b6020fd07d8376020fd07d83b6020ff07e83effc1f60db05dff83ec1d60bbfd07d83ac177fe0fd07d82effc1fa0fb06dff83f41f60eb8003e41ec0f407403601710007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3fc1ee0d705bff83dc1ce0b7f907b835c16ff20f707382dffc1f20f705bfe83e41ea075f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708083c41a2071f107483440e3e20ef05881c7c41de0d1038c041e20ef038c041e20ef068f883bc1d2071f107783b40e3fc0f007783a81cc0ce0377f03c01de0ea07302b80dde20ef06782bffc1e20ef057ff83c41de0cf,0xdcb0db60da10d8c0d770d620d4d0d380d230ccc0c750c450c150be50bb50b850b550b250ace0a770a2009c90973091c08ed08bd088d085d082e07fe07ce079e076f0740071106e206b30684062d05d60580052904d204a304740445041603e703b80362030b02b402840255022601f701c701970168013900e3008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0x20a045002aa014ac40f4f8a5703021800d4a840bfc0c003f0103f018007c0207c03000f0040f006001c0081c00c00300103000aa040cc0600130081900c002401030017404001d6002b808002ec005601000598009e020007b0010a040f105982940e2033012fd03641a5e006c8349f507a7d40e9f10787c40e1c10606cc165b3019694149a5012404103fe07ffd03efd81efdc0efde06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ceb815f440a39e04fcd026e5812f240938e047bf01fde80f6e40736e037b1018d780beac05752029a7013d080867c03f3a01d,0x70606e206bd06a506810669063a060b05dc05ad057e055c052d04fe04cf04a004710442042003d703b40391037b0365034f03390323030d02f702e102cb02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 9 then (0x10807403764032009b202100cc2019004d900c805f900c805e100c805f500cf40332c01a00b8e027003d801e7e07f01fbc91dfe7c07e01f3bf1dae7807c01e3b51d544e7d58e87d50e83d08e5a26be8472f9a81d406ae5c719133f2c38cccc0e603371838189978b1c0f811bbe6007001825a06d016b6d1b1e5606b015b631ac44abac0d3b27033809da70d13260330099a20ceb978c92241900180040c9463511de4a31be4831ac740ba01d63631088df1b188f1a18863405a00d30617e6fc17962c05600b2f21746e816ec4471102880456e8b4f0f027803d698b270e02700390c02600315a0aab080240021550a7e20baa8541,0x7a107810760073f071f06fe06de06be06ab06990678065706460622060a05e605ce05aa0585056d05550530051804f404cf04b70493046e0456043e041a03f603de03ba0395037d03590341031d030502e002bc0297027f02670243021e020601ee01ca01b2019a0176015e0139011500fd00d900c1009d00790061003d00180000) else (0x5c01e008003881b80d80610168047801b2072f001479d0cbf5f8ad3d60cb055fd83ac197de0eb055f783ac197f60ef075f783b41d7ee0e7063f7839c14fde0e7063fb83bc1cfde0e9073f5839fac1cbce0e5fb06d826f6c19609bfb06d832f7c1b609bdf06d832f741b609bdf06e836f7c1ae097f706f835f7c1ae0c7d906b831f6c1afd40da067033019604aea06d033019608a0256b03381900c7043011b981ac0c8063821808dba0bd04eee827411bba0a104ede828413b4209d046ee82741373a09b046d08274137b40ba04f027013601ad904c8226e4132089a104c82272c15608bcb04d822f2c11a08b9b046822f1c1120878b043fb03580afd81ac097b40d604bf606d035f7033811f4819c04fbc0d2067f605b00dfb02d812fb815c02fdc0ae047,0x92708b60893087d0865084d082b080907e707c507a30781075f073d071b06f906d706c206ad0698067606540632061005ee05cc05aa0588056605440522050d04c4047b043203e903c703a503830361033f031d02fb02d90290026e024c022a020801e601c401a20180016b014a0129010800e700c600a500840063004200210000))) else (if page < 12 then (if page < 11 then (0x8d034bc0011d54017804401f55003e011007d5410e086022005001800a404001100755409702b80dc03e01800bc01c00d004f082d014209f042554005001aaa14ac09e011007f0834019e0ca063023ba11c0c1680a505102100d4066016f4238c81a80cdf507e83e7841680a104882133c1920a604b024411c0870034001e20ee06803341920b005101c3b81bc0d006782f813e09a047021c09c01eff06782f816e09f04d023810fdc0d0067832818c08ee805802a414c0a40444d426603f81c40dfe20ed07302b41450007e83c41dc0e406802c01520a20384001fa0f1077034015a0910385c01e008003f81c40d605002680c3bc1c80cf057828bfc1de0e4057828b971c0c1cc0e403c81c40d2025ff077839019e0a2d005802a414009f048821c0217804001e40ec0680308124071a505682a7fc1e20ef072028bc41de0e4067828b101680a76819c0cb055822bc41de0e4057828be81c00d951018806402a013008b02021290077034015c0a004f0248023401600af051028012208c0084001c20dc06b8340141ac09e04b8227b81b80bc057028013c07c01f00d003aaa14ac25c0ae03701780a004f01f00c005e02000fe222bf888f8019c08003701840bc05b028013c04001b0077c41c20de06d833c14009b047018009d3901cba81cc0e40515d02d01660a20195380dc05e028013c094007be050027c13409604779313ff7f13ef6b13cf57139d1022810c084be05802bc1540a604758010006102d81600a00209684ac14e03701780ba059028013c01db305d82dfe01a4,0x11dc11c511af117d114b10cb104b100f0fea0fab0f620eef0ebd0e9a0e5e0dfb0d8a0d000c9d0c540c0b0bcd0b910b130aaf0a3e0a0209c60960092408c1085d083a07fe07c207a20766072a070706bd06a6064205df0595056604ea0443041e0387030902f202c30287023001e701cf01b7019f01870158010f00b8003900160000) else (0x55402780bc01f9c0ae037014009e04a02300f806002f015003a48074036018c0c40440123bc1ce0b805802a4110028f6077039c18c0b105482940cdd08e3207103780be000f907383601700b705481e3901980c504267832c1920c70510213c41da0e6066828bdc1900c704369014009901f80ec05fbc0be051028013e0960488213661a507e83e81d80dc05e02d00f9c80c806282128813e09d04d825c109c20d705b82d015e0a204f82134a0f1038f083741b20cd05a0212aa013c03e00fd8e07f02f813f1108b4447d00e0700070836c1a00a004dcc81c00d95380e206102f013c08c02f0077f837c13fb1c0fe06102fec7030817c09f88844621fd8e14e03701780a004f026803800ffa0e106e83641680848003b81c20de068033c14008e030013b841be0cfe106f827f10088f7c19e09f8003fc1dc0de05f02dc13607edde261b4c21d8003841bc0db06803241680a00424001c20de066832414192c483a7449fa2449b9d4493b1c4afb1c0b4056db625b9500a9f00d906b0320130058f807003641ac09802c7003641ac0c804c0163f01c00dd06d02700b9b40d6b24219ad0211ff06f833f6381fc0be01ffc06e836819809c02e7f83841bf6809c04c0213f01f00f507202d380073,0xe5f0e2d0d960d3e0ce80c850c460be20bb30b6a0b2e0aff0ab50a5209e109b20969090608e3089a08680836081107f907af078b0727070506d306a1067c060905c00542052004fe04e604c404600448043003bf0375035d0345032d031502fd02d802c002a90260021701ce0185017001580140011e00ec00a30081005200160000)) else (if page < 13 then (0x12f07883381800b805b82a412007f038814008003e017806401dfc0e106f030016e0ae054828013a051027810002200e8803c41800b805b82a412005002000c00400190074001e20e106f033414009d03055410f03f81e20ae04f02400fe071037017807c03b01980c005e01d008803b4a0c005a02b815209e04801fc08003e00774238c955025c0ae03700f806002f016803ab812006e02800f806002f016806402200e005cfc10007b03b819e0be03f6002a40de04f02000be3a0e003c41dc0d005c82dc1600af05481c005a00bf1068833818009103f81e40dc05e02000f801d800b405481fc0de040017c580a901880bc0234f06883000fe07b038813c08003fb803e81e00ea06d83441800be04001f00e206e03601000757007802000e206e03601400530007083781b00d004ec780bc03e00f806802c00e97833810007f03701780b605002780f801d9c09004001fc0e206102780f806002f010004763844410006e03081780a004f010003bf01f60ea06e82eb401600a00488238119b1cb4c07d03081740b3dc0e606d833c13e08b043013808d1d08d836603f017807ed3018404201fe84717363955029c0e506701b80bc05002780380178884461a5072f703a81bc0da0678238114087d283781b60be050027c11df0077039017c0b0057823a3511185801c00c004001fc0c20500268100041fc0e006002040e3e20c9058026412208e0466c72aa05380dc050027813403f900a804c022410c084d8e5540a703380dc06b02f014009e00ec440a80147c41c20cf051028013a0910420180021f1070834019e0b105002380c1a501680a66612605c01e00ef06f033c1940ad051028012208404001c40a203001480424c12403b81bc0cf0510238108071028ff83c41c20d0067828011c060b4c01c00c6702180dc05e027813409202600b0038010007a401a00b0050024803c00f0007c83d81d00d805c74238b83940d4066aa825a12b04bc0dc04f01f008003e00e9684ac05f027807fa11c64aa812e05701b807c03001780a401da507e83b019a0c905682881400910470210099a507e83341920ad051028013e09104278833c15a0a00488238119c005b82d6dc14209f0488212d3155022007102800a40400110076ee358f883901680b10528288122084aa824e07f83a81be07a03601ac0a004d01780aa000ff07b03b81b60be,0x1af91a2d197c18d71873177e16f3166615cf1577152e148813f1139b135d12ec122d11c9117f1128109d10060f860f4a0f010eb50e450dfa0dc80d210cef0c8c0c350bde0b450b090ab30a4d0a040984095f08e1087d085a076606e70684065f05c80571052704e80468042a039d030502870231020e01d2015f014700e4004a0000) else (0x1c0078030016e0a2027010005e02800fe8033c1600a9051028013a09104702130016e0400140063639698aa821e037013c09203e00f8074023e20c005b82c014c04001f80b803fb1caa814e037014009e04900fe002dc1600a9037813c08002eff07a83c41c80c005a02c00e0061028813c081800b4054813c08003e017807c0233f08e83800f106f033c16e09b04702100e204e01f80bfb81bc0c004701840a204e0200046410e003c419e0b701f80bc03ffe0f1070833c17c08e0277190b804b81e00c003701840a004001f80bc05a01f0077d418008103881840817007802000e206e034014005bb1c2c008003081780a00490100077b01b80cd0650310119d08e3217009703c0100071037018406002f016804401ddc0de068033c14409b047021009d55005e01f007e002dc11e0408f83f819c0c005a02a40dc06102f01400800200074c81a506002d0152040b505301980c003f81b80d806b03001780a004f02000a803801b00700300158006f027810005ffe0f507883901a00b405802b414408403855429589684ac23a11b07001e20ae03881b80a004f01780a404001f0077f83c41c80e105f02dc1456982c00ff07883801a00c005802a40e005e0280100041fe0fd07883901a00b005102100e1fe0f106002d0122071028813c081b1c2fc0fe03f81e40e206e02f00f80373c09802e00ff07c03d41e00e405f02ec16e0b405682040e206e02800c00537007803781800a004881b80d0060028010006002db4c0f006703000bc040014808002200eb4c02100f8047a11c64d8e5540a703380dc05e028013c01de20c005c02c014c0400140064022009d8e55411d07001fc0f106702dc13c07f03881b80a004f018808003e0190077803381800b405482400bc040018008003200eaa8110048014006002d010006402200ef00600100062011e8471903881bc09ffc0f107083381800b705702a013e090020006401db1caa823a0e003c419c0b705702400fe071028013c05e02900880380110007f83b81c80de05f02dc1457009703fc1e00cf06002dc15c05002000c005201f0076c72aa047813c05e01f008003e01900755409702b80dc03e01d80c005e0290075a62aa044012005001800a403a01100700238c9b1caa81c006702b80fe071028013c07c03601780a402200efe06002dc15c09f04c814409e040014804401dd08e326c72aa044419c0ae02f014009e03001780a401dfe0c005a027c0a204f02000471109904461a5014f4238c955025c0ae03f80f806002f014803ba11c642e012e07802b810007102800c005e029012803b6381840be01fff07703901c20de06002dc08003f017807f63955043c11e04f017807c02000e803b2518343800b4aa8110048018409e030016806402200e,0x1f751ef71e7a1e3e1db11d411cdb1c781be11b711abe1a4e19e9199318df1895183117be177516c11651161f15f0154b1500140d13d11347125f1209115510e510750ff50f010e5c0ddc0daa0d1d0ca00bab0b140a940a580a190975088d0829077706f7067705ea051c048503d1036e032f02a201ee01bc013200b200800000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<895 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3521 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000000001000000000001008000040000000000000000000040010000810080000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3522 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3522 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3522 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3522 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3522 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3522 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3522 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3522 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3522 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3522 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3522 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3522 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3522 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 63, refAt (832+i.val)<3522 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<895) : refAt i<3522 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3522, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<895) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3522, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<895
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21782b98085e059e0217816f8085e057a021782c98085e0c82021780ed8085e03aa01e48096c0f34025b05810096c1474025b050d0096c116c025b04fb0096c15f4025b04130096c16e4025b04210096c10a4025b042f0096c10c4025b04f90096c10cc025b04370096c10ec025b06070096c111c025b060d0096c16ac025b042b0096c108c025b06310096c0f44025b05010096c1b3c025b044b0096c113c025b04570096c1154025b04510096c1504025b03e10096c1914025b03ef0096c16a4025b04390096c1be4025b04710096c107c025b03dd0096c0df4025b05850096c1b4c025b06830096c1074025b041b0096c105c025b04150096c1044025b03eb0096c1674025b043d0096c168c025b05b30096c10b4025b06fd0096c0f8c025b054d0096c07bc025b012d010bc0de4042f022f010bc08a4042f063f010bc085c052703970149c098c052704270149c0fd40527058b0149c155c0527020f0149c0ca4052704890149c0fb40527063b0149c084c052702990149c0a4c053f0291014fc1bec053f04c7014fc070c053f043f014fc0724053f00e7014fc06a4053f0101014fc142c053f0195014fc0844053f0189014fc05ec08a5029981f780a660c76029981f680a66079a029982c080a660a3a0299828680a6608b60299822a80a6608a20299822780a6608ae029981fa80a660aae0299827d80a660afa0299820980a66053e0299814c817de07ce05f781f4817de0c7a05f780b2817de032a05f7836f817de031205f7808a817de02f605688109c0e2c042704a10109c13d404250549808581526031e05498080815260312054980738152602fa05a08244c0a8c09130565037d40ca6070a0329832480ca60df60329815181112041f03790107c0f34041f04fb0107c15f4041f04130107c16e4041f04210107c10a4041f042f0107c10c4041f04f90107c10cc041f05a70107c1694041f03dd0107c0e8c041f06270107c1bec041f05bd0107c070c041f03ed0107c0724041f00d70107c06c407cd012d8217804b60b56012d8215804b60846012d8318804b607c6012d80f7804b6079a012d827d804b60afa012d8209804b607a2012d8280804b60c8a012d82a6804b60706012d82c0804b60a3a012d8286804b608b6012d82dc804b60842012d8214804b60862012d827c804b60866012d821b804b60876012d8303804b6088e012d8306804b60d9e012d8225804b6089e012d822b804b608aa012d8228804b60a82012d81f0804b607de012d837c804b60da6012d8341804b6083a012d820d804b6082e012d820a804b60822012d82e9804b608b2012d822e804b608c2012d8232804b60a26012d82d9804b607d6012d82ce804b6087a012d8291804b609ee012d82c7804b6080e012d82d3804b60b4a012d81ee804b6080a012d8354804b60d6a012d82bc804b60dfe012d8355804b60212012d8018804b602ba012d8380804b60d3a012d81cb804b6044a012d8194804b607da012d80968083e0aae020f82338083e0b1a020f83508083e0786020f80818083e0202020f80768083e0c9e020f81f88083e06be03f28096c0e5c025b042f0096c16ac025b042b0096c108c025b03cd0096c13ec025b057d0096c104c025b03d10096c1404025b06450096c1534025b020f0096c16340259020f81f78083e07ea020f831d8083e010a020f80ab8083e07ca020f80948083e041e04528096c0fb4025b042f0096c16ac025b042b0096c108c025b03cd0096c13ec025b057d0096c104c025b03d10096c1404025b06450096c0fbc025b06a10096c0f0c025b01570096c0404025b012d0244c03b4091303f30244c0d7c07e1032981e880ca60a02032981e380ca6085e032982d580ca608560329821180ca6079a0329827d80ca60afa0329820980ca60c8a0329836980ca60a9a032981cb80ca60c7e032980ff80ca603de032982c080ca60a3a0329828680ca608b6032982dc80ca608420329821480ca608620329827c80ca608660329821b80ca608760329830380ca6088e0329830680ca60d9e0329822580ca6089e0329822b80ca608aa0329822880ca60a82032981f080ca6078a032981f780ca60ba60329822c80ca608ba0329823080ca608ca0329828980ca60a220329828780ca60b7a0329838180ca60aae0329823380ca60d42032981e180ca606ce032981b180ca608be0329823180ca6025a032980a980ca609120329808c80ca60a92032981f380ca6065205f78135817da0e0705bd0381c0e5c0e07042f0381c16ac0e07042b0381c108c0e0703cd0381c13ec0e07057d0381c104c0e0703d10381c14040e0706450381c15340e0703ef0381c16040e07051d0381c16e40e0704210381c10a40e0704310381c13e40e0704330381c10dc0e07043b0381c181c0e0704470381c174c0e0704590381c11740e0704610381c14440e0703dd0381c1c0c0e0b03f50382c02140e0b03e50382c083c0e0b020d0382c146c0e0b04530382c142c0e0b03b10382c04a40e0b02710382c055c0e0b02e10382c06740e0b032501f841c0e0d42070381e181c0e06c6070380ab81c0e025a04628380c07bc0e03042f0380c16ac0e03042b0380c108c0e0303cd0380c13ec0e03057d0380c104c0e0303d10380c14040e0306450380c15340e0305410380c0f840e0303c70380c0f140e0303ef0380c1b4c0e0305810380c14740e0305b90380c10840e0304290380c10c40e0304f90380c10cc0e0304370380c10ec0e0306070380c111c0e0305d30380c11640e03045d0380c11840e0304650380c144c0e0305110380c143c0e0305b30380c0fac0e03059d0380c10f40e03050d0380c116c0e0304550380c0eb40e03058b0380c1a240e0304670380c11140e0302630380c1a840e03063f0380c0f0c0e0303670380c0d8c0e0301ff0380c117c0e0304630380c04b40e0301570380c054c0e0304890380c04640e0305490380c0f9c0e0303290380c09ac05c106ff806e81bfe0c4e06ff82de811120dfb03cd037ec13ec0df9) (ReplayFast.packedGroup 3 0x1e100f1c0ffc03c7039703384075603c601d580ea80792036703df00d9c16dc036703cd00d9c1834036703dd00d9c1be40367037d00d9c16140367042f00d9c16ac0367042b00d9c108c0367063100d9c1b4c036704fb00d9c15f40367041300d9c148c036704f700d9c163c036703a300d9c085c0367040500d9c079c036706fb00d9c06cc052701cb0149c06e4052704ad0149c142c052701d100f24085e0746021781ef8085e0da6021781e68085e0c1a0217827d8085e0afa021782098085e0b72021782108085e0852021782178085e08620217827c8085e08660217821b8085e0876021783038085e0b66021782d38085e07ba0217806e8085e01b60217806a8085e088a021781f38085e086a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e581ee8079606fa01e582c2807960da601e582988079607ee01e581fd807960a4601e5827b80796080e01e58201807960b1e01e58202807960af601e580f180796070a01e582b9807960d5601e581f68079600da01e580ae807960ce601e5836c80796072e01e581e1807960c7601e582a381a8203c7038d00f1c075403c705e100f1c075c03c7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e582fa8079600e201e581c68079607be01e582db80796085e01e582d580796085601e582118079609f601e582be80796082601e581e8807960a0201e58322807960c1a) (ReplayFast.packedGroup 0 0x1e581e6807960b0201e5828e807960a1a01e5822d8079607de))))))
def a0 : List (Nat × Nat) := [(150,0x3c01800b7027010005001f), (217,0x1a5067830016e071028810005001e), (234,0x37816e0a004f826811c01e), (241,0x8281bc0b7051028013e09d048023810806e02800c005e02d00f006402200e), (242,0x38c83c019e0c005b82400a004001780b403c019), (263,0x3b819e0c005802a413a09104701c40a2040), (265,0xcb05d02b01560a2), (267,0x34a0de06002dc13a071028810003c011), (404,0x2d3098019e0b0054828813a091047021004201f), (580,0x1c20cf05a02c01520a204e824411c084), (676,0xd8e11f07f038010007f03701840bc05001f00ec040019), (895,0x980498248077033c14408e04201c40a2011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e700fdc079403f706f900fdc18c403f7060d00fdc1a0c03f7041d00fdc106c03f7041700fdc105403f7041100fdc160403f7051d00fdc10ec03f7060700fdc111c03f705d300fdc116403f7045d00fdc143c03f703eb00fdc167403f7043d00fdc163c03f705d500fdc101403f706b500fdc199403f701ff00fdc07ec05fb03ed017ec1a2405fb069d017ec042c05fb0031017ec19ec05fb06ab017ec004c05fb024b017ec106405fb047d017ec117c05fb0541017ec040405fb0501017ec068c079d01ff81e6807fe09f601ff82be807fe082601ff8217807fe0b5601ff8215807fe084601ff8291807fe09ee01ff82c7807fe080a01ff8203807fe0daa01ff81c6807fe070601ff81f5807fe0b3a01ff82dc807fe084201ff8214807fe086201ff827c807fe086601ff821b807fe087601ff821e807fe077201ff8180807fe07ea01ff82c5807fe0d3a01ff8018807fe00de01ff8009807fe0aea001480fdc0f3403f704fb00fdc15f403f7041300fdc16e403f7042100fdc10a403f7042f00fdc10c403f704f900fdc10cc03f7043700fdc16a403f7043900fdc0a8403f705ab00fdc183403f7068300fdc107403f7041b00fdc105c03f7041500fdc104403f7042b00fdc108c03f7052300fdc13dc03f7058f00fdc101403f706b500fdc0e0c03f703dd00fdc0df403f7058500fdc1b4c03f7058100fdc147403f7043b00fdc181c03f7044700fdc174c03f7045900fdc117403f7046100fdc119403f7051300fdc0fac03f7059d00fdc10f403f7040700fdc0a4403f7028f00fdc17bc03f703e700fdc002c03f7001300fdc00c403f7069d00fdc162c03f7046700fdc1b9403f7036900fdc092403f7065d00fdc0d7403f704c500fdc13540b2501e5809680796079a01e5827d807960afa01e58209807960b7201e5821080796085201e5821780796086201e5827c80796086601e5821b807960b5201e5821c807960c1a01e581ee807960df201e581be807960b0a01e582d580796085601e58211807960c6201e58369807960b4e01e581d18079603ca01fb82de807ee0b1a01fb81f6807ee07ea01fb80fd807fe06f201ff8119807fe0df601ff80e1807fe096a01ff80e4807fe035201ff80d8807fe0a1601ff81f3807fe01ae01ff8066807fe079e01ff821a807fe0a0201ff813d807fe0c8a01ff82f180a2203f703cd00fdc13ec03f7057d00fdc104c03f7042f00fdc16ac03f7042b00fdc108c03f7052300fdc13dc03f7058f00fdc101403f7067500fdc037403f703cf028040796074601e5809680796079a01e5827d807960afa01e58209807960b7201e5821080796085201e5821780796086201e5827c80796086601e5821b807960b5201e5821c807960c1a01e581ee807960df201e581be807960b0a01e582d580796085601e58211807960c6201e58369807960b4e01e580f2807ee06f201fb8119807ee091201fb837d807ee07da01fb80e1807ee039201fb80d4807ee036201fb8285807ee07ce01fb806b807ee019a01fb81e7807ee086a01fb8280807ee04f601fb8322807ee0a7a029080f2c04b403cb03cd00f2c13ec03cb057d00f2c104c03cb05b900f2c108403cb042900f2c10bc03cb043100f2c13e403cb043300f2c10dc03cb05a900f2c10e403cb06d300f2c16ac03cb042b00f2c108c03cb052300f2c13dc03cb058f00f2c101403cb01e500fdc0fb403f700dd00fdc1ba403f703cf00fdc14f403f70645028040796079a01e5827d807960afa01e5820980796085e01e582d580796085601e58211807960a4601e5827b807960b1e01e5820280796074601e58096807960b7201e5821080796085201e582188079609f201e5821980796086e01e582d480796087201e583068079607ba01e5837c8079606fa01e582c2807960c6201e58369807960b0201e5828e80796087601e5830380796088e01e582e98079608b201e5822e8079608c201e58232807960a2601e580d980796079e01e58280807960c8a01e5833a807960a7a01e5823380796052201e58147807960dca01e581b480796049201e5832e8079606ba01e582628079609aa059280d9c0ebc036703a300d9c0f34036704fb00d9c15f40367041300d9c16e40367042100d9c10a40367042f00d9c10c4036704f900d9c10cc036705a700d9c1694036703dd00d9c189c036700db00d9c03540367053d00d9c0c2c0367031100d9c0f9c0367043500d9c099c036702cf00d9c19e4036704b10141404b6079a012d827d804b60afa012d8209804b60b72012d8210804b60852012d8217804b60862012d827c804b60866012d821b804b60b52012d821c804b60c1a012d81ee804b60df2012d81be804b60b0a012d82d5804b60856012d8211804b60c62012d8369804b60b02012d828e804b60876012d8303804b6088e012d82e9804b608b2012d822e804b60a1e012d81f5804b60b3a012d821e804b60b46012d8291804b609ee012d82c7804b60a1a012d822d804b608aa012d81e8804b607de012d8280804b6078e012d8322804b60a82012d8367804b607c2012d8225804b6089e012d8228804b608ae012d8096806ce07be01b382db806ce036601e5814980796080a01e580f2807ee07c601fb82a6807ee03de01fb8130807ee044a01fb831f807ee03f601ff80ff80bf6053202fd81f680bf6053e02fd825880bf6095602fd825a80bf603be02fd80e980bf603a202fd82c980bf6087e02fd828580bf6075202fd813e80bf601ce02fd810880bf6059202fd814680bf6052202fd822980bf6077a02fd813980bf60bd602fd815a80bf6025202fd82f180bf60b2e02fd836d80bf605fa033581a480cd60672033581a280cd6066a04ff81fa813fe0c7604ff822f813fe0aae04ff82e4813fe09fe05df80b68177e032e018a814fc0754053f05e100f040a6604c2029982b980a660bbe029983208164a052705b70149c079c052701d50149c1784052701d70149c076c0527050b0149c164c052703710149c07c4052701a90149c09bc0349) (ReplayFast.packedGroup 3 0x3eb007ec167401fb043d007ec0de401fb02a5007ec08cc01fb0329007ec122401fb06fb007ec0fb401fb01c3007ec1a2401fb01c9007ec1a7401fb0373007ec06a401fb01b1007ec042c01fb009b007ec01bc01fb03f9007ec0f9c01fb00eb007ec040401fb0105007ec0f0c01fb00fd017ec0fcc05fb01ff017ec0f3c05fb0501017ec191405fb053d02a9407fe071a01ff80a1807fe029601ff80a8807fe00ca01ff82358025203f7038300fdc0e3403f703cd00fdc13ec03f7057d00fdc104c03f7042f00fdc16ac03f7042b00fdc108c03f7052300fdc13dc03f7040700fdc1b5403f7012d00fdc16e403f7042100fdc10a403f7043100fdc13e403f7043300fdc10dc03f705a900fdc10e403f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12d007ec16e401fb0421007ec10a401fb0431007ec13e401fb0433007ec10dc01fb05a9007ec10e401fb06e7007ec079401fb060d007ec0f7401fb06f9007ec0df401fb0585007ec18c401fb06d3007ec1a0c01fb041d007ec106c01fb0417007ec105401fb0411007ec14c401fb03f7007ec100401fb03fd007ec10ec01fb0607007ec16cc01fb) (ReplayFast.packedGroup 1 0x1fb0383007ec0e3401fb03cd007ec13ec01fb057d007ec104c01fb042f007ec16ac01fb042b007ec108c01fb0523007ec13dc01fb0407007ec1b5401fb))))
def a1 : List (Nat × Nat) := [(126,0x6002dc12204e02000bc05001f), (150,0x1e00c005b8138080028), (217,0x3c41c20de067830013a08e0388144080011), (242,0x1800b705702780a204e02000f805000e), (253,0xde06002dc12004e02000bc05001f), (255,0x29012e078832010207102c014009203e0178038010007), (329,0x19e0b7054828813e09d048823810801e), (332,0x34a0e106f02dc1680af051027c11c084), (335,0x1bc0be05b828814009f04e823810801e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99830380266088e009982e98026608b20099822e8026608c200998232802660a260099804c80366053a00d9814b80366063200d981f38036607d200d9800580366002600d980848036601a600d981e08036604ca00d982da803660cde00d9811f8077a01a703ed0069c0f3401a704fb0069c15f401a704130069c0fd401a7063b031e40266079a0099827d802660afa0099820980266085e009982d580266085600998211802660a460099827b802660b1e009982028026607da0099801a802660b7200998210802660852009982188026609f20099821980266086e009982d4802660872009982db802660da6009982c0802660a3a0099821d802660c0e00998223802660ba60099822c8026608ba009982308026608ca009982898026607d6009982ce80266087a00998220802660b3e009981ee80266052200998147802660dae009981cc802660bde009981f3802660016009980758026600260099808480266013200d3804a8034e029600d380808034e0a0e00d382e48034e088600d382338034e04fa00d381328034e0aba050a8017c16dc005f060d0017c13ec005f057d0017c104c005f03af0017c0a84005f05730017c0754005f04af0017c1b5c005f02dd0017c14f4005f03110017c1914005f03cf028040066079a0019827d800660afa00198209800660b7200198210800660852001982178006608620019827c8006608660019821b800660b520019821c8006607be001982db800660da6001982d580066085600198211800660032002f81f6800be01ba002f8374800be079e002f829e800be0c8a0500800cc0e8c003303cd000cc13ec0033057d000cc104c003305b9000cc108400330429000cc10bc00330431000cc13e400330433000cc10dc003305a9000cc10e4003303df000cc16dc003306d3000cc1834003305ab000cc10ac00330423000cc0f7400330573000cc06cc003301d5000cc0f3c003306d7000cc140400330645029e4003e025a000f81e68003e09f6000f82be8003e0826000f82dc8003e0842000f82148003e085e000f82188003e09f2000f82198003e086e000f82d48003e0872000f83068003e07ba000f837c8003e06fa000f82c28003e0b56000f82158003e0846000f83188003e0da6000f807e8003e07c6000f81828003e03de000f81188003e044e000f81148003e001e001981bc80066054a0019837d8006603860019825a800660392001980d4800660362001982858006609420019810480066042200198148800660ab6001981cc80066098e0019825d8006609b600198171800660bc60019800c800be0636002f818f800be076e002f817f800be05f6002f81cf80a220033060d000cc13ec003305dd000cc0f5c003303c9000cc0f2c00330235000cc0814003303db00f54003e01fa000f80698003e07d6000f82ce8003e079a000f827d8003e0afa000f82098003e0b72000f82108003e0852000f82178003e0862000f827c8003e0866000f821b8003e0876000f821e8003e07c6000f82d58003e0856000f82118003e0c62000f80f78003e0da6000f80968003e0b52000f821c8003e060a000f81188003e044e000f81318003e07ea000f82c58003e085a000f812d8003e084e000f81148003e0dea000f81c18003e0df2000f83068003e0d06000f820e8003e0836000f820b8003e082a000f82088003e0a46000f827b8003e0b1e000f82038003e080a000f835a8003e0af2000f834e8003e005e000f80188003e001e001981f68006601b2001981e7800660a02001981e2800660a82001981f0800660d560019802f800660032014780018051e0016014783588051e07ce014782b88051e053a066a806cc00c401b3010b006cc18ec01b30549006cc040401b30147006cc11f40025000f81e68003e09f6000f82be8003e0826000f82178003e0b56000f82158003e0846000f82918003e09ee000f82038003e0af2000f81c58003e0b72000f82108003e0852000f82188003e09f2000f82198003e086e000f82d48003e0872000f81ee8003e0a62000f81fb8003e07f6000f82018003e0b7a000f81508003e0522000f81ce8003e0942000f827a8003e0a16000f81ff8003e0c86000f80128003e04ee000f800780366002203e88069c0f8c01a7042f0069c16ac01a7042b0069c108c01a706310069c07bc01a706d30069c04b401a703cd0069c13ec01a7057d0069c104c01a705b90069c108401a704290069c10c401a704f90069c10cc01a704370069c16a401a704390069c0c1401a702310069c089c01a7025b0069c08a401a7060d0069c0f7401a706f90069c0df401a705850069c148c01a704f70069c163c01a705a70069c0e8c01a700d3006cc101401b30489006cc1bec01b3020f006cc0fb401b301c3006cc12d401b303cf006cc072401b30501006cc06c401b30645006cc150401b303e7006cc178c01b30213006cc033401b30289021a4034e074600d381e68034e09f600d382be8034e082600d382dc8034e084200d382148034e085e00d382188034e09f200d382198034e086e00d382d48034e087200d3821d8034e0c0e00d382d98034e0b4e00d382d28034e07ba00d3837f8034e079e00d382808034e0a8200d381098034e052200d382ad8034e0b7a00d381f68034e01b200d380698079607ce01e5821a8079605d201e58135807960bda031e807ec0e0c01fb012d007ec0f3401fb04fb007ec15f401fb0413007ec16e401fb0421007ec10a401fb042f007ec10c401fb04f9007ec10cc01fb0437007ec16a401fb0439007ec1be401fb05ab007ec10ac01fb0423007ec18c401fb060d007ec1a0c01fb041d007ec106c01fb0417007ec105401fb0411007ec0fac01fb059d007ec10ec01fb043d007ec148c01fb04f7007ec163c01fb0407007ec175401fb038d007ec1b5401fb06e7007ec079401fb00fd00fdc101403f701fb017ec1ad405fb0665017ec0eb405fb058d017ec1a7405fb03f5017ec00c405fb006f017ec199c05fb0013017ec15d40029) (ReplayFast.packedGroup 3 0x9981eb8026607920099828180266084e0099804c803f6077200fd8180803f607ea00fd831d803f6010600fd82e4803f601b200fd8009803f6002a00fd823e803f60aea00fd80868040201b30083006cc0e3401b3006d006cc063401b30067006cc01ec0311009981e6802660bba009981eb8026607960099827d802660afa0099820980266085e009982d580266085600998211802660a460099827b802660b1e009982028026607ba00998369802660c1a009981be802660b0a009982dc802660842009982148026608620099827c8026608660099821b802660b520099821c8026607be009980178026607da0099801a802660032009982db8026608e20099820f802660b020099828e802660876))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9982918026609ee009982c780266080a00998203802660af6009981c68026607ba00998369802660c1a009981be802660b0a009982dc802660842009982148026608620099827c8026608660099821b802660b520099821c8026607be009980178026607da0099801a802660032009981f5802660b3a0099821d80266087a00998216802660bba) (ReplayFast.packedGroup 0 0x9981e68026609f6009982be80266082600998217802660b5600998215802660846))))
def a2 : List (Nat × Nat) := [(7,0x1800b7027010005001f), (12,0xf106002dc13a051027010003c011), (23,0x31107001e20e106782dc13e09d047021009c01e), (76,0x3c41800b704801c409c04001800bc03c019), (105,0x46a16007f03801800710280134080020), (108,0x4441fc08003f81b80bc03b01980c005e00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a7003cc006400f306b3003cc048400f300b9003cc07bc00f3044f003cc115c00f30645003cc11bc00f30531003cc0fdc00f303fb003cc100c00f3042d003cc18fc00f30229003cc098c00f3025b003cc0fd400f30427003cc009400f303ff003cc1b3400f3021102294006e07de001b82178006e0b56001b82158006e0846001b83188006e07a2001b82808006e0a82001b81f08006e079a001b83068006e0df2001b80058006e0742001b827d8006e0afa001b82098006e0a46001b827b8006e080e001b82ec8006e07d6001b82ce8006e0b72001b82108006e0852001b82188006e09f2001b82198006e086e001b821d8006e087a001b82208006e0b3e001b82d18006e0c2e001b80078006e07ba001b83698006e06fa001b82c28006e078e001b80178006e07c6001b81178006e0aca001b80288006e0552001b81f48006e025e001b81578006e07ce001b82c08006e0a3a001b82868006e08b6001b83038006e088e001b83678006e0896001b83538006e0032001b83598006e0242001b80708006e02c6001b80f78006e0706001b822a8006e08a2001b81c88006e0a62001b81fb8006e0802001b81fe8006e085a001b80ac8006e02ae001b81d98006e0232001b808a8006e0786001b81f88006e089a001b82b58006e0496001b826f8006e064a001b804f8006e0406001b82f98006e0352001b81d38006e057e001b81fc8006e087e001b82948006e003600798046801e6048200798121801e601be007981cb801e604b60079828c801e60a4e00798213801e600fa0079803c8047a00a303790028c008400a301c50028c06e400a301a902854003e079a000f827d8003e0afa000f82098003e085e000f82d58003e0856000f82118003e0a46000f827b8003e0b1e000f82028003e0d52000e8017c0fac005f059d0017c0f34005f04fb0017c15f4005f04130017c16e4005f04210017c10a4005f042f0017c10c4005f04f90017c10cc005f04370017c10ec005f043d0017c1104005f059f0017c168c005f000b0017c185c005f05ab0017c10ac005f04230017c148c005f04f70017c101c005f05d90017c1604005f051d0017c1434005f045b0017c0fbc005f06070017c111c005f060d0017c18c4005f03d10017c1404005f06cf0017c112c005f06a70017c1154005f04510017c1504005f03e10017c0f1c005f03a10017c0f74005f06f90017c0df4005f05850017c1b4c005f05d30017c1164005f045d0017c1184005f04650017c144c005f05b30017c1094005f042d0017c0e34005f00710017c003c005f00190017c1acc005f00b50017c058c005f01210017c19cc005f064b0017c021c005f06e30017c14d4005f04670017c1114005f05870017c1594005f06b90017c008c005f00210017c06fc005f04b70017c0fa4005f02dd0017c04bc005f03c300ab4008e07a6002381f78008e00e2002381e88008e0a02002381e38008e079a002382c08008e0a3a0023827d8008e0afa002382098008e0b72002382108008e0852002382178008e08620023827c8008e08660023821b8008e0876002383038008e088e002382e98008e08b20023822e8008e08c2002382888008e07ba002382868008e08b6002381548008e055e002381f48008e07ce002380978008e02320023808a8008e02ae002381f88008e089a002382b58008e0ace0023826f8008e00a20023804f8008e08c6002380bf8047a004303790010c072c004301fd03284006606f20019800580066079a001983068006607ba0019837c8006606fa001982c280066085e001982d580066085600198211800660c62001983698006609f6001982be800660826001982dc800660842001982148006608620019827c8006608660019821b80066087600198303800660b66001982d38006607460019806380066017a0019806180066088a0019821a8006607ce001982b280066037e001980d88072a001f03cd0007c13ec001f057d0007c104c001f042f0007c16ac001f06830007c1074001f041b0007c105c001f04150007c1044001f042b0007c108c001f05230007c13dc001f058f0007c1014001f06b503564002e085e000b82d58002e0856000b82118002e0c62000b83698002e079a000b827d8002e0afa000b82098002e0b72000b82108002e0852000b82188002e09f2000b82198002e086e000b82d48002e0872000b80968002e001e000b81ef8002e0016001981f180066060a001980f7800660462001981308089a001706f90005c0f34001704fb0005c15f4001704130005c10bc001705ab0005c10ac001704230005c148c001704f70005c163c001703dd0005c1b4c001706310005c18340017037d0005c1614001705b90005c1084001704290005c10c4001704f90005c10cc001704370005c16a4001704390005c003c001703df0005c0a4c001704050005c04b40017002f0005c0fb4001700350005c0064001705b70005c0e44001705310005c0fdc001704070005c1004001703fd0005c0fac0017059d0005c10ec0017043d0005c168c001706070005c111c001705d50005c0e340017057b0005c1994001700990005c0f3c001705010005c1914001705410005c1b3c0017053d0005c0f840017044b0005c1aac001700230005c01b4001700fd0005c051c0017029f0005c0a74001704b10005c12ac001704b50005c0f9c001701df0005c002c004300eb0010c0dec004301d30010c0744004300210047c164c011f043f0047c142c011f03f90047c0e4c011f03a90047c023c0297037500a5c09f40297064d00a5c0b24029701b700a5c0a34029704df00a5c07cc029704e900a5c0e2c0297024700a5c094c0429014782db8051e05220147836b8051e0abe014780ef8051e0a16014780e98051e04fa0592807ec0e3401fb03cd007ec183401fb04fb007ec15f401fb0413007ec10bc01fb05ab007ec10ac01fb0423007ec148c01fb04f7007ec101c01fb0581007ec147401fb050d007ec116c01fb0397007ec099401fb0673007ec199c07e9) (ReplayFast.packedGroup 3 0x3d1003cc140400f303c5003cc10bc00f305ab003cc10ac00f30423003cc18c400f30541003cc0f8400f3001b003cc017c00f30059003cc0fbc00f303cd003cc183400f306f9003cc002c00f303a1003cc13ec00f3057d003cc104c00f30523003cc13dc00f30407003cc176400f303eb003cc167400f305b9003cc108400f30429003cc10c400f304f9003cc10cc00f30437003cc10ec00f3043d003cc110400f3059f003cc168c00f30617003cc003c00f303dd003cc1b4c00f3037d003cc161400f303c7003cc00bc00f303e3003cc08bc00f30565003cc014400f302a9003cc0fa400f3012f003cc0ebc00f30581003cc147400f3050d003cc116c00f30607003cc111c00f306cf003cc112c00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f82be8023e0826008f82178023e0b56008f82158023e0846008f82918023e09ee008f82038023e07d6008f82ce8023e0b72008f82108023e0852008f82188023e09f2008f82198023e086e008f821d8023e087a008f81d08023e0d4e008f83598023e0242008f805b8023e0172008f82b88023e0d9a008f80468023e0ad2008f808a8025200f3) (ReplayFast.packedGroup 0 0x23e07ce008f81e68023e0b02008f828e8023e0a1a008f822d8023e09f6))))
def a3 : List (Nat × Nat) := [(5,0xc005b8138080028), (7,0x3c019c0c005a02a412005e020007c03200e), (12,0x30016e0910388144080028), (13,0x7803841800b702000c005001f), (16,0x3401520a5050024411c08c), (17,0x2660fa85c02d40f007083441800b404881b80d2050027810005e02d), (23,0x3c01800b702000bc05001f), (40,0x1a00b005482941440a004e824411c084), (60,0xf007703841800b702000a003e01b), (71,0x38c83301900c003f81c40d806002f01600a004f02000a803801b0070030014008), (126,0x38c84b81800bf05b82a413e04001800bc05a00e), (163,0x3b81a00cf05f02dc14409f047021009c01e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f81f78013e07d6004f82ce8013e079a004f827d8013e0afa004f82098013e0b72004f82108013e0852004f82178013e0862004f827c8013e0866004f821b8013e0876004f821e8013e0882004f82cf8013e077a004f80bd8013e02f2004f80b98013e0cc204428017c0f34005f05810017c1474005f050d0017c116c005f04fb0017c15f4005f04130017c10bc005f05ab0017c10ac005f04230017c148c005f04f70017c101c005f03eb0017c1674005f05b90017c1084005f04290017c10c4005f04f90017c10cc005f04370017c10ec005f043d0017c002c005f00270017c0fb4005f05c70017c0e84005f03ef0017c007c005f00190017c181c005f04470017c1834005f06310017c0f44005f05010017c1b3c005f044b0017c1a9c005f06b30017c058c005f00b50017c003c005f03df0017c0f74005f06f90017c0df4005f05850017c079c005f05410017c0f84005f03c50017c1b4c005f038d0017c01c4005f00fd0017c0a7c005f05cb0017c18ec005f01570017c1b7c005f01290017c016c005f05690017c122c00d1002781f78009e003e0027800c8009e001e002781ef8009e079a002783068009e07ba0027837c8009e06fa002782c28009e03ce002782c08009e0a3a002782868009e08b6002780058009e09f6002782be8009e0826002782dc8009e0842002782148009e085e002782188009e09f2002782198009e086e0027821d8009e0c0e002782238009e0b56002782158009e0846002783188009e07a2002782808009e0d9e002782258009e0d4e002782a08009e07c2002781d08009e0da6002781f58009e0b3a0027821e8009e0882002782cf8009e0a62002781fb8009e07f6002782918009e09ee002782038009e0806002782168009e0b760027814c8009e03aa0027814f8009e07c6002780ec8009e0bc2002780eb8009e03b6002781cb8009e0bfe002780388009e084e002782858009e07fe002782218009e009e002781b88009e03e2002780d48009e034a002780518009e073205fc800fc003c003f03cd000fc1604003f051d000fc1434003f045b000fc002c003f03ef000fc13ec003f057d000fc104c003f05b9000fc1084003f0429000fc10bc003f0431000fc13e4003f0433000fc10dc003f043b000fc181c003f0447000fc1834003f05ab000fc10ac003f0423000fc18c4003f03d1000fc1404003f06cf000fc112c003f06a7000fc1504003f03e1000fc0e84003f06f9000fc0fac003f059d000fc10f4003f0523000fc13dc003f058f000fc101c003f03dd000fc14c4003f03f7000fc1014003f056f000fc1aa4003f00cb000fc006c003f03ed000fc171c003f003503564006e079a001b827d8006e0afa001b82098006e085e001b82d58006e0856001b82118006e0a46001b827b8006e0b1e001b82028006e07be001b83068006e07ba001b81be8006e0b0a001b83698006e0a62001b81fb8006e07f6001b82038006e0806001b82b98006e0b76001b814c8006e03c603e28007c0f34001f05810007c1474001f050d0007c116c001f000b0007c0fbc001f04fb0007c15f4001f04130007c16e4001f04210007c10a4001f042f0007c10c4001f04f90007c10cc001f04370007c10ec001f06070007c111c001f060d0007c16ac001f042b0007c108c001f06310007c0f44001f05010007c1b3c001f044b0007c1a9c001f06450007c0e84001f06f90007c1b4c001f06830007c1074001f041b0007c105c001f04150007c1044001f03eb0007c1674001f043d0007c1104001f059f0007c168c001f05230007c13dc001f04070007c0e0c001f05d90007c185c001f002f0007c0f8c001f000f000dc08bc00370019000dc1acc0037010f000dc02cc0037001b000fc0fb4003f0649000fc1a74003f0397000fc18fc003f054b000fc18ec003f0101000fc11dc003f00e7000fc00b4003f052102d04006e079a001b82c08006e0a3a001b82868006e08b6001b827d8006e0afa001b82098006e085e001b82d58006e0856001b82118006e0a46001b827b8006e080e001b81f58006e0b3a001b82dc8006e0842001b82148006e0862001b827c8006e0866001b821b8006e0876001b821e8006e0016001b82ec8006e0742001b82208006e0b3e001b82d18006e0c2e001b81f78006e0c0e001b82238006e0c1a001b83188006e07a2001b82808006e0d9e001b82258006e0d4e001b837c8006e001e001b800c8006e0d66001b80908006e005e001b81f18006e045e001b80f78006e089e001b822b8006e0a82001b81f08006e0c8a001b81e38006e078a001b81ee8006e06fa001b82c28006e0da6001b82b28006e00a2001b81548006e07d2001b80978006e0036001f802c8007e003e002781cb8009e0c7e002782848009e0a96002782788009e07ea002782298009e0cc60027804f8047a003f03d1000fc1404003f03c5000fc10bc003f05ab000fc10ac003f0423000fc18c4003f0541000fc0f84003f001b000fc017c003f0059000fc0fbc003f03cd000fc1834003f06f9000fc002c003f03a1000fc13ec003f057d000fc104c003f0523000fc13dc003f0407000fc1764003f03eb000fc1674003f05b9000fc1084003f0429000fc10c4003f04f9000fc10cc003f0437000fc10ec003f043d000fc1104003f059f000fc168c003f0617000fc003c003f03dd000fc1b4c003f037d000fc1614003f03c7000fc00bc003f03e3000fc08bc003f0565000fc0144003f02a9000fc0fa4003f012f000fc0abc003f03e7000fc0ebc003f0581000fc1474003f050d000fc116c003f0607000fc111c003f06cf000fc112c003f06a7000fc0064003f06b3000fc064c003f00b3000fc02dc003f01ef000fc0e0c003f0645000fc11bc003f0531000fc0fdc003f0401000fc0ff4003f069d000fc11e4003f001f0013c11ec004f065b0013c01e4004f054b0013c0fd4004f06bd0013c0fc4004f024b0013c023c004f04690013c009c022b03f9008ac1684022b01a9008ac0224022b0203008ac0ecc0129) (ReplayFast.packedGroup 4 0x5f000b0017c0fac005f059d0017c0f34005f04fb0017c15f4005f04130017c16e4005f04210017c10a4005f042f0017c10c4005f04f90017c10cc005f04370017c10ec005f043d0017c009c005f03ed0017c171c005f03ef0017c007c005f00190017c003c005f03df0017c1834005f03dd0017c1be4005f037d0017c1614005f01e70017c0de4005f05810017c1474005f050d0017c116c005f06070017c111c005f05ab0017c10ac005f04230017c18c4005f03d10017c1404005f06cf0017c112c005f044f0017c115c005f06a70017c1504005f03e10017c1914005f03c70017c0f14005f03a10017c11bc005f06d30017c1104005f059f0017c14c4005f03f70017c0fec005f05230017c13dc005f04070017c100c005f05a70017c1acc005f01630017c064c005f01210017c00bc00b703e3002dc07bc00b70261002dc08bc00b7022b002dc18fc00b7029f002dc014400b7038b002dc13c400b7054b002dc0c2400b70453002dc0fd400b7063b002dc138400b704e3002dc04a400b70157002dc017400b7004f002dc047c00b7018b002dc0e7400b7009f002dc029400b700a1002dc10d400b703ff002dc110c00b705a1002dc06fc00b702a7002dc075c00b7020d002dc130c00b704cd002dc039c00b7016d002dc073400b705e3002dc165c00b701dd002dc0fc400b70201002dc1b6c00b70259002dc0d34065d))
def a4 : List (Nat × Nat) := [(7,0x1e00c005b810005001f), (13,0x1a5070830016e0900370140080030016807803200e), (15,0x1e00c005b8240080028), (19,0x1e00e106002dc080028), (23,0x1e00c005b810005000e), (39,0x17007803a81a20c005f02000fe07b03701b00d6040)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x380f78000e04620003837a8000e0d3a000380188000e0166000380558000e004e000381fa8000e0d5e000380098000e002a00038001800be08da05708013c098c004f030301134007e079a001f827d8007e0afa001f82098007e0b72001f82178007e0b56001f82158007e084a001f82108007e085a001f832581bb2001f000b0007c0e84001f06f90007c10bc001f05ab0007c10ac001f04230007c18c4001f06d30007c0f34001f060d0007c13ec001f057d0007c104c001f05b90007c1084001f04290007c10c4001f04f90007c10cc001f04370007c10ec001f06070007c111c001f05230007c13dc001f04070007c1604001f051d0007c1434001f045b0007c0f44001f03ef0007c1404001f06450007c1b3c001f044b0007c1a9c001f000f000fc0f7c003f001f0013c009c005f03ed0017c00bc00bb05ff002ec0f8c00bb01ef002ec098400bb022f002ec08ac00bb063f002ec13c400bb054b002ec0c2400bb005d002fc03b400bf00eb002fc0fc400bf03e7002fc092c00bf01b102fc4017607de005d801380176079a005d827d801760016005d82be801760826005d8217801760b56005d8215801760846005d82918017609ee005d820380176005e005d82ff8017607c6005d81e8801760a02005d832280176003e005d831880176045e005d836980176001e005d81ef8017604c2005d831f801760a96005d831d801760b02005d828e801760a1a005d822d801760b72005d8210801760852005d82188017609f2005d821980176086e005d821d801760c0e005d8223801760c1a005d8367801760896005d8353801760032005d82a08017607c2005d802f801760dbe005d81d08017603de005d81158017609e2005d81848017609c6005d82708017607ba005d837c8017606fa005d82c280176078e005d80f38017600a2005d814f8017606f2005d81c88017600ba007980df801e6054e007980e6801e607ce007982f1801e6035200798100801e6023200798285801e60482007981f8801e6094200798265801e60b26007982cb801e6099a00798197801e606620079836d801e60696036c802ec0f3400bb0581002ec147400bb050d002ec116c00bb000b002ec0fbc00bb04fb002ec15f400bb0413002ec16e400bb0421002ec10a400bb042f002ec10c400bb04f9002ec10cc00bb0437002ec10ec00bb0607002ec111c00bb060d002ec16ac00bb042b002ec108c00bb0631002ec0f4400bb0501002ec1b3c00bb044b002ec1a9c00bb0541002ec0f8400bb044f002ec115c00bb0645002ec007c00bb0523002ec13dc00bb0407002ec00bc00bb05ff002ec0f8c00bb022f002ec1b4c00bb000f002ec0f7c00bb0261002ec18fc00bb01ef002ec08ac00bb04f1002ec114c00bb0129002ec0f7400bb06f9002ec0df400bb0585002ec0f1c00bb01e7002ec014400bb054b002ec0fd400bb0027002ec18ec00bb005f002ec013c00bb038b002ec0fac00bb059d002ec10f400bb03ed002ec171c00bb0019002ec0fa400bb005d003cc027c00f30107003cc048c023d005f81e68017e09f6005f80058017e0afa005f82098017e085e005f82d58017e0856005f82118017e0a46005f827b8017e080e005f80178017e0bfe005f81f18017e07a2005f82808017e0c8a005f800f8017e0c62005f81178017e0da6005f80078017e07be005f81308017e0c7e005f82a58017e07ba005f83068017e0df2005f81be8017e0b0a005f81e38017e03ce005f80288017e004e005f81f68017e07de005f800c8017e08e2005f820f8017e0b72005f82108017e0852005f82188017e09f2005f82198017e0b4e005f80b28017e00be0079823d801e601d600798069801e607ce00798153810d200bf0161002fc059400bf042f002fc16ac00bf042b002fc108c00bf03cd002fc13ec00bf057d002fc104c00bf03d1002fc140400bf0645002fc007c00bf0631002fc002c00bf0523002fc13dc00bf0407002fc00bc00bf05ff002fc0f8c00bf022f002fc1b4c00bf000f002fc0f7c00bf0261002fc18fc00bf03a1002fc160400bf051d002fc143400bf045b002fc0fbc00bf05b9002fc108400bf0429002fc10c400bf04f9002fc10cc00bf0437002fc10ec00bf0607002fc111c00bf060d002fc1b3c00bf044b002fc1a9c00bf054b002fc07bc00bf022b002fc13c400bf0309002fc138c00bf0027002fc18ec00bf03dd002fc1be400bf037d002fc161400bf03c7002fc079c00bf0051002fc0a7c00bf03eb002fc167400bf043d002fc0fb400bf05c7002fc006400bf0379002fc150400bf046f002fc0e4400bf0531002fc0fdc00bf0401002fc0ff400bf0107002fc0eac00bf005d002fc06fc00bf02a7002fc073400bf03e7002fc178c00bf01a9002fc080400bf050b002fc0fe400bf0241002fc075c00bf04a1002fc083400bf061f002fc132c00bf01dd002fc1b6c00bf0119002fc165c00bf0395002fc096400bf034d002fc17cc07e1005d8217801760b56005d8215801760846005d81e68017609f6005d82be801760826005d81e8801760a02005d832280176003e005d8318801760016005d82918017609ee005d820380176005e005d82ff8017607c6005d8117801760da6005d80078017607be005d8130801760c7e005d81d0801760b02005d828e801760a1a005d822d8017607de005d82dc801760842005d8214801760862005d827c801760866005d821b801760876005d830380176088e005d8306801760d9e005d8225801760d4e005d82a58017603de005d81158017609e2005d81848017609ca005d82708017607ba005d837c8017606fa005d82c280176078e005d80f38017600a2005d80138017607da005d800c8017607d6005d82ce80176087a005d8220801760b3e005d82d28017607d2005d815b801760be2005d807a801760736005d80d8801760886005d82fc801760bf6005d82618017604960598802dc065c00b70163002dc0e8400b70189002dc061c00b70493002dc05e400b700ad002dc12040b41) (ReplayFast.packedGroup 3 0x1d7000ac0e5c002b0261000ac0994002b0235000ac0ffc002b03e3000ac0fd4002b0053000ac1994002b067f00334000e079a000380078000e0bba000381eb8000e09f6000382be8000e0826000382178000e0b56000382158000e0846000382918000e09ee000382c78000e080a000380058000e0196000381ee8000e0a62000381fb8000e080e000382b78000e07420003837c8000e0c62000383698000e0c1a000383418000e083a0003820d8000e082e0003820a8000e0822000381f58000e0b3a000382dc8000e0842000382148000e08620003827c8000e08660003821b8000e08760003821e8000e0882000382cf8000e0b46000382168000e07060003830b8000e0d6a0003800f8000e07c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x503000ac109c002b03cb000ac10ac002b0423000ac148c002b04f7000ac163c002b0405000ac002c002b00cb000ac0f74002b0531000ac0fdc002b0407000ac15bc002b03a1000ac1834002b06f9000ac0df4002b0585000ac18c4002b06d3000ac0fec002b0403000ac1754002b0003000ac0f7c002b0573000ac16ec002b01d5000ac0a7c002b) (ReplayFast.packedGroup 1 0x2b03cd000ac13ec002b057d000ac104c002b05b9000ac1084002b042f000ac16ac002b042d000ac003c002b05dd000ac0f5c002b))))
def a5 : List (Nat × Nat) := [(1,0x6002dc120071037010005001f), (7,0xf006002dc080028), (10,0x70830016e09003881b8080028), (19,0x7f83c416e0b0057829811c02e), (45,0x1b1c2e20fe04001fc0dc06b02f014009e03e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb30009c0544002701010009c14140205000380058000e07d6000382ce8000e079a0003827d8000e0afa000382098000e0b72000382108000e0852000382178000e08620003827c8000e08660003821b8000e08760003821e8000e002a000381f68000e0b8e000380078000e07420003837c8000e0b56000382158000e0846000383188000e0da6000383068000e0a460003827b8000e0b1e000382038000e0b8a000381ee8000e0a62000381fb8000e080a000382b78000e01920003801a8000e0036000381f18000e03de000381188000e004e000383788000e0da2000380018004e079e001382808004e0c8a0013829b8004e0c7e001381cb8004e04c20013834e8103a0007042f0001c16ac0007042b0001c108c000706310001c002c0007001b0001c003c000703e30001c08c4000706f10001c1b4c000701ef0001c009c000706f90001c0054000703ed0001c0f34000704fb0001c15f4000704130001c148c000704f70001c163c000704050001c00d4000700c90001c0f74000705310001c0fdc000704070001c15bc000703eb0001c1674000705b90001c1084000704290001c10c4000704f90001c10cc000704370001c10ec0007043d0001c171c000703a10001c181c000704470001c1124000703fb0001c100c000705d50001c16040007051d0001c14340007045b0001c000c0027063b0009c0f7c002706550009c0984002705090009c089c002705370009c0c34002700130017c01dc005f04190017c0824005f01e90017c142c005f03ff0017c1564005f06470017c06b4005f010f0017c0f9c005f00eb00804004e006a001380648004e0d0200138009800be0832002f81b9800be03d20558800dc0054003703ed000dc002c003703cd000dc13ec0037057d000dc104c0037042f000dc16ac0037042b000dc108c00370523000dc13dc0037058f000dc1014003700c9000dc0f7400370531000dc0fdc00370407000dc15bc003703eb000dc1674003705b9000dc108400370429000dc10c4003704f9000dc10cc00370437000dc10ec0037043d000dc171c003703a1000dc1be400370631000dc183400370607000dc111c003705d5000dc16040037051d000dc14340037045b000dc19b400370665000dc006c005f03cf0017c1404005f05410017c1b3c005f03e10017c112c005f06810017c02c40d65001b81e68006e09f6001b82be8006e0826001b82178006e0b56001b82158006e0846001b82ea8006e0a46001b827b8006e0b1e001b82028006e0c62001b83328006e0016001b83368006e0df2001b800a8006e07da001b801a8006e001e001b81d08006e0c1a001b81ee8006e06fa001b82c28006e0da6001b82dc8006e0842001b82168006e0bba001b80018006e07ae001b81ef8006e0a06001b82138006e0036002f800f800be07ea002f831d800be01060656800fc0994003f05cb000fc0784003f04ab00ef4006e079a001b80078006e0bba001b81eb8006e0796001b80058006e085e001b82d58006e0856001b82118006e0c62001b83368006e0006001b81ef8006e09f6001b82be8006e0826001b82ea8006e0a46001b827b8006e0b1e001b82028006e0cca001b837c8006e002a001b81f68006e006a001b80648006e07ba001b82988006e07ee001b82038006e0ade001b81f58006e0b3a001b82dc8006e0842001b82148006e0862001b827c8006e0866001b821b8006e0876001b821e8006e0b8e001b82008006e07fa001b82d18006e03a6001b80e88006e0472001b821f8006e07f2001b833d8006e0122001b805881732002b000f000ac0f34002b060d000ac0f74002b06f9000ac0df4002b0585000ac10bc002b05ab000ac10ac002b0423000ac18c4002b06d3000ac13ec002b0015000dc0de400370233000dc1594003702b3000dc0714003701c7000dc06a4003701b9028540056001e001580058005607420015837c80056085e001582d580056085600158211800560c620015836980056079a0015827d800560afa00158209800560c1a0015834180056083a0015820d80056082e0015820a800560822001582dc800560842001582148005608620015827c8005608660015821b8005608760015830380056088e001581f5800560b3a0015821e800560a460015827b800560b1e00158203800560b4e001582e280056085a001581ee800560a62001581fb800560b020015828e800560a1a0015822d80056080a001582b780056002a001b81e78006e0a02001b83228006e0d9e001b82258006e089e001b822b8006e0036001f81c68007e03de001f81188007e0a6e001f83788007e004e001f831f8007e07ea001f81cb8007e04c2001f812d8007e0bae001f82078007e084e001f835a8007e0d3a001f80598007e031e001f83598007e0746001f80628007e017e001f81f38007e086a001f81748007e0ac2001f818f8007e0786001f81788007e0312001f80bd8114a0037042f000dc16ac0037042b000dc108c00370631000dc0054003703cf000dc140400370541000dc0f84003703dd000dc14c4003703f7000dc002c003703cd000dc13ec0037057d000dc104c00370523000dc13dc00370407000dc163c00370405000dc15bc0037060d000dc1be40037037d000dc1614003705d5000dc0f8c0037066d000dc19940037001f000dc0f7c0037001b0017c15cc005f05bb0017c1a440cf9001f82178007e0b56001f82158007e0846001f81e68007e09f6001f82be8007e0826001f800a8007e079e001f82808007e0c8a001f82918007e09ee001f82c78007e080a001f80078007e0016001f83188007e0c1a001f82c08007e0a3a001f82dc8007e0842001f82148007e0862001f827c8007e0866001f821b8007e0876001f83038007e088e001f82e98007e08b2001f822e8007e08c2001f82328007e0a26001f83768007e072e001f80438007e0d8a0466800ac003c002b000b000ac10bc002b05ab000ac10ac002b0423000ac18c4002b0015000fc04f4003f06f1000fc08c407c5) (ReplayFast.packedGroup 4 0x1380058004e079a0013827d8004e0afa001382098004e085e001382d58004e0856001382118004e0a460013827b8004e080e001381f18004e0bfe001383188004e0cda001380078004e0006001381198004e06f2001381f58004e0b3a001382dc8004e0842001382148004e08620013827c8004e08660013821b8004e08760013821e8004e002a001381f68004e0b8e001383068004e07ba0013837c8004e06fa001382c28004e0da6001383418004e083a0013820d8004e082e0013820a8004e0822001382988004e07ee001382008004e07fa001382ea8004e084a001382168004e0bba0013800c8004e07ae001381e48004e0a06001382138004e0026005f81ef8017e03ce005f800d8017e07ea005f831d8017e0106005f802e8017e00a6005f80388017e029a005f820c8017e037a005f80e68017e0ca2005f81b98017e036a005f80d48017e0556005f81f38017e07f2005f81f48017e01d6005f80468017e0b86005f805b8025200a700830029c17fc00a700670029c019400a70053002fc01ec00bf0571002fc062400bf046b002fc064c0b99005d81d080176016a005d80c8801760cb2005d805480176030e005d824081682005f02330017c0de4005f01a90017c1514005f031701014006e04ca001b82e580a7a002705ff0009c171c002704410009c167c002705a30009c0e0c0027064b0009c1924002706190009c1a74002705250009c042c0027))
def a6 : List (Nat × Nat) := [(1,0xc005b8240080028), (9,0x1800b705701c4080028), (10,0xe106002dc080028), (13,0xff05b828814009f04e823810801e), (15,0x3fc16e09f04e825811c01e), (23,0x1e20b8054829814009f048821c0e2028), (41,0x155025c0fe05702000fe07103701840bc04f01d80cc06002f), (46,0x1b1c25e0fe04001fc0dc05e028013c07c00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f0003c1a14000f069d03114000e0da6000381e68000e0c1a000382178000e0b56000382158000e0846000381ee8000e09f6000382be8000e0826000383188000e0df2000381be8000e0b0a000380058000e001e0003800a8000e07da000380018001e0466000780038004e0032001381e78004e0a02001381e38004e0c8a0013802f8004e0a6e001380098007604c2063e800cc10bc003305ab000cc10ac00330423000cc18c400330007000cc07bc0033038d000cc003c00330003000cc08cc00330379000cc0f340033060d000cc0f74003306f9000cc0df400330585000cc1b4c003304fb000cc0064003b0013000ec0984003b01e7000ec089c003b0313000ec1514003b01c7000ec06e40a15001383698004e001e001380038004e071a001382178004e0b56001382158004e0846001383188004e0006001381198004e03de001380138004e0016001383788004e07d6001382ce8004e079a0013827d8004e0afa001382098004e0b72001382108004e0852001382188004e09f2001382198004e086e0013821d8004e087a0013800a8004e07da001382e38004e07420013837c8004e0c1a001383418004e083a0013820d8004e082e0013820a8004e0822001382918004e09ee001382038004e0b8a001382078004e0bb2001383248004e0dea0013836881a72000f000f0003c10bc000f05ab0003c10ac000f04230003c18c4000f00030003c08cc000f03790003c002c000f03eb0003c1674000f03cd0003c13ec000f057d0003c104c000f05b90003c1084000f04290003c10c4000f04f90003c10cc000f04370003c10ec000f043d0003c0054000f03ed0003c171c000f03a10003c1834000f03dd0003c1be4000f037d0003c1614000f046f0003c1b4c000f06830003c1074000f041b0003c105c000f04150003c1044000f03910003c14c4000f03f70003c148c000f04f70003c101c000f04010003c0ff4000f05a30003c181c000f04470003c1604000f051d0003c1434000f045b0003c0f8c000f066d0003c17fc000f00130003c0f3c000f05010003c0f1c000f06cf0003c112c000f005f0003c1acc000f010f0003c02cc000f00e10003c0074000f03df0003c079c000f001b0003c0144000f03f50003c0ac4000f02ab0003c0f9c000f03e90003c03ac000f00610003c0a7c000f003b0003c020c000f03e50003c0764000f05150003c0dec000f04cb0003c0744000f05930003c10fc000f050b0003c0fe4000f04cd0003c1344000f00890003c0dd4000f01b90003c001c00b30621002cc077400b301b7002cc037c00b301cd002cc0e1c00b3024f002cc0eec00b302010123400ee079a003b827d800ee07ba003b8369800ee0c1a003b837c800ee06fa003b82c2800ee0afa003b8209800ee085e003b82d5800ee0d06003b820e800ee0836003b820b800ee082a003b8208800ee0856003b8211800ee0c62003b8005800ee001e003b800a800ee0006003b81f1800ee0026003b81f6800ee0466003b81e7800ee0a02003b81e3800ee00be003b82c0800ee0a3a003b8286800ee08b6003b8291800ee09ee003b8203800ee07d6003b82ce800ee0b72003b8210800ee0852003b8218800ee09f2003b8219800ee086e003b821d800ee087a003b82ff800ee0742003b82e3800ee0cda003b8303800ee088e003b8367800ee0896003b8359800ee021e003b8059800ee01c2003b800e800ee07be003b80f3800ee00c2003b814f800ee00a2003b8158800ee07ce003b8075800ee0036003b81fa800ee016a003b822a800ee08a2003b82a0800ee07c2003b81e2800ee0a62003b81fb800ee0802003b81fe800ee0ce6003b8334800ee00b2003b81f8800ee00c6003b8125800ee05ce003b81c3800ee0406003b80d4800ee0a16003b81fc800ee03ae003b8235800ee00760065828a80196089a0065826580196064a006582cb80196097a006582f980196061e02e08030c000c00c3000f0030c0f3400c304fb0030c0f7400c306d30030c10bc00c305ab0030c10ac00c304230030c18c400c3060d0030c1be400c3037d0030c161400c300130030c0f3c00c305010030c0f1c00c302330030c15f400c304130030c1a0c00c3041d0030c106c00c304170030c105400c304110030c002c00c300150030c0f8c00c303ed0030c017c00c305810030c147400c3050d0030c116c00c305230030c13dc00c304070030c0fac00c3059d0030c16e400c304210030c10a400c304310030c13e400c304330030c10dc00c3043b0030c10f400c305ff0030c0e8400c305c70030c19b400c306070030c111c00c306cf0030c112c00c306b30030c043c00c300b30030c038400c3001d0030c0f7c00c301e70030c014400c302ab0030c0fa400c3001b0030c0fd400c301210030c02d400c305410030c0f8400c303c50030c14c400c303f70030c100400c303fd0030c10b400c303970030c097400c300fd0030c19a400c304270030c016400c300610032c0fc400cb00630032c092c00cb02e70032c0e1c00cb02030032c06a400cb03f90032c00ec00cb05690032c0ed400cb017b0032c027c023d001d8217800760b56001d8215800760846001d81e68007609f6001d82be800760826001d81e7800760a02001d8322800760a46001d827b80076080e001d82ff800760466001d81f5800760b3a001d82dc800760842001d8214800760862001d827c800760866001d821b800760876001d821e8007607da001d82e3800760b02001d828e800760c0e001d8223800760ba6001d822c8007608ba001d82308007608ca001d8289800760882001d82cf800760706001d8324800760d3a001d81cb80076010e001d8233800760d86001d829f800760562001d81558007607ce001d81f48007601d6001d808080076020a001d81e18007601ea001d8221800760b42001d8261800760c02001d800e801960112006581dd8037a00bf0379002fc0f7400bf03cd002fc13ec00bf03a3002fc030400bf0051002fc0f9c00bf01c3002fc06c40391) (ReplayFast.packedGroup 4 0x4290007c10c4001f04f90007c10cc001f04370007c10ec001f06070007c111c001f00030007c0f44001f05010007c1a3c001f044b0007c0fbc001f060d0007c1a0c001f041d0007c106c001f04170007c1054001f04110007c1604001f051d0007c174c001f04590007c1174001f04610007c1194001f05130007c0fac001f059d0007c10f4001f05c50007c1434001f045b0007c103c001f00070007c1ad4001f04670007c1824001f006d0007c05740d3d000b81f18002e0d52000b81e68002e09f6000b82be8002e0826000b82dc8002e0842000b82148002e085e000b82188002e09f2000b82198002e086e000b821d8002e0c0e000b82238002e0b56000b82158002e0846000b80018002e07a2000b82808002e0d1e000b82258002e0c8a000b81f78002e0da6000b83068002e0d06000b820e8002e0836000b820b8002e082a000b82088002e0b66000b81f58002e0b3a000b821e8002e0a46000b827b8002e080e000b82d38002e0b8a000b82d28002e07ba000b82c08002e0a3a000b82868002e08b6000b81d18002e0dfe000b806e8002e01b6000b806a8002e0a8e000b82228002e07ce000b821a8002e07ea000b82de8002e000e000b81c18002e0ae6000b810b8002e03aa000b82d68002e0b0a000b81e18002e058a000b80e78002e05be000b82678002e059a000b82c98002e06de000b81d28002e064e000b813480aea000f057b0003c103c000f06b50003c021c000f058b0003c1a34000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3cd0007c13ec001f057d0007c104c001f042f0007c16ac001f042b0007c108c001f05230007c13dc001f04070007c0f8c001f057b0007c1aa4001f05b90007c1084001f) (ReplayFast.packedGroup 0 0x7c002c001f))))
def a7 : List (Nat × Nat) := [(1,0x6002dc080028), (3,0x74238c9b1cb4c55410f02b813c07f01800bc052011), (5,0x78033c1800b70570144080011), (7,0x78033c1800b70570278080011), (47,0x3001600a9052827412208e030814409e040)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58344800160022000581cb800160c7e0005811080016043e0005810c80016044a000581c38001603ee000580fa800160a3600058226800160a16000581fc80016076a0005813f80016022e000581ba80016000a001381778004e036e001380248004e09b2001381bf8004e0886001380168004e08ea001383118004e07020013807b8004e0952001380818004e067e063a8008c103c002306850008c1a740c45000f82178003e0b56000f82158003e0846000f81e68003e09f6000f82be8003e0826000f81e88003e0a02000f83228003e0b72000f82108003e0852000f82188003e09f2000f82198003e086e000f82d48003e0872000f82a68003e071a000f82c08003e0a3a000f82868003e08b6000f821d8003e0c0e000f82238003e0006000f83478003e0896000f82278003e08ae000f822a8003e08a2000f83068003e07ba000f81c48003e078e000f80f68003e07de000f83698003e0ba6000f822c8003e08ba000f82308003e08ca000f82898003e0a22000f82878003e0b4e000f82de8003e001e001182ab8004608ce00118131800460c7e00118350800460432001181e18004606ce001181b180046044a0011822f8004608c6001180fb8004603ea0011808d800460a36001182858004602a60011813f8004602560011814880046052a04348007c16f4001f03cd0007c13ec001f057d0007c104c001f042f0007c16ac001f042b0007c108c001f05c50007c103c001f03d10007c1404001f06450007c1534001f03ef0007c000c001f060d0007c1a0c001f041d0007c106c001f04170007c1054001f04110007c1604001f051d0007c16e4001f04210007c10a4001f04310007c13e4001f04330007c10dc001f043b0007c181c001f04470007c174c001f04590007c1174001f050f0007c0fac001f059d0007c10f4001f05230007c13dc001f04070007c003c002303f50008c162c002300110009c1a7400270685031140046085e001182d58004608560011821180046079a0011827d800460afa001182098004607a200118280800460c8a001182a680046071a001182c0800460a3a001182868004608b60011822a800460b7200118210800460852001182188004609f20011821980046086e0011821d800460c0e001182238004600060011834780046089600118228800460c1a001181ee800460712001181e38004603da001181f7800460da6001182e98004608b20011822e8004608c20011828880046072e00118042800460c7e001181f28004604420011810c80046044a001180fb8004603ea0011828d80046089a0011828580046076a0011813f80046022e001181778004602aa0011819e80046033204628007c098c001f06a10007c0f0c001f03670007c0554001f011b022f4002e079a000b827d8002e0afa000b82098002e085e000b82d58002e0856000b82118002e0a46000b827b8002e0b1e000b82028002e0d52000b82dc8002e0842000b82148002e0862000b827c8002e0866000b821b8002e0876000b83038002e088e000b80018002e07a2000b82808002e0d1e000b82258002e0c8a000b81e28002e07de000b83068002e0d06000b820e8002e0836000b820b8002e082a000b82088002e080e000b82c08002e0a3a000b82868002e08b6000b81f18002e0af6000b82fa8002e0016000f8007800460b6e00118009800460022001581f680056006a001583048005600da001580ae800560c2a0015834580056072e001581e1800560c76001582a381a82002303cd0008c1834002303dd0008c004c0023037d0008c1614002304fb0008c15f4002304130008c10bc002305ab0008c10ac002304230008c148c002304f70008c163c002304050008c000c002300090008c003c002305b70008c0e0c0023000b0008c16040023051d0008c14340023045b0008c0fbc002305b90008c1084002304290008c10c4002304f90008c10cc002304370008c10ec002306070008c111c002303d10008c14040023068f0008c112c002303e30008c17d4002304070008c15ec002306a90008c1b4c002305310008c0fdc002303fb0008c100c002305a70008c0ebc002305730008c006c0023029f0008c0754002303f50008c0e5c002301d70008c12bc002301db0008c1a34002303ff0008c164c0023006d0008c057c002300170008c0044002b0435000ac0a54002b052b000ac0b7c002b03c3000ac0af4002b0155000ac047407cd001381e68004e09f6001382be8004e0826001382178004e0b56001382158004e0846001382918004e09ee001382c78004e080a001380078004e0b6e001380058004e0b020013828e8004e0a1a0013822d8004e07de001382dc8004e0842001382148004e08620013827c8004e08660013821b8004e0876001383038004e088e001380018004e07a2001382808004e0d1e001382258004e07c6001382fa8004e080e001382bd8004e0d52001383228004e078a001383068004e0d060013820e8004e08360013820b8004e082a001382088004e0c46001380098005607da00158019800560c12001580368005602ba0015830a800560d16001581cb8005607860015831d800560a8e06a08009c0f34002704fb0009c15f4002704130009c10bc002705ab0009c10ac002704230009c148c002704f70009c163c002704050009c003c0027060d0009c1a0c0027041d0009c106c002704170009c1054002704110009c1034002705910009c1024002701cf0009c188c002705b70009c0e0c0027000b0009c16040027051d0009c14340027045b0009c0fbc002705b90009c1084002704290009c10c4002704f90009c10cc002704370009c10ec002706070009c111c002700030009c0f44002705010009c1a3c0027044b0009c0f8c002705f50009c101c0027057b0009c1aa4002703c50009c1b4c002703dd0009c0ebc002705730009c0784002703970009c18540027006d0009c057c002706990009c0034002700470009c0f9c002701550009c0a6c002702c50009c0f0c05b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5a90002c169c000b05a50002c10e4000b000b0002c0e34000b054d0002c1bfc000b00050007c0e0c001f05b70007c0984001f02990007c18fc001f01470007c0fb4001f02210007c087c001f02190007c0894001f01f70007c07d4001f051b0007c1134001f050b0007c0ed4001f027f0007c045c001f03750007c0bbc001f01b70007c0a34001f04d90007c075c001f02730007c17ac001f04430007c102c001f03e70007c178c001f02b50007c03dc001f00330007c1b6c001f05950007c0d1c001f03370007c19bc001f063b0007c1724001f05570007c1b74001f016500aa40016079a0005827d8001607ba000582be800160826000582dc8001608420005821480016085e000582188001609f2000582d2800160866000582d380016086e0005821d800160c0e000582d9800160da6000582d4800160872000581f7800160b5600058215800160846000581e8800160a0200058322800160a9a0005837f80016071a00058354800160b020005828e800160a1a0005822d8001608aa000582238001600060005834780016089600058228800160c1a000581c480016078e000580f6800160d060005820e8001608360005820b80016082a000582088001607d6000582ce80016087a00058220800160b3e000582988001607ee000582918001609ee00058203800160802000581fe800160b8a00058207800160d6a000582bc800160c1200058084800160062000580268001602ba000580078001607da) (ReplayFast.packedGroup 3 0x2c0f34000b04fb0002c15f4000b04130002c10bc000b05ab0002c10ac000b04230002c148c000b04f70002c163c000b04050002c1aa4000b05810002c1474000b050d0002c116c000b05b90002c1084000b04290002c10c4000b04f90002c10cc000b04370002c10ec000b06070002c111c000b00030002c0f44000b05010002c1a3c000b044b0002c113c000b04570002c1154000b04510002c1834000b03dd0002c0e24000b06450002c0f1c000b01ed0002c0fbc000b06d30002c1a0c000b041d0002c106c000b04170002c1054000b04110002c16c4000b05d30002c1164000b045d0002c1184000b04650002c144c000b03eb0002c1674000b043d0002c1104000b059f0002c16cc000b))))
def a8 : List (Nat × Nat) := [(2,0x1e00c005b824009c040), (8,0xd8e5a62aa087823c09e02f00f804000e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x281000ac135c002b049f000ac0c1c002b0593000ac142c002b04bf000ac139c002b04e3000ac0e94002b01d3000ac0dc4002b0563000ac0e7c002b01c1000ac0aec002b05e3000ac1944002b05db000ac08840505001381d78004e07ba001381e18004e03320013816d8004e05ba001382e080fca001703cd0005c1834001703dd0005c0014001705650005c13ec0017057d0005c104c001705b90005c1084001704290005c10bc001704310005c13e4001704330005c10dc001705a90005c10e4001702a30005c16f4001703af0005c16040017051d0005c14340017045b0005c0fbc0017043b0005c181c001704470005c16ac0017042b0005c108c001700030005c0f44001705010005c1a3c0017044b0005c0f8c001705f50005c01d4001703eb0005c16740017043d0005c148c001704f70005c101c001705c50005c103c001706d50005c002c00270013000ac0fd4002b0087000ac162c002b0615000ac057c002b0191000ac0054002f03c3000bc0664002f02db000bc0b74002f05c101f9400560bea0015803a800560312001580ab8005602aa0015824780056022e05688009c0f34002704fb0009c15f4002704130009c16e4002704210009c10a40027042f0009c10c4002704f90009c10cc002704370009c16a4002704390009c002c002705ab0009c10ac002704230009c148c002704f70009c101c002703e30009c17140027040f0009c1b540027060d0009c0f74002700050009c1594002702a30009c16f4002703af0009c16040027051d0009c14340027045b0009c0fbc0027043b0009c181c002704470009c000c002703d10009c14040027068f0009c112c002705f50009c01d4002706450009c1b4c002705470009c1a1c0027028f0009c0a44002705bf0009c1854002705ef0009c0f0c0027015f0009c0f9c0027011d00aa4002e079a000b827d8002e0afa000b82098002e085e000b82d58002e0856000b82118002e0a46000b827b8002e080e000b81f18002e0b8a000b82078002e0daa000b83068002e07ba000b80028002e0aca000b81518002e0b7a000b82c08002e0a3a000b82868002e08b6000b81f78002e0b72000b82108002e0852000b82188002e09f2000b82198002e086e000b821d8002e0c0e000b82238002e0006000b81e88002e0a02000b83478002e0896000b82fa8002e00ea000b81c48002e0c8a000b81e38002e03da000b83698002e0d06000b820e8002e0836000b820b8002e082a000b82088002e0ba6000b822c8002e08ba000b82308002e0a22000b81f58002e0b3a000b821e8002e0882000b82cf8002e0b4e000b82d28002e0c4e000b82a38002e07ea000b80438002e0b16000b830a8002e00de000b80af8002e0322000b80088002e0016001381be8004e08de001382398004e0b0a0013832d8004e037a001381bf8004e0ca20013810e8004e03ba001381658004e05a2001382218004e08c6001382438004e033201888005c0fac0017059d0005c0f34001704fb0005c15f4001704130005c16e4001704210005c10a40017042f0005c10c4001704f90005c10cc001704370005c10ec0017043d0005c16ac0017042b0005c108c001703d10005c1404001706450005c169c001705bd0005c0f74001703ef0005c1694001706d30005c189c001705470005c0fd40017058b0005c021c001705230005c13dc001704070005c1b540017060d0005c0014001705650005c0a8c001703af0005c16040017051d0005c14340017045b0005c181c001704470005c000c0017068f0005c112c001705f50005c01d40017044f0005c115c001704550005c1144001703890005c0f1c001701ed0005c1a0c0017041d0005c106c001704170005c1054001704110005c1034001705910005c188c001704090005c11fc0017065b0005c002c002703c30009c0674002702db0009c0b1c07e1000b81bc8002e0c52000b80c38002e0312000b81408002e0906000b82298002e02f205a08002c0f44000b05010002c1b4c000b03cd0002c1834000b04fb0002c15f4000b04130002c16e4000b04210002c10a4000b042f0002c10c4000b04f90002c10cc000b04370002c10ec000b06070002c16cc000b03dd0002c002c000b03df0002c0014002704450009c16ec0027029900094001607ba000582988001607ee000581e68001609f6000582be80016082600058217800160b5600058215800160846000582918001609ee000582c780016080a0005820380016000a001582b780056074200158001800560c1a0015834180056083a0015820d80056082e0015820a800560822001581f5800560b3a001582dc800560842001582148005608620015827c8005608660015821b8005608760015821e800560b8e0015835b80056006a001580198188a002703e30009c002c002703df0009c0fbc002703cd0009c13ec0027057d0009c104c0027042f0009c16ac0027042b0009c108c002705230009c13dc0027058f0009c1014002700050009c032c002703dd0009c14c4002703f70009c101c0027056f0009c0e84002705b90009c1084002704290009c10c4002704f90009c10cc002704370009c10ec002706070009c111c002700030009c0f44002705010009c1a3c0027044b0009c1b4c0027060d0009c0e44002703eb0009c16740027043d0009c15cc002705bb0009c003c002703f50009c1a5c002703970009c0a7c002701e10009c073c0b09000f82dd8003e0ae6000f81328003e0036000f80f08003e039e05848005c0f74001705310005c0fdc001703cd0005c13ec0017057d0005c104c0017042f0005c16ac0017042b0005c108c001705230005c13dc0017058f0005c1014001704070005c00140017056f0005c0e84001700030005c1834001706830005c10740017041b0005c105c001704150005c1044001703eb0005c1674001705b90005c1084001704290005c10c4001704f90005c10cc001704370005c10ec0017043d0005c11040017059f0005c168c001706170005c1ad40d6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x44b0005c0f8c001705f50005c01d4001700050005c1154001704510005c1834001703dd0005c0e24001706450005c0f1c001701ed0005c1b4c001703eb0005c16740017043d0005c168c001703af0005c16f4001702a30005c15940017000b000bc0e0c002f000f000bc0754002f03f5000bc1b5c002f0013000bc0054002f056d000bc0e64002f04e5000bc0c1c002f044d000bc13ac002f0117000bc00e4002f0017000cc055400330167000cc04440033016f000cc16840033043f000cc0ea400330269000cc09bc003304c5000cc178c0033050b000cc0b7c003302db000cc126c003301d7000cc0eac003302d3000cc16240033039f01434005e079a001782c08005e0a3a001782868005e08b60017822a8005e09f6001782be8005e0826001782dc8005e0842001782148005e085e001782188005e09f2001782198005e086e0017821d8005e0c0e001782238005e0b56001782158005e0846001781e88005e0a02001783478005e0896001782288005e09ca001782268005e0072001781f78005e022e001781cc8005e0bea0017803a8005e06f2001783228005e07d6001782ce8005e087a001782d18005e0b4e001781ee8005e0c52001780b38005e0222001780b78005e087e001781348005e04de001781f38005e0bc6001782858005e019e0017824d8005e050e0434800ac0e0c002b05bd000ac1594002b01d5000ac003c002b02a3000ac0f44002b0501000ac0f1c002b039d000ac0a2c002b) (ReplayFast.packedGroup 2 0x5c0f34001704fb0005c15f4001704130005c16e4001704210005c10a40017042f0005c10c4001704f90005c10cc001704370005c16a4001704390005c16040017051d0005c14340017045b0005c0fbc0017043b0005c181c001704470005c16ac0017042b0005c108c001700030005c0f44001705010005c1a3c0017))))
def a9 : List (Nat × Nat) := [(2,0xf006002dc120040), (5,0x3c01c20c005b82b809c040), (7,0xff07082dc1680a204f823810801e), (9,0x1c20de06803001680a004081fc0e2040), (10,0x7803bc1c80e1067832c16e0b405702b414409f048823810806e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d820b800b6082a002d8208800b607d6002d82ce800b6087a002d8220800b60b3e002d82d1800b60b8a002d8212800b6085a002d8207800b60c2e002d80168012607da00498063801260c92004983598012600320049805a8012602c600498325801260d1600498370814d2005b03eb0016c1674005b03cd0016c13ec005b057d0016c104c005b05b90016c1084005b04290016c10bc005b04310016c13e4005b04330016c10dc005b043b0016c10f4005b04410016c167c005b05a30016c002c005b06170016c0f8c005b05ab0016c10ac005b04230016c148c005b04f70016c101c005b05ff0016c0e84005b05810016c1474005b050d0016c116c005b03ef0016c181c005b04470016c000c005b03d10016c1404005b068f0016c112c005b05f50016c01d4005b00050016c1834005b03dd0016c0e24005b06450016c0f1c005b01ed0016c0f14005b05d30016c1164005b045d0016c1184005b04650016c144c005b05110016c143c005b05b30016c1094005b042d0016c0ebc005b05650016c0074005b06b30016c02d4005b01630016c1854005b068b0016c0e5c005b064b0016c0204005b00870016c0f0c005b05350016c0f94005b04670016c0f54005b03d30016c161c005b06bb0016c0c84005b03230016c118c005b03590016c04cc005b03410016c0564005b05930016c0474005b02bf0016c0f9c005b02af016d40076079a001d83068007607ba001d8002800760aca001d81bc800760006001d81c48007609f6001d8217800760b56001d8215800760846001d82be800760826001d81e8800760a02001d832280076078e001d80f68007607de001d8369800760b72001d8210800760852001d82188007609f2001d8219800760b4e001d81d180076017a001d806180076086a001d81f3800760382001d8328800760396001d811080076043a001d80d7800760356001d82c2800760a16001d81c080076059e001d80ee80076093e02848005c0f34001705810005c14740017050d0005c116c001703ef0005c13ec0017057d0005c104c001705b90005c1084001704290005c10bc001704310005c13e4001704330005c10dc0017043b0005c181c001704470005c16ac0017042b0005c108c001700030005c0f44001705010005c1a3c0017044b0005c0f8c001705f50005c00140017060d0005c0f74001703890005c1914001703c70005c07b4001706d30005c0fac0017059d0005c10f4001705a90005c10b4001704390005c002c003b03ed000ec0074005b03830016c16dc005b060b0016c0754005b001b0016c0fd4005b063b0016c1724005b002d0024c00ec009301970024c011c009303970024c0974009301890024c061c009304270024c05ec0093017d0024c15a40093016f02d04011e0c16004781c18011e0bce0047814f8011e039e0584801dc0f3400770581001dc14740077050d001dc116c007703ef001dc13ec0077057d001dc104c007705b9001dc108400770429001dc10bc00770431001dc13e400770433001dc10dc0077043b001dc181c00770447001dc16ac0077042b001dc108c007703d1001dc14040077068f001dc112c007705f5001dc01d4007705a7001dc0f7400770157001dc05540077011d001dc045c007703e7001dc15a40077054f001dc049400770435001dc184407e5002d81ee800b6000a002d8305800b606f2002d81e6800b60c1a002d8001800b60712002d827d800b6085e002d82d5800b60856002d8211800b60afa002d8209800b607a2002d8280800b60c8a002d81e3800b603da002d81f7800b60da6002d82dc800b60842002d8214800b60862002d827c800b60866002d82d3800b60746002d8068800b601ae002d821a800b607ce002d80e0800b60396002d80d7800b60356002d82c2800b603ae050a800dc182c00370383000dc09940037001b0016c179c005b01cf02c2400760016001d81f680076079a001d827d800760afa001d8209800760b72001d8210800760852001d8217800760862001d827c800760866001d821b800760b52001d821c800760b02001d828e800760a1a001d822d8007607de001d821d800760c0e001d8223800760b56001d8215800760846001d80018007607a2001d8280800760d1e001d82258007607c6001d82fa8007600ea001d8322800760da6001d8306800760d06001d820e800760836001d820b80076082a001d8208800760ba6001d822c8007608ba001d82308007608ca001d8289800760a1e001d81f5800760b3a001d821e800760b46001d82918007609ee001d8203800760b4e001d82e2800760b4a001d821280076085a001d81ee80076081e001d8324800760d12001d800c80076072e001d832580076010e001d829a8007608ce001d8370800760b1a001d82a380076002e001d835080076003a002d80b2800b60206002d8080800b60c9e002d81f9800b60686002d81af800b606aa002d822f800b60656002d8072810fa003b03cd000ec13ec003b03dd000ec15f4003b0413000ec16e4003b0421000ec10a4003b042f000ec10c4003b04f9000ec1694003b0433000ec169c003b06d3000ec0fbc003b05ab000ec10ac003b0423000ec0f44003b0501000ec1914003b0437000ec16a4003b0439000ec1604003b051d000ec10ec003b0607000ec111c003b05d3000ec1164003b045d000ec1184003b0465000ec144c003b05c5000ec103c003b03e3000ec1434003b045b000ec148c003b04f7000ec101c003b03eb000ec1674003b043d000ec1834003b0683000ec1074003b041b000ec105c003b0415000ec1044003b0003000ec1a3c003b044b000ec01d4003b05f5000ec002c003b03ed000ec1924003b0689000ec0064003b0087000ec119c003b0017000ec10b4003b0425000ec192c003b0535000ec1b84003b03d3000ec1b54003b069f000ec055c003b0155000ec0434003b011b000ec040c003b03f1000ec060c003b056701f940066081e0019836a800660c2a0019803780042002f058d000bc151c0c4d) (ReplayFast.packedGroup 3 0x3d10024c14040093068f0024c112c009305f50024c01d4009300050024c1b4c0093060d0024c0fac0093059d0024c10f4009303dd0024c16ec0093001d0024c003c009300470024c0fd4009303970024c175c009306150024c02d40d65002d81f1800b6079a002d827d800b60afa002d8209800b6085e002d82d5800b60856002d8211800b60a46002d827b800b6080e002d8005800b60bfe002d81d0800b60b02002d828e800b60a1a002d822d800b607de002d82dc800b60842002d8214800b60862002d827c800b60866002d821b800b60876002d8303800b6088e002d8001800b607a2002d8280800b60d1e002d8225800b60bea002d803a800b6078a002d8306800b60d06002d820e800b60836))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3830024c0f8c009303cd0024c13ec0093057d0024c104c0093042f0024c16ac0093042b0024c108c009305230024c13dc009304070024c002c009305ff0024c0e84009305810024c14740093050d0024c116c009303ef0024c16e4009304210024c10a4009304310024c13e4009304330024c10dc0093043b0024c181c009304470024c000c0093) (ReplayFast.packedGroup 0 0x24c00b40093))))
def a10 : List (Nat × Nat) := [(5,0x1e00c005b82b809c040), (11,0x49824807f839019e0a204702100e2051), (12,0x1d08e326c72d3155043c0ae04f01b80bc03e01800bc052020), (13,0xff06f02dc1680a204f824411c084), (14,0x3c01c20c005b814409e040), (22,0x1e00c005b82b813c040), (29,0x170078030015a0a004f824410007f028010005e029), (35,0xde05f02dc1680a204f824411c084), (36,0x1e00e106002dc15c040)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6182758018605d6004c801fc0e2c007f020b001fc114c007f009f001fc05ec023d000180018000607a20001828080006078a0001802180006007e000181f7800060096000181e6800060b020001828e800060a1a0001822d8000609f6000182be80006082600018217800060b5600018215800060846000182918000609ee000182038000607d6000182ce800060b7200018210800060852000182188000609f20001821980006086e0001821d80006087a0001830380006088e000183478000608960001801280006074200018369800060c8a00018005800060c1a000181ee800060712000181e38000603da0001800280006045a000180158000607ea000182eb800060d4e0001800e800060bb200018359800060226000180c980006015e000180b1800060aca000181bc8000608aa00018228800060c56000181c8800060a62000181fb800060802000181fe80006085a0001832f80006076e00018030800060c7e0001803280006010a000181f2800060a0600018103800060a6a000182848000607aa000180fb8000603ea0001828d80006089a000182858000607f2000182778000606ea000180dd80006036e00018049800060002006781118019e038e006780e68019e0222006781bd8019e04a20067812a8019e055e0067831a8019e0776006781228019e049a05828032c0fac00cb059d0032c0f3400cb04fb0032c15f400cb04130032c16e400cb04210032c10a400cb042f0032c10c400cb04f90032c10cc00cb04370032c10ec00cb043d0032c009400cb06d30032c0f4400cb05ab0032c10ac00cb04230032c140400cb06450032c002c00cb060d0032c0f7400cb00030032c0e2400cb03c70032c07b400cb00050032c08b400cb002b0032c0fd400cb05d70032c160400cb051d0032c143400cb045b0032c181c00cb04470032c1a3c00cb044b0032c0fbc00cb06a70032c061c00cb01890032c123c00cb05690032c05ac00cb016f0032c0fc400cb05a10032c05d400cb017d0032c0fcc00cb03e50032c159c00cb050301ec40186072e0061812d80186030e006180c480186084e006180be80186091e006182d08018602de0568802cc044c00b30163002cc009400b3001d002cc0f3400b3060d002cc0f7400b30005002cc159400b304fb002cc1b4c00b303d1002cc10bc00b305ab002cc10ac00b30423002cc15f400b30413002cc140400b30645002cc002c00b30003002cc0e2400b303c7002cc07b400b3022d002cc00ac00b303f5002cc160400b3051d002cc143400b3045b002cc16e400b30421002cc10a400b30431002cc13e400b30433002cc10dc00b3043b002cc181c00b30447002cc1a3c00b3044b002cc0fbc00b306a7002cc113c00b30457002cc0fac00b3059d002cc10f400b305a3002cc012400b303c3002cc067400b30199002cc004c00b303f1002cc0fcc00b302a9002cc0abc00b30567002cc0fa400b303e7002cc0f6400b3011d002cc0f2c00b30159002cc0edc00b30127002cc15a400b30453002cc0ec400b3008b002cc082c00b302eb002cc013400b30509002cc0e1c00b3023d002cc08dc00b30111002cc187400b3016f002cc0afc087d004d8105801360ace004d81ec801360796004d81c68013603f2004d811a801360476004d8114801360c3a004d82768013605ae004d8163801360bca004d812b81612009300250024c0074009303cd0024c1834009303dd0024c0014009305650024c13ec009306d30024c0f440093042f0024c16ac0093042b0024c108c0093057d0024c104c009305010024c19140093000b0024c000c009303890024c0f1c009301ed0024c08b40093002b0024c0fd4009305810024c14740093050d0024c116c009305b90024c1084009304290024c10c4009304f90024c10cc009304370024c10ec009306070024c111c0093068f0024c112c009303ef0024c1a9c009305a70024c197c009301550024c0edc0093011d0024c045c009303e70024c15a40093054f0024c0494009304350024c184c07e5002b8131800ae0a96063e8012c0f34004b060d0012c0f74004b00030012c0e24004b04fb0012c10bc004b05ab0012c10ac004b04230012c15f4004b04130012c0f44004b05010012c1914004b03c70012c07b4004b00050012c002c004b022d0012c0e34004b05810012c1474004b050d0012c116c004b05b90012c1084004b04290012c10c4004b04f90012c10cc004b04370012c10ec004b06070012c111c004b068f0012c112c004b044f0012c115c004b04550012c1144004b03ef0012c1b4c004b06830012c1074004b041b0012c105c004b04150012c1044004b040d0012c1644004b05310012c0fdc004b03fb0012c148c004b04f70012c101c004b04030012c0fac004b059d0012c10f4004b05a90012c1714004b042d0012c10e4004b054d0012c18fc004b03970012c0984004b02630012c096c004b01f90012c103c004b03f50012c109c004b02290012c155c004b058b0012c082c004b02090012c146c004b04530012c142c004b03ff0012c05ec004b03710012c09c4004b00250015c00b4005703ed0015c18ec005706490015c0624005701950015c063c0057002b0024c0dec009301a50024c158c009301a70024c0f9c009304090024c035c009300eb0080400b60b7a002d815180a3a001700050005c0f34001704fb0005c15f4001704130005c16e4001704210005c10a40017042f0005c10c4001704f90005c10cc001704370005c10ec001706070005c111c001705ab0005c10ac001704230005c000c001703d10005c14040017068f0005c112c001703c50005c0fbc001706d30005c1834001703eb0005c16740017043d0005c148c001704f70005c101c001703dd0005c16040017051d0005c14340017045b0005c0f8c001700750005c17d40017000b0016c0e84005b05ff0016c00b4009300490026c0fb4009b05c70026c031c009b06b30026c02d4009b01630026c1854009b068b0026c0e5c009b063b0026c172c008d) (ReplayFast.packedGroup 4 0x12e079a004b82c08012e0a3a004b82868012e08b6004b827d8012e0afa004b82098012e085e004b82d58012e0856004b82118012e0a46004b827b8012e080e004b81f58012e0b3a004b82dc8012e0842004b82148012e0862004b827c8012e0866004b821b8012e0876004b821e8012e0c0e004b82238012e0006004b81e88012e0a02004b83478012e0896004b80128012e0742004b83698012e0c8a004b80058012e0c1a004b81ee8012e0712004b81e38012e03da004b80028012e045a004b80158012e07ea004b82eb8012e07de004b83538012e003a004b82ec8012e0d66004b80908012e016e004b82b28012e089e004b822b8012e08aa004b82288012e078a004b82d18012e085a004b802c8012e009600658021801960002006581e180196033a006580cc801960026006580a48019607e2006581f980196055200658157801960ace006581f48019607ce006581ec8019607960065828180196084e0065804280196007e00658030801960a12006580fb80196046e0065811e80196089a006581758019601160065819780196074e00948030c0f4400c305010030c159c00c303d90030c0f2c00c301930030c02dc00c303a10030c0e3400c301f90030c08d400c3023b0030c08a400c300610032c0ed400cb017b0032c0c2400cb01850032c138400cb052f0032c0cbc00cb02bf021f40186089e0061822b8018607a200618280801860ad200618229801860762))
def a11 : List (Nat × Nat) := [(0,0x7803841800b7040010006201f), (5,0xf006002dc15c040), (18,0xf006002dc09c040), (21,0xf803fc1c80b705802bc14408e), (22,0x3b81c20cf063024411c04e), (31,0x9a82d40af05682ac0fe06e036013c09a03b), (36,0xb803c01c20c005b8200080030), (37,0x3c01c20de06002dc08001f), (38,0x34a10007e83e41d80eb07403841a20bf05b82d01600af056823810807c), (48,0x1d08e322560a784001fc0fd07c83c01c80e1068832017e0b705a02c015e0ad05502a011c08403f81f00f006e03401780a004f02480f8076008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5010030c191400c303c70030c07b400c300050030c002c00c3001d0030c0f7c00c3060b0030c012400c303a10030c0de400c3022d0030c098400c3004d0030c073400c301b50030c0adc00c305810030c147400c3050d0030c116c00c303eb0030c167400c305b90030c108400c304290030c10c400c304f90030c10cc00c304370030c10ec00c3043d0030c181c00c304470030c174c00c304590030c117400c304610030c144400c306830030c107400c3041b0030c105c00c304150030c104400c3062b0030c1a3c00c3044b0030c1a9c00c3002b0030c0fd400c3063b0030c18fc00c300470030c0dcc00c303e70030c178c00c3011d0030c058400c301690030c065c00c305310030c0fdc00c305230030c13dc00c304070030c100400c303fd0030c0f1400c300370030c016400c300610032c0be400cb044f0032c115c00cb040d0032c164400cb05690032c114c00cb03b10032c022c00cb020b0032c13bc00cb02eb0032c025400cb02230032c1b6c00cb03a70032c03ac00cb00e90032c0d4400cb034f0032c102400cb03f10032c12940659006182eb801860742006181c68018608c60061803080196076a006580b9801960612006580c58019603ee00658297801960456006582d0801960716006580508047a00c3044f0030c115c00c305690030c114c00c3008b0030c082c00c304eb0030c13bc00c300950030c088c00c306db0030c193c00c304cd0030c12e40b29005980cb8016602c6005980b080166073e005981bc801660c160059811680166039a005981b98016604c200598063801660bae00598353801660742005981c680166076e0059802c80186077e0061802d80186076a00618247801860922006181848018603160061828b8018603ee006182978018607f200618115801860b420061824b8018603a2006180d38018607520061828a801860b0a0061829c80186095e06da802dc0edc00b70569002dc04c400b7008b002dc04d400b70533004b40166076e0059806380166089e0059822b8016608c600598092801660ad200598229801660116005981058016609de0059804a8016604460059836d801660c9e0059826680166097205948026c08b4009b021b0026c06ec009b05090026c07d40a15004b80cb8012e02c6004b82eb8012e0742004b80c38012e0312004b802d8012e0ad2004b82468012e02de004b80568012e090a05a0801fc0f34007f04fb001fc15f4007f0413001fc16e4007f0421001fc10a4007f042f001fc10c4007f04f9001fc10cc007f0437001fc10ec007f0607001fc111c007f05ab001fc10ac007f0423001fc0f44007f0501001fc1a3c007f044b001fc0fbc007f0581001fc1474007f050d001fc116c007f0155001fc0474007f0117001fc0f9c007f0569001fc0a9c007f054f01f44007607de001d8012800760002001d81f680076018e001d81e68007609f6001d83698007607a2001d8217800760b56001d8215800760846001d82be800760826001d8280800760c8a001d8005800760c1a001d81ee800760006001d81c480076078e001d80f680076000a001d8116800760056001d831d8007607d6001d82ce800760b72001d8210800760852001d82188007609f2001d821980076086e001d821d80076087a001d81fa800760bae001d82c0800760a3a001d82868007608b6001d830380076088e001d8347800760896001d8353800760742001d8315800760afe001d834180076083a001d820d80076082e001d820a800760822001d82918007609ee001d8203800760b4e001d82e2800760706001d82ec800760c92001d835980076021e001d80598007602c6001d80818007601a6001d8080800760022001d832f80076086a001d832780076010a001d81db800760382001d81f98007607ca001d81038007604aa02228000c002c000303d10000c1404000306d30000c0f340003060d0000c0f74000304fb0000c0004003b03df000ec16ec0531000181f78000600060001800280006079a0001827d8000607ba00018306800060da6000181c480006085e000182d580006085600018211800060afa000182098000607a200018280800060c8a000181e38000603da00018005800060aca0001802480006055e000181f380006023a000181548000607d20001801280006003a000181f5800060b3a000182dc800060842000182148000608620001827c8000608660001821b8000608760001821e80006045a000180158000607ea000182eb800060b020001828e800060a1a0001822d800060c0e00018223800060d1e00018225800060d4e000181d080006089e0001822b80006078a000182d1800060a460001827b80006080e00018216800060bb2000183598000602c60001809080006009600018000800fe0786003f80ce800fe0332003f81f8800fe07e6003f82b3800fe07b2003f81e5800fe0a06003f8213800fe010a003f816a800fe009a003f80ac800fe007e005980218016600c2005982848016603ee0059811b80166047a0059817581872009b03d10026c1404009b05670026c0f64009b03cb0026c113c009b04570026c0edc009b01270026c15a4009b04530026c0ec4009b020b0026c0bac009b004d002cc142400b30237002cc08f40c39004981168012606f20049829680126038a004980de801260376004982c280126034e050a8000c0f34000305810000c14740003050d0000c116c000304fb0000c15f4000304130000c10bc000305ab0000c10ac000304230000c148c000304f70000c101c000303eb0000c1674000305b90000c1084000304290000c10c4000304f90000c10cc000304370000c10ec0003043d0000c181c000304470000c000c000303d10000c14040003068f0000c112c000300250000c0e84000306d30000c19140003000b0000c1834000303dd0000c0e24000303c70000c07b4000300050000c08b40003002b0000c0fd4000305d70000c0fbc000306a70000c0074000305d90000c1acc000301630000c00040091) (ReplayFast.packedGroup 4 0x16607de0059800180166079a0059827d8016607ba00598306801660da6005981c480166085e005982d580166085600598211801660afa005982098016607a200598280801660c8a005981e38016603da005980028016600160059800e8016607be00598305801660092005981bc80166045a0059813080166009a005980e680166036a005981f380166023a005982f180166004a005980008016607da005980638016607420059815b80166008e0059831f8016600560059831d8016607ea005982c0801660a3a005982868016608b6005982dc801660842005982148016608620059827c8016608660059821b8016608760059830380166088e005983478016608960059835380166071a005981e280166006e00598315801660d060059820e8016608360059820b80166082a00598208801660ba60059822c8016608ba00598230801660a22005982988016607ee005982918016609ee00598203801660802005981fe8016607f6005982018016607d6005982ce80166087a005982168016602d2005980258016600b20061803080196076a006581848019603ee0065811580196071600658103801960412006582138019607fe0065803f80196014a011e8030c0fbc00c300250030c000400c303ed0030c031c00c303cd0030c13ec00c303dd0030c183400c306d30030c000c00c303890030c10bc00c305ab0030c10ac00c304230030c15f400c304130030c0f4400c3))
def a12 : List (Nat × Nat) := [(0,0xf0070830016e040), (14,0xf006002dc08001f), (31,0xb803c01a20c004882000fe06e0280100060029), (36,0xd005a02bc15a0a2050024411c084), (37,0x1d08e326c70b883f810007f037014009e03e), (38,0x17c0b705782b414a0a2048823811a084), (44,0x171078030016e040), (45,0x74238c85201900c403e01b40d406803201500a004f0260124058008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1001bc0f8c006f058f001bc1014006f057b001bc0014006f06cb001bc032c006f0041001bc1774006f03d7001bc140c006f0427001bc1a0c006f041d001bc106c006f0417001bc1054006f0411001bc1604006f051d001bc181c006f0447001bc174c006f0459001bc1174006f0461001bc1194006f0513001bc119c006f0025001b401060a62004181fb80106070a004182b9801060d8e040e801bc0f34006f0581001bc1474006f04fb001bc15f4006f0413001bc16e4006f0421001bc10a4006f042f001bc10c4006f04f9001bc10cc006f0437001bc10ec006f0607001bc111c006f05d3001bc1164006f045d001bc1184006f0465001bc144c006f0467001bc0004006f06c5001bc1374006f0369001bc161c006f05ab001bc10b4006f03d7001bc140c006f0427001bc1b2c006f03af001bc1b4c006f060d001bc1a0c006f041d001bc106c006f0417001bc1054006f0411001bc16c4006f03eb001bc1674006f043d001bc10ac006f0423001bc148c006f04f7001bc101c006f05c5001bc0f74006f02dd001bc0b6c006f03a7001bc1704006f0653001bc0d64006f032b001bc0c8c006f0593001bc1744006f05af001bc0b2c006f001d001bc0f9c006f059b001bc102c006f040f001bc17a40ded002582bd8009600e6002581cb8009604ca0025834d80096081e0025835a81862000b00030002c0f8c000b03cd0002c13ec000b057d0002c104c000b042f0002c16ac000b042b0002c108c000b05230002c13dc000b058f0002c1014000b00730002c0004000b06d30002c1834000b06830002c1074000b041b0002c105c000b04150002c1044000b05810002c1474000b05b90002c1084000b04290002c10c4000b04f90002c10cc000b04370002c10ec000b06070002c111c000b05d30002c1164000b045d0002c1184000b04650002c144c000b03eb0002c1674000b043d0002c101c000b05a90002c1714000b03dd0002c1434000b045b0002c10e4000b05bd0002c0a84000b00050012c0f3c004b05010012c1914004b068f0012c14f4004b044b0012c0a44004b06d70012c0a3c004b001d0012c001c004b04670012c1b94004b03690012c0924004b035d0012c13cc004b04d50012c146c004b026d02c9400760706001d82b9807520017027b0005c09dc001702790005c190c0a150005800080016079a0005827d800160afa00058209800160b7200058210800160852000582178001608620005827c8001608660005821b800160b520005821c800160542000582de8001607c600058369800160b020005828e8001608760005830380016088e000582e98001608b20005822e8001608c200058232800160a2600058224800160a1a0005822d80016000a000b81dc8002e0276000b809c8002e026e000b81488002e051e000b82338002e0c36000b83728002e06d2000b81248002e06ba000b82798002e09aa000b828d8002e04da05928002c0f34000b04fb0002c15f4000b04130002c10bc000b05ab0002c10ac000b04230002c148c000b04f70002c163c000b04050002c16e4000b04210002c10a4000b04310002c13e4000b04330002c10dc000b05a90002c10e4000b00050005c10b4001700010005c1774001703d70005c140c001704270005c1404001702a10005c16f4001703e30005c101c0017057b0005c000c001700730005c0ebc001706d30005c1834001706830005c10740017041b0005c105c001704150005c10440017040d0005c1644001705b10005c0f740017000b000ec1894003b03f5000ec020c003b069b000ec01b4003b0577000ec1ad4003b03df000ec0264003b01d5000ec1024003b051f000ec1b5c003b0593000ec0c44003b02c1016d4002e09f6000b82be8002e0826000b82dc8002e0842000b82d58002e085a000b82ee8002e07ae000b82818002e084e000b82158002e0846000b82918002e09ee000b82038002e0af6000b80398002e0c1a000b83418002e083a000b820d8002e082e000b820a8002e0822000b82e28002e070a000b82b98002e0c12000b82078002e00da000b837381a6a000b00010002c0a84000b05bd0002c1b4c000b03cd0002c1834000b04fb0002c15f4000b04130002c16e4000b04210002c10a4000b042f0002c10c4000b04f90002c10cc000b04370002c10ec000b06070002c16cc000b05a70002c1694000b03dd0002c1bfc000b00db0002c0354000b01b30002c14f4000b03110002c0c34000b03e70002c10d4000b05850002c099c000b05ad0002c0b14000b04a3013a400060006000181c4800060da6000181e6800060c1a000182c0800060a3a0001827d800060afa00018209800060b7200018210800060852000182178000608620001827c8000608660001821b8000608760001830380006088e000182e98000608b20001822e800060a1e000182d5800060856000182118000607ba000181f5800060a1a0001822d8000607a2000181f7800060a02000181e280006078e00018322800060c560001834780006006e000180f6800060896000180028000606f20001800580006071a0001811680006004a000181d0800060d4e000180158000607ea000180008007607da001d831d80076018e001d800e8010607be004183058010604c200418024801060c7e0041802380106009a004180e680106036a004181f380106056e004182f180106023a0041802c8010602b6004180aa80106076e004180208016e00b6006181da801860612006180fb80186045600618104801860a16006180e880186034e0061828a801860b0a0061826980186095e0061829c81b6a00b703b7002dc0e7c00b705e3002dc0dcc00b703d1002dc18fc00b7044f002dc115c00b70569002dc114c00b703b1002dc082c00b704ef002dc0bac00b70509002dc088c00b706db002dc07d400b703ab002dc133400b704b9002dc18d400b70595002dc164c00b704a7002dc129400b703bf002dc0d3c00b704c9002dc187400b7005b0030c117c00c301710030c05ac0a85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x982148002608620009827c8002608660009821b8002608760009821e800260882000982cf800260b46000982e280026084a000982168002607ba000982ee800260196000981eb8002607920009828180026084e0009802080026006e000981e0800260bae0009835180026010600098004801660d36005983118016600ba0059833b801660b760012801bc0f34006f03dd001bc13ec006f057d001bc104c006f05b9001bc1084006f042f001bc16ac006f042d001bc10ac006f0425001bc108c006f05c5001bc148c006f04f7001bc101c006f03eb001bc1674006f0429001bc10c4006f04f9001bc10cc006f0437001bc10ec006f043d001bc168c006f0441001bc167c006f060d001bc000c006f) (ReplayFast.packedGroup 2 0x981f180026000a00098365800260742000981e68002609f6000982be80026082600098217800260b5600098215800260846000982918002609ee00098203800260b1e00098202800260af6000980018002600e600098000800260c1a0009834180026083a0009820d80026082e0009820a800260822000981f5800260b3a000982dc800260842))))
def a13 : List (Nat × Nat) := [(0,0x78030016e040), (2,0x3841800b7057024009c040), (4,0x7083401800b705702400e2040), (5,0x77037819e0cd065828811c084), (14,0x70837816e0b404f826811c084), (18,0x1698aa825a12b08781fe0bf05b82b80dc04f01d80bc052011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182dc80106084200418217801060b5600418216801060002004182ee8010607ae0041828180106084e004180018010607c60041803a801060852004182188010609f20041821980106086e004182d4801060872004180028010607da00418369801060c1a0041834180106083a0041820d80106082e0041820a80106082200418206801060b22004182c0801060a3a0041821d801060c0e00418223801060ba60041822c8010608ba004182308010608ca00418289801060892004181f5801060b3a0041821e80106085600418211801060a460041827b801060b1e004182038010607ba004182868010608b600418202801060af60041806e801060082005981ef801660132005982db801660c4600598204801660066005980e7801660c12005980368016600b2005b834d8016e0772005b809d8016e0272005b809b8016e08ce005b830d8016e04ca005b83508016e06320146802cc16dc00b30397002cc1bac03bd0041806e8010609f6004182be801060826004182d580106085600418211801060a460041827b80106080e004182bd801060c1a0041834180106083a0041820d80106082e0041820a801060822004182e28010607060041835a801060dce00418344801060c120041801880042006f06d3001bc075407bd00058000800160006000581c4800160da6000581e6800160c1a00058217800160b5600058215800160846000581ee8001609f6000582be80016082600058002800de06f2003782b2800de05660037801b80106079e0041828080106078e00418322801060c0a004180f680106038e004180e2801060376004180de801060a16004180d381612006f03e3001bc0f34006f03dd001bc10bc006f05ab001bc10ac006f0423001bc13ec006f057d001bc104c006f05b9001bc1084006f0429001bc10c4006f04f9001bc10cc006f0437001bc16a4006f060d001bc1b4c006f0003001bc0e24006f0001001bc0014006f0025001bc1b2c006f0523001bc13dc006f0407001bc17fc006f02b3001bc1594006f03af001bc0fac006f059d001bc10ec006f043d001bc169c006f05c5001bc10b4006f05dd001bc01d4006f03d7001bc0f24006f0503001bc109c006f00370020c0fd4008305d70020c020c0083069b0020c01bc008300b50020c064400830041002cc16ec00b3040f002cc00a400b303c3002cc053c00b3019d002cc066400b306f3002cc18dc00b303f1002cc0fcc00b303e7002cc10d400b302c3002cc0b3405b1002980c4800a6030e002980be800a600fa002982d0800a6090600288020c0644008303eb0020c1674008303cd0020c13ec0083057d0020c104c008305b90020c1084008304290020c10bc008304310020c13e4008304330020c10dc0083043b0020c10f4008303f50020c175c008305ab0020c10b4008300010020c1774008303d70020c140c008304270020c1834008305a70020c004c0083005d0020c0624008300bd0020c030c008301770020c10d4008303e70020c0fcc0083036b02d6400de079a0037827d800de0afa00378209800de0b7200378210800de085e003782d5800de085a00378000800de0bba003781eb800de0a0600378213800de0006003781f1800de00ea003781ee800de085600378211800de085200378218800de09f200378219800de086e003782d4800de0c1a00378369800de071200378002800de004a00378365800de0a460037827b800de080e003782ff800de0566003782b2800de075e003781f5800de0b3a0037821d800de087a003782e2800de084a003782c3800de0d7e003781b4800de00360037816e800de05b600378207800de0bb600378325800de07d20037834d800de016a06368012c0acc004b05650012c0de4004b04fb0012c15f4004b04130012c10e4004b00090012c0f3c004b05010012c0f1c004b06450012c1814004b053d0012c07b4004b01c70012c0714004b002d0012c06ec004b04990285400260b7a00098159800260aca000981bc80026075e000982ee800260a0200098317800260c5a000982c280026038e000980e280026094e000980d38002605b6000982858002606220009824e80a42000b03e30002c0004000b00030002c1b4c000b03cd0002c13ec000b057d0002c104c000b042f0002c16ac000b060d0002c1a0c000b041d0002c106c000b04170002c1054000b04110002c1604000b051d0002c16e4000b04210002c10a4000b04310002c13e4000b04330002c10dc000b043b0002c181c000b04470002c174c000b04590002c1174000b04610002c1194000b05130002c0fac000b059d0002c10f4000b04410002c167c000b05a30002c10ac000b04230002c148c000b04f70002c163c000b04070002c1714000b04250002c10b4000b03dd0002c14c4000b03f70002c1014000b057b0002c0014001303a10004c1b2c001300370004c1404001303d70004c0f3c001305030004c032c001300090012c109c004b02b90012c0ab4004b03130012c0f9c004b000d0012c1a8c004b04670012c161c004b00250020c16d40083001d0020c103c008306b50363400de07c600378002800de0d96003781d0800de079a0037827d800de0afa00378209800de085e003782d5800de085600378211800de0a460037827b800de080e003782c7800de080a003782bd800de000600378039800de0002003781c4800de0da600378306800de0d060037820e800de08360037820b800de082a00378208800de081a003782c8800de07d6003782ce800de0b7200378210800de085200378218800de09f200378219800de086e0037821d800de087a00378220800de0b3e003782d1800de0c0e00378223800de0b8a00378216800de07ba003782c0800de0a3a00378286800de08b600378322800de0d1e00378225800de006e004181fa801060bae00418003801060706004182b9801060b76004183528010608120041834a80106039e004183598010603c20041805a80106072e0614801bc1b14006f025f001bc0094084d) (ReplayFast.packedGroup 4 0x20c0f34008304fb0020c15f4008304130020c16e4008304210020c10a40083042f0020c10c4008304f90020c10cc008304370020c16a4008304390020c0014008303ed0020c0f8c008300010020c000c008306d30020c16ac0083060d0020c1a0c0083041d0020c106c008304170020c1054008304110020c16040083051d0020c10ec008306070020c111c008305d30020c11640083045d0020c1184008304650020c144c008303eb0020c16740083043d0020c10ac008304230020c148c008304f70020c101c008305c50020c0f7400830041002cc0a9400b3005b002cc103c00b300590030c1b5400c306490030c1b9c00c306890030c0ee400c3013b0030c051400c301430030c004400c304670030c042c00c3058d0030c040c00c301010030c0a4400c3028f0030c002c00c305ef0030c0fa400c303e70030c03ec00c300eb03114016e0c16005b82db8016e0706005b81528016e06f2005b80ea8016e0dae005b818a8016e038e005b80e28016e095a005b824d8016e0b0a005b80d38142a00b304fb002cc15f400b30413002cc16e400b30421002cc16ac00b3042d002cc177400b303d7002cc140c00b30427002cc01d400b3060d002cc1a0c00b3041d002cc106c00b30417002cc105400b30411002cc10ac00b30423002cc148c00b304f7002cc101c00b305c5002cc103c00b306d5002cc192400b306e7002cc1a2400b30011002cc01bc0d35004181e68010609f6004182be801060826))
def a14 : List (Nat × Nat) := [(2,0xe106002dc15c040), (4,0x1e20e106782d014409104702100e204e), (18,0x188849c1c007883841680a8048823810804e), (20,0xd8e17e08f03f813c08003f81b80bc03e01d80cc03e00e), (27,0x3781800b7050026808001e), (32,0x1800b705701c409c040)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f001bc112c006f060d001bc1a0c006f041d001bc106c006f0417001bc1054006f0411001bc1034006f0591001bc16c4006f03dd001bc1604006f051d001bc1434006f045b001bc1b5c006f0147001bc00dc008b02650022c0e14008b03f50022c15dc008b006d0346400c607c6003181e6800c609f6003182be800c6082600318217800c60b5600318215800c6084600318291800c609ee00318203800c60af600318001800c600e6003182dc800c6084200318214800c608620031827c800c608660031821b800c6087600318303800c6088e00318020800c6079e00318280800c60d1e00318225800c60b520031821c800c6000200318322800c60a7a00318002800c607da00318369800c60c1a00318341800c6083a0031820d800c6082e0031820a800c6082200318206800c60b22003182d8800c60b020031828e800c60ba60031822c800c608ba00318230800c608ca00318289800c607d6003182ce800c6087a003182e2800c60a1a0031822d800c6081e00318003800c60d6a00318373800c60d1200318233800c60022003182c6800c6006200458374815da008703cd0021c1834008703dd0021c000c008703890021c13ec008700410021c0f3c008705010021c0f1c0087042f0021c16ac0087042b0021c108c0087057d0021c104c008706450021c07b4008705b90021c1084008704290021c10c4008704f90021c10cc008704370021c16a4008704390021c0004008706d30021c0164008706050021c01c40087060b0021c0f34008704fb0021c0104008703cf0021c1404008703c70021c00040087042f0021c16ac0087042b0021c108c0087057d0021c104c008706450021c1834008703dd0021c0164008706050021c16e4008704210021c10a4008704310021c13e4008704330021c10dc008705a90021c10e4008702a50021c16040087051d0021c14340087045b0021c10ec008706070021c111c008700030021c1a3c0087044b0021c113c008704570021c0e24008701ed0021c14f4008703c50021c0014008703ed0021c0f8c008706830021c10740087041b0021c105c008704150021c1044008703eb0021c16740087043d0021c148c008704f70021c101c008705c50021c103c008706d50021c1924008706e70021c1a24008700110021c00640087010b0021c026c0087006f0021c063c0087003d0021c011400870043002dc018c00b7005b003dc163400f703f5003dc01e400f70189003dc061c00f70495003dc15a400f70453003dc05ac00f702f3003dc0fc400f7031d003dc0bb4063d007981e1801e60336007982a880fca00ef03f5003bc0f3400ef0581003bc147400ef050d003bc116c00ef044f003bc115c00ef0189003bc061c00ef0495003bc15a400ef0453003bc05ac00ef02f3003bc0fc400ef02e5018f401c6054a007181bc801c60c1e007180e2801c60376007180de801c60a16007180d38161200b703cd002dc13ec00b703cf002dc140400b703c7002dc000400b7042f002dc16ac00b7042b002dc108c00b7057d002dc104c00b70645002dc183400b703dd002dc181400b705b9002dc108400b70429002dc10c400b704f9002dc10cc00b70437002dc16a400b70439002dc0a9400b70003002dc0e2400b701ed002dc14f400b706d3002dc1a0c00b7041d002dc106c00b70417002dc105400b70411002dc0fac00b7059d002dc10ec00b7043d002dc168c00b70291002dc0a3c00b7000b002dc0e6400b705ef002dc0fa400b703e7002dc033400b70095002dc03ac00b700e3002dc188c00b7043f002dc1b7400b7026d002dc0f0c00b70555018e40166079a0059827d801660afa00598209801660b7200598210801660852005982178016608620059827c8016608660059821b8016608760059830380166088e005982d5801660856005982118016600060059802080166079e00598280801660d1e00598225801660b520059821c80166000200598322801660a7a005982bf80166000a005981f68016607c600598369801660c1a0059834180166083a0059820d80166082e0059820a801660822005982c0801660a3a005982e98016608b20059822e8016607d6005982ce80166087a005982918016609ee005982c780166080e005981ee801660a1a0059822d80166080a00598039801660af60059802c8016e0b6e005b83748016e00b60071814e801c6052e007181f3801c607d200718006801c600c200718084801c600da0071830a801c6072e00718032801c6070a00718033801c607ea00718041801c60c7a007181f2801c6033e007180cd801c60a06007181f8801c607e6007182b3814d200cf04610033c144400cf050f0033c1a8400cf03c30033c0d8400cf03650033c118c00cf045f0033c03e400cf00e9007f401960706006580f080196053e006580e78161200c3040d0030c164400c305b10030c15dc00c306990030c00d40c45005b83698016e000a005b81f68016e079a005b827d8016e0afa005b82098016e0b72005b82108016e0852005b82178016e0862005b827c8016e0866005b821b8016e0b52005b821c8016e0002005b82d58016e0856005b82118016e0082005b81e78016e0a02005b83228016e0a7a005b81f58016e0b3a005b821d8016e087a005b80018016e07c6005b83038016e088e005b83478016e0896005b802c8016e0b6e005b83748016e0706005b82918016e09ee005b82038016e0af6005b80398016e0c1a005b83418016e083a005b820d8016e082e005b820a8016e0822005b82068016e0b22005b82d88016e07ba005b82c08016e0a3a005b82868016e08b6005b80a38016e0dae005b81cb8016e006e005b830a8016e070a005b8036815da00b30073002cc13ec00b3057d002cc104c00b305ab002cc183400b30683002cc107400b3041b002cc105c00b30415002cc104400b3042b002cc108c00b30523002cc13dc00b30407002cc171400b30581002cc147400b3050d002cc116c00b3040f002cc1ad400b306e7002cc1a240031) (ReplayFast.packedGroup 3 0xd82e98003608b2000d822e8003608c2000d8232800360a26000d81ee800360a1a000d822d80036006e000d814e80036052e000d81f38003607d2000d80068011600c2004580848011600da004583468011608ce004581328011600ca004581c28019a006f06d3001bc0014006f03ed001bc0f34006f04fb001bc15f4006f0413001bc16e4006f0421001bc10a4006f042f001bc10c4006f04f9001bc10cc006f0437001bc16a4006f0439001bc0004006f05ab001bc10ac006f0423001bc0104006f03cf001bc1404006f0645001bc14f4006f0031001bc16dc006f06e9001bc0e0c006f03e3001bc148c006f04f7001bc101c006f057b001bc000c006f0073001bc10ec006f0607001bc111c006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd821980036086e000d82d4800360872000d8000800360082000d81e7800360a02000d8322800360a7a000d8018800360b6e000d83748003607c6000d8203800360af6000d80018003600e6000d821d800360c0e000d8223800360d1e000d8225800360c1a000d834180036083a000d820d80036082e000d820a800360822000d82c0800360a3a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd827d800360afa000d820980036085e000d82d5800360856000d8211800360a46000d827b800360b1e000d8202800360b72000d8210800360852000d82188003609f2) (ReplayFast.packedGroup 0 0xd836980036000a000d81f680036079a))))))
def a15 : List (Nat × Nat) := [(6,0x30016e0ae048013808003e), (24,0x30016e0ae04f0138080011), (33,0x1800b705701b809c040), (48,0x1698aa811004801840a0030014804401c008), (50,0xde05f02dc1680a2050027c11c084), (51,0x3b585801fe0f107703901c00de05f02dc1440610280134092020), (56,0x1e20cf05a02c015a0a2050024411c084), (59,0x7190bf03f81e20ee06803241800b005682000e006e02f010007c02b), (60,0x3c41dc0d006002b412208103f81c00c2040)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3781b28160a006b03cd001ac13ec006b057d001ac104c006b042f001ac16ac006b060d001ac1a0c006b041d001ac106c006b0417001ac1054006b0411001ac0014006b03ed001ac10ac006b0423001ac1714006b040f001ac1924006b0523001ac13dc006b058f001ac00c4006b0405001ac0fac006b059d001ac16e4006b0421001ac10a4006b0431001ac13e4006b0433001ac10dc006b043b001ac10f4006b000d001ac171c006b03e3001ac1b2c006b0407001ac17fc006b03a1001ac0004006b0003001ac1b4c006b0441001ac167c006b05a3001ac181c006b0447001ac169c006b05d5001ac0f74006b0581001ac1474006b050d001ac116c006b0619001ac0044006b00b3001ac00d4006f038f001bc01d4006f053b001bc00f4006f03cf001bc1064006f0063001bc1404006f038b001bc1a3c006f044b001bc1acc006f03a3001bc0304006f00bb001bc0f9c006f0435001bc0704006f02f7001bc18e4006f0651001bc088c006f04b302c2400d607c6003581e6800d609f6003582be800d6082600358217800d60b5600358215800d6084600358291800d609ee00358203800d6001a003582ff800d60b8a00358207800d60d96003581f5800d60b3a003582dc800d6084200358214800d608620035827c800d608660035821b800d608760035821e800d60882003582cf800d60b4600358306800d60d060035820e800d608360035820b800d6082a00358208800d6000a003581f6800d60c920035830c800d60b8e00358001800d60c0e00358223800d60b020035828e800d60a1a0035822d800d600320035834d800d60896003581f2800d60a0605ce8018c0014006303ed0018c0fac0063059d0018c0f34006304fb0018c15f4006304130018c16e4006304210018c10a40063042f0018c10c4006304f90018c10cc006304370018c10ec0063043d0018c0034006305c70018c0f8c006306cb0018c16ac0063042b0018c108c006305230018c13dc006304070018c17fc006303a10018c0004006300030018c1834006306830018c10740063041b0018c105c006304150018c10440063040d0018c1644006305b10018c181c006304470018c1124006304250018c10b4006303dd0018c14c4006303f70018c16040063051d0018c14340063045b0018c01cc006300c90018c00c4006b03df001ac00cc006b0577001ac01b4006b00b1001ac1a4c006b0655001ac18cc006b044b001ac0f0c006b05cf001ac1a3c006b0503001ac1404006b0427001ac0f3c006b069b001ac020c006b0057001ac18ec006b01a3001ac0e5c006b0069001ac0fc4006b0039001ac0c8c006b061b001ac14fc006b05cb01ab400ce006a003380198188a006300730018c13ec0063057d0018c104c006305230018c13dc006304070018c17fc006303a10018c1034006305910018c16c4006304410018c167c006305a30018c16040063051d0018c14340063045b0018c1ad4006306c70018c15dc006303cf0018c1a4c006305010018c112c0d1d000d80028003607da000d81f1800360002000d8001800360712000d836980036079a000d827d800360afa000d820980036085e000d82d5800360c1a000d834180036083a000d820d80036082e000d820a800360822000d82dc800360842000d8214800360862000d827c800360866000d821b800360876000d830380036088e000d81f5800360b3a000d821e800360856000d8211800360a46000d827b80036080e000d82d4800360b8a000d81ee800360b02000d828e800360a1a000d822d800360872000d802080036079e000d828080036078e000d8322800360d1e000d80f6800360896000d802180036001a00318302800c600e2003181c2800c60c1600318207800c60daa00318373800c60d1200318008800c6021600318018800de0b1a003781fa800de02820037809f815a2006303eb0018c1674006303cd0018c13ec0063057d0018c104c006305b90018c1084006304290018c10bc006304310018c13e4006304330018c10dc0063043b0018c10f4006303ed0018c16ac0063042b0018c108c006305c50018c0f740063060d0018c1b4c006300010018c16a4006304390018c000c006303890018c0f3c006305010018c0f1c006306450018c07b4006306050018c01c40063060b0018c103c006306890018c0e14006302a50018c14f40063057f0018c0a440063028f0018c002c006305ef0018c0fa4006303e70018c033400630031001bc0fd4006f0079031e400c607da00318066800c6079a00318306800c607ba00318001800c607120031827d800c6079e00318280800c6078e00318217800c60b5600318215800c60846003182be800c6082600318322800c603da00318000800c60b020031828e800c60b7200318210800c6085200318218800c609f200318219800c6086e0031821d800c60c0e00318223800c60ba60031822c800c608ba00318230800c60a2200318360800c60d9200318033800c608c6003181ea800c604920031807c800c607b200318081800c6020a003181e5800c60786003180d0800c6074e0031811a800c6066603f08006c010c001b03cd0006c13ec001b057d0006c104c001b05b90006c1084001b04290006c10bc001b04310006c13e4001b04330006c10dc001b05a90006c10e4001b00010006c16ac001b042b0006c108c001b00410006c0f3c001b05010006c1914001b053d0006c0014001b03ed0006c0f8c001b00030006c1b4c001b060d0006c1a0c001b041d0006c106c001b04170006c1054001b04110006c1034001b05910006c16c4001b05810006c1474001b043b0006c181c001b04470006c174c001b04590006c1174001b04610006c1194001b05130006c148c001b04f70006c163c001b04070006c0f74001b04050006c01cc001b057b0006c00c4001b03830006c16dc001b06e90006c0034006f0397001bc01ac006f0147001bc0194006f0467001bc0a74006f0297001bc0e14006f03e7001bc0fa4006f0577001bc042400cd) (ReplayFast.packedGroup 3 0x5cf001ec13f4007b03e5001ec119c007b03c7001ec1774007b03d5001ec0f4c007b044b001ec07b4007b053f001ec1814007b06ef001ec113c007b06c9001ec1acc007b0457001ec0ac4007b02ab001ec043c007b00b9001ec03cc007b0037001ec0f9c007b03e9001ec1a84007b0039001ec00f4008303230020c159c0083035b0020c1804008304630020c0ef40083033f0020c110c008300f90020c0604008304530020c0274008300f10020c029c008306030020c0154008304c10020c0dfc008303770020c0e2c008301b701ff400f6006e003d822f800f60b06003d8077800f60342003d812a800f605ea003d819d800f6020a003d81d580d4a00730101001cc1b74007300eb0311400de06c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x607001ac111c006b05d3001ac1164006b045d001ac1184006b0465001ac144c006b0511001ac143c006b0441001ac167c006b03dd001ac14c4006b03f7001ac0fec006b0403001ac16a4006b05c5001ac1094006b042d001ac1434006b045b001ac103c006b0649001ac00d4007b0397001ec192c007b0081001ec021c007b03d7001ec14d4007b) (ReplayFast.packedGroup 0 0x1ac1474006b))))
def a16 : List (Nat × Nat) := [(6,0xc005b82b809c040), (24,0xc005b82b8080011), (25,0x2d30184042011), (26,0x3639ac4d3a64a31b18d4c446212d315504461c0078838019c0c005b82d015c0a8051027812208e03901b80c205e027810005e00e), (27,0x2020ff07a83c41c80b4), (28,0xd8e5a60b0038010006102f0140092020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s17 := by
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
  exact h17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<899 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<899 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<899 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<899 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<899 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<899 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<899 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<899 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<899 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<899 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<899 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<899 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<899 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<899 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<899 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<899 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<899 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<899 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<899 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<899 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<899 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<899 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<899 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<899 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<899 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<899 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<899 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<899 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<899 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<899 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<899 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<899 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<899 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<899 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<899 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<899 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<899 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<899 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<899 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<899 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<899 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<899 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<899 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<899 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<899 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<899 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<899 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<899 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<899 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<899 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<899 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<899 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<899 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<899 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<899 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 6, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<899 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3526) : outRef i%2≠0 → outRef i/2<899 ∧ newAt (outRef i/2)=i := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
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
      · by_cases he7_10 : i<640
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
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
      · by_cases he21_24 : i<1536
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
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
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
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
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
    · by_cases he42_49 : i<3136
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3526 → wantedMask (newAt (0+i.val))=get4 s17 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3526 → wantedMask (newAt (64+i.val))=get4 s17 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3526 → wantedMask (newAt (128+i.val))=get4 s17 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3526 → wantedMask (newAt (192+i.val))=get4 s17 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3526 → wantedMask (newAt (256+i.val))=get4 s17 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3526 → wantedMask (newAt (320+i.val))=get4 s17 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3526 → wantedMask (newAt (384+i.val))=get4 s17 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3526 → wantedMask (newAt (448+i.val))=get4 s17 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3526 → wantedMask (newAt (512+i.val))=get4 s17 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3526 → wantedMask (newAt (576+i.val))=get4 s17 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3526 → wantedMask (newAt (640+i.val))=get4 s17 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3526 → wantedMask (newAt (704+i.val))=get4 s17 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3526 → wantedMask (newAt (768+i.val))=get4 s17 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3526 → wantedMask (newAt (832+i.val))=get4 s17 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 3, newAt (896+i.val)<3526 → wantedMask (newAt (896+i.val))=get4 s17 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<899) : newAt i<3526 → wantedMask (newAt i)=get4 s17 i := by
  by_cases he0_7 : i<448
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
  · by_cases he7_11 : i<704
    · by_cases he7_9 : i<576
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
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
