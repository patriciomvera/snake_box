import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0xf103c312d03c20e603990e5837e11c437c2cec1f807ec34c2b241e80de03be0dd03ee0dd83bc2d34b3a2c48ad10cd418005fc19e2ce4b112b40146051c14805243922b201110e4038f2b3c0dd03780df0d083400cfc1da0a8c1d62b3817805dc197066025303540d70670096025c19d else (if page < 2 then 0x170c60016fc61e170459d166c224159c5fd15941f5158c599157c1f416f4561165cad706141840690b522cfc14b053014e15d85752d44b3e03840e20390b5b2d40b3d0af04010b002bf0b6c2d10b542d813842d912404c90ab03f20ab83f411d02af0fd42a811d82ab0fc44b60ab43f3 else 0x2da0b582d18b212b804d813584d52fac4c012e84bc12f462311f047e11fc6052fa4b552d0c40217705df19e43f90ffc5c80fec5c40ff45c60f183cb168459e0e203800e1456c0e0856815a8bdc2eb0acb2f10bbd2ec4b9d2d50b412c6cada17282c90b202c70b802b117002b217082b9)) else (if page < 5 then (if page < 4 then 0x20082960a5c29a0a647a2215c79f213c79c08988291d3c74c207074907181c707201cc07281c91db07631d987b41d187441d0c79a1e5c7d91d0473f1e5479405547bd1ee47b81e3478c1e2c1171da40e703a80eb1db876a1cd87351cd00a4140450819446b83004bfd2fb0bca2f04ba3 else 0x254c44110f043a251080f20248eb203091020389210f883e30f9c3e5236c8d60ec43b70ed43b41f2838d0e2838b0e307a9240c7a81e9c8fe1e948fd0dbc36c1df077722d033a0cec33c1d588da1d547541d4c8cf1d488ce0c248c322ec8b822dc2cb0b388041ff87fd200480021ec803) else (if page < 6 then 0x13ec4fa13e4511143450e143c510145051714644db1368883221488624a087f25a088224908842498965130c87024549582448980244c95612a84b012b84ad216485d241885c24148f3210095423b88f1258c84323c0951258446711b446b11a046a20c08de20a894b20bc8dd20b88dc else 0x1af46c11b206c41b1892c24c8a0a24b8a0629809302820a6d246491e246c9fa295891c23d88f82770a5319586491920647223488e18a06092768a22206c815206081a16c45b216d45b4163058d164058f1f3c7d21f349e91ebc7ac27887611554558155c7841dfc9be26f49b122404f8))) else (if page < 10 then (if page < 8 then 0x17245a2160456d15184e813484be126848010003cc0e783860d4c2e40aec260087c1f606a49a22698a4c269ca4d29e89a82938a7b29f070f1c3470c2924a7726287031c087011c0098e261898928f06ee1bb46ec1bac96c25b896f257095b2574a5824cc6ba1af86c21afc6c51b006c7 else (if page < 9 then 0x31f0c491748c7931e0c401488c7630f04c830e048c31d0c311038c7331c4c260c30c6e306024730502020218085020c081020009401ec07801d407301b0067018005d0168092010c026301ca791ad49a1140094310a430e1c6c7131c1c6fb1b906a61a60681198865518f4632185c5e3 else 0x150821c17f860717fc0a20ba007d019803c01d00010058014021c05800540131c48ce4338cc62337ccde3170683315c6663350cd23344c50333ccce1868c4e3330ccb17ecc4c312c5e5331ccc63118cc4330cc433300cba32dccb41c68c893220c87317869f3218c853210c823200c7e)) else (if page < 12 then (if page < 11 then 0x28d483720d09cc20d8a26272c835288ca21147c5212320959231c952251c8c525189451f147c421a48671f087c121447761dd483e20f0773208077220781fe1c7c86d21087a31e647931e4478e1e287501d387421cf073a1cdc7331cf839d0e6c5451a306630ba425c15f461d087821b else 0xec84e01fc7090238072222499629a44791b286de22a0a18229c8f22298a032244a19255c2c31cf47480db43e00ae85f81d807d51cc47df31a0c6331a471c1f007711e241cb3354186259cc08154c6a11c7871d06f4cbd242490a29848e223248cc26ec86427b886328e49ed21889ec) else (if page < 13 then 0x228084006c08201480440144439014c054013c08c022c02402542c20064021008c04701dc0500124045013004a018804801f001719145a616c007001b829c00fc046023c0900a6c03401a006f01ac04b00d8030010403e223006401a405e00cc065024c07e11d4a02024405f016405c else 0x339401c008005700740250154056007c01801b447801e405b0078061008801a))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x336ccdb336ccdb336c06f0a9c9981cf8cdb336c096336c02d00d403f020ccdb01a0cdb336c798336c76e00b0cdb0110cdb336c089023005b336c0620220505336c02301d402a00b8043336c2a1028ccdb336c066017c0a1336ccdb0264cdb000404f022c04d0128059022809f0124017 else (if page < 2 then 0x108cdb336ccdb336ccdb01b0cdb0174cdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb0190cdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb020405e12d4cdb336ccdb336ccdb015c4b40180cdb1e00cdb0184cdb336c03a336ccdb336ccdb else 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336c09a01c8cdb336ccdb0100cdb336c504336ccdb336c036336ccdb336ccdb336ccdb336ccdb336ccdb01b4cdb336ccdb021003b)) else (if page < 5 then (if page < 4 then 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336c9a4336ccdb336ccdb336c951336ccdb336ccdb336ccdb336ccdb336c097336ccdb336ccdb else 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb) else (if page < 6 then 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb else 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb))) else (if page < 10 then (if page < 8 then 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb else (if page < 9 then 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb01a4cdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb else 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb)) else (if page < 12 then (if page < 11 then 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb else 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb) else (if page < 13 then 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb else 0x336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb336ccdb))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x7d02080f405bf407a03b016fd02080f40770407a03b016fb01d80cc057ec07a03b015fa03b01980afc8104072029f204101c80de080e406e0299b84a66c0b601f00e006e032013005a6c0b603b00f8070037013005bb80dc06602799843f88104062011e204101880a78810406202de203101680a78810406202fe203101780a7880c405e02d9784b65e12997847e5e1119702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ebc056027007cb42532d08fcb42232c05600f006002d01500900192c05601b006002d01500900192c05601b007802d01500900192c05601b00780300168090019b407a02d015cac21f2a05501a807402c0158088015ac05e02d015f602f01680ae521119402a007003001480980480089402a00d003001480980480089402a00d003801800a4048008d2039014809f380bc052027dc05e029013e102080840238408202100fc1010807c0231f088c7813c05e01f008003e01a00747813c05e01f008003e0160074201f00b803e100f806c01f6c07601f00dc40120030010004401c00c004440120050018004401c00c0047e02f00f803e1c08e017007802000f005001a1c08e027007802000f005001a780bc03e00f,0xe5b0e2d0dff0dd10da30d750d470d1a0cec0cbe0c900c7a0c160bb20b840b6e0b400b120ae40ab60a880a5a0a2c0a160a0009ea09d40970090c08a8087b0865084f083907d50771070d06a9067b0665060105d305a60590052c04c804640436040803db03ad037f0351033b02d702730246021901eb0187012300f60092002e0000) else (if page < 2 then (0x3f81840be04ffe06102f815f0817c0ae04ffe06102f816f0817c0b604ffa06102e8137081740b604dac03600f005902b0150090018f206102c8127c81840b2057c205902b8127881840a2011e20610288127881840a204de205102681278814409e011e2061028813f8814409e049e205102781369e111a703380dc05e028013c09400ea703380dc05e028013c08c00e9e04b023803e9a12da684a6980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d02200335813c09a04bb604f026812e9212da484a6900c802c01400920460220022900c803401400920460220022900c803401600a004902200228212fa084b682129a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020c1040810404382041018808704082039010e0810407a021c1040810407f8204101f80870408203f01ce0810407e03dfe03f01b807ff80fc06e02ffe03f01d807ff80fc07602ffe03f01d80dff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f,0xd860d580d2a0cfc0cce0ca00c720c440be00bb20b840b560b280afa0acc0a9e0a700a420a1409e609d0096c090808da08c408ae084a07e6078207540726071006fa0696063205ce05b805a2058c052804c4046003fc03cd039e036f0340031102e202b302840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x5fc25f7f096dfc2537f08fdfc2237e07f02000fe07a03b01b807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7d0b0df01f808003e81e80d805c01e7f03d816c077fc0f606b01dff03e81ec077fc0fa07b02dff03b815c06ffc0ee06701bff03c81dc06ffc0f207702bdc42c371096dc42537004001c40dc06c0340140061e20710348147c40e206d028f881c40da069e206f02780bff81c40de02ffe071037813f881bc0ce02fe206f033813f881bc0d602fe206f035813f881b409a02dfa07103680b7e81c40da04de206d0328136d40ea03d01b80d806b02500ab881a4092029f207103480a7c81c40d2049e206903280a7881a40ca049e20690338126c6159b1851ec610fb0853ec214db08526c2141b084b6c2129b0847ec2111b0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020c205d02c8086f815c09e01ffe05f02b813ef816c09e01ffe05f02d813ff81840be01f,0xbbf0ba90b930b7d0b670b510aed0a890a250a0f09ab097d094f092108f308c508970869083b0825080f07f9079507660737070806da06ac067e0650062205f405c60598056a053c050e04aa047c044e042003f203c403960380036a0354033e0328031202fc02e602d002ba02a4024001dc0178011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x1820a104f8246f814009f04d025811c01ede050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b6c17609b045ed82ec13e09bbb04f826c1177609f04e826e7c13a09b045ec02e014009904b0220031be0d704f825f5c16e097043db827c12e087b704f826412f3e09904b821ec01400910470230110010d0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c044004344142091044d0824411a089a1048823c1134209104782373c15e08f043e7827c11e087af04f823c10f9e0af047822ebc13e08f045e7827c12208fcf048823c10f3e091047821f3c12208f045cf824411e08bcc056027011a08a04200333415a091046e6827412208dad04e824411b9a091046822eb412208d045ce824411a08bca055026811c08c045802a84132091044d402601200890430210011900a804c022410c0840046402a01300900448210011920a90488226a4132091044e48244112087a9048822410f32091044821f1814c096047022010e0068103881840830207f0388106040fe071030c081fc0f2071bf85c6fe16bbf8586fe14fbf8536fe141,0xdc10d920d3c0ce60c900c3a0c0b0bdc0bad0b7e0b4f0af90aca0a9b0a6c0a3d0a0e09b80962090c08b60860080a07db07ac077d074e071f06f006c1069206630634060505d605a70578052204f304c4049504660437040803b20383032d02d702810252022301f401c501960140011100e200b30084006e00580042002c00160000) else (0x6082f41720b5f405e02e016a0b205200d2ec16e0b3019db82d4166033bb05b82d4167e20c10588247c41620a9048f883041620a9f105882b4123e20c105882b7c41620af048f883041620afbe05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef05f82bc14fde0af055829ef01600ad055029011802cec05e02c015a0aa05200b3b01780b005682a811802cec05e02c015a0a404600b2f415a0ab046f502e815c0ac0558288055d40ae05602ac14408a0157502e81580ab0510228055d40ba05702ac14408a0157582bc15608beb05d82bc157760af055822fac15a0ab045f582bc15a0abaf05682ac117760af05682afa01700b00548298148028e805c02c01520a604400a3a41520a7044d4829c14a089b9054829c14bcc0ae054029c1440860137302d81500a7051021804dcc0b6057029c1440860137382bc14e087e705b82bc14f6e0af053821f9c1520a7043db82a414e087e705782a414f5e0a9053821edc15e0a9053da02b01500a50510210049ca0b505682979416a0a9052f282b41520a5b505682a414bc00a104f027013009001070030014209e04e0260041c20c1050824784142099048e08284132091e10508274123820a104e8247841820a104ff0828413e091,0xef30ec40e6e0e3f0e100de10db20d830d540d250cf60cc70c980c420bec0b960b400b110ae20a8c0a3609e0098a095b090508af0859080307d407a507760747071806e906ba0664060e05df05b00581052b04d5047f0450042103f203c3039403650336030702b102820253022401f5019f0149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x10006082f81780b00500102000c105f02e01600a00204001820bc05c02c0140040808304142041c10588284083820b905081070417a0a1020e082fc142041c105f82c4083820bf05c81070417e0bd020ff030017e0b6057027807dfc0bf05d02d815c09e01f7f82fc16e09fff05f82ec13ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057e082fc17609fc105f82ec15f820bf05d82df0017a0ba05a02b013803cfd06082f413bfa0c105e82b7f41820bd05ae082f416a0adfd06082f4177820bd05d82b70417a0bb05adf02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d5d82cc15609bbf05d82cc1377e0bb05982aef41760b304dde82ec1660abf906082e4153820b90548267e41820b905ae082e416a0a9f905c82dc153f20c105c82df041720b704ce082e416e0a9c105c82dc16b820bf05c82def81700b7059029812c036f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705b82cc12fee0b7059829edc1660a704bfb82fc16e0b3bf05b82cc12f7e0b7059829ee416e0b304bdc82dc1660a7,0xe0d0db60d5f0d080cd80ca90c7a0c4b0c1c0bed0bbe0b8f0b390ae30ab40a850a560a2709f809c9099a096b093c090d08de08880859082a07fb07cc079d076e073f06e90693063d05e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602d0027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x1e20ef05881c7c41de0d1038c041e20ef038f883bc1d2071f107783b40e3e20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833ffc1e20ef073f883bc1d60aff107783ac19ffe0f107783afc41da0cd056fe83c41da0adf1076839415be20ed0728337f41e20ed072f883b41d60adf10748324153e20e907282a7c41d20e5064fc83c41d20e5f407603a01ca0c40520192000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1fe0df06b827ffc1be0db04ffe03741b40d406602700b9c00d906b035019009802c7c83641ae0c9f907083641afe20e10688247c41a20c9048f8834419a091f1068833c123bc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809db80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0cd0628237b419a0cb046e6832c18a08ddf06d833c197b60cf065822f3c19a0cb045f5833c19a0cbe806c03401920c60620223a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e9064831c113920c706282279c19e0c9063eb833c1920c7e5066832418b0006082f81780b805802830417c0bc05c02c0140040,0xed10ea20e730e430e140de50db60d870d580d290cfa0ccb0c9c0c6d0c3e0c0f0be00bb10b820b530b240af50ac60a970a680a1209bb0964090d08de08af0859080307d407a507760747071806e90693063d05e70591053b04e5048f0439040a03db03ac037d034e031f02f0029a024401ee01980169013a010b00dc00ad00560000)))) else (if page < 10 then (if page < 8 then (0xcf027e681372c09792049c7023df80fef407b7603bb901cdb80debc05f5a02dab015d480a69c04f420219f00fcd806e5c02f220118f007c041e20e1060c041f20f1060c041f20f1070c041fa0f1060c041fa0f1070c041fa0f9078c041fe0f1060c041fe0f1070c041fe0f9078c041fe0fd078c001fe0fa07b03b817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f60f706fff83ec1ee0ef8003f41f40f407603701790007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0f506e82f7fc1f60db05dff83f41f60bbff07e83ec1b70007c83d81e80e805c01e2000f907b03d01b00b803c4001f20f607403601700788003e41e80e806c02e00f1fe0f706b82dffc1ee0e705bff83e41ee0b7fd07a839416bf20f507282d7f41f20f505afe83e41ea0e58003c41dc0ec0740340161e20d105881c6020f105881c6020f106881c7c41d20d1038c041e20e9038f883b41a20718083c41da071,0xbb40b9f0b8a0b750b600b4b0b360b210b0c0af70ae20acd0ab80aa30a8e0a790a640a4f0a3a0a250a1009fb09cb099b096b093b090b08db08ab087b084b081b07c4076d071606e706b80661060a05b3055c050504d604a70478044903f2039b034402ed02be028f02600231020201d301a4014d011e00ee00be008f005f00300000) else (if page < 9 then (0x21a108610102c4a32803400a10287effb0f8fe21e68916440620113cc1dcf703a311ec780bc01e74438d11cc700b801c718379de06c62318c0160030d8869fa70cef3a192889624052009324188e202fb10dc3409a00d5f421785812c016fe03f0017f00f8005f803c001798017800c0005d5002e7013800b9804c002e4012000b80040002dd00e800b6c036002d700b800b5802c002d400a000b460059e00f001640020005e006c8349f10787c40e1c1060704081b30596cc065a5012404103fe07ffd03efd81efdc0efde06fed036f481a7940cbc2061df02fee8177640b3a2051,0x70e06f606d106ad0695067e065a0636061f05fb05d705b3058f0578055405300519050204de04ba04a3047f045b0444042003fe03dc03ba03a60384036f034d032b030902e702c502a30281025f023d0228020601e401c101ab0195017f01690153013d0127011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x7702b811ec815c02fdc0b2057d702bdb02bd1818c06602b013808e0069902c80e403a01a00cc0455400ba801720058a0059400ba0059002c280163002d801780167e07f01fbc91dffbf1dafb51d544e7d58e87d50e83d08e5a26b9a81d406ae58717133ccc0e6033716381f04378f02377ef036d896f781b77771b6e5a06d016b6e1b1c4afb70d93b68d8f2b03580adb20d66255d8c6b112aca80d402a6b234feb034ee9e34489374f1a2f4e1a274519d4493a20ceb978c97928c6f8d8c474004001013f89d73a89af35898730895a26f9b81dc06e9584999304859084718e045d8b8449890435,0x737071606f506d406bf06ab065405fd05e905d605c405b0059d058c057b0566055305420532050e04f604de04b904a1048904640440041b03f703df03c703af038a0372035a0336031102f902e102bd02980273024f0237021f01fa01e201ca01a5018d0175015d01450121010900f100d900b40090007800600048003000180000))) else (if page < 12 then (if page < 11 then (0x37c1ba0dbf706b825f5c18e097f706b831f7c1ae097f706f835f7c1ae0c7d906b825fdc1b20d7df06c835f501980c80628210089c80d40660314108044f505a8297d417a0b5bd05a8296f41720b5f505a82ced41660a5bd05a82cee416a0b3dd04e8236f413a08ddd0508276f414209da104e82367413608da104e826f64132089b904c822764142099b9050826684132089b904c825e6412e089a104c825ed813c09804b821802da80b404e02601096a09db504ce5826c1175608f045e582341175608d045cd82341171e08d045e3825c10f4e097043cb823c10f8e089043d3822410f2e089043c7822410f16087f606b015ed03580afb819c08fd606be5032d880e406a03301900456c09601bf605b025fb02e816fb815c02f5c08e017,0x8ee08cc08aa0888086608440822080007de07bc079a0751070806e606c406a20680065e063c061a05f805d605b405920570054e052c050a04e804c604a404820460043e041c03fa03b103750360034b0329030702e502c302a1027f025d023b021901f701d501b30191017c015b013a0119010400ef00a500840063004200210000) else (0x2500af0538164082036018005c00b9609e04e026e000de06b83401680a004d818000b0007f83b81bc0d405f02dc13607ee1050827c00b4209f02000177c1a80cf04fc001fe0f107583781b60bee807030755f810007f03b01c40bc04f02080de720397f03dc1cc0d605b01dba81cc0e40516d03581a9740b605a02cc1450007c83d01e20d805c02a70417e0b405982bc145fe0df06a033e000e106f035019a0c90507f83841be0d4d982ec16ba20b6059818409e03b01077034019e0ca044821f4019e0b00548280122087ef075033c1700b505802a414c0a20147702f81600af053021810802ede06c703f817c03fbc0d8e05a02b7402e01600a90520222f814009f04d025811dac0b604c025c10dac09e04c025c11fe4c4ffd5c4e73fc5034408a04302136813c09c04d82375813c09804b82276817409c04d822b4019a0b0050027c12208b008742382cb42560a701b80bc05d02c814009e00ed982ec16ff00d274034019e0c9062024410e048e8471707503980fe071037ea03041680a10488212bc14409104782124c12402c015e0a2050027412208d04201c40a2010ce865feb06582afb41d60abf7077839fa41ce0a7e50628297d41ca0a5f50728317ec1b609bfb06d832f7c1b609bfb06f836f7c1b60cbdd06d826f741b60cb,0xeea0e790e4a0dd90d680d390d0a0cdb0c840c5f0bee0bd70b8e0b5f0b3d0b010aaa0a610a3209db09ac0989093308ea0894081707b40775074306fa06b1067506390621060905f105c20586054a050e04ab0493041403f103db0378031f02d6029a01f401dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 13 then (0x324168091046822400bf40f4076037017807c002f403301800b0054828413c06102f013c04000f002fb03d01d00d805c01e000b9e0cb06382000fa0790308178040005c205f00f8016c008003e81e40c205e028008000bfc0c005f82cc15c09e019e7831c10e0800308178040005d104882000c2020002e6032010006102f014009e020002da028413e091002c001dc0e606803241600af05682ac11a005ee06f033c1600a00078017110017f810007f03701840bc05b028013407c03b0107702c015008d045820008203e01d80e005c0200078016e016c0b405702a4140088043003c00ba00b4054828001e005c0054020007c037017808000b0007b03a017006102c812400b9008003081780ae04f01000170016209104000f807602f01000170015008001f00dc04c020002e002bc15608b04000f8076020002c001fc0ec06f836c17806e030814009a03e01d808000bdc0d006782c014009d0488234112080037014005e0058003f81780b8048823411606102f014008203e01d80bc0400059104682240c2051002c401e0058003841bc0d406802801360970304001dc0e106f03501a00cf05002380c004eee06f03501a00cf04d825c11c04e80030417c0b0050026c0800058003b01ca0e106e836417807f03d80ec00b0007083501a00c105f027c11c01e80034017c08e030013803c005a0030010003e01800b4052020002ecc17e0af04f8017660c105f827c00b0007083781a80d006082f813e08e00f7703781820be047013808202f010004400b7e07f02000dc06402f00f8076037002c001d80dc05e01fc0f603b002c001d00d805c01fc0ee037002df82c010007f03b01c00bc04001b80bc05001f00ec0400058003f81dc0de05c023810004e01f00c0040011002e0823805c02000f004400b820be05e82ec1720b3050023803c005d983b817c0b0050023805c01e002f0837c1a809f9602ec15e0ab01e00c000b7e08003f81d00e506c01b80bc05d027810406e0059604a01dc0be05802380820300170016f816008e027010405c0200088016580af055822c082030002ecc1fe0bf0578016000fe06b033c18e0b805b01840b2057002ecc076037e106f835019f820bf057828400bdc0cb06382f816008e0170016500a802080dc060026002cb015804101d80c0054005,0x1a561a0d19b7191318bd1840181217a1174b16e8169f162f15f31568151214fa146313b2133512ec1289122511c2115210ef107f0fcd0f1c0e500e070de80d770cec0c7c0c180b8d0b1c0ab80a470a0a09cd094f08c5084707e3077f06c0061b05c5054804d704a8045103ac032e02be0267022a019f017c014d011100ae00570000) else (0xfe06802d014008d04482000bc050027810407c03b01c00dc06000f002ff03b81820bf04f80dc04200f002f702fc0c200f002ff82fc0c2021002ff03d81a00c005c02d015c06102780f80760210078017f81a00b404f823411206e030813c07c03b01800a4042010002ff033019006e034018409e03e01d80c0042005fe06601b80c2059027812407c03b0108017f81a00c005f82d815c0a0030813c01e005c805c02d0140096046822c110058028013c08203b017807801e005fe07e01b80c205e02680f807803b002ff03881840b8057028013c09204101bc001f40ec05e01840ba04d002d702a00dc03e01c00dc06002a002ff03401600a004f82000bc05001f00f007603801b80c005e00f002ff02b010005e028013409203e01d80dc06002f002f7033c1600a004f803c00b680b004f82000c205e027808001e005,0x9e8090308930857081b076a069f0608057e04f4041c039f032302bf024f017700d3007d0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<850 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3301 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x4000000000010000001000010000220100000000400180024981000000008020
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3302 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3302 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3302 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3302 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3302 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3302 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3302 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3302 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3302 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3302 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3302 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3302 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3302 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 18, refAt (832+i.val)<3302 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<850) : refAt i<3302 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3302, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<850) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3302, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<850
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110033c019c0403015f0100c189c040303d10225404e6088a01398271804e6040e01398105814da020f04210083c10e4020f060b0083c10ec020f02b50083c175c020f06450083c10b4020f04e90083c1074020f05a90083c10a4020f04470083c0cec020f03f50083c0f5c020f04490083c17ac020f05bd0083c134c020f05af0083c1314020f04bf0083c13c4020f04450083c12b4020f06630083c1264020f049b0083c1274020f059d0083c127c020f04a30083c12a4020f04af0083c12e4020f04270083c0f7c020f02010083c18cc020f061b0083c196c020f04370083c07ec020f04330083c0164020f03db0083c01b4020f001f0083c180c020f006b0083c019c020f01630083c057c020f04b30083c112c020f05710083c0f440695000f821c8003e0c8a000f82168003e09d2000f820e8003e0b52000f82148003e0d3e000f82238003e0676000f81eb8003e041a000f81ea8003e0156000f80078041e020e01398211804e6085601398318804e60c1601398217804e6087601398000804e605a604368083c113c020f03d70083c1a7c020f06450083c10b4020f04e90083c1074020f05a90083c10a4020f04470083c0cec020f020d0083c0f54020f00ab0083c040c020f04270083c0524020f02750083c0764020f01d70083c0fd4020f0107009cc10bc02730001009cc10dc027302d3009cc10ec02730453009cc114402730441009cc036c02710451832281146085a045182298114608620451827181146035e04518228811560b720455803681156033204328229c13a408a7041d0229c16a408a704270229c10c408a704e30229c017c08a7005d0229c10cc08a704350229c066408a701ad02dc404e6089e01398274804e6083a013982d4804e6084e013980c8804e60c8a01398216804e6086201398272804e609c60139816e804e6086601398036804e60cbe013982dc804e603360139821f804e6026a01398012804e602ae013980bd804e602aa0139809c818aa05bb044f016ec13a405bb041d016ec16a405bb0427016ec064405bb0431016ec139c05bb04e3016ec066405bb019f016ec16e405bb043f016ec06b405bb0435016ec01e405bb013f016ec00dc05bb0159016ec05f405bb0155016ec04b40c55010782278041e0206010782748041e083a010782d48041e084e010780a48041e0852010781ea8041e0c8a010782168041e04ea010781068041e0676010781fa8041e088a0107816a8041e05ba0107830d8041e08760107811a8041e01b60107806e8041e0882010782ed810fa020704f10081c1114020704ad0081c198c020704990081c126c0207049d0081c16740207049f0081c128c020704a90081c12bc020704490081c17ac020705bd0081c134c020705af0081c1314020701070081c040c0b9102358274808d6083a023582d4808d6084e0235821b808d600b202358227808d60322023581eb808d60c8a02358216808d603b2023580eb808d6086202358271808d608a6023580cc808d6046a045582dc811560b6204408229c13a408a7041d0229c16a408a704270229c10dc08a700590229c113c08a701910229c10cc08a7006d0229c007c08a706870229c1a2408a706030229c01d408a7017b00b9408d6086202358271808d60332023580cf808d60b720235821f808d6035a06848007c0f5c001f069f0007c1914001f042d0007c13a4001f041d0007c16a4001f04290007c111c001f033b0007c0834001f03d50007c02ac001f04390007c1a84001f042f0007c0004001f000f011ac10dc046b0423011ac0b4c046b042b011ac182c087500ab8223802ae088a00ab8221802ae0c1206408007c1a7c001f04470007c13a4001f041d0007c16a4001f04290007c0f54001f00ab0007c125c001f05bb0007c1254001f04930007c1244001f00a50007c0bac001f046d0007c0bb4001f00a70007c11a4001f00a90007c1124001f05eb0007c16f4001f04d30007c16bc001f04c50007c13c4001f04450007c12b4001f06630007c1264001f049b0007c1274001f059d0007c127c001f04a30007c12a4001f04af0007c113c001f04390007c1a84001f042f0007c172c001f00110007c003c046b03d7011ac1914046b042d011ac0cec046b020d011ac09d4046b01d9011ac075c046b03f5011ac109c046b0149011ac0004046b048d011ac10dc046b048f011ac0b4c046b048b011ac10ec046b0489011ac121c046b0485011ac120c046b0481011ac11fc046b0451011ac1104046b00db011ac11ec046b06a3011ac11f4046b0533011ac11e4046b0477011a41146086e0451832281146085a045181eb8114609d20451820e811460b5204518213811460862045182728114609c6045180d781146036a045182dc811460a3a045180cd8114603320451813281146087e045182198114607ce0451809a811460c020451802180092046b0437011ac10e4046b0645011ac10b4046b03d7011ac13a4046b041d011ac16a4046b0427011ac10c4046b04e7011ac138c046b0441011ac08d408a3019f0228c066c08a305b90228c14ac08a301ad0228c099408a304350228c0f8c08a3013f0228c180c08a30043001b408d6088202358231808d60892023582f5808d60b7a02358269808d60b5e02358262808d609e202358222808d6095a02358331808d609320235824d808d6093a023582ce808d6093e02358251808d6095202358257808d6089e02358217808d60b960235821c808d609d20235820e808d60b5202358213808d609d602358272808d609c60235821f808d60ad602358239808d608ea02358238808d608de02358235808d608ce02358232808d608c20235822f808d6046a0451821981146026a045180128114602ae045180bd8114602aa0451809c818aa046b0437011ac1914046b042d011ac0f5c046b0431011ac13a4046b04e3011ac0664046b05b9011ac14e4046b0529011ac14ac046b0451011ac1154046b0265011ac114c046b0457011ac08d408b30459022dc117408b5) (ReplayFast.packedGroup 3 0x118214800460d3e00118223800460676001181eb80046041a0011816c8004605ae001181ea80046085e0011821b80046000200aa8007c113c001f06450007c10b4001f04e90007c1074001f05a90007c10a4001f069f0007c111c001f033b0007c0fd4001f03d70007c109c001f04310007c1394001f04e30007c10e4001f000f0008c10940023043d0008c10ac002301910008c10840023060b0008c10ec002305d70008c0acc002301070008c10bc002302e90008c09ac002301390008c0fac0023065b0008c075c002301d90008c0994002304330008c19fc0023051d0008c114c002303e30008c01b4002301a30008c08bc002306030008c1944002305470008c1524002305950008c01ac0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10782d48041e08520107819d8041e07ae010782138041e088a010781ef8041e0c36010780fd8041e00ce010781c58041e069a010782fd8041e0b0605e48033c191400cf042d0033c0f5c00cf04450033c10c400cf04e30033c075c00cf01d90033c14a400cf054d0033c16e400cf0197029b400460c8a001182168004609d20011820e800460b52) (ReplayFast.packedGroup 0 0x10783228041e085a010782238041e0272010782748041e083a))))
def a0 : List (Nat × Nat) := [(7,0x1fc0ee05f82d801e005), (8,0x1dc0c105f82dc01e005), (51,0x3401680b0050026c01e005), (85,0x8003b81a00a0047018009c005), (129,0x3f817c09e005), (131,0x16809f04b018001e005), (156,0xe105a0284122005), (282,0x3f81a00b0057028013e06e02f014008203e01d80dc01e005), (366,0x3f815209104682240dc05e028013408203e01d80dc060005), (553,0x12208d0448104062005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b28002c1914000b042d0002c13a4000b041d0002c16a4000b04290002c0cec000b04470002c113c000b04270002c063c000b066d0002c0f84000b03350002c110c000b038d0002c0e24000b000f0002c0f5c000b04310002c0014018f042f0063c006c018f00010063c108c018f043d0063c0bfc018f02fd0063c10dc018f02630063c10ac018f027f0063c1084018f02af02f14001608720005832280016085a0005827480016083a000582d48001608520005819d80016088e0005822780016084e000580c7800160cda000581f080016066e000582208001606720005821f80016066a0005822180016071a000581c18001607120005820080016001e000581eb80016088a000582768001609ce000582718001609ba000581ef80016000a00c782128031e087a00c782158031e084200c7830e8031e0c1600c781f58031e00b200c7821d8031e019e00c782eb8031e03e200c780ef8031e021600c7829b8031e018e00d3828b8034e03c200d380db8034e03ee00d380fe8034e07d200d382c48034e056200d3815b8034e0bca00d3812c8034e0ada00d382b98034e03d600d3811980652018f03d70063c10c4018f04e30063c16e4018f065d0063c14a4018f053f02e24001607be0005821c800160c8a000582168001609d20005820e800160b52000582148001606760005822380016089e0005821380016031e000583368001607c20005819a8001608860005819b800160672000581c680016001e000581eb800160862000582718001609be0005826e8001601a6000581f58001604c20005830e8001604c6000580028031e07c600c782158031e07ce00c780928031e084600c780508031e015200c780528031e018e012b821d804ae048a012b830c804ae0b72012b8021804ae043e06028063c13a4018f041d0063c16a4018f04270063c113c018f01490063c03fc018f018f0063c1104018f043f0063c10a4018f04490063c1384018f06970063c053c018f012d0063c04ac018f062b0063c142c018f01890063c143c018f01690063c031c026d00d381ef8034e087200d383228034e085a00d382748034e083a00d382d48034e085200d3819d8034e088e00d382278034e084e00d380c78034e0cda00d381f08034e066a00d382218034e066e00d3819c8034e071a00d381c48034e080200d381eb8034e086e00d380088034e087600d38069807be084601ef817f807be05fa01ef8215807be0c3e04208069c10dc01a704390069c191401a7042d0069c13a401a7041d0069c16a401a704290069c0cec01a704470069c109c01a7018f0069c19b401a703e10069c0cdc01a704410069c0ce401a7043f0069c0cd401a704430069c0e3401a703830069c0e2401a704010069c0f5c01a700a90069c033c01a701f10069c077c01a7010b0069c034c03df02a700f7c0b04060500d383228034e085a00d381eb8034e03be00d382228034e09ce00d382718034e01a601ef828b807be0a6e01ef80db807be055601ef816180c0a021703df0085c1124021705eb0085c16f4021704d30085c16bc021704c50085c12fc021704f10085c1114021704ad0085c198c021704990085c126c0217049d0085c16740217049f0085c128c021704a90085c12bc021704b90085c13a40217041d0085c16a4021704270085c07bc021705550085c07e4021705c50085c07a4021705e50085c12cc021705870085c1a2c0d1900d383228034e085a00d382228034e086200d382718034e0b7200d3832e8034e035600d38155814da019f04410067c10fc019f04e90067c1074019f05a90067c109c019f04eb0067c139c019f04e50067c10cc019f001f0067c04d4019f06030067c0304019f00cf0069c02ec01a700bd0069c042c01a700d30066407c607be01f18322807c6085a01f181eb807c6086201f18271807c6033201f180ce807c60b7201f180f8807ee03f201fb82e2807ee03d205c28008c113c002300990008c0f84002304e90008c1074002305a90008c109c002301490008c03fc0023018f0008c11040023043f0008c182c0023042b0008c108c002300a90008c0294002306850008c1a5c0023068f0008c04d4002301310008c0b2c002304330008c112c002302ad01814003e0c8a000f82168003e07ae000f82748003e083a000f82d48003e0852000f834f8003e088e000f819d8003e001e001181e380046002201fb8212807ee085601fb820f807ee084201fb8307807ee086e01fb80fd80806087602018305808060872020181728080604f20201821780806027202018000802aa03f7000f00fdc13a403f7041d00fdc004403f7042500fdc10ac03f7060f00fdc10dc03f7069f00fdc111c03f705a900fdc10a403f703c700fdc191403f7042d00fdc0cec03f703d700fdc175c03f702e300fdc04e403f7042f00fdc000401550011834f80046088e0011827480046083a001182d48004608520011800780046078e0011832280046085a0011819d8004607ae001181068004605be001181708004601560011821b800460002042e8007c1914001f042d0007c13a4001f041d0007c16a4001f04290007c1a7c001f04470007c0cec001f03d70007c13c4001f04450007c12b4001f04490007c17ac001f05bd0007c134c001f05af0007c1314001f04bf0007c12dc001f04b10007c12ac001f06630007c1264001f049b0007c1274001f059d0007c127c001f04a70007c1294001f04a10007c109c001f04310007c138c001f044f0007c003c0023001100fdc109403f7042b00fdc107c03f7042100fdc16ac03f7027900fdc0a1403f7028700fdc10ec03f7013900fdc196c03f7043300fdc041c03f7067100fdc0fac03f7026b00fdc099403f701d700fdc076403f703e700fdc14ac03f7067f00fdc16e403f7043f00fdc065c03f7013500fdc14dc03f7059f00fdc06cc03f701b100fdc110403f7043500fdc093403f7013f00fdc166c03f705d300fdc110c03f7043d00fdc017c03f7060100fdc052403f7019100fdc056402a9) (ReplayFast.packedGroup 3 0xcf82dc8033e086600cf82958033e047e00cf809a8033e03be00cf821a8033e034600cf802d8033e054200cf834b8033e014202fc8063c0f84018f03d70063c13a4018f041d0063c0004018f042f0063c031c019f04230067c18f4019f02fd0067c10ac019f05c50067c0a0c084100c782748031e083a00c782d48031e084e00c782278031e029200c7821d8031e087e00c7804a8031e0d2a00c780008031e085e00c781f08031e01fe00c782208031e0c8a00c782168031e07ae00c782228031e09c600c780548031e014a00c7834b8031e0d1e00c7809a8031e086600c7814f8031e060600c781668031e059200c7829b8031e03c600c780ce8031e03ee00c780fe8031e03be00c783488031e0b12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc782748031e083a00c782d48031e085200c7819d8031e088e00c782278031e084e00c780c78031e0cda00c781f08031e066a00c782218031e029200c7819c8031e087e00c7819b8031e071a00c781c48031e080200c780078031e07ae00c782188031e09ca00c782718031e087600c780638033e086e00cf81318033e04c200cf81138033e043a) (ReplayFast.packedGroup 0 0x31e000a00c783228031e085a))))
def a1 : List (Nat × Nat) := [(2,0x1fc0ee06882d801e005), (7,0x7702fc01e005), (8,0x4001fc0cc064030417c0b0030814009e03b01b80bc042005), (99,0x3f81dc0d106082e801e005), (133,0x2000ec05f02ec14009f04e823811a07f030814009e04d024810406e005), (248,0xbe05d82d81520a004f822401e005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1190017c055c005f017b0017c02c4005f00d30017c09bc005f04350017c00d4005f002f0078c03c4022704430089c17cc022701f90089c18fc03ed00f18274803c6083a00f182d4803c6084e00f1802f803c6089e00f18045803c6031e00f18204803c6089200f182f5803c60b7a00f18269803c60b5e00f18262803c6097e00f18278803c6088a00f18256803c60cc600f1824c803c6093600f1824e803c60b3a00f1824f803c6094600f18254803c6095e00f1825c803c609da00f18270803c601be00f1807f803c60bda00f180aa803c602e600f180b0803c602c600f180af803c6026a00f18097803c60b9200f18259803c6089600f1821f803c60a1600f18282803c6067e00f18094803c601e201128069c10bc01a706450069c10b401a703d70069c075c01a700670069c07e401a705c50069c07a401a7051b0069c14f40b85009382278024e09d20093820e8024e0b52009382138024e031e0093821c8024e000a009380078024e0c8a009382168024e07ae009382148024e088a009382188024e09c60093813a8024e03ae009380ec8024e0c8e009380548024e0296009380498034e013200d3821d8034e014e00d382218034e0d0600d383328034e0c9600d382178034e080e00d38069804ae0866012b800f804ae024a012b802b804ae0846012b8215804ae0bae012b829b804ae0a8e012b80cb804ae0602012b82dc804ae07e6012b80d78033a024b06470092c113c024b04e90092c1074024b05a90092c109c024b018f0092c1024024b04f10092c1114024b04ad0092c198c024b04990092c126c024b049d0092c1674024b049f0092c128c024b04a90092c12bc024b04490092c17ac024b05bd0092c134c024b05af0092c1314024b04530092c006c024b06030092c0464024b017b0092c0434024b010f0092c05c4024b01730092c13ec024b050502e44034e0c8a00d382168034e09d200d3820e8034e0b5200d382148034e04ea00d382218034e0cca00d3821d8034e07ae00d380ec8034e001e00d382228034e086200d382718034e0cb600d382e88034e058200d382dc8034e0a5200d382958034e0a5a00d3815c8034e066200d382c38034e0ae605e48053c10ec014f044f0053c10e4014f00990053c13a4014f041d0053c16a4014f04270053c052c014f03eb0053c1914014f03d70053c10b4014f04290053c09d4014f01d70053c063c014f00ff0053c0004014f042f0053c07c4014f04330053c015c014f001f0053c029c01a704230069c10ac01a705d70069c019c01a701f90069c171401a701e90069c146c01a7053d02e14029e086600a7821d8029e0c8a00a782168029e09d200a7820e8029e0b5200a782148029e04ea00a782278029e09e200a782228029e095a00a783318029e093200a7824d8029e093a00a782ce8029e093e00a782518029e095200a782578029e089200a782f58029e0b7a00a782698029e0b5e00a782628029e084e00a780368029e0c0600a783448029e02f600a781f38029e0bda00a780b98029e02c600a780af8029e082a00a782e48029e089600a780b28029e07a600a782268029e058a00a781818029e057200a781548019a0127044f0049c13a40127041d0049c16a4012704270049c0f5c0127000f0049c1914012700050049c10b4012701d70049c0764012700a90049c052c012703eb0049c10c4012704e30049c024c014f060b0053c10ac014f04230053c114c014f00a70069c110c01a706830069c199401a7042f0069c101c01a7001b0069c031c01a704410069c06bc01a701b50069c16e401a704350069c174401a7002d0069c10cc01a7006d03444031e09d200c7820e8031e0c1600c782158031e084600c782298031e089e00c780498031e0b5200c782138031e029600c783238031e031e00c782788031e088a00c782568031e0cc600c7824c8031e093600c7824e8031e0b3a00c7824f8031e094600c782548031e095e00c782248031e0bd600c782de8031e09a600c782d78031e098a00c782728031e05ba00c783308031e086600c782e48031e00da00c7800f8031e02c600c780148031e02f601708053c1914014f042d0053c0f5c014f01d70053c0764014f06470053c113c014f00ff0053402a6086200a98271802a6086e00a98131802a604c200a98295802a60a3a05b88053c13a4014f041d0053c16a4014f04270053c113c014f01490053c182c014f042b0053c108c014f00930053c0fac014f00010053c08d4085d0005822780016001e0005832280016085a000581eb8001609d20005820e800160b520005821480016084e000582188001609c6000582008001607120005819d80016070e000581c680016066a0005819c80016066e000582238001608860005821f80016031e000580a4800160cda000581f080016000a00a78053802a6084a00a9821e802a6085600a9800d802a6083e00a98210802a60b5600a9830e802a604f200a9821d802a6012a00a9802c802a60d2a00a9834b802a6026a00a98098802a6086600a98225802a6054a00a980548031e03be00c7811c8031e044600c781458031e0d2205b88054c112c015302a50054c10bc015306450054c10b4015303d70054c1114015304310054c138c015301990054c0674015305b90054c14dc015301ed0054c07e4015305c50054c07a40153028f0054c0d04074100a780028029e0c8a00a782168029e09d200a7820e8029e0b5200a782148029e067600a782238029e089e00a782138029e031e00a783368029e07c200a7819c8029e087e00a7819b8029e071a00a781c48029e080200a780078029e09d600a782728029e018e00a782d58029e085600a782118029e015200a780528029e014e00d380678034e060600d3814f8034e054600d382198034e089600d3809a8034e01de00d380128034e018200ba8067c1104019f04e90067c1074019f05a90067c109c019f04eb0067c139c019f02c30067c0b14019f04350067c1134019f013f0067c00dc019f00f50067c03440191) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5a90017c10a4005f04270017c1114005f00930017c0fac005f014b0017c0264005f002f0089c111c022700f10089c10940227043d0089c10ac022701910089c01640227060b0089c10ec022705d70089c196c022704330089c01b40227001f0089c1a24022706030089c0f9c022700b50089c05ec022700b10089c0fcc022701130094c0e2c025300ab0094c040c025300010094c05cc0253042f0094c10540253061b0094c041c02530643015c4044e0876011382278044e09e2011382228044e095a011383318044e09320113824d8044e093a011382ce8044e093e011382518044e0952011382578044e0892011382f58044e0b7a011382698044e0b5e011382628044e00ce011380698044e0572011382e58044e082a01728078c111c01e300930078c003c01e303d70078c13a401e3041d0078c16a401e304290078c111401e303d50078c02ac01e300010078c18e4085d009380078024e0c8a009382168024e07ae009382748024e083a009382d48024e08520093821b8024e04d6009380eb8024e015201d88017c024c005f043d0017c10e4005f00050017c13a4005f041d0017c1094005f042b0017c182c005f043b0017c175c005f065b0017c10cc005f006d0017c16a4005f04270017c017c005f044f0017c022c005f018f0017c003c005f06450017c10b4005f03d70017c10a4005f04450017c0fac005f014b0017c1964005f001f0017c1a24005f001b0017c180c005f042f0017c02d4005f) (ReplayFast.packedGroup 0 0x17c10e4005f00050017c113c005f000f0017c0f5c005f04e90017c1074005f))))
def a2 : List (Nat × Nat) := [(2,0xfe077034401e005), (23,0x1fc0ee05b028001e005), (73,0x1dc0d005000b801e005), (83,0x7f03401820be05b02800c204f01d00bc01e005), (84,0x7702f816008e046822405c005), (99,0x7f024411a089030817809a03b01b80bc040005), (103,0xcc06082f417606102800f0060005), (105,0xd005f02d81680b0050007801e005), (120,0x3b81a00c1050018001e005), (146,0x1fc0a8048823411206e030817808203e01b809803e005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef8198803be032a00ef818e803be062e00ef818f803be044a00ef82f2803be0bce00ef82ba803be06aa00ef82e3803be062a00ef82c8803be087e00ef833c803be01de012180af80486021a012180c3805c200eb044f003ac13a400eb041d003ac16a400eb0427003ac063c00eb0439003ac026400eb014b003ac13c400eb0445003ac12b400eb0663003ac126400eb049b003ac127400eb059d003ac127c00eb04a3003ac12a400eb04af003ac112400eb05eb003ac16f400eb04d3003ac16bc00eb04c5003ac10a400eb04eb003ac138c00eb00cd003ac172400eb0113003ac048400eb043f003ac0e1400eb030f003ac171c00eb059302b4400a6005e0029821c800a60c8a00298216800a609d20029820e800a6088a00298271800a60b4600298014801d6084600758215801d60c16007582eb810ea0053044f0014c19140053042d0014c00bc005301ff0014c10bc005301010014c138c005304450014c168c005304e90014c1074005305a90014c109c0053018f0014c1024005304390014c02640053014b0014c0fac005303e10014c003c005304f10014c12b4005306630014c12640053049b0014c12740053059d0014c127c005304a30014c12a4005304af0014c1124005305eb0014c16f4005304d30014c16bc005304c50014c1394005300590014c0bcc005302f50014c0be4005300750014c10ec005301290014c10cc0053006d0014c007c005306890014c00a4025b03e70096c0464025b017b0096c05c4025b01730096c104c025b01630096c057c025b04150096c1724025b044b0096c0af4025b05050096c157c025b01110096c100c074501298017804a605f201298322804a6085a012980ff804a6085e01298000804a6088601298274804a6083a012982d4804a608520129813a804a6000a012981eb804a6084e01298218804a609c601298079804a603b601298094804b601ca012d8073804b60882012d821f804b6035e012d81ab804b60b72012d81c7804b6064605a68094c0014025303d70094c19140253042d0094c13a40253041d0094c16a4025304290094c09d40253002f0094c07fc0253042f0094c03cc025301db0094c0be4025302f50094c0004025304430094c113c025301010094c109c0253018f0094c10e4025300990094c052c025303e10094c1124025305eb0094c16f4025304d30094c16bc025304c50094c12fc025304f10094c1114025304ad0094c198c025304990094c126c0253049d0094c16740253049f0094c128c025304a90094c12bc025304b90094c10c4025304e30094c1374025301210094c1724025304b30094c0334025301af0094c16e40253066f0094c0cb4025303310094c15dc025303210094c0c5c025301950094c0e3c025302250094c0d540bcd012182278048609d20121820e804860b520121821380486031e012182048048608720121804c804860296012182148048609f2012180b1804860226012180b880486087e012180c38048606ae012180868048608060121830680c4201e700010079c110c01e7044f0079c040401e704e90079c107401e705a90079c109c01e7018f0079c10e401e700990079c052c01e7002f0079c0f8401e700050079c191401e7042d0079c0f5c01e704490079c17ac01e705bd0079c134c01e705af0079c131401e704bf0079c13c401e704450079c12b401e706630079c126401e7049b0079c127401e7059d0079c127c01e704a30079c12a401e704af0079c12e401e704310079c138c01e7019f0079c066401e7043f0079c16e401e700e70079c044c01e705c90079c12cc01e700cd0079c0c6401e7032f0079c15cc066100cd82278033609d200cd820e803360b5200cd821380336031e00cd82048033609d600cd827380336088200cd807980336021e00cd809080336030e00cd8066804a60a0e0172803ac13a400eb041d003ac16a400eb0427003ac016400eb044f003ac191400eb042d003ac00bc00eb01ff003ac10bc00eb0101003ac063c00eb0439003ac026400eb014b003ac0fac00eb03e1003ac139400eb0129003ac10cc00eb006d003ac007c00eb0689003ac00a400eb00b5003ac05ec00eb00b3003ac01d402e501298017804a605f20129817a804a605e601298322804a6085a012980ff804a6085e01298000804a6088601298274804a6083a012982d4804a608520129813a804a6089e0129821c804a60132012981f0804a6000a012981eb804a6084e01298218804a609c601298094804b603b6012d8095804b601ca012d8073804b60882012d821f804b6035e012d81ab804b60b72012d81c7804b6064605a68095c13a40257041d0095c16a4025704270095c0164025700010095c110c0257044f0095c04040257018f0095c052c025703eb0095c0014025706450095c10b4025703d70095c1124025705eb0095c16f4025704d30095c16bc025704c50095c13c4025704450095c12b4025706630095c12640257049b0095c12740257059d0095c127c025704a30095c12a4025704af0095c12d4025704c10095c10c4025704e30095c1374025706490095c16e40257066f0095c0cb4025703310095c0c74025705e50095c12ec025705770095c05ac025706610095c0654025701730095c1104025703e30095c05fc025701b50095c012c0257002d021a404a6000201298221804a6089e01298080804a609d20129820e804a60b5201298213804a6031e0129821c804a60132012980a5804a6005e012981f0804a6000a01298322804a6085a012981eb804a60892012982f5804a60b7a01298269804a60b5e01298262804a6097e01298278804a6088a01298256804a60cc60129824c804a609360129824e804a60b3a0129824f804a6094601298254804a6095e0129825c804a6086201298271804a6033e012980cc804a6087e012982dc804a601ce01298089804a60b9201298259804a60cc201298220804a6063201298197804a60ae603308089c1024022701630089c03ac022701710089c061c0219) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x42f003ac040400eb0001003ac03cc00eb0443003ac076c00eb054f003ac083c00eb0545003ac01d401df00e50077c039c01df04410077c10fc01df01af0077c0d5c01df05b90077c19bc062100758017801d607c200758322801d6085a00758274801d6083a00758014801d6084a00758215801d6087200758305801d60876007582eb801d60cd200758204801d6000a007581eb801d60b5200758214801d6089e0075804c801d6084e007580c7801d60cb200758139801d6085e00758079801d603b6007582a7801d6041e0075829d801d60a86007582a2801d6000200758221801d60202007580a5801d6088a00758218801d609c60075826e801d600ea00ef80d7803be0b7200ef8337803be065a) (ReplayFast.packedGroup 2 0x14c113c005304390014c02640053002f0014c0f84005300050014c19140053042d0014c0f5c005304e90014c1074005305a90014c10a4005304270014c10c4005304e30014c10240053018f0014c00a400eb0425003ac196400eb042b003ac09cc00eb060b003ac10ec00eb05d7003ac19a400eb))))
def a3 : List (Nat × Nat) := [(20,0x3f81dc0b603080bc01e005), (102,0x1fc0cc03701840bc05b02800f8040005), (137,0x7f02000fe06e03081780ae05002480f806e020), (149,0x10007f03b81780b804682200c205002080f807602f010007c01e005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e9005fc1074017f05a9005fc10a4017f0275005fc109c017f0057005fc13ac017f04e7005fc06b4017f01af005fc10d4017f0441005fc00b4017f013f005fc00ec017f00d1005fc0564017f00c9005fc0554017f00f5005fc04d4017f0133005fc1134017f043f005fc112c017f03cf005fc19fc017f02a3005fc0b240605009582278025609d20095820e802560b520095821380256031e009582048025600520095804780256029600958002802560c8a009582168025607ae00958214802560862009582718025604e60095809680256084a0095821580256083e00958210802560b560095813c8025608760095832d802560cd2009581f080256085e009580808025600020095805f8025603b600958094802560a9e009582dc80256041e009582a180482011f04e90047c1074011f00950047c023c025f043b0097c108c025f05ab0215404b60052012d814f804b609d2012d820e804b60b52012d8214804b60c8a012d8216804b604e6012d8227804b6084e012d80c7804b60296012d8002804b6001e012d81eb804b6088a012d8218804b609c6012d8017804b607c2012d82d1804b603fe012d8217804b60202012d8000804b6017e012d80ed804b60252012d82dc804b60a56012d8294804b60242012d821d804b60582012d813b80afa025304430094c1114025304dd0094c088c0253066f0094c0654025303310094c0cb4025305770094c16140bc9012180028048607ae0121832280486085a0121827480486083a012182d48048608520121813980486089e012182138048602960121805f8048603b6012181f280486031e012181f58048609ce012180d680486035e0121821a8048608820121802a80486005a0121809f8048601ca012183308048600760121804d8048600a6012181ab804860096012181f1808e2017f0443005fc113c017f04e9005fc1074017f05a9005fc109c017f018f005fc0014017f0645005fc10b4017f03d7005fc1124017f05eb005fc16f4017f04d3005fc16bc017f04c5005fc12fc017f04f1005fc1114017f04ad005fc198c017f0499005fc126c017f049d005fc1674017f049f005fc128c017f04a9005fc12bc017f04b9005fc10c4017f04e3005fc067c017f0199005fc10fc017f05b9005fc039c017f009b005fc13dc017f00cd005fc12cc017f0319005fc0cbc017f057301984026e09d2009b820e8026e0b52009b82138026e087e009b80738026e0886009b82048026e0892009b82f58026e0b7a009b82698026e0b5e009b82628026e09e2009b82228026e095a009b83318026e0932009b824d8026e093a009b82ce8026e093e009b82518026e0952009b82578026e096a009b82608026e09d6009b82728026e0b92009b825d8026e01d6009b818d8026e021a009b81988026e023e009b81fb802fa005f029f0017c13a4005f041d0017c16a4005f04290017c1914005f042d0017c09cc005f03d70017c10c4005f04e30017c196c005f01d70017c0764005f01990017c191c005f05b90017c14ac005f01ad0017c14a4005f01af0017c10d4005f002f004dc00b40137043b004dc0b0401370277015f400be09d2002f820e800be0b52002f8213800be086a002f8220800be027e002f802a800be07ca002f81f5800be0852002f8275800be09ce002f801d800be00a6002f8068800be02b2002f8025800be0192002f80aa800be07c6002f807a800be081a002f811d800be089a002f82b1800be079e03028014c113c0053000f0014c19140053042d0014c0f5c005304e90014c1074005305a90014c10a4005304270014c10c4005304e30014c10e40053002f0014c0f84005300750014c111c0053018f0014c00a401370437004dc09ac01370263004dc0984013703e3004dc026c024304250090c10f40243042b0090c022c0243060b0090c19440243043b0090c087c0243024502dc4026e0c8a009b82168026e0872009b80178026e00ea009b82238026e0052009b821b8026e07ae009b80078026e09d2009b820e8026e0b52009b82148026e04d6009b81308026e07c6009b81318026e089e009b82138026e031e009b80028026e09e2009b82228026e095a009b83318026e0932009b824d8026e093a009b82ce8026e093e009b82518026e0952009b82578026e096a009b825e8026e0986009b82638026e0892009b82f58026e0b7a009b82698026e0862009b82738026e09c6009b82d18026e040a009b80ff8026e085e009b80808026e01360121807780486086601218079804860876012182eb80486047a0121812280486048e0121821580486086a012182dc8048608460121802d804860a3a012181158048605f2012183018048603b6012182d2804860bce012180bd80486036e012180b88048606ba012180af80486071e012181a88112a01e704330079c0f8c01e703e70079c113c01e704f10079c111401e704ad0079c198c01e704990079c126c01e7049d0079c167401e7049f0079c128c01e704a90079c12bc01e704b50079c12f401e704c30079c131c01e704490079c17ac01e705bd0079c134c01e704e90079c107401e705a90079c109c01e704310079c138c01e7060b0079c10ac01e704230079c017c01e706030079c010c01e7017b0079c184401e706010079c16e401e702410079c08ac01e705a50079c179c01e7040b0315403be086e00ef8130803be04c600ef8227803be09e200ef8222803be095a00ef8331803be093200ef824d803be093a00ef82ce803be093e00ef8251803be095200ef8257803be096a00ef825e803be098600ef8263803be089200ef82f5803be0b7a00ef8269803be09d200ef820e803be0b5200ef8213803be086200ef8271803be044200ef810f803be0b7200ef811f803be048a00ef8124803be086a00ef821d803be0b4a00ef82f3803be0c1600ef8286803be085600ef8315803be084600ef80bd803be02fa00ef802e8185200eb04e9003ac107400eb020d003ac04e400eb0425003ac10ac00eb060b003ac175c0875) (ReplayFast.packedGroup 4 0x25b04e90096c1074025b00290096c04a4025b043b0096c16ac025b042b0096c108c025b06450096c10b4025b05a90096c10a4025b02750096c0014025b03d70096c075c025b01d90096c191c025b044f0096c109c025b018f0096c023c025b014b0096c003c025b04490096c17ac025b05bd0096c134c025b05af0096c1314025b04f10096c1114025b04ad0096c198c025b04990096c126c025b049d0096c1674025b049f0096c128c025b04a90096c12bc025b04b50096c1304025b052b0096c06ac025b05290096c06bc025b012d0097c0404025f00010097c006c025f04430097c0334025f06650097c12ec025f009b0097c161c025f067f0097c0b040571012d821d804b6088a012d8271804b6085e012d82e2804b603f2012d80f4804b603c6012d82f2804b60a6e012d82c3804b6058202b88094c19140253042d0094c13a40253041d0094c16a4025304290094c09d4025300050094c0f5c025301d70094c0764025306470094c0254025304330094c113c025304270094c063c0253014b0094c00a4025303ed0094c003c025304450094c10c4025304e30094c0fc4025300bf0094c16e40253051d0094c147c025301970094c146c025301210094c0004025304430094c0cb40253064b0094c0cc4025305370094c16140253029d0094c179402530575014840486085e012180fb804860b8a012182c4804860a9a05b2805fc191c017f))
def a4 : List (Nat × Nat) := [(20,0xfe07702d801e005), (23,0xd006082f816e0a905002000dc06101f00bc01e005), (58,0xe1050824406e005), (71,0xb703f80fc05e005), (74,0x3f81dc0a903080bc01e005), (77,0x77034019008e04582000c205e02d0138040005), (95,0x30417c0b7050024411a08b04482000dc06101d80bc052005), (119,0x7f03b817c0b0054823810005e01f00dc05c005), (121,0x3f815e0ab054029c10005e01f00ec06e005), (144,0xbe05d028012c08e046822803c005), (148,0xfe077030414006101d80bc01e005), (150,0xfe077030414008b03080bc01e005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff828f803fe033600ff807f804de032e0137821f804de08860137829b804de01ce01378196804de0be601378217804de003601378329804de0c9601d8804dc00a4013704e9004dc107401370129004dc10940137042b004dc16ac0137043b004dc107c01370421004dc09e40137043d004dc113c013705a9004dc109c0137018f004dc023c01370005004dc003c01370645004dc10b4013703d7004dc1114013704e3004dc026c026f01d7009bc0774026f0653009bc14a4026f01ab009bc006c026f0537009bc10bc026f01e302e24026e0052009b82748026e083a009b80948026e084a009b82158026e0b56009b821d8026e083e009b82108026e04f2009b821e8026e012a009b82198026e089e009b82d48026e084e009b80c78026e011e009b80028026e001e009b83228026e085a009b81eb8026e088a009b807f8026e0886009b804d804de0ca60137800d804de085e013782f9804de03f20137829880cba01370005004dc113c01370029004dc023c01370095004dc10cc01370129004dc13a40137041d004dc10940137042b004dc107c01370421004dc09e4013705ab004dc10ec013700ff004dc110c0137043d004dc16a401370427004dc063c0137014b004dc19140137042d004dc0f5c013701d9004dc1a0c01370665004dc191c013701af004dc19fc0137042f004dc101c01370441004dc006c01370661004d403fe087a00ff8274803fe083a00ff82d4803fe084e00ff802b803fe089e00ff80c7803fe029600ff81f5803fe0c8a00ff8216803fe085200ff807f804de000201378217804de025601378137804de0ca60137821a804de005a0137803c804de0c020137805b804de02fa01378058804de02e2013781f7804de0826069a8095c113c025700ff0095c13a40257041d0095c16a4025704270095c063c025706450095c10b4025703d70095c0764025706990340404a609d20129820e804a60b5201298213804a6012a01298219804a600ae01298227804a6031e01298014804a6011e012980a5804a607da01298002804a6001e01298322804a6085a012981eb804a60892012982f5804a60b7a01298269804a60b5e01298262804a609e201298222804a6095a01298331804a609320129824d804a6093a012982ce804a6093e01298251804a6095201298257804a6096a01298260804a6085201298272804a609c60129813a804a60252012b81f0804ae0b46012b80ff804ae053a012b8217804ae0202012b8000804ae0886012b809b804ae0cde012b8196804ae0662012b82c2804ae0bca012b825d804ae03ce012b80ce804ae0aea012b813c804ae04ee012b82ad804ae0522012b820f804ae0876012b81f1804ae0a3a012b8215804ae02d6012b80ed804ae0846012b80b9804ae05f2012b80bd804ae0256015380a98009a026f0645009bc10b4026f0129009bc07fc026f042f009bc0004026f0443009bc00a4026f04e3009bc1114026f05a3009bc0a74026f03ed009bc0014026f000f009bc0f5c026f0431009bc16e4026f013700c4c10ec031302c100c4c09dc0313018900efc179403bf019d00efc0cb403bf057b00efc15e40529019d81f6806760aee019d82ba80a520313031b00c4c07d40313032f00c4c161c057501378218804de09c6013782dc804de0c8a01378216804de0252013780ff804de085e01378000804de088601378227804de0202013781f0804de09d20137820e804de0b5201378214804de04ea01378213804de012a01378219804de00ae013780c7804de081201378014804de011e013780a5804de000a013781eb804de0892013782f5804de0b7a01378269804de0b5e01378262804de097e01378278804de088a01378256804de0cc60137824c804de09360137824e804de0b3a0137824f804de094601378254804de095e0137825c804de09ce0137809b8062603b6018980d6806260a5a018980d780626086a0189819880626065e0189822080626005a0189809f806260ae60189807280626007601898259806260236018980be80626021a0189827d805c2026f0431009bc138c026f05b9009bc1914026f042d009bc04a4026f01ff009bc10bc026f0001009bc110c026f044f009bc0404026f0209009bc0f84026f04e9009bc1074026f05a9009bc10a4026f0275009bc0254026f0029009bc023c026f0427009bc052c026f03eb009bc0014026f03d7009bc1114026f04e5009bc0744026f01a3009bc04dc031300e500c4c11040313031900c4c0cc40313032f00c4c15cc0313030b00c4c17940313057f0195404de07e201378221804de0892013782f5804de0b7a01378269804de0b5e01378262804de09e201378222804de095a01378331804de09320137824d804de093a013782ce804de093e01378251804de095201378257804de096a01378260804de025e0137809b806260bca0189825d80626060e018980668062606320330809bc110c026f04e9009bc1074026f05a9009bc10a4026f04df009bc0c6c026f0331009bc0cbc026f0309009bc0c34026f0589009bc0e3c026f012d00d4404be089e012f8274804be083a012f82d4804be084e012f80c7804be0852012f81e7804be07a6012f8226804be0896012f80b3804be0ce6012f80c3805ca025b03e70096c13a4025b041d0096c16a4025b04290096c10c4025b05990096c0944025b035f02f3404a60c8a01298216804a609d20129820e804a60b5201298214804a604ea01298227804a6084e012980c7804a6029601298014804a607da01298002804a6001e012981eb804a6088a01298218804a609c6012980eb804a603b201298323804a60252012d821d804b6025a012f82dc804be0a3a012f80cb804be0a36012f8097804de000201378221804de0c960137829b804de053a0137813b80a62025f06450097c10b4025f04e90097c1074025f05a90097c10a4025f02750097c0fb4025f03d70097c1114025f042f0097c07dc025f05c50097c1624025f00670097c1794025f029d0097c15d40521) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xff8260803fe063600ff818c803fe019a04ba804dc00a4013704e9004dc107401370129004dc10940137042b004dc16ac0137043b004dc10f40137044f004dc16a401370427004dc063c0137008f004dc00140137000f004dc19140137042d004dc0f5c01370431004dc138c0137009b007fc16e401ff00ff009bc075c026f01dd009bc194c026f001b009bc10bc026f01e50090403fe086200ff8271803fe013600ff82dc803fe005200ff8274803fe083a00ff8094803fe084a00ff8215803fe0b5600ff821d803fe083e00ff8210803fe04f200ff821e803fe012a00ff8219803fe089e00ff82d4803fe084e00ff80c7803fe011e00ff80a5803fe000a00ff8322803fe085a00ff81eb803fe088a) (ReplayFast.packedGroup 2 0x26f044f009bc13a4026f041d009bc16a4026f0429009bc05cc026f0171009bc059c026f015d009bc1134026f03cb0225403fe089200ff82f5803fe0b7a00ff8269803fe0b5e00ff8262803fe09e200ff8222803fe095a00ff8331803fe093200ff824d803fe093a00ff82ce803fe093e00ff8251803fe095200ff8257803fe096a))))
def a5 : List (Nat × Nat) := [(77,0x3f81dc0a003080bc01e005), (127,0x3f819e0cb04581b80c205e02800f8040005), (148,0x3f81dc0c103080bc01e005), (149,0x7f03401680b0050027c11206e030813c07c03b01800a401e005), (150,0x1da0e605d02b8156005), (151,0x4041fc0c103701840bc05001f00ec040005), (155,0x2fc10107f02000dc05e02b80f8076005), (206,0x1be0d705f02e016e0b2)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68300a9c109402a7043d00a9c110c02a7042b00a9c053402a7041f00a9c108402a7012d00a9c16ac02a7027900a9c10ec02a7065b00a9c019c02a7043300a9c171402a7009b00a9c07940b71012d821c804b601a6012d8305804b60bae043a804bc003c012f0645004bc10b4012f03d7004bc13a4012f041d004bc16a4012f0429004bc109c012f0445004bc10c4012f04e3004bc0e24012f038d004bc0cd4012f0443004bc025c025b00010096c10dc025b02630096c0984025b01010096c108c025b043d0096c10ac025b041f0096c1084025b01290096c168c025b05d70096c09e4025b03e10096c175408750129817e804a605fe012982b0804a6055e012981408178a020304e90080c1074020305a90080c109c020301930080c006c0cd9009782748025e083a009782d48025e0852009782138025e0712009780028025e001e009783228025e085a009781eb8025e088a009782178025e00e6009781f08025e0bea009780c9819b200e704190039c01cc012f05e5004bc0d14012f01f9004bc1634077d0073820c801ce068e007380fb801ce0afa03bc8014c1714005301f90014c07a40b8500058007800160c8a000582168001607ae0005827880016088a00058256800160cc60005824c8001609360005824e800160b3a0005824f8001609460005825480016095e0005825a80016097a0005826180016098e00058224800160bd6000582de8001609a60005827480016083a000582d480016085200058213800160862000582728001609c60005822780016000a00298014801ce00e60097821b8025e0126009781358025e07c2009781318025e04c2009781138025e043a009781148025e0b72009782198025e047e009781228025e0a56009781248025e086a0097821d8025e03b6009782d28025e0bce0097802d8025e034e009780d18025e06a60097803e8025e012a0097821e8025e0322009780428193a00fb0245003ec10ec00fb023f003ec0f9c00fb03e1003ec13a400fb041d003ec16a400fb0429003ec09ac00fb044f003ec109c00fb018f003ec01f4012f043d004bc02140c9d007d8227801f609d2007d820e801f60b52007d8213801f6031e007d821a801f607c2007d8214801f609ce007d80ff801f6085e007d8080801f6012e007d803e804a6071e012981e7804a6025e01298226804a602a2012980b3804a60076012980be805ca00fb044f003ec025c00fb0101003ec13a400fb041d003ec16a400fb0429003ec0d7400fb035b003ec110400fb044d003ec01f40d1d00738014801ce000a00738227801ce0c8a00738216801ce09d20073820e801ce0b5200738214801ce084e00738272801ce011e00738039804a6088e0129804a804a6084a0129821e804a60856012980c8804a600b20129820f804a60842012982d5804a604f20129821d804a602720129832d804a6086601298078804a607a2012981e6804a6089601298226804a600e201298099804a600f601298012804a6016a00b08078c191401e3042d0078c111c01e301390078c003c01e303d70078c111401e300ab0078c000401e3042f0078c186c01e301070078c190c03f1009b82748026e083a009b82d48026e084e009b802c8026e035a009b80d78026e0cfe009b821a8026e0882009b821f8026e005a009b809f8026e01c6009b809a8026e0c02009b80ac80552012b0447004ac1914012b042d004ac083401e100738227801ce005200738047801ce09d20073820e801ce0b5200738213801ce0296007381f5801ce07da00738002801ce001e00738322801ce085a007381eb801ce0892007382f5801ce0b7a00738269801ce0b5e00738262801ce09e200738222801ce095a00738331801ce09320073824d801ce093a007382ce801ce093e00738251801ce095200738257801ce096a00738260801ce031e0073804a801ce08660073802b801ce025200738212801ce087a00738215801ce083e00738210801ce0b560073813c801ce08760073804d801ce07c200738334801ce085e00738080801ce000200738221801ce025a00738337801ce066200738196801ce0b0a007382f2801ce0976007380f3801ce0aea007380b5801ce02e6007380bf801ce030200738056801ce015e007381f7801ce00e6015381488054e07c6004a8096c113c025b00290096c023c025b04e90096c1074025b05a90096c109c025b018f0096c0254025b04330096c04a4025b04250096c10ac025b05ab0096c10ec025b009b0096c0f84025b00b70096c1914025b042d0096c194c025b00050096c0f5c025b04310096c138c025b05b90096c04b402a701ad00ed402de087a00b78274802de083a00b782d4802de084e00b7802b802de086a00b7831a802de005a00b7805b81802025b00050096c1914025b042d0096c00a4025b04e90096c1074025b01290096c1094025b042b0096c107c025b04210096c09e4025b009b0096c19a4025b042f0096c0004025b04430096c0f5c025b044f0096c16a4025b04270096c052c025b008f0096c0f84025b01010096c10c4025b04e30096c16e4025b00ff0096c0cbc025b05ab0096c10ec025b018f0096c194c025b00950096c10cc025b00570096c1024025b03eb0096c1394025b01a70096c0744025b020f0096c068c025b05510096c154c025b054b0096403fe09d200ff820e803fe0b5200ff8213803fe063200ff807f8054e01ca04408096c110c025b043b0096c10f4025b04490096c17ac025b05bd0096c134c025b05af0096c1314025b04bf0096c13c4025b04450096c12b4025b06630096c1264025b049b0096c1274025b059d0096c127c025b04a30096c12a4025b04af0096c12e4025b04e90096c1074025b05a90096c10a4025b04310096c137c025b03310096c06a4025b05730096c0c24025b030d0096c0f9c025b012d00a9c179402a704b300a9c0e3c02a7058700a9c04dc02a7017d00a9c060402a7060100a9c02bc02a7063500a9c090c02a7025500a9c01ec02a705e700a9c16440cf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3c500d5c1134035706770225406a6083201a981de806a6077e01a982bc806a60b1605e480c4c13a40313041d00c4c07fc0313066900c4c10940313042b00c4c107c0313042100c4c175c0313027900c4c10ec0313060b021c4054e000a0153820c8054e001e015381eb8054e09d20153820e8054e0b52015382148054e084e015382228054e02a601898000806260886018982ee806260cca0189819680626065e018981c580626077a018981df806260af2018982c58179202a7000500a9c003c02a7064500a9c10b402a703d700a9c13a402a7041d00a9c16a402a7042900a9c109c02a7044500a9c10c402a704e300a9c10bc02a7007300a9c106c02a7038b00a9c0f2402a701d700a9c076402a7) (ReplayFast.packedGroup 2 0x357009700d5c00140357000f00d5c19140357042d00d5c0f5c035704e900d5c1074035705a900d5c10a40357044500d5c054c035703e100d5c06240357042f00d5c19d40357000100d5c110c035705dd00d5c0cb40357032f00d5c06a40357041b00d5c0f0c0357))))
def a6 : List (Nat × Nat) := [(2,0x7f03b801e005), (20,0xbe05b028013e09a04c023810c01e), (57,0x10007f83b81a80be050027c11c01e), (62,0x1fc0ee07403941a00af055828412208b0370184060005), (74,0x1dc0d0060818001e005), (75,0xee068818401e005), (77,0x5a024411a08b04482000dc04101d80bc052005), (91,0xc0056020007c03b01780a4040005), (120,0x8003b81a00b403000bc01e005), (127,0x1fc0cf065822c0dc06102f00f8040005), (128,0x1a2091030810403e005), (148,0x2000c105f02cc1600ab0538288140040), (150,0x1b306802f816c0b0050007801e005), (169,0x1dc0d005000bc01e005), (196,0x50827c122005), (212,0x8003fc1dc0de06a032c18e0be), (213,0xee03080bc01e005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9382898024e09ea009380938142a00d700010035c110c00d7044f0035c003c00d700990035c0f5c00d704e90035c107400d705a90035c10a400d704270035c001400d7037d0035c0dfc00d706450035c10b400d701d90035c075c00d704110035c10c400d704e30035c01ac012705b90049c1744012704330049c007c0249006b800d801ae09d2006b820e801ae0b52006b8213801ae00b2006b8227801ae001e006b804c801ae031e006b8322801ae085a006b8214801ae000a006b81bf801ae06fa006b81eb801ae03ae006b80ec801ae0c8e006b8208801ae09e2006b8222801ae095a006b8331801ae0932006b824d801ae093a006b82ce801ae093e006b8251801ae0952006b8257801ae0892006b82f5801ae0b7a006b8269801ae0b5e006b8262801ae09ce006b80d6801ae035e006b821a801ae0882006b8066801ae027e006b82e4801ae02c6006b8089801ae02e2006b821f801ae02fa006b80cf801ae0076006b80228049200d304310034c001400d304e90034c107400d305a90034c10a400d300010034c110c00d3036d0034c0d9c00d305e70034c143400d3044f0034c003c00d300990034c109c00d3018f0034c0f5c00d3037d0034c0dfc00d306450034c10b400d301d90034c075c00d304110034c182c00d3062b0034c10ac00d3017d0034c108c00d300590034c006c00d300c70034c110400d301b50034c10d400d3002d03004018e089e006380078018e08720063804c8018e0c8a006382168018e09d20063820e8018e0b52006382138018e0852006380028018e06fe006381be8018e07ae006380eb8018e03b2006383238018e07d6006381bd8018e0892006382228018e09de006382708018e09be0063826e8018e085e0063802d8018e08760063816a8018e03e2006380968018e014e006380698018e0866006382158018e0886006380018018e05820063802b8018e003e006382118018e0be600638031801a6060600698301801a600da006980fb801a60ab200698035801a607b600698279801a200b704e9002dc107400b705a9002dc109c00b70429002dc001400b7037f002dc0df400b70411002dc182c00b70235002dc108c0855000f82788003e088a000f82568003e0cc6000f824c8003e0936000f824e8003e0b3a000f824f8003e0946000f82548003e095e000f82248003e0bd6000f82de8003e09a6000f82d78003e098a000f807c8003e01fa05c88002c1914000b042d0002c0f5c000b04e90002c1074000b05a90002c10a4000b04450002c003c000b0005002dc106400b7005b0049c111c0127033b0049c1764012703c70049c0254012703bd0049c10940127042b0049c1084012700970049c10dc012700930064c09ac019302610064c01d40193028d021c4025e09d20097820e8025e00b6009783228025e085a009782d48025e0852009782238025e06760097804a8025e084a009782158025e08420097820f8025e000a009781e38025e02a6009780788025e00ea0097813c810e200b7000f002dc191400b7042d002dc0f5c00b704e9002dc107400b705a9002dc10a400b70427002dc10c400b704e3002dc025c00b701ab002dc10dc00b70093002dc09ac00b70261002dc0f8400b70189002dc098c00b7042f002dc016c019304250064c10f40193042b0064c064c019300890064c10e4019302270064c16ac019305b90064c10ec0193008303274022609d20089820e80226084a0089821580226087a008981f18022608620089827180226011200c98305803260ca200c9821d80326043e00c98122816e200b704e9002dc107400b705a9002dc109c00b703d7002dc003c00b70005002dc025c00b701ab002dc10a400b70645002dc10b400b70437002dc09ac00b701df002dc037c00b70263002dc0f9c00b70261002dc024c00b70431002dc13ac00b704e7002dc139400b704e3002dc0f2400b70209002dc077400b70439002dc089c00b7021d002dc08a400b705b9002dc10cc00b7023f002dc14ac00b70249002dc10d400b701db002dc179c00b7005b0064c068c019303530064c0e3c0193040f0064c0d740193035b0064c00ec019304410064c1134019300d10064c03d4019101df82228077e088601df82ee8077e065a01df830280cba03bb009700eec06ac03bb009300eec191403bb042d00eec081403bb04e300eec111403bb05a300eec13a403bb041d00eec16a403bb042900eec001403bb03c900eec062403bb042f00eec19d403bb043700eec09ac03bb03d700eec003c03bb026100eec0f8c03bb026300eec0f8403bb040900eec109c03bb043100eec139c03bb00df00eec077403bf043b00efc175c03bf02c100efc08f403bf024500efc091c03bf042b00efc10d403bf05b900efc108c03bf005d00efc087c03bf051d00efc08ac03bf019300efc180c03bf01db00efc179c03bf004300efc046403bf01b700efc186403bf010f00efc0d7403bf007f00efc101403bf044d00efc0ea4076101dd827480776083a01dd82d480776084e01dd806f807760c8a01dd821680776012e01dd80d580776012601dd80c480776085e01dd833a80776086e01dd80078077607ae01dd82148077604d601dd81318077607ce01dd81308077607c601dd81f080776086201dd8271807760c1601dd821580776084601dd80c98077603ba01df82dc8077e043e01df828e8077e045601df82198077e03b601df802f8077e0c0601df80218077e0c0201df80da8077e0cce066a80eec13a403bb041d00eec16a403bb042700eec182c03bb042b00eec108c03bb019300eec037c03bb064500eec10b403bb009700eec06ac03bb009300eec062403bb042f00eec19d403bb043700eec003c03bb03d700eec10a403bb026b00eec098c03bb03e700eec098403bb03e300eec0f8403bb043100eec139c03bb023f00eec14ac03bb024900eec10d403bb01db00eec01e403bb005d00eec00f403bb004300eec180c03bb022100eec08dc03bb019f00eec179c03bb038f00eec0d740cd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4310031c138c00c705b90031c14a400510051832280146085a0051827480146083a005182d480146084e0051821480146000a005181bf8014606fa005181eb8014603ae005180ec801460c8e0051821c8014607d600518208801460892005182188014609d6005182728014609c20051826e80146089e005180c7801460132005180078014600c600518000801460886005181b38014606da005182f3801460a1a005180348014608760051803580146084600518215801460bae0051832d801460cfe0051821980146087e0051802b80146003e0051809a80146004e005180288024e0182009380ab8024e02f6009380258024e01760093805e8024e02aa009380b88024e01d6009381fb8024e0a22) (ReplayFast.packedGroup 2 0x5181eb8014609d20051820e801460b520051821480146084e005180028014606fa005181bf801460c8a005182168014603b2005180eb80146088a00518028801a606e200698221801a6000200698217801a605c200698069801a60a6600698031801a60a2e0069828d801a60242006982e2801a603ee006980f9801a6068e05e48031c10bc00c7))))
def a7 : List (Nat × Nat) := [(2,0x3b801e005), (7,0x3f81840be005), (40,0x30416c0a003080bc01e005), (45,0x3f815c0a004f81780a003e01d80dc01e005), (49,0xbe05b028013008e046821803c005), (68,0xc005782ac14e08001b808003e005), (239,0xff077034017c0b0047013805c005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4330033c015400cf067f0033c015c00cf037b0033c104400cf04310033c139400cf04e30033c16e400cf01a30033c026c00cf01af0033c0a8400cf043b0033c0c0c00cf03f300674015609d20055820e801560b5200558213801560c8a00558216801560cfe0055821f80156026a0055802b80156089e0055821480156000a005581bb8015606f60055820880156088a005582188015609c6005581688015605d60055821d801560136005582dc80156032e0055829b801560366005582ab80156036200558220801560c520055821a80156027e005580b980156031601548017c13a4005f041d0017c16a4005f04270017c0014005f04290017c00e4005f00010017c110c005f03710017c113c005f018f0017c0d9c005f00070017c0f5c005f037d0017c0dfc005f06450017c10b4005f01d90017c000c005f03eb0017c1044005f04310017c139c005f04e30017c0f94005f065b0017c0a7c005f05d10017c00bc00ab05cf002ac16e400ab02d1002ac0f8c00ab01ad002ac06bc00ab043b002ac10d400ab0441002ac00b400ab00550033c04fc00cf003b0033c014c0095003981eb800e609d20039820e800e60b5200398214800e6084e00398002800e606fa003981bf800e60c8a00398216800e603b2003980eb800e60006003981bd800e6082200398218800e609c600398217800e605b20039801c8019e06ca006781b58019e0bce00678033801a6086600698019801a6053a00698181801a605fa00698160801a603260069821d801a6017e006982dc801a60a3601208033c143400cf02d90033c191400cf04e90033c107400cf05a90033c109c00cf04290033c001400cf037f0033c0df400cf03d70033c10b400cf01d70033c0de400cf03770033c0dec00cf04450033c10c400cf04eb0033c138c00cf065b0033c0a7c00cf01990033c067c00cf02170033c0c0c00cf05b90033c159400cf05b10033c15ac069d00398001800e605b200398274800e6083a003982d4800e6084e00398214800e6000a003981bf800e606f6003981be800e6082200398273800e6089e003980c7800e6001e00398047800e6005e00398019800e6053a00398181800e607e600398164800e6058e00398160800e6089a0039821a800e60876003980b3800e6027a00398016800e602e6003980be800e2006703d70019c13a40067041d0019c16a4006704290019c109c006700050019c0df40067037f0019c19140067042d0019c0764006701d70019c1394006704e30019c019c0067067f0019c1714006701e30019c07940345000382048000e09d20003820e8000e0b52000382138000e0852000380028000e06fe000381bc8000e06f6000381be8000e0822000383228000e085a000381eb8000e08620003821c8000e0006003381f0800ce031200338217800ce0cea00338000800ce000e00338221800ce06ce003381b8800ce06da003382f3800ce089e003380c7800ce00660069821e801a60cb20069802c801a600d2006b80ed801ae0a9e006b8107801ae0a8a006b82a1801ae0c4e006b82e3801ae02e2006b82c8801ae0302006b82f0801ae015a006b80378112a00d304e90034c107400d305a90034c109c00d300050034c10a400d303710034c113c00d3018f0034c191400d3042d0034c062400d3042f0034c19d400d303e10034c102400d303770034c0df400d304110034c13c400d304450034c12b400d306630034c126400d3049b0034c127400d3059d0034c127c00d304a30034c12a400d304af0034c112400d305eb0034c16f400d304d30034c16bc00d304c50034c10c400d304e30034c069c00d301d10034c066400d3019f0034c083c00d305b90034c10fc00d305530034c03fc00d300e70034c044c00d305c90034c033400d303fd0193400ce000a00338274800ce083a003382d4800ce085200338322800ce085a003380c4800ce085e00338000800ce0886003381b8800ce089e00338218800ce06da003381b3800ce0bce00338003800ce0872003381f5800ce084e003381bf800ce06f200338208800ce09e200338222800ce095a00338331800ce09320033824d800ce093a003382ce800ce093e00338251800ce095200338257800ce096a0033825e800ce098600338263800ce0892003382f5800ce0b7a00338269800ce09c6003382d1800ce006a00338215800ce08460033817a800ce00b200338019801a600a200698219801a6003e00698036801a60c0600698344801a602f6006980b9801a602e20069828a801a602c200698266801a60992006982678132a00a3021702e3400d60c16003582eb810ea006704e30019c19140067042d0019c1114006705a30019c0014006704e90019c1074006705a90019c10a4006701890019c10bc006700010019c110c006703710019c113c0067036d0019c0d9c006700070019c10e4006703eb0019c109c0067037f0019c1044006704f10019c12b4006706630019c12640067049b0019c12740067059d0019c127c006704a30019c12a4006704af0019c12d4006704bd0019c130c006704c70019c1124006705eb0019c16f4006704d30019c10c4006702f50019c0164006700310019c10cc0067001f0019c01b4006706030019c1a240067017b0019c05cc006701710019c1454006701610019c1334006704c90019c133c0995003181f2800c60332003182e7800c607c6022c8001c10e4000703eb0001c13a40007041d0001c16a4000704270001c10a4000700050001c0dfc0007037d0001c1044000706450001c10b4000703d70001c1384000704df0001c1374000701d70001c0764000706470001c0144000704250001c10f40007042b0001c064c000700590001c021c0007060b0001c10ec000705d70001c196c0007067f0001c10cc000706590001c10fc0007001f0001c01b40007001b0001c04d4000706030001c1a240007012d0001c02d4000701570001c0f9c0007069d0001c02c4000701550001c1a4c000700350001c144c000700030018c00cc0061) (ReplayFast.packedGroup 4 0x8b04e90022c1074008b00550022c108c008b042b0022c1084008b05a90022c109c008b002f0022c10cc008b06450022c10b4008b03d70022c10a4008b00050022c0df4008b037f0022c0764008b01d70022c19fc008b043f0022c04d4008b00570022c191c008b00030022c0de4008b037b0022c1114008b04310022c13ac008b04e70022c1394008b04e30022c0a6c008b02890022c0bec008b06570022c0fcc008b05550022c02ec008b05370022c0304008b00c30022c065c008b00270022c16e4008b00450033c06b400cf003d021a4015609d20055820e801560b520055821380156005e00558219801560c8a005582168015607ae0055821480156000a005581be8015606fe005580ec8015603ae0055833f80156087e0055809a8015600ae0055801c801560002005582218015606e20055822780156031e00558003801560cea00558323801560006005581bd801560822005582228015609ca005582718015600aa00678033801a6032e0069829b801a60aaa006980d9801a6036200698181801a608820069821a801a607de0069809f801a6004a006980ab8055200cf00030033c191400cf04e90033c107400cf05a90033c109c00cf04290033c001400cf037f0033c0df400cf03d70033c10b400cf01d70033c076400cf06470033c00e400cf06750033c001c00cf00010033c110c00cf03710033c113c00cf018f0033c00bc00cf))
def a8 : List (Nat × Nat) := [(1,0xb603080bc01e005), (23,0x3041520a003080bc01e005), (24,0xef075039819e0b805b02d41600ae0548288122089), (25,0x5f02dc1680a8050027c01e005), (26,0xd982d406e005), (28,0x304140061017807801e005), (34,0x6082fc1680a003080bc01e005), (40,0x3a01ca0b805a82c0152088), (42,0x6082d014006102080bc01e005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x427004bc10a4012f037f004bc0de4012f0411004bc0f94012f05c7004bc08e4012f0215004bc0f8c012f0045021a40256087a009582278025607c20095827480256083a009582d480256084e0095821480256000a009581bb8025606f600958208802560c8a0095821680256088a0095827180256034e009580e8802560a6e009582a8802560aa6009583148025602e6009580c080256015e0095803c8025600f60095801c80256089a009582c880eba00af002f002bc000c00af0645002bc10b400af04e9002bc107400af0445002bc138c00af05a3002bc015c012b0423004ac10ac012b041f004ac09e40841005780178015e0c8a005782168015e040a005782718015e088a005782d18015e09d20057820e8015e0b52005782138015e000a005782148015e0312005782178015e0002005782218015e06e2005782278015e031e005781b68015e06ce005780038015e0cea005780018015e07d6005781bf8015e06fa005782088015e07ae005782188015e05e2005781798015e00ae0095821980256012a009780ed8025e012e00b181f4802c6004200b1821d802c604ee00b1804c802c6014e00b181f38093a014f02bf0053c0af4014f058d02db402660a560099829480afa012f04e9004bc1074012f05a9004bc10a4012f0427004bc0014012f037d004bc0f5c012f0645004bc10b4012f037f004bc000c012f002f004bc0624012f042f004bc19d4012f0001004bc110c012f0371004bc113c012f018f004bc015c012f0095004bc076c012f0433004bc0164012f02f3004bc138c012f0445004bc168c012f029d004bc10c4012f036d004bc0d9c012f05e7004bc0f84012f03eb004bc1044012f04ef004bc10d4012f0067004bc06b4012f01b5004bc0864012f0055004bc1104012f0277004bc0394012f027d004bc0e5c012f0395004bc1134012f044b004bc04ec012f0133004bc19cc012f015b00aa402560866009581798025605e200958271802560c8a0095821680256088a009582d180256053a00958104802560862009580028025609d20095820e802560b520095821480256031200958217802560002009582218025606da009581b3802560bce009581b880256000e009581f5802560822009580e88025600d2009580108025608760095813b8025601260095828e801ba012703ed0049c0a64012702970049c15f40b69006f81f1808c2007b04e9001ec1074007b05a9001ec109c007b0429001ec0ddc007b037d001ec1104007b030501944008607d20021827480086083a002182d480086084e0021802c80086089e0021827880086088a00218256800860cc60021824c8008609360021824e800860b3a0021824f8008609460021825480086095e0021825a80086097a0021826180086098e00218224800860bd6002182de8008609a6002182738008600f20021801680086008a0021801e800860042006f80be801be0992006f80b9801be0996006f80b4801be099e04cc8034c10d400d30219001c4015e09d20057820e8015e0b52005782138015e00b2005780178015e05e6005780018015e09c6005783228015e085a005782228015e0b460057814e8015e000a005782148015e0312005782178015e0002005782218015e06e2005782278015e031e005782188015e06da005781b38015e0bce005780038015e0cea005781f08015e06fe005781bc8015e0822005782778015e07ca0057810b8015e00a2005782e78015e03a2005780cf8015e07c60057821f8015e01ce0057801c8015e008a0057821d8015e04ee0057813e8015e072e005781ca8015e089a005782258015e027a005783398015e0262005780ad80552008b03e90022c13a4008b041d0022c16a4008b04270022c0164008b03eb0022c139c008b00790022c00b4008b003d0022c014c009500398274800e6083a003982d4800e6084e00398214800e606fe003981bb800e604aa04348017c000c005f04e90017c1074005f05a90017c109c005f04290017c0014005f037f0017c0df4005f04110017c1914005f042d0017c0f5c005f04450017c10c4005f04e70017c138c005f01d70017c0764005f06470017c00bc00730425001cc10f40073042b001cc064c00730059001cc107c00730421001cc16ac00730279001cc10ec0073065b001cc19fc00730433001cc10fc0073009b001cc04d4007305b9001cc065c00730537001cc06cc007301b1001cc110400730435001cc04fc00730079001cc00dc0073015900aa400be0006002f8274800be083a002f82d4800be084e002f8214800be000a002f81bf800be06f6002f8208800be0072002f833a800be0002002f8003800be0886002f81b8800be089e002f80c7800be005e004582198011600ae00458022801a6053a00698035801a606060069803480bea00d7044f0035c13a400d7041d0035c16a400d704270035c139c00d703f30035c0b2400d702c70035c0b0400d7044d0035c10d400d7043b0035c059c00d7013d0035c05cc00d7017d001b401a600720069800d801a6000600698022801a6053a00698274801a6083a006982d4801a6084e00698017801a608660069802b801a6000a00698214801a6000200698221801a606e200698227801a6031e00698218801a606da006981b3801a60bce00698003801a60cea00698322801a6085a006981bf801a606fa006981eb801a603ae006980ec801a60c8e006981f5801a60812006981bb801a606f600698208801a609ce00698168801a605d60069821d801a60c920069802a801a600ce006981f4801a600f200698016801a6007a0069808d801a602fa06248033c13a400cf041d0033c16a400cf04270033c10a400cf037f0033c0ddc00cf04350033c086404b1005581f38092a008b03d70022c13a4008b041d0022c16a4008b04290022c109c008b00050022c0df4008b037f0022c1914008b042d0022c0764008b01d70022c0dec008b04450022c138c008b00550022c011400cf02fd0033c0bfc00cf05470033c15540a6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2182d480086085200218000800860886002181b88008608220021822780086084e002181be8008607ae002181bf800860862002181b68008606ce002182f380086031e0021802b80086087a0021802c80086084a0021821580086083e002180018008608420021813c800860b560021821d80086012a002180ed8008607c200218204800860a9e00218107800860a860021804b8008608660021805b80086036a002182208008601ca002183308008609760021827180086035a002182dc800860cde002181f58008600aa00218010802c606ee00b181bd802c604b200b18326802c60b2200b18199802c60b1600b182c0802c6076e00b1833e802c600f6068e804bc13a4012f041d004bc16a4012f) (ReplayFast.packedGroup 2 0x218224800860bd6002182de8008609a6002182d780086098a0021827880086088a00218256800860cc60021824c8008609360021824e800860b3a0021824f8008609460021825480086095e0021825a8008609820021832280086085a002180178008603120021821780086000e0021833a80086000a0021827480086083a))))
def a9 : List (Nat × Nat) := [(16,0xbc03080bc01e005), (23,0xa003080bc01e005), (28,0x1de0bc0520230058005), (30,0x3bc1ca0ca0648230098005), (34,0x37010407c03b01780b404c005), (42,0x1d40ba05702ac14408a), (43,0xc103080bc01e005), (51,0x3bc1ca0bc05a82a8058005), (52,0x3bc1ca0bc05a8230058005), (53,0x1fc0c105e82d410006e02f00f8060005), (55,0x1cc0ae054029c144086), (73,0x5f02e016e0b20530278130089), (74,0xfe07283001680a104482000bc03e01d80c001e005), (75,0x1de0e505c02a411004101f00ec05e005), (76,0x2f81780bb059023411603a), (83,0xbe05e02ec1640aa04f027011a03a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x790013c076c004f00070013c0624004f042f0013c000c004f04370013c0dcc004f044f0013c0244004f02f30013c138c004f04450013c168c004f03e10013c0dd4004f04430013c037c004f000f0013c063c004f04310013c0dbc004f03690013c179c004f04090013c0ddc004f037b0013c1044004f00b10013c009c016b0173005ac10d4016b0187005ac06d4016b010f005ac1104016b0405005ac03d4016b044d005ac0e5c075d00798274801e6083a007982d4801e6084e00798214801e6000a007981bc801e606fe00798001801e6086e00798218801e606de007981b4801e60bce00798271801e60c8a00798216801e6088a00798003801e60b460079817a801e607c200798179801e600960079802b801e6031200798217801e606e600798227801e6012200798102801e6041200798303801e606ea00798221801e601be00798007801e6082200798224801e60bd6007982de801e609a6007982d7801e6098a00798278801e6095a00798331801e609320079824d801e6093a007982ce801e6093e00798251801e6095200798257801e6096a00798260801e609ca007980e8801e600d200798013801e608760079813b801e601260079812e801e60a3a0079815f801e60b72007980d1801e60bfa007980fa801e6007a0079825d801e607fa00cc8013c13a4004f041d0013c16a4004f04270013c0174004f03e90013c10a4004f00050013c0de4004f037f0013c000c004f04370013c10c4004f036f0013c0da4004f05e70013c138c004f06450013c10b4004f04450013c001c004f05a30013c0bd4004f03e10013c0bcc004f004b0013c015c004f01890013c10bc004f03730013c113c004f00910013c181c004f000f0013c063c004f04110013c0f5c004f00790013c02c4004f01730013c05f4004f0027005ac1804016b03e3005ac0f9c04cd00b18218802c609d200b1820e802c60b5200b18214802c606de00b181b4802c60bce00b181b9802c6089e00b180b3802c600ee00b181cb81132004f03e90013c10cc004f04e90013c1074004f05a90013c10a4004f04270013c139c004f04e50013c05ec004f017d0013c009c0163014f001b401de09d20077820e801de0b5200778213801de0852007781bb801de06f60077820a801de02ce007781da8113200af03e5002bc087400af0217011d4012e09d2004b820e8012e0b52004b82138012e0852004b81ba8012e0886004b806f8012e06e6004b82278012e001e004b80c78012e0862004b81b78012e06d2004b82f38012e0812004b81bb8012e06f6004b821c8012e005e004b80af8012e0bda004b80c38012e0ce6004b80878012e089a004b82028012e072e03ae8003c000c000f04370003c13a4000f041d0003c16a4000f04270003c10a4000f00050003c0dfc000f037d0003c1914000f042d0003c0f5c000f01d70003c0764000f00070025c108c0097042b0025c107c009704210025c00cc009700350025c09e4087100338274800ce083a00338211800ce085600338210800ce0b5200338213800ce0852003381bf800ce06f600338222800ce086200338271800ce0bbe0033817e800ce05fe003382a3800ce0aaa05368003c0f5c000f04e90003c1074000f05a90003c10a4000f04270003c0014000f037d0003c0dfc000f06450003c10b4000f01d90003c075c000f00030003c10dc000f03730003c113c000f000f0003c063c000f037b0003c1044000f04530003c001c006700210019c0b5c0067029d0019c0c0c006702c10019c01ac00670085021d4008608620021827480086083a002182d4800860852002181b78008606d2002182f38008606ea002182218008606e60021822780086084e002181bf8008606f2002181bd80086082200218272800860872002180458008600d600218010800ce086600338036800ce005e00338099800ce02be00338012800ce02f605ec8017c10c4005f04e90017c1074005f05a90017c10a4005f036f0017c0da4005f05e70017c0dcc005f04270017c0de4005f037b0017c112c005f02a90017c0e54005f03a50017c0e7c005f04130017c15bc0bd1002181f280086042e002181538008604760021812f80c0a000f03d70003c13a4000f041d0003c16a4000f04290003c109c000f00050003c0df4000f037f0003c1914000f042d0003c0764000f01d70003c000c000f04370003c0dd4000f04430003c037c000f03730003c113c000f000f0003c063c000f04450003c10c4000f04e30003c196c000f067f0003c001c004302d70010c00cc0043042f0010c006c0043066b0010c06bc004301b30010c16e400430197029b4001e09d20007820e8001e0b52000782138001e0852000780028001e06fa0007832d8001e0866000783228001e085a000781eb8001e06fe000780ec8001e03ae0007833f8001e087e0007809a8001e08a6000780018001e086e000781ba8001e08860007806f8001e06e6000782278001e001e000780c78001e0862000781b78001e06d2000782f38001e0812000781bc8001e06f6000782088001e09d6000782728001e0872000780458001e00da000783518001e004a0007821d8001e01820007808c8001e02f6000781698001e0176000780698001e08060007800d8001e0c2e010e8001c1024000704e90001c1074000705a90001c109c000704290001c00140007037f0001c0df4000704110001c19140007042d0001c0f5c000704310001c138c000704dd0001c0fac000700030003c00bc000f03e10003c0624000f042f0003c19d4000f00010003c001c004304430010c0d9c004303710010c0db4004305e70010c113c0043018f0010c015c004304250010c10f40043042b0010c01640043041f0010c1084004305ab0010c09e40043043b0010c0254004301db0010c153c0043020f0010c150c0043053b0010c025c004304330010c02dc004301ad0010c16e40043066f0010c0654004303e30010c0084009703f30025c02bc009700b90025c06040097004b003bc01dc02e5) (ReplayFast.packedGroup 3 0x2782188009e06de002781b48009e0bce002781ba8009e0886002781bf8009e06f2002781be8009e07ae002782248009e0bd6002782de8009e09a6002782d78009e098a0027825f8009e09e2002782568009e0cc60027824c8009e09360027824e8009e0b3a0027824f8009e0946002782548009e095e0027825c8009e09ce002781798009e05ea002780258009e07da0027803c8009e03b600278013802d6087600b5813b802d6013200b58053802d60b7200b5812e802d6047a00b5814c802d6036e00b58292802d603ce00b58259802d60caa00b581fc802d6060a03128013c13a4004f041d0013c16a4004f04290013c109c004f00050013c0df4004f03d70013c1914004f042d0013c0dfc004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e30003c001c004f05a30013c009c00f30423003cc10ac00f3041f003cc108400f30035003cc09e40871002783228009e085a002780038009e040a002782718009e088a002782d18009e00060027821b8009e0c0e002780c48009e07c2002782748009e083a002782d48009e0852002780028009e06e6002782278009e001e002782138009e031e) (ReplayFast.packedGroup 0 0x3c1914000f042d0003c13a4000f041d0003c1114000f))))
def a10 : List (Nat × Nat) := [(1,0x3080bc01e005), (3,0x60818401e005), (16,0x3bc1820b605a82bc14008002f0104060005), (23,0x3bc1820b605a82bc0f0005), (25,0xef06082d015e0a00468224080005), (37,0x1de0c105e02d816a0af0308104040005), (43,0x7403941700b705a82c015e0a9), (59,0x3d01de0bc03f81ec076005), (88,0x3bc1780b505781ec076005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35814e800d606060035816c800d6085e0035816b800d6086e00358000800d60886003581b6800d606ce003582f3800d605a2003581eb800d606fa00358322800d6085a003580ec800d6086a00358033800d6035a003581f38092a000f00030003c111c000f06450003c10b4000f04e90003c1074000f020d0003c04e4000f04250003c009c0855000382748000e083a000382d48000e084e000382148000e000a000381bf8000e06fa000382088000e0c8a000382168000e07ae000380018001e086e000781b98001e06ea000782278001e0886000780c78001e001e0007806f8001e000e00358212800d6087a00358215800d6004e0035801a800e603ae003980ec800e60cb600398229800e60cfe00398219800e600ba003982d5800e6087600398042800e602560039801c80196085e006581f9801960aaa0065800d80196059e006580da819aa00bb04e9002ec107400bb0007002ec109400bb042b002ec009c00bb05a9002ec10a400bb0427002ec001400bb037d002ec00d400bb065b002ec10f400bb0003002ec10dc00bb0373002ec113c00bb000f002ec063c00bb0375002ec110c00bb037f002ec10e400bb008b002ec019400bb001b002ec10bc00bb06330069400e609d20039820e800e6000e00398212800e6085600398013800e60b5200398214800e6084e00398002800e606fa0039801a800e60cb600398219800e60c8a00398216800e606fe003981eb800e603ae003980ec800e60cfe0039821e800e608a600398001800e6086e003981ba800e608860039806f800e606e600398227800e6001e003980c7800e6081200398208800e6010a00398095800e6085e0039800d800e60cd60039803c800e6036a0039831a810d2006b04e9001ac1074006b0007001ac1094006b042b001ac009c006b05a9001ac109c006b0429001ac0014006b037f001ac0df4006b0645001ac10b4006b03d7001ac1114006b04e3001ac00d4007301db001cc00e400bb01a7002ec15440a6d00358274800d6083a003582d4800d6084e00358214800d6000a003581bc800d607c200358001800d6086e003581b9800d6089e00358007800d606fe00358003800d606ea00358221800d60c8a00358216800d60312003580c7800d6087a00358217800d601220035801a801760872005d8032801760cf6005d81f280176084a005d821580176004e005d8222801760862005d8271801760a9e005d80e880176035e005d829b801760b72005d82a180176043e0238801cc13a40073041d001cc16a400730427001cc10a400730005001cc0de4007303e1001cc000c00730437001cc0dcc0073044f001cc003c0073037f001cc001c00730375001cc110c00730645001cc10b400730189001cc063c0073043d001cc10bc00730091001cc00d400730439001cc01940073067b001cc0ff400730425001cc10ac00730027001cc10c40073036f001cc0da4007305e7001cc0ddc0073037b001cc0df400730411001cc0f5c007304f1001cc1114007304ad001cc198c00730499001cc126c0073049d001cc16740073049f001cc128c007304a9001cc12bc00730449001cc17ac007305bd001cc134c007305af001cc1314007304e3001cc076c007301a7001cc067c00730537001cc195400730553001cc172400730325001cc163c00730593001cc00e400bb005d003fc01c400ff044d003fc01fc012b0165004ac02bc012b018100b9401c6082e03ae8032c13a400cb041d0032c109400cb042b0032c107c00cb043d0032c16a400cb04270032c10cc00cb06510032c017c00cb006d0032c019400e300ad0038c06040bd900358003800d6087a00358274800d6083a003582d4800d6085200358002800d600060035821b800d606e600358227800d60c8a00358216800d6031200358217800d60122003581f0800d6084a00358215800d6004e00358210800d6084e003581ba800d608860035806f800d6001e003580c7800d60862003581b7800d606d2003582f3800d60812003581bf800d606f2003581be800d60822003581eb800d609e200358222800d6095a00358331800d609320035824d800d6093a003582ce800d6093e00358251800d6095200358257800d60892003582f5800d60b7a00358269800d60b5e00358262800d609c6003582d5800d608760035801a801c607e6007182a8801c6059e0071829b801c60a8a007182a1801c60a82007180ed801c6035a007180da801c604a6007182dc801c60cf600718335801c6019a00718113801c60866007181fc801c60b9200718133801c600e2009581878025605120095808e802560b1e009580868025601da0678801ac13a4006b041d001ac001c006b0425001ac10ac006b05ab001ac10ec006b043d001ac16a4006b0429001ac0014006b0003001ac10dc006b0373001ac113c006b0645001ac10b4006b0189001ac10bc006b0091001ac0f84006b0027001ac109c006b0375001ac110c006b00df001ac003c006b018f001ac10c4006b036f001ac0da4006b05e7001ac1024006b037f001ac0de4006b0445001ac138c006b0035004ac153c012b01d1004ac14dc012b0545004ac150c012b0079004ac01c4012b0433004ac087404710071821e801c609d20071820e801c60b5200718213801c60852007181bc801c606f60071802f801c6015a00718057801c600e20095803d80256089600958226802560722039e803cc13a400f3041d003cc16a400f30427003cc10a400f30377003cc0dec00f30411003cc047400f301810312400d6000e0035821e800d609d20035820e800d60b5200358214800d6000a00358001800d6086e003581b9800d6089e00358322800d6085a003580c4800d6085e00358048800d6084a00358215800d6004e00358007800d6084e003580c7800d60862003581b7800d606d2003582f3800d606fe003581be800d607ae003580ed800d6012a0035802f800d600ba00358219800d6086a0035810a800e2004f04210013c107c004f00350013c09e40871) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x42d001ac13a4006b041d001ac16a4006b0427001ac10a4006b0005001ac0dfc006b037d001ac0f5c006b0007001ac075c006b01d9001ac009c006b042b001ac108c006b0453001ac1094006b0003001ac111c006b0377001ac0dec006b0411001ac1114006b0431001ac0a74006b0303001ac0fd4006b02d9001ac0b44006b02db001ac0b5c006b042f001ac10ec006b044f001ac10dc006b0191001ac0004006b0443001ac1824006b0367001ac0db4006b034b001ac0d34006b05e7001ac18ec006b0173001ac05f4006b0035001cc0fa40073002d0300400d6086200358002800d609d20035820e800d60b5200358214800d6004e00358215800d6084a00358213800d606fe003581bd800d6000e) (ReplayFast.packedGroup 2 0xbe0c8a002f8216800be09d2002f820e800be0b52002f8213800be0852002f8002800be06fe002f81be800be07ae002f8003800be03ae002f80ec800be004e002f8215800be0846002f8229800be084a002f81b9800be005e00398010800e6031a044e801ac1914006b))))
def a11 : List (Nat × Nat) := [(1,0x18401e005), (3,0x28401e005), (19,0x6cc16a005), (23,0x16c0b5057817801e005), (26,0x1780b705a817801e005), (56,0x2000fd07a03b01b80bc)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37d001ac0dfc006b0645001ac10b4006b0007001ac0764006b01d7001ac000c006b0447001ac0de4006b037b001ac1124006b05eb001ac16f4006b04d3001ac16bc006b04c5001ac12fc006b04f1001ac1114006b04ad001ac198c006b0499001ac126c006b049d001ac1674006b049f001ac128c006b04a9001ac12bc006b04b9001ac138c006b0163001ac057c006b04b3001ac112c006b033d001ac0d24006b0627001ac155c006b0547029b400c6006200358227800d6000e00358274800d6083a003582d4800d6084e00358214800d6000a003581bf800d606f60035801c800d603220034801cc0bfc0073029b017d400d6000e00358274800d6083a003582d4800d6085200358213800d6000a003581be800d6005e0035832d800d6086600358322800d6085a003581eb800d606fe003580ec800d603ae0035833f800d606f600358208800d6086200358272800d609c600358229800d6006a0039821b800e60072004582dc8011603460045804d8011605420045821d8011605a20302801cc00bc007303d7001cc13a40073041d001cc16a400730429001cc109c00730005001cc0df40073037f001cc19140073042d001cc001c007301d9001cc075c00730003001cc111c0073037b001cc1114007304e3001cc146c00730197001cc041c00730537001cc10bc00730557001cc00040073034d001cc1824088500358274800d6083a003582d4800d6084e00358003800d6085200358002800d606fa00358017800d60cb600358219800d60c8a00358216800d607ae003581bf800d603b2003580eb800d60cfe0035821f800d6026a00358001800d6088e003581bd800d6088a00358275800d609ca00358271800d606ea0035816b800d6088600358181800d601ba003581f7800d60a8e00358012800d60a6e00358060800d60aae0035805d800d6080603488017c0f5c005f04e90017c1074005f05a90017c10a4005f04270017c0014005f037d0017c0dfc005f06450017c10b4005f00070017c0764005f01d70017c000c005f04470017c0dec005f04110017c13c4005f04450017c12b4005f06630017c1264005f049b0017c1274005f059d0017c127c005f04a30017c12a4005f04af0017c1124005f05eb0017c16f4005f04d30017c16bc005f04c50017c009c005f042b0017c108c005f04250017c114c005f00310017c113c005f002f001ac0644006b02eb001ac0b04006b043b001ac0214006b006b001ac101c006b05cb001ac18bc085d00318002800c609d20031820e800c60b5200318214800c606e60031802d810da005f00350017c10e4005f00030017c111c005f00070017c13a4005f041d0017c16a4005f04270017c10a4005f00050017c0dec005f037d0017c00bc006304070018c0d340063034b0018c19140063042d0018c0dfc006303d70018c075c006301d90018c009c0063042b0018c108c006304530018c1094006303770018c1044006304f10018c1114006304ad0018c198c006304990018c126c0063049d0018c16740063049f0018c128c006304a90018c12bc006304490018c17ac006305bd0018c134c006305af0018c1314006304310018c113c006305cb0018c06440063008b0018c0114006301030018c10bc006304430018c18dc006303750018c0d9c0063036d0018c0b54006302ed0018c10dc006305e70018c10ec00630031001cc18ec0073001f001cc05ec02e900358017800d609d20035820e800d6004e00358215800d6084a00358003800d60b5200358213800d6085200358002800d606fe003581bd800d609e200358222800d6095a00358331800d609320035824d800d6093a003582ce800d6093e00358251800d6095200358257800d60892003582f5800d60b7a00358269800d60b5e00358262800d6053a00358181800d605b20035816d800d6085e003582e58113a005f04e90017c1074005f00270017c10ac005f04250017c108c005f05a90017c109c005f00350017c00bc00730437001cc016c0073044f001cc06440071005b80018016e088e005b82748016e083a005b82d48016e084e005b82148016e000a005b81bd8016e06fa005b81eb8016e088a005b81b88016e0886005b80008016e085e005b8170818e200730035001cc10e4007304e9001cc107400730027001cc10ac00730423001cc00bc00730437001cc021c00730645001cc10b4007305a9001cc109c00730429001cc00140073037f001cc0df4007303d7001cc001c007301d7001cc076400730453001cc10940073037b001cc104400730431001cc113c00730039002dc10ec00b70045002dc05c400b7017b002dc007c00b702a7002dc0c0c00b702d5002dc10bc00b70001002dc110c00b70367002dc0db40061001f82198007e003e06028022c13a4008b041d0022c009c008b042b0022c1094008b00030022c111c008b05a90022c109c008b04290022c0014008b03790022c0dec008b04490022c17ac008b05bd0022c134c008b05af0022c1314008b04bf0022c13c4008b04450022c12b4008b06630022c1264008b049b0022c1274008b059d0022c127c008b04a30022c12a4008b04af0022c12e4008b01630022c057c008b04b30022c112c008b02a90022c0cf40c4d0039801a800e6087200398274800e6083a00398013800e6085600398211800e6005e0039821b800e6010e00398322800e6085a003982d4800e6084e00398214800e6000a003981bf800e606fa003981eb800e6000e003980eb800e603b200398229800e6084a003981bd800e6086200398271800e607e20039801c80116054e004580cc80116033e00458181801160b720045821f8011605ce004580d78011600b600458071811020073044f001cc13a40073041d001cc009c0073042b001cc108c00730437001cc021c007305a9001cc109c00730429001cc0dfc00730377001cc104400730433001cc01b40073001f001cc1a2400730603001cc0114007303e7001cc05ec00730435001cc05cc00730259001cc159c00ed) (ReplayFast.packedGroup 3 0x34e8022c00bc008b03d70022c13a4008b041d0022c16a4008b04290022c109c008b00050022c0df4008b037f0022c1914008b042d0022c001c008b01d90022c075c008b00030022c111c008b037b0022c1114008b04e30022c0d2c008b034d0022c1524008b0557029b400d6089e0035801a8011609d20045820e801160b520045821380116000e0045821480116000a004581be80116005e0045832d8011608660045832280116085a004581eb8011606fe004580ec8011603ae0045833f80116087e0045809a801160822004582728011608a6004580c8801160116004580368011602e2004580bd80092006b002f001ac0f5c006b04e9001ac1074006b05a9001ac10a4006b0427001ac0014006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b82868016e0c8a005b82168016e07ae005b82138016e06fa005b81bf8016e000e005b80ec8016e03ae005b80178016e0cfe005b832d8016e06f2005b81bb8016e06f6005b82758016e09c6005b82aa8016e0a6e005b82a48016e032e005b81a48016e0b72005b82028016e0afe005b80d68016e035e005b81a18016e0436005b82b58016e075a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5b820e8016e0b52005b82148016e088a005b80018016e088e005b80228016e0c12005b82218016e0c36005b82178016e0002005b821b8016e06d2005b81b78016e0bce) (ReplayFast.packedGroup 0 0x16e0862005b80028016e09d2))))))
def a12 : List (Nat × Nat) := [(15,0x4a015004101b80c005e005), (23,0x2d401e005), (24,0xc105e02dc01e005), (26,0x1fc05e02080dc01e005), (28,0x4001820bc05b82c0140040), (34,0x37801e005), (45,0x2f401e005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4250003c0834000f04470003c073c000f01d30003c113c000f04230003c0bdc000f02f10003c14cc000f04f10003c1114000f04ad0003c198c000f04990003c126c000f049d0003c1674000f049f0003c128c000f04a90003c12bc000f04b50003c12f4000f04c30003c131c000f04490003c17ac000f05bd0003c134c000f05a90003c10a4000f04270003c10c4000f04e50003c138c000f03eb0003c0984000f02630003c1474000f021d0003c08a4000f05b90003c068c000f04330003c0924000f005f0003c179c000f05a50003c0d4c00f90005827480016083a0005801380016085600058211800160b520005821380016089e000580c880016084a000581788001607c20005814e8001607da000580008001609ce00058272800160822000580028001e085a000780308001e0016000780268001e02ee00078003800be086e002f8047800be02e6002f80b8800be008e002f8209800be07c6002f814b800be04ee002f82af800be00ee043a8003c1394000f03e10003c0004000f042d0003c139c000f04e90003c1074000f05a90003c109c000f00270003c10ac000f04230003c0184000f000b0003c0364000f003f0003c10a4000f03790003c1044000f04250003c0bdc000f02f10003c0a74000f05330003c10c4000f04e30003c0fac000f03750003c0da4000f036f0003c110c000f05e70003c0384000f00d70003c015c000f00690003c0fec000f01a10003c0694000f03e90003c00f4000f02270003c1464000f013f0003c099c000f03e7001d4001608220005827480016083a0005801380016085600058211800160b520005821380016089e000580c880016084a000581788001607c20005814e800160a660005800080016031200058217800160122000580028001e086e0007802c8001e000e002f821d800be04ee002f8049800be07c6002f8023800be009e002f80bf800be002a002f80b9800be07ba002f820a80aea000f04e90003c1074000f05a90003c109c000f00270003c10ac000f04230003c0014000f04370003c0164000f044f0003c0624000f042f0003c0244000f04290003c0ddc000f04110003c1094000f02f70003c0bc4000f00010003c001c005f017f0017c0124005f03e70017c00b4005f0257021a4001e09d20007820e8001e004e000782158001e0846000782278001e085e000780488001e0822000782d48001e084e000780c88001e084a0007814e8001e07da000782998001e09e2000782228001e095a000783318001e09320007824d8001e093a000782ce8001e093e000782518001e0952000782578001e0892000782f58001e0b7a000782698001e0b5e000782628001e02e6000780b88001e02d60007803b8001e0826000782e48001e0abe0007827c8001e0b6a02948002c13a4000b041d0002c009c000b042b0002c108c000b044f0002c0624000b042f0002c0244000b04250002c0834000b04110002c16a4000b04270002c0644000b02f10002c0f84000b029d0002c14cc000b04290002c0dd4000b04430002c000c000b01730002c1054000b00b10002c10ec000b02770002c024c000b025d015e4000e09d20003820e8000e0b52000382138000e088e0003806f8000e0002000382248000e0bd6000382de8000e09a6000382d78000e098a000382788000e088a000382568000e0cc60003824c8000e09360003824e8000e0b3a0003824f8000e0946000382548000e095e0003825a8000e09820003825f8000e0972000380c28000e030e000380878000e0b5a010c8000c13c4000304450000c12b4000306630000c12640003049b0000c12740003059d0000c127c000304a30000c12a4000304af0000c12d4000304bd0000c130c000304490000c17ac000305bd0000c134c000305af0000c1314000304c10000c13a40003041d0000c16a4000304290000c109c000304310000c13ac000304e70000c138c000303d70000c19140003042d0000c0014000304110000c0df40003037b0000c0dfc000300030000c111c000300070000c075c000301d90000c00bc0003067f0000c10fc000300450000c101c000306090000c186c000304430000c10bc000300dd0000c0004006304370018c0da4006305ef0018c1344006304d50018c135c006304d90018c16fc006305d90018c136c00630031001ac1094006b043d001ac10ac006b0191001ac00d400b70091002dc107c00b70421002dc10e400b7027b002dc10ec00b7005b002ec14dc00bb0549002ec065c00bb0349002ec16e400bb057f002ec06b400bb01af002ec12ec00bb0435002ec110400bb00c5002ec05ac00bb013f002ec032c00bb018300b94016e088a005b80018016e088e005b80228016e0bb2005b82038016e0062005b821e8016e006a005b821c8016e09d2005b820e8016e084a005b82158016e083e005b82108016e04f6005b821d8016e0c36005b82178016e0892005b82f58016e09e2005b82568016e0cc6005b824c8016e0936005b824e8016e0b3a005b824f8016e0946005b82548016e095e005b825a8016e097a005b82618016e000a005b82d48016e0852005b83048016e0886005b80008016e086e005b81b48016e0bde005b82688016e09aa005b826b8016e09b2005b82df8016e09b6005b80488016e084e005b80c88016e0c8a005b82168016e06fe005b81be8016e07ae005b80038016e03ae005b80ec8016e08a6005b802d80176005e005d833f80176087e005d806e801760cb6005d821980176026a005d81bb8017606f6005d8208801760366005d82ab801760362005d8220801760c52005d821a80176027e005d80b980176031601548018c1114006300030018c111c006300450018c17640063005b0018c1824006304430018c186c0063042f0018c0004006304370018c101c0063002f0018c0f5c006304e90018c1074006305a90018c10a4006304270018c00140063037d0018c0dfc006306450018c10b4006300070018c0764006301d70018c00cc00630031002ec00d40871) (ReplayFast.packedGroup 3 0x2f10017c0f84005f029d0017c0fb4005f05330017c0004005f002f0018c05e40063017f0018c004c006300470018c0124006303db0018c0f8c006303e70018c00b4006302990018c10d40063055d012d400be089e002f8274800be083a002f82d4800be084e002f821b800be0296002f8217800be07da002f8000800be09e2002f8222800be095a002f8331800be0932002f824d800be093a002f82ce800be093e002f8251800be0952002f8257800be0892002f82f5800be0b7a002f8269800be0b5e002f8262800be02e6002f80b8800be02d6002f8209800be0b92002f827c800be0a06002f82da800be0026002f8148800be009e002f81f18011a000f04e90003c1074000f00270003c10ac000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f8017800c608760031813b800c60126003181f1800c6008e00318027800c602fe0031800a800c602e6003181ee800c6082a02ba8017c13a4005f041d0017c16a4005f04270017c009c005f042b0017c108c005f00050017c001c005f04370017c0164005f044f0017c052c005f01890017c10bc005f00910017c0644005f04250017c0bdc005f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x782138001e089e000780c88001e084a000781788001e07c20007814e8001e0a66000780008001e0312000782178001e012200078003800be086e002f80a5800be00b2) (ReplayFast.packedGroup 0 0x1e000a000782748001e083a000780138001e0856000782118001e0b52))))))
def a13 : List (Nat × Nat) := [(0,0x1e005), (1,0xbf838010006e02f013c040005), (2,0x1fc0ef05e02dc16a0a104602240bc005), (3,0x1fc0bc05b82d414209104602240bc005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ed001ec0004007b04f1001ec1114007b04ad001ec198c007b0499001ec126c007b049d001ec1674007b049f001ec128c007b04a9001ec12bc007b0449001ec17ac007b05bd001ec134c007b05af001ec1314007b0189001ec0834007b042f001ec111c007b0091001ec00f400bb0437002ec052c00bb0059002ec017400cb01790032c05fc00cb01870032c004c00cb00150032c012400cb00470032c0f6c00cb03e30032c0a6400cb02770032c10ec00cb000d0032c00b400cb05c90032c10d400cb04fd0032c06d400cb010d0032c03940881005d82278017609d2005d820e801760b52005d821380176007a005d821b801760296005d8013801760856005d8211801760312005d8217801760122005d821280176041a005d822380176000a005d80c88017605f2005d81788017607c2005d80008017609e2005d822280176095a005d8331801760932005d824d80176093a005d82ce80176093e005d8251801760952005d8257801760892005d82f5801760b7a005d8269801760b5e005d82628017602e6005d80b880176082a005d82098017600b6005d80b58017602ce005d82e480176089a005d82818017609f6005d80ae801760026005d822580176022e005d81c9801760222005d820280eca00b704e9002dc107400b70027002dc10ac00b70425002dc0a7400b703ed002dc10c400b704e3002dc10ec00b70277002dc026400b70295002dc0a5c00b7052302dc4015e09e2005782228015e095a005783318015e09320057824d8015e093a005782ce8015e093e005782518015e0952005782578015e0892005782f58015e0b7a005782698015e0b5e005782628015e02d6005780b38015e00ee005782e48015e089a005781c98015e02ba044a801ec0014007b01cd001ec13a4007b041d001ec009c007b042b001ec1094007b0423001ec0bdc007b02f1001ec0114007b0411001ec13a4007b041d001ec16a4007b0429001ec009c007b042b001ec108c007b0425001ec0bc4007b02f7001ec0014007b01cd001ec0114007b0375001ec110c007b044f001ec0624007b042f001ec0244007b020d001ec109c007b0191001ec0f84007b0003001ec05cc007b0171001ec104c0079004581f5801160862004582718011604c20045813180116044e00458295816e2007b04e9001ec1074007b0027001ec10ac007b0425001ec0a74007b03ed001ec14d4007b00b1001ec10ec007b0277001ec029c007b025d014b4001609d20005820e80016004e00058215800160846000582d480016084e00058227800160322000582128001605ee000581788001607c20005814e8001607da000580008001609ce0005827280016000a003d8216800f600c2003d8005800f6009a003d80bb800f60076003d821b800f60296003d8047800f6008e003d80b8800f60092003d81f1800f60826003d81f3800f6052e003d813b800f60aba003d821d800f6005a003d812d810d2007704e5001dc0f8400770001001dc10b4007704e7001dc13a40077041d001dc16a400770427001dc108c00770061001dc002c00770177001dc03640077044f001dc064400770425001dc0bdc007702f1001dc00c400770443001dc00d400770149001dc0244005d003581f5800d6086200358271800d6085e00358310800d6038e003580e1816e2005f044f0017c05cc005f002f00b8400c607d600318218800c609c6003181ff800c60c26003180e2800c6039605b88017c0004005f04f10017c1114005f04ad0017c198c005f04990017c126c005f049d0017c1674005f049f0017c128c005f04a90017c12bc005f04490017c17ac005f05bd0017c134c005f05af0017c1314005f04e90017c1074005f05a90017c109c005f04430017c0384005f00d70017c0354005f05070017c13fc0b9100058002800be09d2002f820e800be004e002f8215800be0846002f82d4800be084e002f8227800be0322002f8212800be05ee002f8178800be07c2002f814e800be0a66002f8218800be09c6002f81ec800be0312002f8106800be085e002f8223800be0202002f8048800be03b6002f82d0800be086e002f80a5800be00b2002f8017800c6006200358001800d60886003580df800d6037605b88018c113c006304e90018c1074006305a90018c109c006304370018c052c0063042f0018c0fb4006300010018c13c4006304450018c12b4006306630018c12640063049b0018c12740063059d0018c127c006304a30018c12a4006304af0018c1124006305eb0018c16f4006304d30018c16bc006304c50018c05cc006301710018c05ac006304130018c1724006304f90018c140c006305c10018c004c006302910018c013c006303e30023400be09d2002f820e800be0b52002f8213800be004e002f8215800be0846002f821b800be00b2002f8227800be0296002f8217800be0122002f80c8800be084a002f8178800be07c2002f814e800be07da002f8000800be0876002f813b800be000e002f80bc800be02fe002f8009800be008e002f81ed800be07c602988003c10ec000f044f0003c0fb4000f04310003c138c000f01730003c05c4000f04150003c104c000f02bd0003c0a54000f052f0003c14840b710005827480016083a0005801380016085600058211800160b520005821380016089e000580c880016084a0005817b8001605e2000581f080016053a000581f6800160002000582738001609ca000580028001e000e002f8216800be00c2002f8005800be009a002f80bb800be005e0031821b800c6029600318047800c6009200318023800c602e2003181f3800c607c600318209800c6052e0031813b800c60aba0031821d800c6005a0031812d810d2005f04e50017c0f84005f00010017c10b4005f04e70017c13a4005f041d0017c16a4005f04270017c009c005f042b0017c108c005f00610017c002c005f003f0017c00ac005f04250017c0bdc005f02f10017c14cc005f04e30017c0fac005f06150017c1464005f05cd0017c08740349) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf001ec172c007b0447001ec080c085d0005827480016083a0005801380016085600058211800160b520005821380016089e000580c880016084a0005817b8001605e2000581f080016053a000581f6800160002000582148001609ce0005827280016000a003d801e80176085a005d801d8017600c2005d821b801760016005d80a580176011e005d80268017602ee005d802480176008e005d80b98017602e2005d81f38017607c6005d820980176052e005d802d801760aba005d80168017602ce005d821a80176089a005d81b080962007b0005001ec13a4007b041d001ec009c007b042b001ec108c007b05a9001ec109c007b044f001ec0644007b0425001ec0bc4007b03e1001ec0a74007b) (ReplayFast.packedGroup 2 0x2c13a4000b041d0002c009c000b042b0002c1094000b04f10002c1114000b04ad0002c198c000b04990002c126c000b049d0002c1674000b049f0002c128c000b04a90002c12bc000b04490002c17ac000b05bd0002c134c000b05af0002c1314000b044f0002c0014007b))))
def a14 : List (Nat × Nat) := [(2,0x1fc0bc05b82d4142005), (3,0x2fc0fe05f02f01700b7059023c10006e02f00f8074005), (23,0x2fc14e07f033810006e02f00f8022005), (24,0x6782f81600af0208080022005), (26,0x1820af0100078022005), (29,0x7041fc0af05082400bc005), (34,0x7702f816e0b0057823811a005), (43,0x7782f016a07f03d81dc076005), (45,0x7b02f81780b705a8234074005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c5002ec12fc00bb04f1002ec111400bb04ad002ec198c00bb0499002ec126c00bb049d002ec167400bb049f002ec128c00bb04a9002ec12bc00bb04b9002ec0fc400bb0041002ec10d400bb01b5002ec06b400bb0441002ec039400bb006d002ec017400bf0415002fc017c00ef0399003bc0e7400ef044b003bc179400ef04b3003bc0e9c00ef00ed003bc113400ef010d003bc01ec00ef00f5003bc04ec00ef016f00b6401b609d2006d820e801b60b52006d8214801b60862006d81b2801b606d6006d802a801b600ce05e68021c13a40087041d0021c16a4008704290021c0dcc0089002d8002800b60832002d8274800b6083a002d8013800b60856002d8212800b60846002d817c800b605e2002d81f0800b60002002d8224800b60bd6002d82de800b609a6002d82d7800b6098a002d8278800b6088a002d8256800b60cc6002d824c800b60936002d824e800b60b3a002d824f800b60946002d8254800b6095e002d825a800b60982002d825f800b60972002d82d4800b60852002d8213800b609ce002d8272800b60086002d8216800b600c2002d8005800b601b2002d808a800b6005a006d8051801b600d6006d821b801b60102006d8046801b60876006d8217801b60bee006d8223801b601d2006d8087801b6021a006d82d6801b60886006d81b8801b60bba006d81df801b6077a006d81d5801b6073a05e48035c13a400d7041d0035c009c00d7042b0035c109400d704230035c027400d704e50035c0f8400d700010035c10b400d704e70035c16a400d704270035c018400d7000b0035c00fc00d700050035c106400d702f90035c0bc400d705350035c14cc00d704290035c111400d703730035c00d400d703df0035c020c00d702110035c10ec00d705d90035c09dc00d706190035c17e4057d002d8272800b607c2002d8000800b60086002d8216800b609ce002d8274800b6083a002d82d4800b6084e002d8013800b60856002d8211800b600c2002d8005800b6009a002d8002800b6084a002d8178800b6053a002d81f6800b6088a002d8032800b6086e002d8023800b60092002d81f1800b607ce002d8035800b6005a006d821d801b604ee006d814b801b6057e006d815e801b6073a006d82c68179200d700050035c13a400d7041d0035c009c00d7042b0035c109400d704230035c0bdc00d702f10035c0a7400d703ed0035c16a400d704290035c10c400d704350035c095c00d7025b0035c0d6400d7035f0035c157400d705e70035c0e6c052d006582728019607c20065800080196085a006582738019609d20065820e801960b5200658213801960846006580308019600160065806c80196002e006582128019605ee006581788019609e20065822280196095a006583318019609320065824d80196093a006582ce80196093e0065825180196095200658257801960892006582f5801960b7a00658269801960b5e006582628019600620065801a801960886006581ef801960026006580708019601ae0065800a8019601aa00658284801960a0205c88021c0014008704e90021c1074008700270021c10ac008704250021c108c008702f70021c0bc4008705a90021c10a4008704310021c138c008701890021c10bc008700430032c023400cb00830032c10dc00cb043b0032c0dcc00cb05a10032c098400cb02630032c089c00cb024502dc4010e09d20043820e8010e004e004382158010e0846004382d48010e084e004382128010e041a004382238010e0326004380c48010e085e004380028010e05ee0043817c8010e05e2004381f08010e053a004380008010e0852004382228010e08620043801e8010e086e0043802c8010e00ca0043821d8010e04ee004380348010e073a004382f28010e07560043802e8010e057a0043815d8010e06ca00438021801ae07ce006b80fa801ae07d2024e8034c0fb400d302950034c0a5c00d303db0034c0f8c00d300130034c013c008d0065827480196083a006582d480196084e00658013801960856006582118019607c2006582128019605e20065817b80196000a006580c480196041a0065801e80196086e0065802c80196088e006580c98019605f20065814e801960852006582228019608620065802080196086a006580218019600ba0065802f80196073a006581cd801960776006582f2801960be2006582f38019606be0065810c8095200bf0437002fc10bc00bf0419002fc0fb400bf0001002fc112400bf05eb002fc16f400bf04d3002fc16bc00bf04c5002fc13c400bf0445002fc12b400bf0663002fc126400bf049b002fc127400bf059d002fc127c00bf04a3002fc12a400bf04af002fc12d400bf04c1002fc0ef400bf0587002fc179400bf04bb002fc15dc00bf000d002fc0a4400bf0015002fc0f8c00bf004f002340176088e005d8217801760832005d8000801760892005d82f5801760b7a005d8269801760b5e005d826280176097e005d827880176088a005d8256801760cc6005d824c801760936005d824e801760b3a005d824f801760946005d825480176095e005d825c8017609d2005d820e801760b52005d821380176077e005d81e0801760bba005d82ba801760732005d8221801760966005d82258017601be005d807680176021a005d808b801760246005d8009801760a0200d48021c13a40087041d0021c16a4008704290021c10c4008703650021c0dac0087006902f34010609d20041820e801060b520041821380106086e0041802c801060002004181f480106005a004183008010600a60048801ec13a4007b041d001ec16a4007b0427001ec111c007b0193001ec19b4007b042f001ec0f64007b03ed001ec0004007b0429001ec10c4007b04e3001ec0fac007b0373001ec1684007b01df001ec0984007b0263001ec076c007b00df001ec1474007b021d001ec0f9c007b05b9001ec10cc007b0245001ec08fc007b005f001ec10ec007b0601001ec0104007b0043001ec046c007b0013001ec17fc0219) (ReplayFast.packedGroup 4 0x5f814e8017e07da005f829a8017e0a66005f82248017e0bd6005f82de8017e09a6005f82d78017e098a005f82788017e088a005f82568017e0cc6005f824c8017e0936005f824e8017e0b3a005f824f8017e0946005f82548017e095e005f825a8017e0982005f82148017e0862005f82178017e0422005f800a8017e0026005f82ec8017e001a005f81ed8017e0976005f81488017e0532005f82f88017e0736005f82ae8017e0bce005f81af8096200bb004f002ec13a400bb041d002ec009c00bb042b002ec01ac00c9004f80168013e000a004f82748013e083a004f80138013e0856004f82128013e0846004f817b8013e05e2004f80e68013e0312004f82178013e0086004f821b8013e011a004f82748013e083a004f82d48013e084e004f80138013e0856004f82118013e084a004f81788013e05ee004f80028013e005a004f80e68013e0086004f821b8013e00b2004f80c48013e085e004f81f08013e0a6a004f80008013e088a004f802e8013e0876004f802d8013e04ee004f81ce8013e014e004f82f28013e07ce004f81d58013e0092004f815d8013e009e005f81ee8005200bb04e9002ec107400bb05a9002ec109c00bb0027002ec10ac00bb0423002ec109400bb02f1002ec0bdc00bb0005002ec00b400bb01cd002ec010c00bb0437002ec016400bb020d002ec111c00bb0193002ec062400bb02f9002ec0f8400bb029d002ec112400bb05eb002ec16f400bb04d3002ec16bc00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f82738017e09d2005f820e8017e0b52005f82138017e004e005f82158017e0846005f80308017e0016005f800b8017e000a005f82128017e05ee005f817c8017e05e2) (ReplayFast.packedGroup 0 0x17e086a005f82728017e07c2005f80008017e085a))))
def a15 : List (Nat × Nat) := [(22,0x5e02dc16a0a104601b80bc005), (30,0x1fe0e005f02dc1600af04f024411805e02080f8040005), (32,0x2b80dc04101f00ec05a005), (33,0x7f82f816e0b0057823811a005), (39,0x5e02dc16a0a104881b80bc005), (46,0x5e02dc16a0af05081b80bc005), (47,0xbc05b82d41540a6050827812005e01f00ec058005), (52,0x3d817c0b805b82c815c09e037017807c030017808003e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b80228016e0b52005b82148016e04ea005b81818016e0836005b82138016e0702005b81e48016e079e005b81ea8016e088e005b821b8016e089e005b80478016e00ba005b821d8016e04ee005b80a58016e07a6005b82258016e089a005b81c48016e07b2005b802c8016e00c2005b80348016e03b2005b80eb8016e00b6006b8323801ae0826006b8339801ae030e01708034c070400d300070034c000c08850061821b80186089e006180478018609d20061820e801860b5200618213801860296006181f6801860002006182178018600d2006182098018602e2006180bc8018602fe0061800980186008e006181ed8018607c60298802ec10dc00bb04e9002ec107400bb05a9002ec109c00bb044f002ec052c00bb044d002ec016400bb0001002ec010400bb007b002ec059c00bb0435002ec1a3c00bb0173002ec110400bb017f002ec06d400bb0049002ec0f9c04ad00458212801160846004580008011609d20045820e801160b520045821480116084e004582738011609ca004581348011605ae00458181801160836004581c48011606f6004581ea80116079e004581e980116088e004582268011608960045800b80116085a0045803080116003a004580748011600160045808a819ca002f0431000bc138c002f03d9000bc1684002f004500ec4001609d20005820e80016004e0005821580016084a000582118001607c2000581788001605f20005817b80016000a0017800b801760086005d821680176009e005d821b8017600d6005d801e8017200d704070035c106400d704e90035c107400d705a90035c10a400d704450035c023400d700810035c10bc00d7043b0035c17dc00d704470035c017c00d704430035c0dc400d703bf0035c0ef400d703ab0035c0e740bc9005f82788017e088a005f82568017e0cc6005f824c8017e0936005f824e8017e0b3a005f824f8017e0946005f82548017e095e005f82248017e0bd6005f82de8017e09a6005f82d78017e098a005f807d8017e01ee05c8802ec13a400bb041d002ec009c00bb042b002ec0f8400bb0423002ec109400bb02f1002ec0bdc00bb0017002ec010c00bb042d002ec013c00bb0437002ec139400bb0001002ec139c00bb05a9002ec109c00bb0061002ec002c00bb004d002ec101c00bb0005002ec106400bb02f9002ec10a400bb0445002ec10c400bb0047002ec012400bb03e3002ec0f9c00bb005d002fc010400bf0435002fc017c00d703bd0035c0e7400d7039b0035c179400d705f10035c179c00d7035f0035c086404b1005f82748017e083a005f82d48017e0852005f82188017e06ca005f81b58017e00ce05e6802ec005c00bb0407002ec001400bb0419002ec13a400bb041d002ec009c00bb042b002ec109400bb0423002ec0be400bb02f1002ec0a7400bb03ed002ec111400bb043b002ec09dc00bb02bf002ec0af400bb0297002ec0ee40bf1004f82128013e0846004f82788013e088a004f82568013e0cc6004f824c8013e0936004f824e8013e0b3a004f824f8013e0946004f82548013e095e004f82248013e0bd6004f82de8013e09a6004f82d78013e098a004f80188013e006a004f82218013e020a004f808481722008701890021c08340087042f0021c19d4088d001780028005e0832001782748005e083a001780138005e0856001782128005e08460017817b8005e05f2001781788005e07c20017829a8005e0a66001782788005e088a001782568005e0cc60017824c8005e09360017824e8005e0b3a0017824f8005e0946001782548005e095e0017825a8005e097a001782618005e098e001782248005e0bd6001782de8005e09a6001782d48005e0852001782138005e002e004382088010e007a0043821b8010e0086004f82168013e0062004f801a8013e0886004f81ef8013e0282004f80a28013e0422004f82ec8013e077a004f81ce8013e0736004f82f28013e0992004f82f88013e0996004f826781332008704250021c108c008702f70021c0bc4008703e10021c06240087020d0016400f60822003d820c800f609e2003d8222800f6095a003d8331800f60932003d824d800f6093a003d82ce800f6093e003d8251800f60952003d8257800f6096a003d825e800f60986003d8263800f60892003d82f5800f60b7a003d8269800f609d2003d820e800f60b52003d8214800f6084e003d80a6800f60286003d80a3800f60886003d82ee800f6077a003d81ce800f60736003d82f2800f60992003d82f8800f60996003d826781332005b042f0016c10c4005b04e30016c0fac005b05a10016c0984005b02630016c010c005b02270016c00f4005b05b90016c020c005b0245021d4005e000a001781f08005e09d20017820e8005e004e001782158005e0846001780008005e0b52001782138005e09ce001782728005e005a001780278005e085a001780308005e00160017806c8005e022a0017802e8005e086e001780328005e085e001780468005e09d20017820e8005e004e001782158005e000a001780168005e009e001782168005e09ca001781f08005e0002001782738005e0b52001782138005e0846001780308005e00160017806c8005e022a0017802e8005e086e001780328005e085e001780268005e002e005f82128017e05e2005f814e8017e07da005f80238017e0092005f81f18017e07ce005f80098017e07b6005f814c8017e04ee005f821d8017e0082005e8032c108c00cb04250032c0bc400cb03e10032c000400cb04490032c17ac00cb05bd0032c134c00cb05af0032c131400cb04f10032c111400cb04ad0032c198c00cb04990032c126c00cb049d0032c167400cb049f0032c128c00cb04a90032c12bc00cb04b50032c130400cb04bf0032c12e400cb04e90032c107400cb05a90032c10a400cb04270032c10c400cb04e30032c17dc00cb04470032c03a400cb01930032c043400cb010f0032c16b400cb04430032c0dc400cb05dd0032c18b400cb05270032c07240b71) (ReplayFast.packedGroup 3 0x3d5002dc0f3c00b703d3002dc111c00b7044d002dc112c00b7001d002dc03a400b7000b002dc04540ce5001b82748006e083a001b80138006e0856001b82128006e053a001b80028006e008a001b821b8006e07da001b82118006e0b52001b82148006e084e001b82188006e09c6001b81ec8006e04ea001b81818006e0836001b81c48006e0702001b81ea8006e0792001b81e78006e088e001b82278006e011e001b802e8006e0876001b813b8006e00b6001b800d801ae085e006b8034801ae03b2006b80eb801ae0132006b82dc801ae0a3a006b828d80a6200d304310034c138c00d301b90034c06f40b71005b82748016e083a005b80138016e0856005b82118016e084a005b814e8016e000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d822780176011e005d827480176083a005d82d480176084e005d80a580176085a005d800080176088a005d82738017609ca005d80058017600c2005d806c8017602ee005d801780176000e005d81ff801760be60622802dc10b400b70425002dc108c00b70001002dc13a400b7041d002dc16a400b70429002dc109c00b704e7002dc139400b7) (ReplayFast.packedGroup 0 0x176086e))))
def a16 : List (Nat × Nat) := [(2,0xbc05b82d4142005), (11,0xee06802f816e0b00578280122005), (13,0x2f81780b705a82440bc005), (22,0xff077038017c0b705802bc13c09102f0104040005), (30,0x4001fe0be05b81bc05e005), (33,0xc105082440be005), (34,0xe082f01700b705782800bc005), (39,0xe082f81600af02f8080022005), (45,0x7042020900400178060005), (46,0x8003f81dc0be05e02e016e0b2057024010005e01d00c0040005), (47,0x30817c09e005), (48,0x7f02f81700b705902b813c08002f00c0040005), (50,0xe0858029c0ff050827c11a06e02f00bc022005), (52,0x4f824411e005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd821180036084a000d80038003605a2000d821d8003607ea000d814e80036000a000d802280036086e000d82d480036084e000d816d80036089e000d80a5800360082000d821a8003605b2000d82178003605de000d802c8003607da000d80008003609e2000d822280036095a000d8331800360932000d824d80036093a000d82ce80036093e000d8251800360952000d8257800360892000d82f5800360b7a000d8269800360b5e000d8262800360852000d82188003606ee000d800480036036a000d8220800360032000d80bc8003602fe000d80c2800360026000d800a80036008e000d80248003607b6000d80068006e07c6001b81f38006e0b92001b80338006e04b2001b82808006e0aba001b81498006e0b2e001b82f38006e06ce001b82218006e01b600d4800cc13a40033041d000cc009c0033042b000cc108c003305a9000cc109c0033044f000cc064400330173000cc015c02e1000b82238002e09d2000b820e8002e0b52000b82138002e09d6000b82728002e0336000b80cc8002e087e000b82198002e026a000b80758002e021a000b808f802ea001304e90004c1074001305a90004c109c001304290004c0ddc0013037d0004c0f64001304350004c10c4001304e30004c0764001301d50004c095c001305190004c14bc0b71000782748001e083a000782d48001e084e000780138001e0856000782118001e084a0007814e8001e000a000780228001e086e0007802c8001e0002000782148001e09ce000782728001e0036000782168001e000e000981e48002606060009813680026086a0009800e8002600160009800480066014a001980508006602a20019800c8009600a60036800ec13a4003b041d000ec009c003b042b000ec1094003b05a9000ec10a4003b029d000ec0014003b03c9000ec0c0c003b026d000ec10d4003b0271000ec10cc003b0427000ec108c003b0437000ec0164003b04e7000ec1394003b002b000ec00fc003b004d000ec0064003b009f000ec0274003b0025000ec053c006d0019827480066083a0019801380066085600198212800660b520019821480066053a00198002800660792001981818006604da0019821a80066084e001981bf80066086e0019801e800660832001982118006600b2001981f680066000200198222800660082001980238006600920019821d8006607c6001981f38006604ee0019814b80066057e0019815e80066077605f88003c006c000f042d0003c13a4000f041d0003c16a4000f04270003c009c000f042b0003c108c000f04250003c0a74000f00050003c0114000f04370003c0164000f00010003c10a4000f04450003c139c000f04e50003c113c000f01910003c052c000f008f0003c016c000f03030003c0dfc000f038d0003c09b4000f04350003c0104000f043b0003c09dc000f005d0003c0074000f00a50003c0064000f04470003c10bc000f06390003c001c00d701770035c05f400d700090035c0544006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1380208004e086a001380c88004e00b2001380008004e0852001382188004e09c600138009800560676001580ec8005603aa0015828c800560b72001580dd800560a5e001582218005604ae0015812d80056081e001581b18005606c200158109800560882001582268005608660015806d8005600f6001580b38005602e6001580bf800560302001580c580056008e0015805980056004601548009c0f64002704350009c113c002704e90009c1074002705a90009c10a4002704310009c138c002704470009c19b4002701d90009c0754002705190009c16e4002701bb0009c14bc002704430009c095c002700030009c0d84002701730009c059c0899000d827480036083a000d8013800360856) (ReplayFast.packedGroup 0 0x1382d48004e084e001382278004e0296))))
def a17 : List (Nat × Nat) := [(3,0x17c0bc05b82d40bc005), (4,0x7782f01600a00488230058005), (5,0x1c0091044821c10005e02b8140040005), (6,0x7782f016e0b50488178040005), (9,0x1a407f02f016a0b0057028012208c02f010407c03b0178080020005), (14,0x8883fc17c0bc05b82d415c005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<850 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<850 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<850 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<850 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<850 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<850 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<850 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<850 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<850 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<850 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<850 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<850 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<850 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<850 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<850 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<850 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<850 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<850 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<850 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<850 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<850 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<850 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<850 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<850 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<850 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<850 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<850 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<850 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<850 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<850 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<850 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<850 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<850 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<850 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<850 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<850 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<850 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<850 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<850 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<850 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<850 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<850 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<850 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<850 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<850 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<850 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<850 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<850 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<850 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<850 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<850 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 27, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<850 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3291) : outRef i%2≠0 → outRef i/2<850 ∧ newAt (outRef i/2)=i := by
  by_cases he0_26 : i<1664
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
    · by_cases he13_19 : i<1216
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
          · have h := routePg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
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
      · by_cases he19_22 : i<1408
        · by_cases he19_20 : i<1280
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
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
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
      · by_cases he32_35 : i<2240
        · by_cases he32_33 : i<2112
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
        · by_cases he35_37 : i<2368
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
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
    · by_cases he39_45 : i<2880
      · by_cases he39_42 : i<2688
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
      · by_cases he45_48 : i<3072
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
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3291 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3291 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3291 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3291 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3291 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3291 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3291 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3291 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3291 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3291 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3291 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3291 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3291 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 18, newAt (832+i.val)<3291 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<850) : newAt i<3291 → wantedMask (newAt i)=get4 s18 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
