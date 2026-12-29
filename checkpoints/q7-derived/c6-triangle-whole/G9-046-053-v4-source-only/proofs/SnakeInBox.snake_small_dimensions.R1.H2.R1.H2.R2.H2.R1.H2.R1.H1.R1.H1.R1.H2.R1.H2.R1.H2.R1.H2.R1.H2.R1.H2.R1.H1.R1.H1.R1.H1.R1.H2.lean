import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xd3854b19e83160c60e600b782d10b585a414f459d39f8e6a39a45a505204cf051c14613304cb05144ca1324570042056c041056b39a00bc02ec4bd02e44fd01c44f713404c8130ce67094436f0db80670c3c304015c05603d40f4092405403c814204f413804dc0e402c80ac02ac045 else 0x39943a30e787a20e848401e8035b0d587750d648281dcc2ed0b9c7710ba879e1db42ec1ef476f3b84eb83a10e701e7cec31e0477e1dc80c31d1cec201dc7443a3ce7a3ad4e8139b43fd100c5de0fe840517806761770407178867910086b816ac39616a85a91ae4ebf398454d0d3054c) else (if page < 3 then 0x1a6469a1a7083720e08392268ed41a0868420b468520bc88e3bcced33988f033bf0ee33ae8eaf3a80e8639c87d81824603181860518105f41f4088b1f488a322a85ae16d45b42284e92153c5561de45541ddc8883becef63bb8ee23ab8e8539c4410104c7ca10547cc105882a2108ef2 else 0x28b4c4b28b0c4631c49e631a8c68278cc6713844df2d78a5e2ea0ba62e949db2d609d92d549d82a50a902a3ca4a28a4a22287ca1e27087141c548d71c5886b23608d93c28f063bfcee63b70ebd3a24e753c24f053b94ebc21348ad3c30f023bd0ec91af06be21146bf211c8a63b90ebb)) else (if page < 6 then (if page < 5 then 0x326ce1e2f5cbdb3784bd93780e0c2e54dc22e4ce003704b3e36e4b452cfcdbb2d08dda36e0ddc3730dc929c4dcb3728da527b89ed36b4da73698d973598bd32f34d502f44cc02ed4cab341cca934fcb8e3254b8734a0b8b3248b6a31d8b682cccc552a74c533140ca7299cca428b8c4d else 0xa3428c0a2c2880a1c2840a08279134ccfa1898c4512e893c24c4923248490c22ec8af229c89d223c87d21bc858214484820f08301fe47d61ea07891dec7531b4c6c01a8068618885b815e8557142441d0e9035d0c782f209cc114031007a361cd883634e223568e103914e0f34ccc98) else (if page < 7 then 0x1eb07a91e4478d1e287621d7075a1d646ae1aa06a41a8c66d199465f19745cc172c5ca171c5c517105c117005be16f4590163c58d1628589161c584160457f15ec52f14b852d14a45231468519144c50d0f383cd0f2c3c80f183c40f003bf0ef43bc0ed83b20ec02950a502930a4428f else (if page < 8 then 0x1e205771e187521d445061d4088913744dc136c7850e0c8430e088411e0c31d1d3c82b1d3831b20a474d206c817205481620504950e70144050c3730d500b802dc3080c1c3580d1010203a40e201a005a01540433ca4f283c90f232490914218c862218081e207481c20607b11ec07af else 0x289c6771664e1230d865601e4ab224f4acd34b0d1c14848b5364095f32bccb13758db338fcc5c3180c5f3178e3d38d8e332ef0dd42eecdd3385ce152dc4b70380cdb03804e0230e4a9b2a68a982ea8ba928acb8128a0b592894b572df8a592954a4e292ca4727a49dd27509be26e899b)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1ac43fe27f4d0c30905b9237079714dc33734e416f3c943cf09b48b20f5496025905d326d097f25782d209806603ca8b9e2f9c962258479811e0deb2ff4bfc30308fe37f497925ec98525c4d10092817b091897c00a07f7000c9722b6c6013098cc91cb4031003c3392898336208cd60 else 0x3c886701accf201ac8f1f16e864316ec64214d0f1c1654f1b3c5cf18394891e219c86820447b91ee876919c4644165c2a50a988133c5403303549023958c7e33ec7681ee0d96367013f108042310ac33b1c2896a25a0a7416c4a880974b162dcc00e215024d2e60a75183cc7f1744822) else (if page < 12 then 0x1208321003080d20288092020802203880f1fe8807200c00a0cc03280cb03220cb4329008c021007c01e006c01a004455e158055c157c4e90bf02fe04780db00dc8f223c48f321c489f21c0886249493721cc3ab0eb4493124838e0e3c3420d0cf2b209881220f8f261da87993c8479a else (if page < 13 then 0x189c9f126e0ad42b3c09e2c4cdb52c50a0f2a2c9f227ccc212c54d382b44ab42d40a0627f0c0f3050c1134dcd61304ca7a3590e1c1bdcc9d1c1c7053608e2a2dd8cba16600d31ce8736348cb542decb7d26d4ba32f909b02b7cd4a384c62411ec320124048f123848c122c4851204487 else 0x10e06c41b1885208844e408081251e50206147c23c1d046de08f8361065408201ec09606346d91b7044d113844c1124128045c07e112812a198833d0e2858518fcab62824ad92b70da32918a1132780ce0318b9b379cbbf2d34b5127e0c642c487021c10ba212f80042838a6c0348130))) else (if page < 16 then (if page < 15 then 0x8ac98223f098310b01e424a482405fc16a060092c24741e514301761bb802903b8954066005c0b087b207d41f40a603c3017c2b811109480a8cb4b00346f82538980342c5b30b6096d272c10d137897725d0b49263cc4c1be8b3103247650f040950ce86c31a3068f10e863e1a9443f else 0x38c8219151018714401840b3822e07d87f42c9051109fc1d514741d407e85151fe08921fb0514237c872085021308cc1aa08681d821fc1da077c16807e0543085c21016dc88310a01cd168820c24446d7178c5a00bbce5d0bc416405c041e05e85f808a8904073071317cc1941b5422d) else (if page < 17 then 0x6d01cb2ffcc011bf490d07741e906c8388171861108b03e306e8265083451c10702580fac2661f683e409641ce1458526181c5ff102c3de234c9fb34a4b3b11182c50608b1d085416e166cac92fac1cf2ce0bf92b28c0b0d78b4c33a8a0a27e8aac2aac7ce215467804649f928486fb else (if page < 18 then 0x24e46d60b8859f1f2042215146d4168419c0674bee08d825f098c1c4071c621146028615f4b2205e02e307041af156015d068841a16a01fc18c82230570b3d06ac1be06cc1ea06e426106b41a506dcd85226460806641b007cc18c070c90e05ac1f209781ec07ac1ed300c1a63010700 else 0x3cb81d218801a707088ab0690ce00fb4acc2ac0c660f5cca00f603ee15f03d92a146db145c15f07bc1532468267097025310b438b22e8ceb2cd444f0ad42b40ea03a92c68441)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x21844433e0c6042c383e40bd01a63e0cf831150f83069c86307ccf831c2c85f0a30f833e0c69b0908a6e00047011d5854118186652df81690b247420a6c23811d472e0f2c17911c445307141b122ec3cd077015c20bca7709941f70f043d409386460ba81b50b9c47f0f08440163c168 else 0xd40f830458f833e0cf831148f833e0cf833e0cf833e0cf830a24f830bacf830734994076c470167821d152c19218145943e0cf8310a4b6211086a007d8f833e0c3d20858543217887c07ec9642cd460b17d096810a81ca0f38f830fec5f13e0cf831a7486411d8441311c3f9117023f) else (if page < 3 then 0x3e0cf833e0cf8309dcf8307fc1b83e0c69a3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf830f001d53e0cf83097c58e3e0cf833e0cf83187cf8315f0f831524f833e0cf8306dcf8306d81173e0cb973e0cf833e0cf833e0cf833e0cf833e0c43f350816710943d80e84f833e0cdb9 else 0x3e0cf833e0cf8311f82a63e0cf833e0cf833e0cd683e0cf832598f833e0cf833e0cf83262cf833e0cf831544f833e0cf833e0cf833e0c17a0b58877175cf83173c5b73e0cf833e0cf833e0c45a0998f830680f830980f831508b243e0cf833e0cf833e0cf833e0c1dd3e0cf8311348d3)) else (if page < 6 then (if page < 5 then 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83087cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0c9623e0cf833e0cf833e0cf833e0cf833e0cf8305acf833e0cf833e0cf833e0cf833e0c5613e0cf83 else 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83057cf83) else (if page < 7 then 0x3e0cf83211cf833e0cf833e0c1b33e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf830620f833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf831d04f833e0cf833e0cf83 else (if page < 8 then 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0c17b3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83084cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83 else 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf8306f0f833e0cf83)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83 else 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83) else (if page < 12 then 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83 else (if page < 13 then 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83 else 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83))) else (if page < 16 then (if page < 15 then 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83 else 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83) else (if page < 17 then 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83 else (if page < 18 then 0x3e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83 else 0xf8306a8f833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf833e0cf83)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4101c80dc03304072037014ff03b80fc06fdc06e03300bf701c80dc02f33084f102080c4023c4062029008f101880b4023c4082031016f101880bc053c406202f016cbc23f2f088cb4223c40da031016ed016809401bb407a02d012fa02d01280371016809401be80c405a025da02d0158096d015809401be80b4056025c405a02b012fe03b01780af580bc05600bd602f01680aef01680ac017d80bc05a02b948447480a404a009e4052025004e9014809c04b4809c04a009fc06e02f013e7017809c00f9c05e029013d2819405a025a503280a404b4a02d01480963e111fc03e01b007db00f8074037d807c03a01bae03700b801eb80dc03e017ae01f00c805e7807c01e007bc03e00f003cf00f803c0177807c01e00b9e02f008803e7804401e0079e011007802e680b403a00d9a02d00880366807402200db403a011006da011006802e480a4022009920190088026900c804401348044012007,0xadf0ab10a830a550a2709f909e309b509870959092b08fd08cf08b908a3088d085f0831080307d607a9077c074e072106f406c7069a066c063e061105e405ce05a005730545051804eb04bd048f04600431040203ec03bf039103640336030802da02ac027f0251022401f601c8019a016c013e011000e300b60088005a002d0000) else (0x2ba10dfa06102e80770817409a01dfa06102e8137081740b601dfa06102e816f081740b604df206102c806708164092019f206102c8127081640ae019f206102c815f081640ae049e2061028804788144092011e206102881278814409a011e206102881378814409a049e20510278047881840a204fe205102781269e141a784be9e11fa78447881b40a204da584cf5816c09e04bd604f026812f881a40a2049d2059024802748164092047a384ceb813c08e007ae04f024811e8a125a2846e8212fa0847e82111fe03f017807ff80fc06e01ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ffc07e03b01bfe03b01b80bff810407e01ffe04101f80bff810407e0378203f01b807ff810407e03bfa04101e80b6080f405a01dfa03d01d80b6080f407602dfe07b01f80ee721339c8427c8104072029820390148067c80e406e029,0xa2e0a1809ea09bc098e09600932090408d608a8087a084c081e07f007c2079407660738070a06dc06ae06800652063c0626061005fa05cc05b60588055a052c04fe04d004ba048c045e04480432041c040603f003c2039403660339030b02dd02af02820254022601f801ca019c016e0140011200e400b600a0008a005c002e0000)) else (if page < 3 then (0x1e40d205901cf903a8164073e40ea06901cf903a81a40b3e40ee06902cf903b81d40b3e40ee075034ddc273fc0ee05701bff03b819c06ffc0ee06702bff03c81dc06ffc0f207702bff03c81dc0cf750a5dd427375084dc42c3710a7dc428371097dc425b71094dc423f71088dc01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187f03881bc05fc40de067027ff03881bc0cfc40de06b027ff03881bc0d70207d03881b7881b409a02dfa07103680b7881b40d602dfa07103681aed2125e206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b0853ec214db08526c2141b084b6c211fb08447f817c09e01ffe05f02b807ff817c0ae04ffe05f02d807ff817c0b604ffe06102f807ff81840be057fe06102f816eba14b,0xacd0a9f0a710a430a1509e709b9098b09750947091908eb08bd088f0861084b0835081f080907f307dd07c707b1079b0785076f070b06a7064305df057b051704e904bb048d045f0431040203d403a60378034a0334030602d802aa027c024e0220020a01f401de01c801b2019c01860158012a00fc00ce00a00072004400160000) else (0x2c41520a5044dc82c41520a5a90538294113620a905382979c16e0af053db82bc14e087e705b82a414fce0af054829ebc1520a7043db82bc1520a7e5054829404b5a0a905280977c13e09b04bdd827c13608bdb05d8274137b609f04e826eec13e09d04ddb827c12e087d705b826412f6e09904b821edc13e09904bcf826412e087d1066824411b9a09d0488236b413a091046e6824411a08bc90548264113920a9048822724132091044d48264122089c9054822410f020790388106040fa071020c081f40f20718103f81c40830207f0388186040fe079038c081fc0fa071bf85c6fe161bf853efe141bf84eefe12fbf847efe111be85c6fa161be8506fa12ffa0750368177e81ec0ea06dbd85d6f615dbd852ef6133fe07b02d80eff81ec0d603bfe07b035816ff81f40f603bfe07d03d816ff81f40f606bbc8506f212f,0x9f609c709980969093a090b08dc08ad087e084f082007f107c2079307640735070606d706a80679064a061b05ec05bd058e055f0530050104d204a304740445041603e703b80389035a032b02fc02e602d002ba02a4028e02780262024c02360220020a01f401c601980182016c01560140011200e400b60088005a002c00160000))) else (if page < 6 then (if page < 5 then (0xf9074839c1530107e83841bbfa0dd0668277f41c20dd04efe83741b60cde106e836c13bc20dd06d8336020f90708367e41c20d904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064e88334192091e10688334193c20d106782474419e0c9048f0834419e0c9d10678334123c20d106783374419e0cd064f083741a20cddd0688334197a20cf066832fac19e0cb045f5833c19a0cbdb0678334197a20cf064831f9c19e0c7043eb833c18e087e706b833c18fce0cf064831f5c19e0c9063e883341920c58083f41820bdfd06082f413b820bd0568277f41820bd05de082f417609dc105e82ec15bf60bb059826fec1760b3055fd82f41760b3bd05d82cc1570107c8304173f20c105c8267e41820b9054e082e4152099f906082e416f820b905b8267041720b7054fb82dc166097f705b82cc14f720b7059825f041620af048f682c415a0a5b1056829411b7a0b10568296c415a0ab052f582ec15e0abbb05782ac117d60bb05682aee41520a5044f482c41520a5,0xbc40b950b650b360b070ad80aa90a7a0a4a0a1b09ec09bd098e095f0930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e205b305840554052504f604c704980469043a040b03dc03ad037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x67024009c010cc0480130021900900240042e812003a0085b024006c010ae04800b80215809001600427812001e0087a82cc14a0750198097660b2d980cb4a0a4d2809202081fd03efd81efe40f3ee077ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3ae057d1028e7813f3409b9604bc9024e3811ef407b7603bb901cdb80dec40635a02dab015d480a69c04f3e01f9d00ecc80665c02f220118f007c5802e240130e0078083e41c20c18083f41c20c18083f41f20c18083f41ea0ddfd07d83ac1770107c83d41b30107c83d41d3f20f707a8367e41ee0e705bfc83a41920a9,0x753072406f506c6069706680639060a05db0592057c05660550053a0524050f04fa04e504d004bb04a60491047c04670452043d0428041303fe03e903d403bf03aa03950380036b03560341032c0317030202ed02d802c302ae02990284026f025a02450230021b020601f101dc01ac017c014c011c00ed00bd008d005e002f0000)) else (if page < 7 then (0xe0067018009d9c0550277f03300fc04ce006601800999c0cc0270133f819007e0247003200c0048c802a81233819004e0247f02e80fc03ae005d01800757405501d6702e809c03afe05b01f806dc00b603000dad80aa036ce05b013806dfc0ae03f00bbf015c07c0177c02b80f002ee0057018005d5c0550176702b809c02ecc057013005d900ae02400bae815c03a0175b02b806c02efe05601f8059f80ac03e00b3e01580780167002b00c002cac02a80b33815804e0166402b009002cba05600e80596c0ac01b00b2b815802e0167f02a00fc028fc05401f0051f00a803c00a3801500600146702a009c028ba05400e80516c0a801b00a2b815002e0145602a0058028fe04f01f803df809e03e007be013c07800f7002780c001e9e02a807b3813c04e00f66027809801ec804f012003d7409e01d007ad813c03600f57027805c01eac04f00b003d5009e014007bf812007e0087e02400f8010f804801e0021c00900300042400aa010,0xb580b290b070ad80aa90a7a0a4b0a1c09fa09cb099c096d094b091c08ed08be089c086d083e080f07e007b1078f07600731070206d306a406750646061705e805c6059705680539050a04db04ac047d044e041f03f003c1039203630334030502d602a702780256022701f801c9019a016b013c010d00de00af0080005100220000) else (if page < 8 then (0x1ec0d604bda06b015ed035812fb819c08fbc0ce047d2067013e9033811fb81a40cfd40ca025da065012e90328097d816c0977c0b601bf605f02ddd02d806fd81740b7740b604bee05700bf702b811fb817c0af7c0ae047b205700bf702c815ec815c08fd40ab740ab640ab6c0ab5c0ab2808ee80f403b7403a00df403a00dba01d00dd901c8066c8064013c806401364032017e4032017aa019e80665806c01758034017e00d005c700b801e3803c00f7007801fc012007e2c703e046efd886b1d6069dfe07e01f80f9fc0f803f01e3f81c007e0307e03800f8060f807001e00c1fc07e02afe01f00abf007802af001800abfc0ce03f013bf019c07c0277c03380f004e,0x81907f807d707b60795077407530732071106f006cf06ae068d066c064b062a060905e805c705a60585056405430522050104ed04d904c504b1049d048a046904480428040703e603c503a5038403640350033e031d02fd02df02be029d027e0260024802300218020001d101a201730144011500f300d100af008d005e002f0000) else (0x5f02e016e0b20530278130089d980ec06ffc0fc07c03c01d40e60167f03f01f00f007503981b5d40e6072028b4a035a701b80bc050027812800f7c0a004f826812c08ea204502181097c0b005782a814c08ed982ec16fa505af603841b60d0067831015004c01474238b83a81cc07f03881bfa01b00d006483181895e0a2048823c109d60cb055f783ac157de0eb065f7839c18fee0ef073f2831414bea0e5052f6839414bd20e5052f5839fac1cbce0e5fb06d826fec1b60cbdf06d826f7c1b60cbfb06e836f7c1ba0dbf706b825f7c1ae097f706f835f7c1ae0c7f706c835f6c1af4a0a3dd04e8236f413a08da104e82377413a09bbd04e826f64132089b9050826684132089b904c825e6412e089a104c825e741339608f045cd823c1175608d045cd82341171e08d045e3829c10f4e097043e3823c10f2e089043c7822410f4a085,0xa1b09b80995093f08e908ba08a4084d080407d5078c0769075306e3068a0641060505e305c1059f057d055b0539051704f504d304be04a9049404720450042e040c03ea03c803a6038403620340031e030902f402d202b0028e026c024a0228020601e401c201a0017e016901470125010300e100bf009d007b0059003700150000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x15fc17403afe05d00fc05e01ff907082e014009904b0222020f507203841820b4d283901820b1057828ae00f005702000fe071037014009a0300177f0380180081038e941ca0cc02662205400a2d300700310007c83d81d00d805c5a62aa04400e2050014808002200eddc6b19e040807aaa013c05e00ffe07d03c01d80eb067032815c0aa0376941ca09e00f67828812208f0426782bc14408f04257f05700bbdc1900c70434001c20d006082f816809f04251027c12208f0424041820ac02780bc058011aa804f00f803ed80b405601b740381fd02f81780bb059026abf838414209fcf051027c11e084af051027c11e084afe0cc02657f051024411408901a00a0045c20df067f0837c13fbe0cf04fc001c20de0668324141f80f507202d00e9b40d6b404e0260109820b4050827c109c20c105a0284109820b40508244109f80f807a839016955005e011007e942200b602800d8060020008803aaa007c02200fe105a028413e084aa800a003700338198071028f903901c40d40690110060012006e105a0284122084ee068033c1940c60475c01e008003f81c40d605002680c3bc1c80cf057828b4a0e5056e94182041a301dc0900470037203501980c8022005001a7007801c80d806802800c6b027812e089b5057f00e0062bf8156000fd07a03b01b80bc,0xf410f1c0ee00e8a0e400df60d6b0d2f0cff0cda0cb50c6b0bf80be00bbe0b8c0b0f0adf0aa30a670a420a1309af0973091c08ea08bb08a3085a082807ec07b0078b0725070306e106bf06750639062405f505b9057d0541050504d30462043003f403cf0393032402e8029f022e01f201cf01ac016f011a00c300940062004a0000) else (0x34d19cf2f188416c036c460ba01d65e311e5e31082e80759c8c437e41680ae01a00bafd82d00698881680ae01a00bb1117e4168034bf45d105400a2fd174efd174415802cbf05d1b5056bb4c57fd203c3b583e00f1c08dda0e00306ef07001835883580ac054d6069b067013b4e833809d97c190048c460b601b62005a00d2fc02b00595a8aaa09000857e0480043621a6c0a95f8aab55010c0840035540450210015b20d281d3641a507a57f0d282b0151740b605a02cebf83200915fc19c04ee40640317901980c5fe06602b00fc011006da60a0030010003e01d80c0052020f006002000f2071037014007c0300148082d3050018008001f00dc06002d0105a82bf830015803d00c600103401680b0054828813e0910425a028413e0910426802a414a0a004882381197007802000e206e034014005bd80dc066832818808caa802f00f803f6016e0a9050026412c091d28270131680ac022005001b380fe06102fd54027804401f7c0bc05d82c815409ad0058028012208e0465602a00e2041018dd10d282b0151a505702b015002ed282b0150055,0xcb60c9e0c6c0c470c2f0bfd0be50ba60b810b420b100ade0ac60a940a7c0a640a4c0a360a1109df09ba098809560931090c08e708c2089d086b08460821080907d707a50782075f072d06fe06d906b406920670062705b4052a04b7046b045603f303b7036102fd02b40282022c020901ce019f016d012400db009f006d00300000)) else (if page < 12 then (0x13903901a80cc0640117202d01580a803400e0063901680ac054011002800d7503901680ac054af81c80b405602a5740e405a02b0152b207202d01580a93303901680ac054bb81c80b405602a5ec0e405a02b01521207202d01580a94b03901680ac0549c81c80b405602a5401a0088038018005001aea05401a00700313302a00d0038018a3815006801c00c4240a803400e00629605401a00700313902a00d0038018b48088014006ae8088014006a58088014006a380880140069c8088014006998088014006848088014006a783a80f406e03601ac09402ab883a80f406e03601ac09402a9783a80f406e03601ac09402ab083a80f406e03601ac09402a9783980ec06e034019c08c026a083580ec05e02c015c08c016b083580ec05e02c015c08c016b882700b803c010007403400c97822809402a00d003801800b88821808c02600b0038010007ed474103976839f81cba181cba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb483f81f807e03e76b07f01fb8b1bb41c8064ba45a7051027804401eba00a204f008803d748b520a20115d02d382880456a0afe09c00e5a604e0072d415fc130018b4c09800c73e38beee36283580adac41b405a02a6ee36283680b5bb0d8ba70ce60c802465f06601334e197f4e19cc19804c,0xf490eff0eaa0e550e180ddb0d9e0d610d240ce70caa0c6d0c300bf30b9e0b610b240ae70aaa0a6d0a300a0009d009a009700940091008e0087c081807b4075006ec0688062405c0055c04f804d304ae0496044a041803cc039a035b0336030402b802790247021501e301be018c0167014f011d00eb00b900a1006f004a00320000) else (if page < 13 then (0x4c80e403a01b00d0067600a00488238118088c6053025811c088043f702f81600af055023bb817c0af055029811d90098048022410c008f007003441980c80487803801a20ce0660323c01c00d10670320121d00d80680324188088ec06e034019a0ca04668028012208e0460223401600910470230111c80b405602a014a0a2f0070034419c0cc0484001f20f40740360171dc0be05802bc14c08ede05f027c1340960477b02f81700b7053025ba01700b00548298111b00b8050026412c088e106f03701b00d00504001c20de06e03601410007083781b00d00507c83d81e80e806c02e2000fd07d03b01b80bc8003841bc0dc0680283701780a004e82681190007e83e81e80ec05e4001fa0fa07a03b01b90005f02e016009d0207d02f81780bb05902aa000be05e02e01400408002f81780b00500102020fe07e03e01e00c08083f81f80f80780383e01720b605a02a0131f80f007683a81c80ac8083941c20c10165280f604c025802a880c4032013008b440620190090045fe07b83981ac0b6d605b0278130097f806c8358190098f807003641ac098e606b033818e086da05d027813809bfe070037c19c09ed6067032018e086ce057027812008ffe07d83a81b40bafe07e03ec1d40daba05a02cc065c80d406603201680ac0540117203501980c805401a0088038018bd81c80d4066032008aee07203501980c8022ba81c80d4066032008ada07203501980c8022b481c80d4066032008a8a07203501980c80229981c80d4066032008a9607203501980c8022,0x11bb1171112810df1096104d10040fbb0f720f290ee00e970e4e0e050dbc0d730d290ce00c970c4e0c050bbc0b730b290adf0a960a4c0a0209b9096f092508db0892084807fe07b4076a072106d8069b065e062105e405a8056c053004f404b8047c0440040403c8038c0350032102bf0250020601bc0172012800de0094004a0000) else (0x50018008001e00e0060020be02000fa07a03601700797c04001f40f407403600f2fc08003f81e80ec06e02f4b80dc03e01800bc05400e9701b807c03001780a804d2e03700c005e02a013003a5806c01e00c005a02a00676038419a0c404e82440992e03700f806002f013003ad007803481980c80480145380dc05e028013c08c00ea701b80bc050027812808d7e04001fc0f407603700fa9c06e02f014009e04a0074e80f403e01e00ec05401a8f017807c02000f806801d1002800c0040011007002220030010004401c00c0045200b005002481180880088f017807c02000f805801d7e04001fc0ec06e02f00fafc08003f81e80dc05e01f58010006102f01700a0020b002000c205e02e01600416004001840bc0580280082c006102f01700b00500105300d8050026812808800c88014006002000880380191002800c00400110060022c008003081700b00500105300d805c028013408800cbb03d80f0077033015806d5806c01e00b20560240062b80dc03e01740b404c00e5b00f806d035019009802cba03d00f00750390190069b20be050027c12c08eef07382e01600a90446f034019e0ca063023bb81bc0cf065031811ddc0de068033c1940c6ca055026811c08c045f403601a00c90630223e81dc0ec07583281551a02d00e803c01b00543009801c0080034015f40be05e02ec15409afe07803bc1d40e60677e02f41740b40560272f81700b7059029812dec0be05c02dc164096d0058028012208e0447b02f81700b7059029bc01a20ce06603201217c0bc05c02c01400408002f81700b00500103e81bc0dc06d83281352403200d0058028012c2009002800c002400dd00d80648318188088ee06f034019e0c6045d280d405a026012c0155809c048023411400c,0x144b13f4139d134612ef1298124111ea1193113d10e6108f10380fe10f8a0f330edc0e850e2e0dd70d800d290cd20c7b0c240bcd0b760b1f0ac80a710a1a09c3096c091508be0867081007b90770072706de0695064c060305ba0571052704dd0494044b040203b90370032702de0295024c020201b9016f012500dc009300490000)))) else (if page < 16 then (if page < 15 then (0x7032aa069425c08403881b807c03001780b401d0007c83841bc0d005a0280109a5039c001fa0e106f03401680a004278030010007d03881b80a003e01800b4041e00c004001c40dc05001f00c005e02d010003b4a0fc05602a00f96980aba508802b00e2049018008002200e8801c4092030014808002200eb4c1100388124060020008803ba083f00f9d041f0078f006002000e206e03400f806002f016808001da503901a80cc06401600a2d3155022005001800b40400110074001fa0f906c02f41680ac054828814008403e01e00814e03901b80bc05a02a014009e02200d805c01c00690037014007c03001780b4040011007002f901a00cf06482e815e0ac055828811c084ce04001b80c205e02d814009e02000d803b3812006e02f014009e030010005c022007aa816105701b80a003e01800bc040011d283b819e0be05a028814009f042013a000fe06e030816c0a004f01f008001d0007f03701840ae05002780f804000ee406802d015e0a5050024411c08400877034019e0be051027c11c084027007b7014008e03e01800bc040011003c780bc05701f00dc05e02000f8046000fe06e030816c0a004b01f0083901a00b405802941400910470213401920b4058028814009104700434a0bb05b82ac1520a604f826c12dfc0ee06a03201680a8022005001a000be05982c01560a70510280081a506f02f81440a004f82381090007083781a00c905a0280109b30d283f41f40ec06e02f0169d08e060b405282100d4066016dc01e008003881b809a02d008e941c20be051027c122084ee07503781b40cf047021e9c06e02f014009e046005fa82d81680b305281d404bc20be05a027c1340960427202d01620af0528244109b00c906082a414009904b7c83841bc0d006082d0109ec0ee07383181620a9052c0017c0bc0548294140040d283f41c20c105f02b41235808e036011006002e00ae806783241880910438122bc06002f81680ac04e00f4a00d003801800a404c0089c01e007203601a00a00317c04001f40e806c02e00f2f008003c81d80d005801c5e010007903b01d00d0038a0030010003e01c00c00417403e01e00ea07203200d2f40fa03e01ec0d405a01d50018008001f00f0060020,0x198318e91885186f180b178116ea16ad1695162415c0155a153515101479142213af12fd125811ce114410ba10300fb00f320eb50e380dbb0d3e0ccf0c5e0bee0b7e0b0e0a9d0a2e09bd095908f50891082b07c70770071a06c3066d061705c1056b051504bf0468041103bc0366030f02b80261020a01b3015c010500ae00570000) else (0x1b30d283e01ea0e4d9869425c0e403700f806002f014803ae00fc07c03c01c808003881b80a0030014eb12d305c410006e03081500a004f008803ae88694058028d284001bc0a003e81c40dc06d034814009e02f01600a002200eaa812c036019c07e03c01800bc05a027008ecc2f812e07802000fa07103701540a002f016803b4a1600a702000dc06a03301900c205e02a014009e0200077020d28380120071028e942000e106f0324140091c441a501600a34a09001600a0021a7434a14e06701b80d406902a014005a01f00769c0d283a0182091026012005188caa81b30d284b80e206e01800bc05a01f00769d0b8833810006e03081500a00200075c01f00f004001f40e206e02800c0051a741c00ce03881478b83f01f00ac03e01c40da069fc07002400f8071028dc01f00f005602000fa0710370140060028f006002b811e071e8470307201fc0e206f03274038b955029c12e037014009e03e01800bc05200ed284b81c80ce037013807c03001780a401d55029c12e03701ac0a004f01f00c005e00efe078033818008003881b807c02f014808003e00ec4617e0b805381e00ee07082b412208003f81dc0e206e02f013c07c030014803ad3030012008003700f806002f014809404000ed2839415006a0335c01e00e404802000e206e028013c07403601800bc058029010003bc01c80ce04802000e206e028013807403601800a404000ed284bc2000e807203841bc0d105402800e206e036813c060028010004401dac42c014e04001b80c2054028013c04000ee06170078039010007d03881b80a0030014f42381955025c0e4037019007c03001780a401d55036612e05601b807c03001780b005200ee061a503f81c40de02de80717035019ad306cc2800c0057020007c03001700b4041ac428208003f81b80a803e010007c01dc0c2e00f004001fc0fa07b03b81c40dc030016f8038019c0c00560278100071037017806002f014003ba084041c207c03c6b10bf027810007f03b01b809e03efe04f010407e02fe0617007802000f2071037014006002dd284001bc0ce04f81c40a2011d906941fa0f9e006701c40a2011aa8171037014006002f01680940400110077802d8100071037014006c03001780b404001100757f0a003d41e00c005602000ea07103701840a805002780d806002d0140082aa05c40dc05001f00c005e020008803bf819c07103780bf8185041e008003881b807c03001780b401dd041ea07c03c01d75885f823c08003f81b80a803e010007c01dfc0f504081d40e2041e2e0fe03901c40de02f8003f81d80dc05e01f008003e01a0076b10bf02000fe076037015009e03ee807172aa04b80dc03e01800bc05a00e,0x1ed51e981e1a1d8f1d021cd01c041b771ad21a1319c71970193e190118671801176716e71669162a15c4157b14f014b4145b13b41329129c11f810f6105c101f0f460e880d950d080c7b0be10b540b080ad60a4909c9092f087e083f07cc0790071006ac067c064005b3050f041a039a035e02d10292020501bc017000f300800000)) else (if page < 17 then (0x70307802000fe07d03c81b80bc05b01f00c005a02000f803b4a0b604001fc0f206e02f01680ac05401f008003e00ed284001820be05982c01520a0d283f41c20c105f02c01520a0f9070830417c0b00548280081a5080030417c0b005482800f8078fe07803901c20de06782040fc06e02080f806002f014808001dfc0f007203841bc0cf06002f815207e03700f806002f010003bc015208003f81b80be03e01800b004001f0076940f807803201680ac05402080e807201cd282b80b40560177802b8082031e806ed0d284b81c806e01f00c005e02d00778039019e0c005702400fe06e02f00c004001fd2850415c08003f81b80bc03e018008003e00ead40ae048007c01fc0cc4455409703c015c06e01f00c005000ecbc1a505d010407a028d283f819c05f00fe9419c0a8014007c01ffc0f007203381800be05d82bc12006e02f008003f5a819c09000f803f3812007102a8147f81e00e40670300152090037017806002000fe9419c0ac016007c01fac42e208003f81b80a803e010007c01dc0c2e00f004001ec0ee06e02800c00519c0a804801c40a2028e06170078032015808003c81b80a0030f004001fc0f206e03381780a003e0187f030017403f00feee078033812005e01f00c004001ff00386942000fc07d03e41d00e407082f81760b805b02a814009f04c823c111a508003e41ec0e406082f817a0bb05be942000e406082f8178091b4c16004001f40c205902b814009e020ddc6c50d282000f2061028013c060020008e220d284400a0030010004401da506f02f813e091e807170d9869425c0e402780f806002f014803ad304400a0030014808002200ee807172aa04b809e03e01800bc05bdc0e405f02c015e0a9052823b4a10007083781a20c906082f416e0a904feee362969823c05e01f008003e00ed283901820b1048e9419e0c105f027fb81c80be05802bc15a0a50476941ea0e407083781a00c10506941ea0e4070830417c0bc05b82b414009f04d00674a0e4070830417c0bb05c02dc15209f04b6941ea0e4070830417c0b80584001fc0f907203601920b805b02a4111fc0f007203041700b705782a411c088d283901760b705782a413e09a048823b4a0be05b82a413e099048823b771b140fe05f027eee36281fc0c205fe8071736285f810007f037017807c0379c04001840bc05c02800f004001d00d0033f81e00e405f02e016e0b005782a411c088e807203601920c604440017c0b80568294140040,0x1c3b1b7a1ac81a641a00199d192c1861179616ff167416371608157b14e4144c140d1380133412f712ad120911ca118e10f710ad102d0fad0f640ee40e670e2b0db80da30cbd0c3f0be80b680adb0a750a38099e093808c5086207d70764072706ea06870623057e04f3048f04110394031602b20273023401b4012a00a000570000) else (if page < 18 then (0xf0072030417c0b005002040ffac43661a50bf02000fe07d03c81b80a804f01f5d107800c4023c0c2fc0f004001fc0fa07903701780a003e01800b75881fc0be054027d001e00e006002000dc06002800f80600290105c01e00e4070034412208003f81b80c0030014e942fc08003f81b80c805e02a012c08e03eb803c01c00d104882000dc06001800b7c01c80e106702bc13c08003f81b80bc030010007801de00e40670278120080037017806002000f003b4a0e105f02bc13ffc0f0072038419c0c105f02bc15207e037017806200ece066013003e00fd283f019c07c00f803ff81e00e4070030417c0af05481fc0dc06002f013c06202000f803b77069410007f03701900bc054028013c07c02000f803bc015c0a904800c7660a801d00d8051b304800e806c010d982b00740360166941c80d005802bc140091aa80f004001b80d005001f00c005e020008803bf81f20f0070837819e0c105f02b815a0a803f01b807c011fe07803901c20c105f02b815008103f01b80be030010007c01dbb8d8a1a509783b01d40e106d834019e0cd06483181820be05d82b815806e03601ac0be03e015008003e00eddc6c509783f81f80ea070833417408003f01b80d806b02f80f805a02afe07803901c20de06082f815208103f01e40dc030017808003e0110077802a010007f037017c06002c014008003e00eddc1a503f817c03fc0c2fc0f807802000fe07d03701a407c037016cb80dc05a02b00f806e03001780b404400ed282e816605a02b00e8067e80f004001fc0fa06e02d015807c03b01800bc05a00eddc6c52d301b80bc03e01780a404a02000f804401da5072038419e0c1048e941fc0f907203841820be05681f80dc05e01780a404001f0077f03c01c80e1067830417c0ae05481f80dc05e018008003e00ee806c50d283900dc05e01f00c005e02d010007c01dfc0f907803901c20cf06082f815207e03700c005e0200077f03c01c80e1067830417c08103f01b80bc030017808003e00ed2839019e0c1057018003e00fd986941f80e405d02b810007f037017807c030014808003e00ed983f01f00ae05402000fe06e02f00f8060028010007c01d0007f03e81b80bc03e01d80cc06002f010007c01da507e83841bc0d0060fc0320150071034dc01e00cc06402a010007d0370140061a507e03e01c80b605702b010007f0370178074030010007c03800eba05702b010007f03e81b80bc03e01980c005802000f803bf41f00f0072038419e0c105f02b815208003700c004000e8003f81d80dc05e01f008003e0160077803901c20cf06082f815c0a904081fc0dc030010007c01da508003f41f20e106082f415207c03c62207e03e01e00e404001b809e030014808002200efe07803901c20ce06082f815e0a903f01b80bc030010003b3817403a00f803f660f8078033815009004001b8074036018008001db3078033815809004001f40dc03a01b00c004000ef006702e815809004001f40dc03a018008001da5080030417c0b305802b4141f00f006702a012008003f81f40dc03e01800a004001f0076941f20e106082f81600ad0507e83841820be05802b4140040,0x23f8239522fb22c9222221e3214b20b320281faa1ef91e621e251d741d381cee1c161b621b261ae91aac1a6f1a18197e18c017f5169815b014cb143413f5135b12d0127911c8112110d7100b0f400e990ddb0d100cac0be00b210a7d0a3309f7097908a007e2072406a705e9056b04c4040603ca0325028001e9018500c700630000) else (0x1bb8d3869b0d986941f80f807202d015c0ac05102000fe06e02f00d0060028011008003e00ef007203841a20cf06082f815c07f010007c01de00ae0540240063e00c8054024010007f03700f8060028010007c01de00e4070833c1820be05702a010207f03700c004001f0076602b00fa071036eee078033010007f037014007c030014008003e00ed283b81c80cf06082f815ffc0f007203841800be03f818004001fee07203781a00cf052823bb81c80e1067829412208ef007483901900a8053f803901800ac04801fc0de05001800a004001ff007683901980ac055eee0d2830012008003f80c005002000fff03c01c80e106702f80fe060010007f1103c015c0310166ee0d986941c80ce05701b807c030014808003fa507e83e41d80e106082f017208cd986942fc08003f81f40f206e02f00fb1103c015c0310145c41e00ce05482400dc05e02780f806002000f804401dfc0f006702b815809e04001b809c03e018008001dc0c1e00ae04801fc0fa06e02f00f8060028008003ba086941fa0e106082f4152078ce057007c01f9c02f00f803f8183c01800ae03f81e40dc05e016808003e00fa003c018007f03c81b80bc03e01800b4041ac01e00ce04882340a201cf007203380fe06fd283f41c80e106082f8161a5077039017c0af048ff03c01de0e405f0180041e00e4070837818209e03f81b80c004e01f00c005e02000f0047c01c80e106f030413c07f03700f806002f016808003c011d2850018009e04000f806002d010007bc018009e04802000dc03e01800bc04001efe07803901c00c105f02c015e0a004f8247c01c80e004802000dc06002f013c060020,0x130511dc1145110910650fa70f6b0ec40e6d0df00d9a0d440cfb0c640c1b0b9b0b1e0adf0a4509d409560917086507c1071a06b40685065605bc053104d8049c044503fb03a502da021c019e0114008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1192 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3886 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x400000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002000000000000000000000000000000000000000001100001000000000001050040000000180004000400000000011010580004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3887 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3887 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3887 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3887 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3887 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3887 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3887 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3887 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3887 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3887 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3887 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3887 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3887 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3887 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3887 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3887 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3887 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3887 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 40, refAt (1152+i.val)<3887 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1192) : refAt i<3887 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3887, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1192) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3887, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1192
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b7004bc2174012f0091004bc0bb4012f022d004bc165c012f02790399402060abe0081817480206085e0081817380206078a008182348020608ea008183bd802060b4a008182da802060996008181ce8020609ce008181cc802060b06008182bc802060ada008182b2802060b36008182b0802060a8600818184802060946008182a6802060aea008182bf80206071a008182a2802060b12008180c0802060b460081841f8020610b6008181c28020601020097804b804ee0276013f809f81ec2030302e900c0c0b9c0303003300c0c00c40fd1009782af8025e05d2009782178025e09ee009784888025e072e009782348025e0802009782568025e070a009783bd8025e0b4a009782da8025e0996009781ce8025e09ce009781cc8025e0b06009782bc8025e107e0097804b806060cca0181819a8060611060181803880606072a018180de8224a012f08e7044840206070a008182af8020610b600818184802060ef6008182d2802060b6a0081826580206073a008182348020608ea008182a6802060aea008182bf80206071a008182a2802060b120081841f8020605ce008182918020600e60081842080206012e008184218020606ca0081842b8020608d60081809d80206027e0081829e802060f62008181f78168a006f090d001bc20fc006f055f001bc1dec006f05b1001bc11d4006f0469001bc0ba4006f02e7001bc24c4006f093f001bc2504006f08ad001bc00dc0103008100c0c05040303056f00c0c0c9c0303057900c0c00c40303058300c0c1f440303039900c0c0e7409cd008182af8020608d20081817480206085e0081801b802060cca00818156802061172008184a08020612960081825e8020608020081825680206129a0081840e802060a76008180618020605da00818175802060e3e0081845280206107e008183bd802060b620081823a802060a9a0081817380206128e008180d180206080e008181ce802060996008183b4802060ece00818206802060062008183fe802060252008180c08020602ae008180d48020602960081849480206025e0081808580206021e008182d780206089a008182d580206006a008180b2802060b8200818372802060572008180c48020603320081835680206117e0081838480206049a00818235802060102053582be814d60f720535806581612081b00c30206c231c1151040780618101e05d6040782348101e08ea040782a68101e09ce040784628101e0732040784548101e1156040782c18101e0ffa040782358101e00ce040780d48101e0afa0407836b8101e00f206d480d1c252c0347055f00d1c0ba4034704bd00d1c24f40347083f00d1c1dec034705b100d1c10bc0347040100d1c11d40347046900d1c0b9c0347035500d1c15bc034702f500d1c0c9c0347035b00d1c0d640347057900d1c00c40347012900d1c160c0347039900d1c139c0347084d00d1c0e74034707b900d1c052c0347004700d1c037c034702d900d1c04bc0347058500d1c16bc0347024d00d1c1ab40347040700d1c08fc0347046f00d1c12cc0347040d00d1c09cc0cd5003782af800de12820037841f800de0ef6003782d8800de05d200378200800de08ea00378234800de05ce003780f4800de006e01a380a08068e027201a3809e8068e0ade01a3819b8068e0e6201a382bc8068e073a01a382c18068e09ce0398801bc157c006f08b9001bc2504006f08dd001bc12f4006f0469001bc0ba4006f0401001bc12b4006f094d001bc2074006f053b001bc030c006f071f001bc2294006f0897001b4030e014a00c380558030e015a00c381a68030e08d6034a801bc157c006f053b001bc0aa4006f02e7001bc0ba4006f01e9001bc2374006f094f001bc0e74006f04cb001bc1d9c006f0769001bc0bac006f083f001bc0f14006f077b001bc11d4006f00370061c1f74018701570061c068c018701b30061c24a40187010b0061c043c0187086f0061c21ac018707f10061c2304018708bd0061c17c40cfd003782af800de055200378173800de05d2003780f4800de11ba003784a7800de073a00378265800de0ed20037841f800de085e003781e2800de08d20037823a800de0ae2003782b4800de0b3a003782b1800de08020037801b8030e008e00c380148030e026600c381b88030e01c600c38061814d60a92053580a5814d602ae077e81b8c20fc06e3055f01b8c11a406e3047501b8c153406e3057501b8c0ba406e3040101b8c0dc40a6b0587029ac14d40b8b039902e2c150c0b8b077f02e2c019c0b8b01a903c54011e05ea0047807180d3a006f055f001bc0aa4006f02e7001bc0ba4006f01e9001bc2374006f094f001bc0e74006f04cb001bc1d9c006f0769001bc1dec006f05b1001bc1004006f03c5001bc11a4006f087f001bc00a4006f05c5001bc055c006f01b3001bc1bdc006f06ed001bc24a4006f0049001bc011c006f010b001bc043c006f0731001bc00dc0a21002982af800a6055200298173800a605d2002980f4800a611ba002984a7800a6073a00298265800a60ece002983b4800a605d6002981a0800a605e600298437800a6113a00298453800a6125200298235800a611ae002980d3800a6113e002983a2800a60dbe00298014821f20b8b083f02e2c157c0b8b077b02e2c16c40b8b02e902e2c10040b8b046902e2c0b9c0b8b003302e2c04cc0b8b014b02e2c04840b8b073102e2c16ac0b8b02d702e2c06140b8b004902e2c09040b8b06f702e2c171412a302bd0356421fe11ba087f82af821fe05ce087f8174821fe03d2087f841f821fe0ef6087f82d8821fe08ea087f8234821fe06aa087f82b7821fe05ea087f819b821fe0af2087f806f821fe0066087f8099821fe0b06087f82c2821fe0732087f8426821fe0296087f8090821fe0b56087f8120821fe0d5a087f8125821fe0b1a087f8085821fa129f046904a7c11d4129f054d04a7c15d4129f057f04a7c0ba4129f042f04a7c0b9c129f03c504a7c139c129f08c504a7c0e64129d) (ReplayFast.packedGroup 3 0x13b81ca804ee0b4e013b8388804ee0f3a013b8159804ee00fa013b8041804ee05da013b81b2804ee0b26013b810b804ee04de04ea804bc0dec012f055f004bc243c012f0309004bc20fc012f0073004bc1dec012f0469004bc11d4012f054d004bc15d4012f057f004bc0e34012f0545004bc1624012f05a5004bc16d4012f04cb004bc0e74012f04e7004bc0e64012f0583004bc15e4012f0181004bc168c012f0591004bc16cc012f02e9004bc10bc012f02e7004bc0f14012f056d004bc1594012f059b004bc0aa4012f01e9004bc20a4012f07e9004bc14b4012f01f9004bc1cbc012f0135004bc19dc012f01c1004bc06fc012f02ab004bc24d4012f0395004bc169c012f06f1004bc1e74012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9782da8025e0996009781ce8025e09ce009781cc8025e0b06009782bc8025e0302009782d18025e0b22009782d98025e05d2009782178025e05ce009781e28025e0ada009782b28025e0b360097804b804ee0cca013b819a804ee103e013b8095804ee000e013b8105804ee028a013b833b804ee05ca013b80e0804ee037e013b8153804ee1272) (ReplayFast.packedGroup 1 0x9781ba8025e0abe009784878025e06120097841f8025e00e6009783bd8025e08d20097823a8025e0a9a009782ba8025e0afe009781c68025e0a8a009782c48025e0b4a))))
def a0 : List (Nat × Nat) := [(20,0x1b307e03e01e00e405702a412008003f81b807c02f016008003e00e), (27,0xfe07803901c20be03f818004001f), (35,0x1900ae04801c40a202e), (64,0x3f81e00e4070833817c0af04801f804001f), (75,0x17009604a01fc0f007703901c20cc06402f815e08e03f01b80a0041), (97,0x1b305701fc07e01f), (192,0x188834a065), (440,0xe060f006402000fe06e02400f806002f016808003e00e), (515,0x37706cc34a0fc07c039015c0a804001fc0dc030017808003e00e), (1191,0x37706cc34a0fc07c039015c0ac04001fc0dc030014008003e00e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9809f800260276000981528002605d2000982178002605ce000981e28002608d20009823a800260ada000982b2800260b36000982b0800260a860009828b8002603320009845c8002606120009825e80026107e000982a6800260aea000982bf80026071a000982a2800260b12000980c0800260b46000983c3800261162000981ca8002611920009844d8002609520009829d80026001201a3827e8068e014e01a3823580d920013083f0004c157c0013077b0004c1694001305b50004c132c0013039d0004c139c001303990004c160c001305790004c0aa4001307e90004c0ba40013042f0004c0b9c001303c50004c11a4001304750004c15b4001305650004c166c001305610004c150c001300810004c0d74001305170004c0a940013013f0004c04ec001301990004c1534001305750004c15fc0013038d0004c1514001305890004c0604001305a30004c1e1c001308b10004c22e4001303090004c12f4001303950004c23240013089b0004c0e5c001301330004c22d4001301e90004c1004001308670004c0194001301570004c1dbc001308330004c052c0013072f0004c0dd4001302c30004c04840013037b0004c1ec4001305a90004c0b5c001300490004c0904001308cb0004c18d4001306ad0004c1a14001308cd0004c0af40013053f0004c162c0013000900d1c0f9c0b710199825e806660abe019983bd806660b4a019982da806660996019981ce8066609ce019981cc806660b06019982bc8066606ba0199809f80666107e019982348066608ea019982a6806660aea019982bf80666071a019982a2806660b12019980c0806660b46019983c38066605d2019982178066605ce019981e2806660ada019982b2806660b3601998291806660fa6019983d18066612760199843880666066a0199843981f12027f083f009fc01a4125d013b82af804ee0ef6013b82d2804ee0b6a013b8234804ee08ea013b82a6804ee0aea013b82bf804ee071a013b82a2804ee06ba013b81c2804ee012e013b842d804ee05d2013b8217804ee05ce013b81e2804ee0996013b81ce804ee09ce013b81cc804ee0b06013b82bc804ee0ada013b82b2804ee0b36013b82b0804ee0a86013b828b804ee107e013b82c4804ee0302013b82d1804ee0f0e013b809d804fe0cca013f819a804fe116e013f81ca804fe0252013f809f806660e3201998254806660a76019984968066609fa019980538066608d60364809fc0e14027f055f009fc216c027f02e9009fc10bc027f02e7009fc0f14027f0469009fc11d4027f077b009fc1694027f05b5009fc132c027f039d009fc139c027f0399009fc160c027f0579009fc15b4027f0565009fc166c027f0561009fc150c027f035d009fc145c027f083f009fc1534027f0575009fc15fc027f038d009fc1514027f0589009fc0604027f05a3009fc1e1c027f0309009fc2104027f00d9009fc13f4027f00a7009fc20cc027f0365009fc0334027f014f009fc11ac027f06e3009fc0524027f053b009fc0af4027f03fb009fc0b64027f04a9009fc16b4027f028b009fc081409c1013b82af804ee08d2013b8174804ee0802013b8256804ee091e013b8217804ee05ce013b81e2804ee08ea013b83bd804ee0b4a013b82da804ee0996013b81ce804ee09ce013b81cc804ee0b06013b82bc804ee0ada013b82b2804ee0b36013b82b0804ee0a86013b828b804ee107e013b82a6804ee0aea013b82bf804ee071a013b82a2804ee0b12013b80c0804ee0b46013b83c3804ee0552013b83f4804ee1166013b827e804ee014e013b81b2804ee0436013b8235804ee0a76013b827c804ee102e013b831f804ee1046013b811a804ee0612013b81cb804ee0952013b806c804ee0ec2013b8099804ee1076013b83cc804ee019a013b80a4804ee0506013b8374804ee07e605a8804bc157c012f085b004bc0ba4012f042f004bc0b9c012f03c5004bc11a4012f0475004bc132c012f039d004bc139c012f0399004bc160c012f0579004bc15b4012f0565004bc166c012f0561004bc150c012f0517004bc1dec012f083f004bc1624012f0181004bc168c012f0787004bc0a94012f0523004bc1e8c012f0869004bc2094012f08b3004bc019c012f07e9004bc20bc012f07c9004bc14ec012f0789029e402060abe008182348020608ea008182a6802060aea008182bf80206071a008182a2802060b12008183bd802060b4a008182da802060996008181ce8020609ce008181cc802060b06008182bc802060302008182d18020605d2008182178020605ce008181e2802060ada008182b2802060b36008182b0802060a860081815280206107e0081820080206121e00818184802060946008180408025e097a0097826d8025e12820097849e8025e0a46009781618025e04b20097812e8025e00e6009781ba8025e1066009780218025e00c6009780a78025e012e013b809d804fe0cca013f819a804fe103e013f8095804fe000e013f8108804fe0416013f8107804fe0cee013f8153804fe0e22013f8159804fe00fa013f8041804fe06ca013f82c9804fe03ee013f80fa804fe082e013f823b804fe0b52013f8237804fe0a82013f81fb804fe049e013f8355804fe0b6e013f8357804fe0d4e013f8223804fe053e013f826b804fe0c42013f811781a620277037b009dc157c0277090f009dc0c240277083f009dc250402770523009dc01cc027702e9009dc10bc02770401009dc136c027702e7009dc0f1402770469009dc11d40277077b009dc1694027705b5009dc132c0277039d009dc139c02770399009dc160c02770579009dc15b402770565009dc166c027702a9009dc07a402770829009dc1fa40277052d009dc07fc027701f9009dc04d402770677009dc0aac027706f1009dc0adc0277085d009dc024402770209009dc081c02770597009dc11dc0277046f009dc105c02770247009dc19ec0277072b009dc1abc0277071d009dc10ec02770629009dc1114027701e3009dc08640991) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x982c1800260af2000982b6800260aca000982cd800260ac2000982a1800260302000982d1800260102000981ae800260f0e0009828b80026027e0009809d80026097a000980cc80026091e000982568002611720009818480026001200a783328029e01be00a7827e8029e014e00e381b28038e08d600e3829d8038e09f200e3840e8038e100200e381618038e04ba00e3810f8038e106600e384518038e029e00e380a28038e119e08ae806fc002401bf0335006fc157c01bf0469006fc0ba401bf042f006fc199401bf0081006fc1dec01bf05a5006fc16d401bf04cb006fc0e7401bf04e7006fc0e6401bf0583006fc15e401bf035d006fc04fc01bf013b006fc0a9401bf02e7006fc0f1401bf0475006fc15b401bf0565006fc166c01bf0561006fc150c01bf0517006fc066401bf08b9006fc0c2401bf0401006fc12b401bf04bd006fc20fc01bf054d006fc15d401bf057f006fc0e3401bf0545006fc162401bf0181006fc168c01bf0787006fc234401bf08bb006fc0e5401bf08cf006fc04a401bf08d3006fc0b0c01bf00df0071c038c034708a500d1c20740347037b00d1c0dd40347039700d1c14ec034707fd00d1c055c0347014b00d1c04bc034707b100d1c16b4034702d300d1c00d40347024d00d1c1ab4034702b900d1c08fc034705c100d1c0f640b1d000982af800260102000983bd800260b4a000982da800260996000981ce8002609ce000981cc800260b06000982bc8002606ba) (ReplayFast.packedGroup 2 0x26054a0009848680026107e000982af8002608d20009823a800260a9a000982ba800260afe0009817480026085e000982008002605ce000981e2800260ef60009801b800260b4a000981c6800260b6a000982a2800260996000982c480026073a00098273800260732))))
def a1 : List (Nat × Nat) := [(4,0x7f03c01c80e105f018004001f), (75,0x3a01b141fc0f007203381800ae02780bc04001f), (159,0x62207802b806202f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe382008038e0a8e00e381788038e098e00e3825d81cda010300090040c24340103083f0040c157c010304690040c11d40103054d0040c15d40103057f0040c1dec010305b10040c0ba40103042f0040c10040103090f0040c020401c7031d0071c0e1c01c705590071c130c01c705450071c139c01c705890071c0e6401c7055b0071c160c01c705790071c060401c707d10071c029c01c702af0071c13dc01c705230071c13cc01c700370071c155401c707490071c0b0c01c700e300a9c199402a7032f00a9c082c02a7020f00a9c19dc02a7013b00a9c056402a708f500a9c025402a7009900a9c0dac02a7036300a9c07dc02a701f500a9c11dc02a7046f00a9c093c02a701e50355404ee0586013b82af804ee0ef6013b82d8804ee107e013b8234804ee08ea013b82a6804ee0aea013b82bf804ee070e013b82a2804ee0b12013b82ad804ee0ab2013b8273804ee0732013b82c1804ee0af2013b80c0804ee0fa2013b80a2804ee0256013b8092804ee06e6013b82d5804ee04ae013b8226804ee06f2013b824a816ba01c702c30071c157c01c702e90071c10bc01c704010071c130c01c700a70071c13dc01c705230071c0abc01c702e70071c0f1401c704690071c11d401c705590071c139c01c703990071c160c01c705790071c15b401c705650071c166c01c7077b0071c16c401c7083f0071c153401c705750071c15fc01c703870071c151401c705890071c156c01c701810071c1f4401c7090f0071c0c0c01c702a90071c07fc01c701f90071c1fa401c706770071c037c01c7014f0071c056401c700e3009dc1c0402770707009dc02440277005b009dc13b4027703b703624038e080200e382178038e098600e3804a8038e013200e381b58038e06c600e381048038e040e00e3823b8038e08de00e380ee8038e048e067a806fc0b0c01bf055f006fc11a401bf0475006fc153401bf0575006fc15fc01bf0387006fc151401bf0589006fc156c01bf083f006fc1dec01bf05b1006fc0ba401bf0401006fc051401bf0147006fc1cbc01bf0131006fc0de401bf0731006fc095c01bf012301b9400de0abe00378234800de08ea003782a6800de0aea003782bf800de070e003782a2800de0ab200378406800da014f02e90053c10bc014f04690053c20a4014f081f0332402060abe0081848780206107e008183bd802060b620081817480206085e008182008020605ce008181e28020608ea008182348020611d2008182cf8020609ca00818178802060aca0081847d802060ada008182bc802060b06008181cc8020609ce008181ce80206007e0081825e8020609b6008184a080206127a008182918020605860081812c8020604ba0081818b80206062a008180038020600e6008183e8802060f660081801881fda000f055f0003c0ba4000f042f0003c0b9c000f03c50003c167c000f090f0003c0bc4000f08fb0003c11a4000f04750003c15c4000f05690003c1684000f083f0003c053c000f01530003c0204000f06650003c0c2c000f081f0003c04ac000f00070053c082c014f06c50053c19dc014f000d0053c0a9c014f04ed0053c020c0e21008180aa80206029e0081847d80206107e008182af8020605d200818154802061052008183fb8020603f20081809a80206001e0081833b802060d8a0081815580206000a0081837880206012204ec8039c20fc00e7055f0039c1dec00e702e70039c051400e7072f0039c125400e703eb0039c04ac00e7012303b1400fe0abe003f8234800fe08ea003f8174800fe085e003f8173800fe078a003f82cf800fe0aca003f82b6800fe0af2003f82c1800fe0732003f82b8800fe0ad2003f82d0800fe0ac2003f82a1800fe11f6003f818d800fe09ca003f818c800fe1226003f8286800fe11ee08ec8004c20fc0013055f0004c11a4001304750004c1534001305750004c15fc0013077b0004c16c4001302e90004c10bc001302e70004c0f1400130009001fc0e4c007f0387001fc1564007f0545001fc139c007f08c5001fc1624007f0399001fc156c007f0583001fc15e4007f056d001fc0604007f0565001fc1f44007f059b001fc1584007f0543001fc00fc00e7056f0039c02b400e705170039c04fc00e708250039c019c00e707b7042f400fe0abe003f8174800fe085e003f8173800fe078a003f8234800fe08ea003f8004800fe0ab2003f8273800fe0732003f82c1800fe0af2003f82b6800fe0aca003f82cd800fe0ac2003f82a1800fe0726003f8462800fe0a9a003f82ba800fe0afe003f81c3800fe0a8a003f8486800fe107e003f8487800fe0606003f8251800fe0102003f84a0800fe0a46003f8279800fe013a003f8039800fe104a003f8499800fe005a003f8058800fe0e02003f8383800fe007e00a780418029e0db600a781df813b20103055f0040c0ba40103042f0040c0b9c010303c50040c11a4010304750040c0024010305590040c139c010303990040c160c010305790040c15b4010305650040c166c010305610040c150c0103090d0040c243c010303030040c128c0103077b0040c16c40103083f0040c1534010305750040c15fc010303870040c1514010305890040c156c010303930040c0604010307d10040c2314010305550040c00dc010300810053c01c4014f08e10197402060ab200818273802060abe008182348020608ea008182a6802060aea008182bf802060aaa008183bd802060b620081841f80206070e008182a2802060b12008182ad802060732008182c1802060af2008180c0802060fa2008184628020610820081848080206014a0081805580206036a008180db8020606d6008181b1802060722008181c78020608d6079c801bc0c0c006f055f001bc1dec006f05b1001bc20fc006f0469001bc11d4006f054d001bc15d4006f057f001bc0e1c006f0545001bc1624006f055b001bc0e4c006f0559001bc139c006f0399001bc160c006f0579001bc0604006f07d1001bc148c006f04f3001bc01cc1201) (ReplayFast.packedGroup 3 0x1bf82d8806fe05d201bf8217806fe05ce01bf81e2806fe0a4601bf83e9806fe037601bf80cc806fe0b3e01bf818d806fe0b4201bf8187806fe063201bf82b2806fe0ac201bf83d1806fe0ada01bf82a1806fe02a601bf82bc806fe09c601bf82c1806fe073201bf8273806fe11ee01bf81ce806fe034601bf8186806fe0fee01bf8018806fe0f6e01bf8068806fe02ae01bf80d4806fe0f8e078280d1c157c0347046900d1c11d4034702e900d1c10bc034702e700d1c0f140347059f00d1c15940347056d00d1c15e40347058300d1c0e64034704e700d1c0e740347083f00d1c1e3c120d0199817480666085e019982008066608d201998250806660976073680a9c2414061d00e381748038e085e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57f00e0c0ba40383042f00e0c0b9c038303c500e0c139c0383039900e0c160c0383057900e0c15b40383056f00e0c1fa40383083300e0c15940383075b00e0c03340383059b00e0c15840383077100e0c150c0383054500e0c127c0383080d00e0c1d1c0dd101bf8489806fe107e01bf82af806fe08d201bf823a806fe0ae201bf82b4806fe0ef6) (ReplayFast.packedGroup 0 0x383046900e0c11d40383054d00e0c15d40383))))
def a2 : List (Nat × Nat) := [(3,0x2e20f0077039017c0af04f02380a004d024810404001e), (4,0x3f81e00e405f018004001f), (27,0x1fc0f0072038018009003f818009e020), (31,0x1e00e4070833815e09e03f808003c011), (57,0x2e00f004001fc0dc0500268124060011), (64,0x7f03c01c80be05781fc0c0020), (83,0x6941dc0e405f02c015e08e), (111,0x5c01e00e0068833c10006e03000c005a011), (113,0x6941c20be048023803c010), (157,0x5c01e00e4070034419e08003f8180060029), (169,0x3c01800ae04f024010006e01f00c004001e), (204,0x1a507082f813e08e), (209,0x78030013c08003700f806002f016808003c00e), (223,0xfe07803b81c80e1067030017c0ae03f80c004001e), (224,0xddc1a505702400fe06e028013c07c030014008002200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5381868014e06420053818f8014e0952005382b28014e0ac20053829d8014e0ada005382a18014e0af2005382718014e0b06005381cc8014e09ce0053847e8014e073a005380d481dfa008b055f0022c0b9c008b02e90022c07a4008b02a90022c0dd4008b09130022c11a4008b04750022c1534008b05750022c15fc008b03790022c0a6c008b061b0022c12ec008b008f0022c011400a705530029c155400a702ff0029c160c00a704e70029c15e400a7010d01ce401160976004580478011605520045848980116107e004582af8011605d2004582178011605ce004581e28011608d20045823a801160ae2004582b4801160b3a004582b1801160802004580c480116073a00458265801160212004580228014e05ea005382a48014e0fce005383bf8014e02ae005380a38014e0f42005380998014e0f4e01f68022c157c008b02a90022c0624008b039d0022c0b9c008b02e90022c07a4008b083f0022c10bc008b03c50022c0434008b05790022c011400a703370029c0f6400a7059b0029c1fdc00a701330029c051c00a7014f0029c055c00a706c70029c014c0ded03d9826580f66055203d982af80f6608d203d9817480f66080203d9825680f66107e03d982b080f66038203d982a180f660ece03d983c980f6611a603d9814980f66028e033f809981fd2066f083f019bc157c066f02e9019bc10bc066f02e7019bc0f14066f0475019bc11a4066f04d9019bc15cc066f0337019fc150c067f0565019fc04cc067f059b019fc051c067f014f03b0401160552004582af801160312004581ce80116021a004582bc801160996004581738011605d2004580f48011608d20045820080116095a0045824780116107e0045821780116078a004583b48011605220045838d8011603ee0045811a801160af6004580ce801160382004582cd801160fee004583d080116008a033f80ab81bda0383058300e0c0e640383055f00e0c0b9c038302e900e0c07a4038302a900e0c20fc0383077b00e0c15840383077100e0c150c038308f700e0c1e4c038308d300e0c2114038307a100e0c211c038303eb00e0c1d8c0383026300e0c12540b09019d841f806760abe019d817480676085e019d817380676078a019d823a8067608d2019d826c806760ae6019d819b806760a86019d82b2806760f42019d82cd80676029e07608086c157c021b02e90086c10bc021b02e70086c0f14021b04750086c11a4021b056d0086c20cc021b05650086c0194021b059b0086c217c021b056102a1404260abe01098154804260312010981ce8042609960109825d8042605ce010981748042603d2010982348042608020109825680426107e0109821780426078a0109823a804260ae2010982b4804260b3a010982b18042609aa0109845280426103a0109838f804260a76010983b4804260ece010983ea80426029e010980ab8042603660109849480426021a010980848067610d6019d837b80676033a01c182a4807060efe07e680cec1344033b005303634062605d2018982178062605ce018981e28062608ea018982348062609ce018980e0806260732018982a3806260b06018982b0806260af2018982cd806260ada05648047c157c011f02e70047c0ba4011f01e90047c0aa4011f04690047c1004011f04ad0047c244c011f083f0047c0b0c011f08530047c2294011f081d0047c1c7c011f053b0047c0dec011f04e70047c0e74011f04cb0047c1da4011f07670047c0efc011f05530047c14cc011f033f0047c160c011f05430047c04cc011f05790047c217c011f01570047c0674011f01a90047c052c011f08c30047c222c011f008f00c4c062407b306fb01ecc05cc0dc903bf827380efe073a03bf841f80efe01b203bf847b8248206f7083f01bdc157c06f7046901bdc11d406f7054d01bdc15d406f7057f01bdc0ba406f7042f01bdc0b9c06f703c501bdc0e6406f7055501bdc160c06f700d901bdc15e406f7054701bdc15b406f7056101bdc15940b35037981ba80de61226037982af80de603320379807180de6061e0379818c80de6061a0379800b80de6121203798166823aa06eb055f01bac11a406eb02e901bac100406eb04ad01bac123c06eb091301bac20fc06eb047501bac153406eb042f01bac0b9c06eb03c501bac0b9406eb01b501bac06dc06eb04e501bac23fc06eb04d501bac1cb406eb019901bac0b0c06eb029b01bac093c06eb028301bac199406eb080101bac084406eb020f01bac083406eb022d01bac132c06eb039d01bac139c06eb039901bac160c06eb057901bac15b406eb056f01bac159406eb00a301bac02a406eb059b01bac15dc06eb057d01bac11ac06eb021d01bac14ec06eb04b101bac164c06eb01df040d40a0e08d20283817480a0e08020283825680a0e091e0283823a80a0e0a9a0283838d80a0e03fa028380f180a0e0996028381ce80a0e09ce028381cc80a0e0b06028382bc80a0e0ade0283805180a0e0152028382bb80a0e0afa0283811980a0e1032028380eb8144a049f04690127c0ba4049f04010127c12b4049f048f0127c11d4049f054d0127c15d4049f057f0127c10bc049f02e70127c0f14049f01f70127c1994049f08010127c0844049f020f0127c0834049f02050127c08b4049f04cb0127c0e74049f04e70127c0e64049f05830127c15e4049f056d0127c1594049f059b0127c1584049f05550127c085c0a8d022d83b4808b612560766810bc0ba4042f02e7010bc00c4042f042f010bc0f14042f077b010bc11d4042f0469010bc15b4042f056f010bc20cc042f0565010bc0194042f00cd010bc166c042f06ed010bc1ff4042f0561010bc00d4042f053d010bc150c042f0705010bc1f2c0c1502058199808161256033080fbc11a403ef02e900fbc100403ef04ad00fbc123c03ef047500fbc153403ef057500fbc15fc03ef02a900fbc1c6c03ef01e300fbc132c03ef039d00fbc139c03ef01f500fbc07040aa901f58183807d6112a030480f1c247c0ed1) (ReplayFast.packedGroup 3 0x5381748014e03d2005382348014e0802005382568014e08ea005382b78014e066e005382bc8014e06b6005382c18014e05220053843c8014e0732005381418014e09ce005380ce80e72002f0913000bc157c002f02e9000bc10bc002f02e7000bc0f14002f0475000bc11a4002f059f000bc0c6c002f030f000bc0c64002f02f1000bc1594002f00170029c15b400a708eb0029c15e400a708f70029c0e640b05004582af8011605ce004581748011603d2004581ba8011608d20045820080116095a004582478011612260045841f8011608ea004582b8801160ad20045821780116078a004580228014e1046005383968014e12220053843b8014e0b3e0053818d8014e0b42005381878014e0632))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10983b48042605220109843c804260e360109814180426046a010982bd8042606760109841980426029e07a08047c11a4011f02e90047c1004011f04ad0047c123c011f04750047c1534011f05770047c15f4011f021b0047c11ac011f08190047c14ec011f01d70047c13e4011f04b10047c08cc0e35005382af8014e03320053814d8014e05ce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1098047804260b06010981cc8042609ce010981ce804260996010980cc804260536010981738042605d2010980f48042608d20109820080426095a0109824780426107e) (ReplayFast.packedGroup 0 0x10982af8042600a601098051804260152))))))
def a3 : List (Nat × Nat) := [(11,0x3c01c80ce057027812008003f80c004001e), (34,0xf0072038419c0c105f02b815207f01f00c004001e), (41,0xf007203841820be05702a413e08003f81b80a003f01800b8040011), (71,0xcbc1a507203841820be054827c074036), (132,0xf007203841820be05702a413e08003f81f00dc05001f80c0040011), (134,0x38198881e00ae037014007c030014008002200e), (196,0x6ee0d282b812007f037014009e03e01800a004000e), (206,0x70307802b815808003c81b80a0030017008002200e), (224,0x1c0ccbe5a607803841a20a904001fc0f206e028013c07c030017808002200e), (241,0x3a086941c20c105e82a40f8078), (250,0x34a100070830417a0a904801f00f0010), (258,0x6941d80e106082f01720a804601f00f0028), (267,0x188834a0e405701f00f006e028013c07c030014808002200e), (278,0xe821a507603841820bc05c82300f8078), (295,0x6942000e407083381820be05882b812007f03e01e00dc05001f00c004000e), (411,0x7802b815808003e81b80a0030017008002200e), (415,0x6942000de05001f40e206e03681a40a004f01780a002200e), (442,0x7803901c20ce06082f815c08103f80c004001e), (445,0x6b00780338120051), (479,0xd620f005702400fe07d03701500a204f01f00c005000e), (492,0x70332f96981e00e106f03441820a904001fc0fa06e028013c07c030017808002200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd825d800361226000d80848003200770469001dc0ba400770401001dc12b40077048f001dc10bc007702e7001dc0f1400770475001dc15c400770569001dc1674007702f5001dc151c007700a3001dc02a4007704ff001dc2364007702f7001dc08c40077053b001dc13e400770801001dc0874007704b1001dc1654007701df040d400360abe000d80cc800360536000d825d8003608d2000d817480036085e000d833280036055a000d820080036095a000d8247800360062000d8051800360152000d80008003611b6000d819480036025e000d829d8003605c6000d827c800360952000d810f820020003055f0000c11a4000302e90000c1004000304ad0000c20fc000302e70000c0f14000304750000c1f040003014f0000c055c000308330000c1b74000306c70000c1db4000304a50000c15e40003057b0000c00ec000300010006c000c001b05510006c11ac001b06f30006c14ec001b053d0006c0eac001b04f90006c0f3c001b04b70006c1794001b000d02c2404be08d2012f8174804be085e012f8332804be0802012f8256804be091e012f823a804be0ae2012f8173804be078a012f82b5804be0656012f846d804be0652012f8199804be0b36012f8118804be0a76012f8148804be0c7e012f810e804be0962012f82c9804be03be081a8018c157c006304690018c0ba40063042f0018c1994006302ad0018c20fc006302e70018c0f140063077b0018c11d4006303550018c13640063056f0018c15cc006303270018c150c006305790018c1594006300310097c160c025f059b0097c0e64025f04e90097c139c025f08f70097c0334025f014f0097c0e74025f06e30097c1ba4025f07b90097c13d4025f01450097c051c025f03fb0097c0fcc025f0609035c404260abe010982348042605d20109820080426095a0109848980426107e010981618042601b20109840e804260e3e0109817a804260a7601098051804260152088c8068c157c01a303750068c005c01a301990068c0a6c01a304bb0068c011401a304690068c0ba401a304010068c12b401a309130068c20fc01a304750068c153401a305750068c15fc01a3077b0068c16c401a302e70068c03440213037d0084c1554021303530084c0bfc0213032d0084c1f34021304e70084c00c4021300410084c055c021301a90084c0e74021302c30084c22940213081d0084c1c7c021303830084c14ec021303810084c24a4021301290084c052c0213012f0084c16bc0213044d0084c16ac021300350084c0594021306e50084c1704021303e50084c0f5c021305f70389403460abe00d182348034605d200d18217803460cca00d1815680346122600d1817380346078a00d1823a803460ae200d182b4803460b3a00d182b1803460ef600d182d88034600a600d180848034605ea00d182a3803460a9200d18180803460fce00d182b080346006200d182cd803460aca00d182b6803460af200d182c180346073200d182738034611ee00d181ce803460f6e00d18068807de035201f78371807de11e206e88084c014c0213055f0084c11a4021302e90084c1004021304ad0084c244c0213083f0084c11d4021305710084c10bc021302e70084c0f140213010900fbc010403ef056b00fbc07dc061b059b0186c1584061b05430186c1e4c061b08d30186c051c061b07dd0186c0a4c067d0041841f801060abe00418173801060506004180a2801060082030d801e80c360dba030d803281bb20507014f0141c055c050706dd0141c00ec0dd9024f82af8093e08d2024f81748093e0802024f82568093e107e024f84528093e103a024f838f8093e0a76024f83fd8093e02ae07fc80fbc244c03ef005300fbc042403ef055f00fbc11a403ef02e900fbc10bc03ef066500fbc0ab403ef040100fbc12b403ef048f00fbc20fc03ef047500fbc15c403ef02e700fbc0f1403ef077b00fbc15ac03ef033300fbc166c03ef029100fbc220403ef08a500fbc158403ef024f00fbc150c03ef079300fbc234c03ef014700fbc0b5403ef03eb00fbc048403ef07bd00fbc1d8c03ef03fd037b40426107e010982af8042605d2010982178042605ce010981e28042608ea010982348042606aa0109826c804260ade010982b980426064e010982a1804260af2010982b2804260062010982c1804260b36010981cc8042609d20109847b80426019a010980d2804260dc60109847881ba200a7055f0029c11a400a702e90029c100400a704ad0029c244c00a7083f0029c10bc00a702e70029c0f1400a704750029c15c400a705690029c167400a705630029c1dec00a705b10029c0b0c00a708490029c214c00a7037b0029c036400a708a50029c207400a7071f0029c00c400a704e70029c23dc00a702f50029c152400a703070029c14ec00a703050029c0e7400a709290029c06a40f6d004582af8011608d2004581748011608020045825680116091e0045821780116008a00538029804261046010983968042612220109843b80426061e0109825480426014601098054804260a76010981898042608d603108029c011400a7055f0029c0b9c00a702e90029c07a400a703750029c11a400a704010029c12b400a709130029c20fc00a700170029c12ec00a701990029c0a6c00a701090029c014c03ef02c300fbc036403ef08a500fbc207403ef035300fbc0e0c03ef053b00fbc028c03ef00a904454042608d2010981748042608020109825680426091e0109817a804260a8e010980518042601520109827f8042611b20109817b804260a760109810d8042610320109827c8042603ae0109838d80426046604b08029c157c00a701990029c0a6c00a702e70029c0ba400a701e90029c11a400a704010029c12b400a7048f0029c244c00a7083f0029c014c021300a30084c02a40213010900fbc0b8c03ef088b00fbc222403ef053b00fbc13e403ef04a900fbc1c6c03ef022300fbc21dc03ef023300fbc07fc03ef051300fbc13ec03ef01d700fbc1e5c0671) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8830084c167c0213031b0084c16840213030f0084c0c640213030b0084c0c840213031f0084c12a4021305650084c15840213053b0084c15b4021305430084c15e4021304e30084c160c021303990084c0344021300a30084c02a4021303130084c11ac062100d183fe80346035208fc8006c0114001b03750006c157c001b04690006c0ba4001b04010006c12b4001b09130006c20fc001b04750006c1534001b00170006c12ec001b01990006c0a6c001b00d10006c0034021305530084c0d4c0213032d0084c160c021300a30084c02a4021305770084c15f4021307bf0084c11ac021302c30084c20740a75000d82af8003608d2000d817480036085e000d8332800360076000d80cc800360536) (ReplayFast.packedGroup 2 0x11611ba094a8006c244c001b00810006c0024001b090d0006c157c001b04690006c11d4001b05710006c15a4001b02e90006c10bc001b04010006c0b9c001b03c50006c06fc001b04ad0006c0dd4001b00450006c1994001b000d0084c208c0213072d0084c1c640213))))
def a4 : List (Nat × Nat) := [(0,0x3c01c80e106f0304120080037014009e03a01b00c005e02c014808002200e), (6,0x1fc0f0072038419c0be03f8180060020), (24,0x1e00e405702a010007f037014009e030017008002200e), (29,0xd283901c20c105f02b815a09f04801fc07e010), (32,0x3c010006e02800f806002f014808002200e), (34,0x7802b8120031), (41,0x7803901c20de067030415c0a804802000fe05102780f806000e), (104,0x35886cc34a0e404001fc0fa079037015009e03e01800bc05200e), (295,0x1e00e407083781a00c104001b80a003e01800bc05200e), (321,0x5c40dc05001f00c005e029012808002200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e900e7c20fc039f019900e7c1f4c039f033500e7c0ba4039f040100e7c11a4039f04a100e7c0b94039f02ed00e7c21ec039f048f00e7c1c6c039f02b700e7c0b9c039f01e900e7c1dec039f05a500e7c16d4039f04cb00e7c0e74039f04e700e7c0e64039f058300e7c15e4039f07e900e7c1354039f042f00e7c0f14039f047500e7c15b4039f056500e7c166c039f056100e7c150c039f054d00e7c15d4039f057f00e7c0e34039f054500e7c1624039f018100e7c168c039f04c500e7c0d74039f079100e7c0a6c039f072d00e7c0114039f030900e7c12ec039f02b500e7c0134039f053700e7c1bcc039f082700e7c1a4c039f025500e7c194c039f000b00e7c0e5c039f069d00e7c06f4039f013300e7c1094039f039500e7c1fcc039f072500e7c09a4039f05a900e7c0774039f021900e7c18740e39000b81748002e0802000b82348002e0942000b825d8002e0ca6000b815b8002e0472000b82898002e0b2e000b81378002e03ae000b81358002e001601cf83ff8073e0e4a01cf82598073e0de201cf82238073e05b206448040c0ba40103042f0040c0b9c010303c50040c11a4010304750040c132c0103039d0040c139c010303990040c160c010305790040c15b4010305650040c166c010305610040c150c010307cf0040c1e040fd1000d8004800360abe000d817480036085e000d82008003608d2000d804080036001a01cf818e8073e06ae01cf81568073e09a601cf828f8073e106201cf825c8073e060601cf806a8073e013601cf80518073e015201cf82918073e06d601cf81b18073e104601cf82358073e0a7601cf81858073e0cca01cf81188073e107201cf83488073e044e01cf810e8073e095201cf82588073e051a01cf80e780c3603be06488185c148c061704690185c0ba4061704010185c147c0617042f0185c134c0617080f0185c086c061704b10185c08cc0d2100d582af8035605d200d582178035605ce00d581e28035608d200d5823a803560ab200d5827380356073200d582c1803560af200d582b6803560aca00d582cd803560ac200d582a18035606ae00d581bf8035609c600d5809f80356030200d582a6803560aea00d582bf80356070e00d582a2803560b1200d582ad80356107e00d580a0803560ef600d582d880356080200d5804180356104600d583a080356016600d583db8035602ae08f28059c157c016702e90059c10bc016702e70059c0f14016704690059c11d4016705590059c139c016703990059c160c016705790059c15b4016705650059c166c016705610059c150c016703570059c04fc0167054d0059c15d40167057f0059c0e1c016705450059c16240167055b0059c1fa40167085f0059c055c11dd008382af8020e05d2008382178020e05ce008381e28020e08d20083823a8020e0ab2008382738020e0732008382c18020e0af2008382b68020e0aca008382cd8020e0ac2008382a18020e06fe008382718020e0302008382a68020e0aea008382bf8020e070e008382a28020e0b12008382ad8020e107e008383bd8020e0b6200838041802ce0eea00b383f4802ce11ea00b3805981eda010705230041c157c010702e90041c10bc010702e70041c0f14010704690041c11d4010705590041c139c010703990041c160c010705790041c15b4010705650041c166c010705610041c150c0107037f0041c138c010701810041c1534010705750041c15fc010703870041c1514010705890041c156c0107083f0041c1dec010705b10041c1004010702c30041c0354010707410041c0dcc0107030b0041c19940107032f0041c083c010707b70041c19a4010700b30041c071c010707070041c020c0b25030b816180c2e0a46030b81cc80c2e0b06030b82bc80c2e107e030b82af80c2e05d2030b815480c2e0a3a030b83f480c2e122a030b83c780c2e012207008181c20fc0607055f0181c13cc06070823047f40ab60abe02ad817480ab6085e02ad817380ab6078a02ad823480ab608ea02ad800680ab60ab202ad827380ab6073202ad82c180ab60af202ad82b680ab60aca02ad82cd80ab60ac202ad82a180ab6010202ad81ab80ab6027e02ad82a680ab60aea02ad82bf80ab6070e02ad82a280ab60b1202ad82ad80ab6107e02ad80a080ab6001202ad818e80ab6121a02ad820080ab6060602ad825380ab603ee02ad816080ab6098a02ad841080ab60e9202ad829180ab609e602ad816180ab6013602ad80208043203ef055f00fbc0ba403ef042f00fbc0b9c03ef03c500fbc11a403ef047500fbc156403ef04e700fbc0e6403ef058300fbc15e403ef056d00fbc159403ef059b00fbc158403ef054300fbc0d5c03ef030300fbc129c03ef013f00fbc20fc03ef014100fbc153403ef057500fbc15fc03ef038700fbc151403ef037f00fbc1e6c03ef080d00fbc20cc03ef090100fbc019403ef01b500fbc06dc03ef039100fbc0e3c03ef079d00fbc07dc055b00a30156c02a4055b036b0156c11ac06c501f783fe80622001b00810006c0024001b090d0006c157c001b02e90006c10bc001b04010006c0424001b000d00fbc07dc055b04dd049d407de001201f78040807de021201f78006807de097a01f78160807de107e01f782af807de08d201f7823a807de0ae201f782b4807de05d201f78217807de080201f78173807de078a01f78097807de095a01f78410807de09ca01f782d0807de061e01f78178807de0ac201f780a0807de121601f782a1807de014601f78054807de094e01f78189807de062201f78235807de0a7601f7840e807de058601f7812c807de04ba01f7818b807de062a01f78039807de029e076a80dfc129c037f083f00dfc157c037f02e700dfc1e640e5d012f8084804be107e012f82af804be0a46012f83e9804be0376012f80cc804be061e012f80a0804be0f4609048084c20fc0213055f0084c0ba40213042f0084c1004021302e70084c0f14021300450084c1cb40213059f0084c0c3c021300690084c01ac0fed) (ReplayFast.packedGroup 3 0x4d826a80136085e004d82628013606ba004d83c8801360536004d839680136008a004d825d80136056a004d804f80136009a01d781b28075e0de601d784138075e043601d781538075e0d2601d7812a8075e0ca601d780f48075e0d2a01d7834d8075e086601d781428075e03ae062680f4c14f403d3053b00f4c11a403d302e900f4c0b9c03d302ef030a4073e0abe01cf81748073e080201cf82348073e094201cf84748073e107e01cf80cc8073e0fa601cf82478073e05ca01cf819a8073e0e3601cf81768073e10f601cf80ff8073e040201cf80fe8073e039e01e981b6807a608d601e9811a807a6046601e98114807a6045601e981cb807a60a2601e980de807a6107a039480e7c157c039f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a100e7c0cd4039f071b00e7c073c03af053b00ebc013403af036d00ebc023c03af023500ebc08cc03af02b100ebc12a403af051300ebc21dc03af022300ebc09bc03af01ff00ebc194c03af081500ebc09540d25004d82af801360a76004d8174801360802004d8234801360942004d847480136107e004d80cc801360fa6004d8247801360e36) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x46900e7c0b94039f04d500e7c1dec039f05a500e7c16d4039f04cb00e7c0e74039f04e700e7c0e64039f058300e7c123c039f042f00e7c1314039f072d00e7c12ec039f) (ReplayFast.packedGroup 0 0xe7c157c039f02e900e7c1004039f08e900e7c20fc039f019900e7c1f4c039f))))))
def a5 : List (Nat × Nat) := [(5,0xb4c1b30d284b02000fd07203841b80c105f02f416e09f01800b4054011), (6,0x3f81e00e405f01fc0c0020), (38,0xd904b82000fe078038417c0a904f81f807e03b), (64,0x3a01c5c34a14e09701b80a004f01f00c005e00e), (65,0x3c01c80e0067030014009104702000dc06001f00c005e020), (89,0x3c01c00d1057024410006e03000f805000e), (106,0xf0072038019c0ae050024411c08003f818007c020), (132,0x1e00e105f02b806201e), (151,0x1fc0f0070830017c0ae04801fc04001e), (223,0x15501e0080037014009a03001780b4040011), (231,0x12e09603f81e00ee072038417c09f04081f807e028), (244,0xd906941740b3), (251,0xf0072038019c0ae04801fc0c0020), (389,0x1a505f02ec16e0b0054827c122040)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12581ce804960f6601258280804960f5a0125808880496109a0125829c8049608aa0125822880496089601258224804960a8e012584a4804960e5e012582788049604c601258092804de052201378149804de06660137823c804de08ce08848092c157c024b02e90092c0b9c024b01eb0092c0364024b083f0092c1244024b03250092c13bc024b05790092c160c024b03990092c139c024b039d0092c1ecc024b009f0092c2524024b05010092c2134024b05390092c151c024b072f0092c13c4024b02630092c11a4024b04010092c114c024b053b0092c10bc024b03c50092c1414024b059b0092c1eb4024b01110092c12b4024b048f0092c010c024b07350092c12f4065901118291804460e020111829380446011a08da806cc157c01b302e9006cc0b9c01b301eb006cc124401b3083f006cc0b9401b301b5006cc06ec01b301b7006cc1dcc01b3004b006cc0d1401b3002f01984012e0a46004b81748012e08a6004b829d8012e05da004b82288012e0802004b82348012e009600d9810f80366044a00d9829b80366096200d9811a8036604f20480804fc0ba4013f0453004fc14ec013f02e7004fc07ac013f0491004fc0294013f00ab004fc235c013f002f046d4018e0abe006382348018e05d2006382008018e0a46006382568018e08a60063829d8018e05da006382258018e08920063801e8018e0d3e0063825e8018e04c208a48025c11a4009702e90025c1004009705230025c12b4009704530025c113c0097063f0025c1984009702390025c09bc0a25004382af8010e05d2004382298010e0a76004381768010e085e004381738010e078a004382488010e03d6004382828010e0b360043829c8010e0a86004382258010e08920043841f8010e0582004380888010e0d3e0043801e8010e0a8e0043806c8010e001a004381928010e105a004380168010e019a0043836f8010e0dae004383718010e075a004383aa8127a007b0523001ec10bc007b0401001ec1184007b0213001ec19e4007b0739032f400360582000d82a1800360a8e000d83b080036005a000d8066800360dbe000d836b800360dc6000d81d6800360eaa049e8004c20fc0013055f0004c11a4001304750004c1534001305750004c15fc001302e90004c10bc001304010004c1dec001302e70004c2434001300090006c0034007b05a5001ec0e34007b0393001ec0c8c007b05b5001ec1514007b072d001ec23a4007b0199001ec132c007b0589001ec0c24007b0045001ec0d74007b029b001ec1314007b039d001ec1e44007b0385001ec139c007b00d9001ec0e64007b0583001ec15e4007b0181001ec20cc007b05a3001ec010c007b0063001ec0194007b00cd001ec053c007b0081001ec00d4007b0145001ec051c007b0039001ec1fa4007b0125001ec00f4009707b10025c0ff40de50039841f800e60abe00398173800e600aa00398098800e60de6003981fa81ec2006b055f001ac0ba4006b042f001ac0b9c006b03c5001ac11a4006b0475001ac1dec006b05a5001ac16d4006b04cb001ac0e74006b04e7001ac0e64006b0583001ac15e4006b056d001ac1594006b059b001ac1584006b0543001ac1534006b0575001ac15fc006b038d001ac1514006b0589001ac0604006b05a3001ac23a4006b083f001ac0664006b07d3001ac123c006b0401001ac1314006b035d001ac1e44006b029b001ac1cb4006b0045001ac1284006b02e5001ac073c006b02a9001ac1994006b0801001ac0524006b053b001ac14f4006b0003001ac0d94006b0727001ac00e4006b009f001ac1bcc006b036d001ac0aac006b0231001ac1904006b050b001ac18f4006b01e5001ac0844006b020f001ac14fc006b0137001ac012c006b04a9001ac0a2c0b59000382af8000e05d2000384748000e107e000380cc8000e0fa6000382478000e0802000382348000e0942000382178000e0552000383328000e1002000381598000e05ce000381e28000e08ea000383bd8000e0b4a000382da8000e0996000381ce8000e09ce000381cc8000e0b06000382bc8000e0ada000382b28000e0b36000382a68000e0aea000382bf8000e071a000382a28000e0b12000380c08000e0b46000381ae8000e0e5a000380228000e06120003810e8000e043e000382588000e0b26000381ca8000e09520003811b8000e000600358094800d611020035813c800d6103600358388800d6042200358326800d603be003580f0800d6006a01bd830c806f605ae07b080a4c157c029302e900a4c23a40293083f00a4c0664029307d300a4c123c029302e500a4c10040293046900a4c12840293042f00a4c0aa40293066500a4c20040293077b00a4c11d40293054d00a4c15d40293057f00a4c0e340293054500a4c1624029305a500a4c16d4029304cb00a4c0e74029304e700a4c0e640293058300a4c15e40293018100a4c168c0293059100a4c16cc029302ed00a4c221c0293021100a4c082c0293020f00a4c0834029301d700a4c14dc0293013700a4c0e54029307ff00a4c18dc029301bd00a4c1074029305a700a4c1c940293022f0323404de0abe01378174804de085e01378200804de0e5a01378184804de107e013780cc804de098a013781c2804de01b201378474804de06ba013783c8804de0fa601378022804de08d201378250804de0ef6013782d2804de0b6a01378495804de044a013781cb804de09620137809b8052603be014980a4808560d420215832480856024a0215821f808560f620215816b8185a03af02ed00ebc0b9403af055f00ebc1dec03af046900ebc11d403af054d00ebc15d403af057f00ebc0e3403af054500ebc162403af05a500ebc16d403af04cb00ebc0e7403af04e700ebc0e6403af058300ebc15e403af018100ebc168c03af059100ebc16cc03af08e900ebc20fc03af019900ebc1f4c03af02e900ebc100403af021d00ebc087c03af021500ebc12c403af039500ebc1ffc03af072500ebc06f403af042700ebc12040b4d) (ReplayFast.packedGroup 3 0x1b580a5806d60e7e08a2809bc0494026f055f009bc11a4026f02e9009bc1004026f02e7009bc07ac026f0453009bc14ec026f042f009bc0f14026f0491009bc1414026f059b009bc0364026f009f009bc0c94026f083f009bc13bc026f0579009bc160c026f0399009bc139c026f039d009bc1ecc026f0501009bc1eb4026f0111009bc12b4026f048f009bc2134026f0043009bc018c026f032d009bc0ccc026f04bd009bc0984026f0133009bc1c7c026f07eb009bc228c0295012582af8049605d2012581738049603d601258229804960a760125821780496078a01258248804960a0a012582cd8049601b20125804f80496064a0125841f8049609de012582bc804960b06012581cc8049609ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x125821780496078a01258248804960a0a012582cd8049601b20125804f80496064a0125841f8049609de012582bc804960b06012581cc8049609ce012581ce804960f6601258280804960f5a0125808880496095a0125842680496024a0137814e804de08c201378109804de026e01b58148806d6052601b58199806d60faa01b58099806d60586) (ReplayFast.packedGroup 0 0x12582af8049608d201258174804960802012581738049603d601258229804960a76))))
def a6 : List (Nat × Nat) := [(1,0x9404001fc0f507803901c20be05b827c0fc029), (4,0x1fc0f007202f80c0020), (6,0x5a62bf02400dc05e028013c07c030016808003e00e), (26,0x2e012e09604a01fc0f007703901c20be04f82040fc03f), (28,0x1d00e2e12e07801b80da06901800bc05a00e), (30,0x10007702f81660af0528280122040), (33,0x8003f81e00e505f02bc14007f037013c08003e018008003e00e), (37,0xd284001fa0f9072838417c040), (49,0x2000fe07e83c01ca0e105f02bc122040), (79,0x1a507281fc07e01f), (108,0x1e00e507082f810207f), (136,0x169836614006002a010003e01800b4050020), (146,0x7f03c01ca0e105f02bc0fe030014008003e00e), (164,0x6cc2e00fe07803901c20be04f82040fc029), (235,0x1b307f03c01d80e407082f81780b905b827c10207e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2181ce800860f660021806580086052200218149800860666002181988008608f200218218800860aae002180878008602ce00218494800860042002380d98008e10b2002381308008e0e7e002382338008e0aa2002384518008e01b6051a8010c043c004308990010c1e14004300230010c0084004f08db0013c009c09d900cb82af8032e05d200cb82178032e080200cb81738032e03d600cb82488032e107e00cb80348032e0a0600cb829c8032e00de00cb82a38032e08c200cb82348032e0a0e00cb82918032e095a00cb81578032e08a600cb829d8032e05da00cb82258032e089200cb801e8032e0d3e00cb825e8032e04c200cb82848032e0d2e00cb83258032e0ca200cb82168032e084605128021c03640087055f0021c1244008702e90021c0b9c008701eb0021c14e4008705430021c1004008704690021c04940087002f0021c010c019704a30065c213c019705470065c12f4019702610065c1264019701b70065c18cc010b055f0042c0ba4010b02e70042c00bc010b04bd0042c0984010b04010042c11a4010b04990042c06dc010b083f0042c1124010b044b0042c1dec010b05b10042c11d4010b04910042c152c010b056d0042c15e4010b05830042c0e64010b04e70042c0e74010b039f0042c1194010b009f0042c10bc010b03c50042c07ac010b05050042c166c010b04530042c14ec010b05010042c01f4010b01590042c06b4010b00850065c0d1c0197047b0065c09c4019706550065c032c025305510094c042c0253012b0094c16340253014b0094c09cc1289010b8085804a6030e06d28065c12f4019702e90065c1004019704690065c1264019702610065c1954019704550065c113c019704630065c19b40197023f0065c071c019704b30065c09d40961008582af802160922008581748021608a60085829d80216085e0085817380216078a008580f5802160a0a008582cd80216005e0085803e8021602b2008580c1802160a46008582008021608d20085824c80216107e00858224802160896008583bd802160b620085823a802160a96008582b6802160af2008582c18021607320085827380216073a008581cf8021608ca00858265802160a020085822a8021608a2008581718021604fa008583d3802160caa008580428032e0a5200cb80948032e058e00cb83858032e029600cb80b38032e019601bb82ab806ee09e201bb8135806ee0dde04b080dbc112c036f044900dbc157c036f02e900dbc1004036f046900dbc1de4036f077d023d4010e107e004382248010e0896004382af8010e0ef6004382d88010e08d20043823a8010e0922004381748010e05ce004380928010e005e004382a58010e0ada004382bc8010e0b06004381cc8010e09ce004381ce8010e073e004382328010e013e0043806c8010e085e004381e28010e03d6004382828010e0b360043829c8010e0a86004382298010e0a76004382808010e0802004384268010e0f5a0043803e8010e091e004382568010e0c66004380db8010e0aa600438021806ee0a0601bb83da806ee00ce01bb80d481e2a036f055f00dbc0ba4036f02e700dbc07ac036f049100dbc112c036f044900dbc1004036f046900dbc12f4036f01b500dbc0d1c036f047b00dbc1c7c036f02c300dbc0964036f025d0450406d6097a01b58319806d60abe01b58247806d608d201b5823a806d6092201b582a5806d60ada01b582bc806d60b0601b581cc806d609ce01b581ce806d6009601b58452806d6068a01b58161806d604ba0846803ec148c00fb052b003ec1c1c00fb007d046b404960abe0125804f8049601b2012582488049605d2012581738049603d60125829c804960a86012582808049608aa012582288049608960125822480496107e01258217804960802012582348049609de01258192804960af2012582c18049607320125827380496073a012583d980496024a01b5814d806d6094601b5828b806d610b201b582a3806d60a0601b5825e806d604c201b5824c806d6033e01b58109806d6114a01b5838f806d60e7e01b58199806d6066201b5823c806d60aa201b58451806d6026601b58218806d608ce01b580a5806d60aae01b5806d806d6036601b58087823e2033f055f00cfc0ba4033f040100cfc11a4033f049100cfc0b9c033f01eb00cfc14e4033f054300cfc128c033f054700cfc1264033f085900cfc0984033f04bd00cfc20fc033f032500cfc13bc033f057900cfc160c033f039900cfc139c033f039d00cfc1ecc033f009f00cfc10bc033f03c500cfc1414033f059b00cfc114c033f053b00cfc1404033f045500cfc113c033f052300cfc0444033f015900cfc067c036b01ad00dac04dc036b01b500dbc18ec036f033100dbc09f4036f07a100dbc1954036f02c700dbc06dc037700db00ddc15440377071500ddc099c0377054100ddc155c037703a300ddc0e940377010f00ddc059c0b7d01b78130806de05d201b7822a806de05ce01b780f5806de08a201b78278806de08ce01b78377806de096601b781358144a036b055f00dac20fc036b07b300dac132c036b009f00dac0ba4036b02e700dac07ac036b049100dac1404036b045300dac0b44036b077b00dac11d4036b02df00dac09c4036b07a700dac1954036b009300dac04cc036b02cb00dac1bf4036b070d00dac061c036b07ab00dac1adc036b06d500dac043c0bf1013782af804de05d201378200804de08d20137824c804de04c20137825e804de05ce013780f5804de09de013782bc804de08aa01378248804de08a201378225804de08920137841f804de0ef2013783be804de0fd601378199804de08f2013783ea804de0aa20137806d8119a024b055f0092c20fc024b04910092c0ba4024b02e70092c07ac024b03250092c13bc024b05790092c160c024b03990092c139c024b039d0092c1ecc024b009f0092c0364024b05390092c150c024b04530092c14ec024b05010092c0494026f0503009bc1f84026f0067009bc06a40f15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4910010c0b9c004301eb0010c14e40043044b0010c11240043083f0010c1004004304690010c010c004305070010c148c004304ad0010c00840047002f0011c01ac004700710011c18cc004705030011c151c0047003d0011c018c0047069f0011c11ec004704bd0011c09840e3d002182af8008608d2002181748008608020021824880086107e002181738008603d600218021800860a0e0021829180086095a0021815780086013e0021806c80086085e002181e2800860a0a002182cd8008608a60021829d800860a72002182808008608aa00218228800860896002182248008609de00218192800860af2002180348008600de002182c1800860a06002182a3800860732002182308008609ce) (ReplayFast.packedGroup 2 0x2382af8008e0922002381748008e05ce002380f58008e0a72002382a38008e085e002381e28008e0a0a002382cd8008e0a860023841f8008e064a002384248008e0f320023828d8008e0ec2002380a38008e00ca0023802a8008e0262002383798008e07ea07c28010c157c004302e90010c114c0043053b0010c0bb40043))))
def a7 : List (Nat × Nat) := [(16,0x7f03c01ca0e105f01fc04001f), (17,0x3c01ca0ce04802000dc03001780a004000e), (62,0x169836614006002b010003e01800b0052020), (66,0xfe07803941c20cf060024410007f01800a404001f), (133,0xbf02000fe07d037016c07c01f), (155,0xb804001fc0f0072838419e09104001b8060028), (207,0x7f03c01ca0e106002000fe030014008003e00f), (218,0xb803f41e00e5070833c1820be04001b806002c), (219,0x10007f03c01ca0e106f034014002c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83f0017c06e4005f055f0017c0ba4005f042f0017c0b9c005f03c50017c11d4005f04690017c00bc00c700e50031c008400c700a50031c02ac00c700630058c166c016305650058c15b4016305790058c153c0163057b0058c160c0163046b0058c0e640163053b0058c14f4016304e70058c0f3c0163039d0058c1f7c016304cb0058c1e84016301470058c04cc0f190063841f8018e01ca006380838018e0abe006381748018e05ce006380198018e0372006382348018e08ea006382a68018e078a006383bd8018e0ac200638031802c60a8600b182c1802c60ec200b182be802c60aee00b18089802c6029e00b180d2802c608d600b18368802c60d9a00b180a3802c6028a00b1829e802c6033600b180bc802c6026200b18382802c6032e00b18305802c607e200b1837c802c605c200b181f081c0a00d709130035c041c00d7055f0035c11a400d702e90035c10bc00d706650035c01ac10a1002d82af800b608d2002d8174800b6085e002d8332800b60012002d8200800b6005a00b18035802c6091e00b18255802c6107200b18411802c610f600b18347802c605da00b18111802c6044200b1829d802c6096200b1811c812a200d7029d0035c244c00d701070035c0a9400d7055f0035c0ba400d702e70035c00cc00d7083f0035c06e400d702cf0035c11a400d704750035c153400d705750035c15fc00d7042f0035c100400d703c50035c148c00d707a90035c027400d700b10035c160c00d705790035c15b400d7056f0035c159400d704610035c166c00d707710035c01ac0197074b0065c0b0c019707770065c01c40197015d0065c0544019701590065c06cc0197084d0065c1b44019706df0065c1b5c019707010065c1c1c019709170065c1b54019705550065c0f0c019707570065c0f740197008d0436402c60a4600b1804e802c6020e00b18152802c6107e00b180dc802c6059e00b181cc802c60fb600b182a9802c6016200cb80ae8032e109a00cb81e681b42016304e70058c0e740163083f0058c157c0163077b0058c16c4016302e90058c1004016304690058c0b9c016301470058c0514016301310058c0174016307310058c1c04016303f10058c06b40f49006b8291801ae013a006b8489801ae020e006b841f801ae0372006b8035802c600e200b180ae802c602a200b180ac802c60da200b18366802c60dae00b18380802c6078600b181da813b200e3055f0038c11a400e304750038c153400e305750038c15fc00e307710038c151400e305230038c027400e3083f0038c0b9c00e301470038c017400e307010038c02c400e301ad0038c209400e306d30038c1b5400e3084b01ce401ae0ee2006b8291801ae013a006b8489801ae054a006b82af801ae08d2006b8174801ae085e006b8332801ae107e006b80dc801ae08ea006b82a6801ae0aea006b82bf801ae0802006b8161801ae01ae006b8070801ae1246006b82aa801ae06de006b8391801ae08c2006b83d6801ae0392006b8333801ae0e02006b8214801ae012205968016c244c005b00090016c041c005b083f0016c06e4005b055f0016c0ba4005b042f0016c0b9c005b03c50016c11d4005b04690016c2144005b048f0016c00bc005b00e50016c00b400d700210035c02ac00d700ad0035c010c00d705830035c018c00d7059b0035c159400d7056d0035c15cc00d7054f0035c13dc00d7021b03474018e0aa6006381cc8018e107e006380728018e0abe006382b08018e0ee2006383fc8018e0a86006380a38018e028a006383b08018e02620063806681f920087048f0021c11a4008704750021c1534008702e90021c10bc008705790021c15f40087056f0021c086c008704f70347400be107e002f80dc800be0abe002f8174800be085e002f8173800be078a002f823a800be08d2002f82a3800be0602002f817f800be0ac2002f806b800be0b36002f82b2800be0ada002f82bc800be0b06002f81cc800be0fbe002f8273800be028e002f80a2800be073a002f8098800be0266002f8265800be0f42002f83f2800be060e002f83b3800be019e002f80d7800be0f3a002f83c5800be014a002f805582362005b055f0016c123c005b09130016c041c005b083f0016c06e4005b02e90016c10bc005b02e70016c0f14005b04750016c11a4005b00e50016c0084005b00a50016c02ac005b00ad0016c00b4005f059b0017c1594005f056d0017c15cc005f05790017c15ec005f054f0017c13dc005f05830017c07b4005f021b0017c11ac005f06430017c14f4005f05130017c0f3c005f041f0017c1f7c005f06590017c0b540289002d82af800b6091e002d841f800b608d2002d823a800b60a9a002d8174800b6085e002d82b0800b60ee2002d82a1800b60ec2002d8066800b6029e002d80a3800b6028a002d8098800b605aa002d83f2800b60b06002d82bc800b60afa002d82b7800b603da002d810d800b609ee002d832c800b60c86002d820f8144a0043083f0010c157c004304690010c11d40043054d0010c15d40043057f0010c1dec004305b10010c0ba40043042f0010c1004004302e70010c0f14004308410010c0e74004300210016c166c005b05650016c15b4005b05790016c160c005b05530016c2494005b01470016c0514005b005f0016c04c4005b06c70016c1cc4005b00cd0016c0fcc0dd1002182b0800860ee2002182a180086001a002183b0800860aaa0021801680086034a078a8004c157c001302e90004c0b9c001300090010c1244004301eb0010c009c004300210017c0d24005f002f019a4009e05d2002781738009e06860027801780cba0043055f0010c0ba4004304530010c14ec004304910010c0b9c004301eb0010c14e40043083f0010c10bc004304010010c0364004300210013c137c004f04bb0013c1cb4004f08e90013c0664004f012f0013c151c004f01090013c140c004f029b0013c1314004f01410013c008c004f002f0013c18cc004f079f0013c0104004f00a30013c02a411ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x798175801e60dbe0079836b801e60dc600798374801e60daa0079803c8033e075a07168065c244c019701070065c157c019702e90065c0b9c019700330065c20fc019701b90065c11a4019704750065c1534019705750065c15fc019703c50065c1dec019705450065c1624019705a30065c032c019f01510067c056c019f084d0067c1b7c019f06d70067c1554019f07570066c1d74019b03a703744032e107e00cb82af8032e028e00cb80a28032e026a00cb80988032e026600cb816a8032e016200cb83f18032e073200cb83f28032e019e00cb80d781e2a016301270058c048c016307b10058c1da40163028f03b34018e107e006382af8018e05860063806b8018e11aa09228017c041c005f) (ReplayFast.packedGroup 2 0x7982af801e600d600798234801e605d200798217801e60cca00798489801e6005e00798411801e6080200798255801e6020e00798152801e6107e007980dc801e605ce007981e2801e600c600798065801e60762007981e3801e60796007981e6801e6079e007981be801e60d960079829e801e6022a0079808f801e60362))))
def a8 : List (Nat × Nat) := [(4,0xfe07802f80c0020), (16,0x78033815209004001fc0dc05e02800f806002d010007c02200e), (19,0x1a507002b0150060), (22,0x2000fe078039019c0be05601fc06002d014008003e00e), (23,0x78033815209003f81b80c2030016808003e00e), (33,0xcbc1a508003901820be054828006c02e), (49,0xfe078039019c0b0056028013c09104001b80c205101f00c004000e), (53,0x1fc0f007203381800ac03f818406002d014008003e00e), (56,0x16982e00f006002000fe06e02f014006002d014008003e00e), (60,0x4041fc0f0072033815807f03080f806002d014008003e00e), (88,0x38b840418207c03881a80d2049), (102,0xa701c80dc05e02d01500a004f011006c02e00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c9003cc199c00f30429003cc073400f30513003cc11bc00f30421003cc07bc00f306b3003cc11b400f3045d023b400be0536002f8083800be0abe002f8234800be05d2002f8217800be0cca002f841f800be0372002f8173800be078a002f823a800be0ae2002f82b4800be0b3a002f82b1800be0ef6002f8430800be10aa002f8249800be1282002f8053800be0a46002f8499800be03f2002f804e800be073a002f833b800be005e00798035801e602ba007980ac801e6036600798368801e60d9a00798380801e60e0e00798369801e60daa007981e6801e6077600798048801e607c2007981e9817f2005b055f0016c0ba4005b02e70016c00cc005b00090016c0b3c005b083f0016c1dec005b05b10016c11d4005b04690016c00b400f3007900cec0b6c033b014100cec1f44033b039d00cec139c033b039900cec160c033b057900cec15bc033b090f00cec2504033b07ed049b401e6020e007982af801e608d200798174801e6085e00798332801e6107e007980dc801e6080200798173801e6078a0079823a801e600f2019d826e80676024a019d803380676091e019d8255806761046019d803b806760586019d812d8067604be019d80ce806ee014a01bb8055806ee015a01bb81a6806ee069601bb81a8806ee0ae601bb810d806ee09ea01bb82b2806ee0d2201bb80ae806ee0b3601bb8119806ee0da201bb807d8165a033b083f00cec06e4033b010700cec019c033b055f00cec1dec033b047500cec250c033b039d00cec05c4033b037100cec066c033b015d00cec0544033b06d100cec1b34033b06df00cec1b5c033b03e300cec0ef4033b03b500cec039c033b03cd02fe4066e073e019b82af8066e05d2019b82008066e08d2019b82558066e107e019b80a38066e0162019b84238066e0266087480b8c20fc02e3055f00b8c11d402e3046900b8c0d4402e3056f00b8c0d5402e304f500b8c15e402e3084d00b8c0e640b05006782918019e013a0066803bc0ba400ef0401003bc11a400ef04ab003bc208c0e81006782af8019e10c60067841f8019e08ea006781738019e0e02006783838019e122e006780288019e03060067837b8019e00ce007780d4801de0dae0077836a801de07ba007783b2801de00ee017181d9805c605ba017181f8805c60912017180b881afa0307052300c1c1c040307009300c1c0ba40307042f00c1c0b9c030703c500c1c11d40307046900c1c15cc0307035900c1c0d6c0307056500c1c1e740307059b03d74049605d201258217804960926090e803cc20fc00f301b9003cc157c00f30475003cc11a400f300790092c0274024b00ad0092c148c024b010f0092c030c024b02f50092c15bc024b00e50092c15e4024b03370092c160c024b035b0092c0e64024b079d0092c139c024b03590092c0674073900798083801e6107e007980dc801e60abe0079803c80496021e012580928060e025e018381e58060e0906018381808060e06aa018383668060e0a8607528097c0494025f01070097c20fc025f01b90097c157c025f077b0097c11d4025f012b0097c0574025f01510097c06cc025f06d10097c1b34025f06df0097c1b5c025f06d50097c0f8c025f03bd0097c0ed4025f03dd02fe404ae107e012b82af804ae0ef6012b82d8804ae05d2012b8200804ae08d2012b8173804ae028e012b80a2804ae00be012b802a804ae0262012b8094804ae0af2012b82c1804ae0732012b8273804ae01b6012b81ce804ae0dee012b8398804ae05ea012b81f8804ae0d8e012b80d281b52025302e90094c10bc025302e70094c0f14025304750094c11a40253056d0094c15bc025305650094c1bdc0253059b0094c0194025305610094c1b1c0a8d0125841f80496037201258167804960abe0125817480496085e0125817380496078a012582348049608ea012582b8804960ad2012582ce804960ac6012582008049601ca012583f6804960a8e012582a48049606020125817a804960ac2012583bf804960b360125806d804960aca012581cc804960ada012582c1815e2021f02e90087c10bc021f049304a04036e00ce00db80d481e2a00f30107003cc157c00f302e9003cc0b9c00f30033003cc11a400f3042f003cc199400f3083f003cc06e400f30401003cc148c00f30865003cc24cc00f30493003cc136c00f3039d003cc029c00f301f9003cc19dc00f3002f003cc1ddc00f3006b003cc057400f30151003cc056400f301b3003cc1b4400f306df003cc1b5c00f30701003cc1c1c00f30917003cc1b5400f303cd003cc0f8c00f303bd003cc0f7400f3008d0436401ae107e006b82af801ae0ef6006b82d8801ae05d2006b8200801ae08d2006b8173801ae028e006b80a2801ae0262006b802e801ae0e62006b8380801ae07e2006b80d681b52005f055f0017c0ba4005f042f0017c1004005f04db0017c124c005f04690017c1994005f083f0017c0b0c005f00e50017c0384005f093d0017c0bec005f07590017c0824005f04770017c0904005f04970017c1c74005f04410017c10dc0965002d8004800b6020e002d8152800b60abe002d8174800b605ce002d8019800b608d2002d8217800b60cca002d841f800b60372002d8200800b61226002d8016800be00d6002f8017801e6095600798411801e600f200db80528036e015600db80568036e019600db80678036e0b0600db81cc8036e073600db82c48036e0b4600db80588036e02ba00db83ef8036e079a06d08067c157c019f08230067c0ba4019f04010067c11a4019f04ab0067c123c019f04750067c1534019f042f0067c15e4019f05770067c15f4019f056f0067c07b4019f021b0067c1184019f06910067c11b4019f08050067c08a4019f01c5023f402c6107e00b182af802c6028e00b180a2802c6026a00b18098802c6026600b1816a802c6016200cf83f18033e073200cf82738033e073a00cf82658033e0f4200cf83b48033e051e07668065c20fc0197055f0065c0b0c019700d70065c235406a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9d00cec1ddc033b019d00ddc05740377015900ddc06cc037706d100ddc1b340377070100ddc1c1c0377091700ddc1b4c037706d500ddc0f340377009100ddc0234037703e100ddc0f4c10d9019d829180676013a019d808380676107e019d80dc806760abe019d82348067608ea019d82a6806760aea019d82bf8067605ce019d81e280676028e019d80358067600ba019d81ce806760e02019d8273806760232019d80d6806760aaa019d8368806760d9a019d8369806760daa019d800f806760036019d81f08067607a60510803cc157c00f302e9003cc100400f30469003cc1c8c00f3090f003cc0b3c00f3083f003cc10bc00f302c3003cc035c00f300e1003cc127400f300cb003cc0dbc00f3) (ReplayFast.packedGroup 2 0x1bb82af806ee05d201bb8200806ee08d201bb8255806ee091e01bb814d806ee107e01bb809a806ee026601bb8472806ee11c601bb80e9806ee0cfa01bb8101806ee0d2201bb811d81a3a033b010700cec157c033b02e900cec0b9c033b003300cec20fc033b01b900cec148c033b))))
def a9 : List (Nat × Nat) := [(22,0x7f03c01c80be05601fc06002d014008003e00e), (23,0x1e00e405f02b012007f037018406002d014008003e00f), (51,0xf006002b810007f037017806002d014008003e00e), (53,0x7030b803c018008003f81b80bc05001f00c005a020), (59,0x34a0e4068030412208e), (60,0x3c01c80ce05f02bc15209104701840a202e), (88,0x38b85c02020f0060824410006e02800c005a028), (101,0xf007203381600a004881840a202e), (103,0x32f03f81e00e406082f815209e04880e806c02e), (109,0xd6212f04001fc0dc05401f008003e00e), (135,0x34a0e4067830417c0af), (146,0x34a0e406782f815e091), (148,0x311069415c090037014007c030015008001c00c), (149,0xb803c015c09004001fc0dc05e02a014007c030016808003e00e), (151,0xf005702400fe06e030815007c030016808003e00e), (184,0xf006602b810007f037014007c030017008003e00e), (193,0x6942800c005702000f003e01800b805a020), (205,0x38185c01e00c806082f81600ac054824410006e02800c005a028), (206,0x78033818007f03701840a0030016808003e00f), (221,0x78034419c0c105f02c015209103680b403e00f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b90016c11d4005b054d0016c15d4005b057f0016c10bc005b02e70016c0f14005b077b0016c0e64005b05550016c160c005b074f0016c1d34005b05790016c15b4005b05650016c166c005b07710016c237c005b06130016c0e74005b018d0016c0614005b04cb0016c15dc005b00cf0016c1da4005b01690016c08d4005b08750016c1d9c005b02270348400ae107e002b80dc800ae0abe002b8174800ae085e002b8173800ae078a002b8234800ae08ea002b82b8800ae0ad2002b82ce800ae0ac6002b8200800ae10aa002b817a800ae0a8e002b8180800ae05fe002b82b0800ae01ae002b82cd800ae0aca002b82b6800ae0af2002b82c1800ae0732002b83ef800ae029a002b816a800ae0032002b8052800ae0156002b817c800ae11b2002b817b800ae0a76002b829e800ae03da002b810d800ae0cb2002b800e800ae0806002b8237800ae0826002b820a800ae0056002d80d8800b6035e07ba8015c0e64005704e70015c0e74005704cb0015c041c0057002b0016c1b44005b011f0016c0684005b06e30016c1f94005b03ff0016c1be4005b06fd0016c05cc0f19002b8273800ae073a002b8265800ae020e002b8152800ae0596002b8015800b60862002d82c6800b601ea002d81f0800b60f1a002d80b981be2005704b30015c121c0057068d0015c196c005702e10015c0b740df1001d817480076085e001d820080076014e001d82368007608ba001d81038007608ee001d82378007608ae001d82028196a0033074f000cc1d340033058d000cc10c40aad001182af8004605d2001181738004600660011800480046059e0011841f800460ef6001182d88004608ea001182348004600220019816d80066028200198489800660fa2001981ce8006609ce001981cc800660b06001982bc800660ade00198487800661282001983f6824da0023002d0008c0a6c0023055f0008c11a4002302e90008c10bc002306650008c00240023083f0008c06e4002304010008c0b9c002303c50008c11d40023002f0008c0674002301250008c052c002300190008c0274002300a50008c02ac0023002b0008c02b4002305230008c0d340023034b0008c15cc002304ab0008c208c002300770008c086c002305650008c096c002306910008c166c002303510008c0adc002302350008c08cc002304f50008c0d6c002305970008c03e40023001102dd4006605360019808380066107e001980dc800660abe0019817380066078a001983bd8006602da0019803b8006604b6001980d4800660a2e0019800e80066003201c782a18071e090601c782608071e026a01c780a38071e02ba01c780d98071e0da201c783668071e0da601c7836a8071e07c201c781e9817ea0353083f00d4c06e40353055f00d4c0d44035304f500d4c0574035301b300d4c1b44035306cd00d4c1b4c035306d500d4c0f84035303d30435405b6020e016d841f805b60372016d82af805b605d2016d8217805b605ce016d81e2805b608d2016d823a805b60ae2016d82b4805b60b3a016d80b6806a60a2e01a982a1806a60ac201a982cd806a60aca01a982b6806a60af201a982c1806a6073201a98273806a6073a01a98035806a602ba01a980ac806a60d9a01a98380806a60e0e01a981dd8149202db055f00b6c11d402db046900b6c15bc02db057900b6c160c02db039900b6c139c02db039d00b6c246402db006b00b6c05640305014b814d8052e020e014b82af8052e08d2014b81748052e085e014b83328052e107e014b80dc8052e05ce014b81e28052e08ea014b82b88052e0ad2014b82ce8052e0586014b80708052e00ee014b82918052e013a014b80e38052e0a2e014b800e8052e0032014b82a18052e0906014b82b08052e0b36014b82b28052e0ada014b82bc8052e0b06014b81cc8052e09ce014b81ce8052e0996014b848c8052e0ece014b80a5805b602b2016d8380805b60e0e016d8049805b6011a016d8292805b60ed2016d82bd805b600fe016d83ce805b608d6054e80a5c132c0297076700a5c157c029702e700a5c0f14029705d700a5c0ba40297003300a5c20fc0297016d00a5c06a4029701ad00a5c1c040297005100a5c0174029706f500a5c052c03bf03f50375405b60996016d82af805b605ce016d81e2805b60b9a016d8174805b60066016d841f805b60ef6016d82d8805b60802016d823a805b608d2016d8369805b60daa016d83d5805b60ed2016d83ce805b605d6016d80ef805b60316016d80c7805b60e62016d80b6819fa03bf02e700efc0f1403bf05cd00efc1dec03bf047500efc17ec03bf073b00efc05bc03bf018d033f4071e0a4601c7804e8071e107e01c782af8071e08ea01c782348071e0ade01c781aa8071e069e01c782bc8071e039201c782c18071e073201c782738071e073a01c782658071e123201c780c18071e06b201c780ac8071e035a01c781408071e0da601c7836a8071e0f5601c783b48071e0f3a01c780dd8071e0aae01c781368071e047e080280ddc11a40377047500ddc15bc0377057900ddc160c0377039900ddc139c0377039d00ddc1dec037705b100ddc0ba40377040100ddc05bc0377016b00ddc0d2c0377073100ddc11ac0377018d01a6406760536019d800480676020e019d815280676107e019d80dc806760abe019d817480676085e019d82008067605ce019d81e28067608ea019d823480676123a019d848d806760e46019d803c80676033a01bb803b806ee037601c780a38071e02ba01c780d98071e0da201c783668071e003e01c780528071e015601c784478071e019e01c782c18071e0aa601c782678071e0a8601c782b08071e0b3601c782b28071e0ada01c782a78071e03da01c7810d8071e102601c782368071e040e04be800fc0f34003f0469000fc11d4003f054d000fc15d4003f057f000fc0b9c003f03c5000fc1b4c003f06d5000fc0f84003f03d3000fc006c003f0555000fc1634003f043102ab4006e003e001b800d81442037b058b00dec10c40b1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b502fe402760ef6009d823a802760362009d80d3802760da2009d8366802760dbe009d836b80276079a009d81f180276077a009d81ea80276076a05fc8016c0024005b055f0016c0ba4005b04010016c11a4005b05230016c12ac005b00cb0016c041c005b02e70016c00cc005b083f0016c06e4005b077b0016c16c4005b06d30016c1b54005b03f10016c00b4013b04e7004ec0e74013b0731004ec062c013b03ff004ec00bc013b03cb004ec0df4013b06cd004ec047c0dc5002f8083800be0daa002f83c5800be0b1a002f808a800be0862002f8366800be07a605568016c0024005b055f0016c0ba4005b04010016c11a4005b05230016c12ac005b00cb0016c041c005b02a50016c20fc005b) (ReplayFast.packedGroup 2 0x5b00090016c157c005b02e90016c1004005b04690016c148c005b04ab0016c032c005b01070016c20fc005b01b90016c1dec005b04750016c0274005b06d30016c1b54005b002d0056c146c015b015d0056c0544015b06d10056c1b34015b06df0056c1b5c015b03cd0056c0f84015b03d30056c0ef4015b))))
def a10 : List (Nat × Nat) := [(8,0x3f81e00e405f02b00fe03001680a004001f), (12,0x1ac410007f03701840a805002780f804000e), (13,0xb4056027808803e00f), (14,0x6941c80be05d82e016e0b0057829811c089), (15,0xd285f819c08003f81b80bc05d02c80f803e00f), (21,0x3c01c80de067030417c0b005482400fe06e036018407802e016808003e010), (22,0xfe078039019c0be05802a412207f037010007c02e016808003e00e), (23,0x6b10bf02000fe06e03081680a805001f008003e00e), (78,0x34a17f04001840bc05001f008003e00e), (165,0x78039019e0ae05602440fe06e030814406002d014008003e00f), (212,0x78033015c07f03701840bc05001f00c005c020), (221,0x1b30d282b80fe07b03b815c05c02d), (222,0x3771b140b4056)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb82b6802ee106600bb82b2802ee0a8e00bb82cd815820157050f0055c157c015702e90055c0b9c015700330055c20fc015701b90055c11a4015704750055c1534015705750055c15fc015703c50055c1dec0157002d0055c051c015701450055c01ac015701310055c01740157039d0055c1c04015704e70055c0464015701ad0055c1554015706d10055c1b540157074f0055c1d34015703cd0055c0fc40c25002d841f800b60372002d83bb800b60a46002d82af800b605d2002d8173800b60066002d80ae800b602b2002d80d9800b60da2002d8366800b60e02002d8383800b6122e002d8369800b60daa002d81e6800b607c2002d81e9800b60122002d8046821b2003f00d7000fc039405fd001182af8004605d2001181738004600660011823480046085e0011833280046107e001183bd800460b620011823a800460022001f80368007e00d2001f82918007e003e002d816d800b61226002d83e8800b61282002d81ce800b60ade002d8273800b60af2002d81cc8160a003f083f000fc01b4003f0523000fc157c003f02e7000fc015c003f004f000fc01bc003f0061000fc01a4003f02af000fc0024003f0107000fc0ba4003f0033000fc06e4003f077b000fc16c4003f042f000fc1004003f03c5000fc11d4003f0469000fc007c005b010f0016c0114005b05730016c15bc005b04dd0016c12ac005b05650016c15e4005b00770016c166c005b05830016c0b0c005b025b0016c097c005b03990016c0d44005b034f0016c139c005b039d0016c00b40157002f0055c05740157014d0055c049c015701230055c0d64015707310055c088c015706910055c0294015701b1036940296031a00a580c280296069a00a5811a80d6a005f06d10017c1b34005f00fb0017c03bc09d9002d82af800b608d2002d823a800b60ade002d82bc800b60b06002d81cc800b609ce002d81ce800b605d2002d8200800b60a46002d8255800b60012002d8083800b6107e002d80dc800b6059e002d83bd800b60b62002d8052800b60156002d8061800b6069a002d81a5800b60a76002d810d800b60d22002d8347800b6046a002d8119800b60c72002d81ad800b60a26002d8143800b601f2002d80e2800b60da2002d832c800b602ba002d80f9800b6029a002d8091816aa005701070015c02740057078b0015c00bc005701150015c03cc0da1001f82918007e0012001f80838007e054a001f841f8007e0372001f81678007e0abe001f81748007e085e001f82008007e05ce001f81e28007e08ea001f82348007e0c3e001f80158007e0956001f80658007e003e002d81a9800b6123a002d826c800b60ae6002d82b7800b606aa002d8016802ee0a8600bb82b2802ee0af200bb8052802ee015600bb8061802ee0b3600bb82c1802ee069a00bb81a5802ee0a7600bb81cc802ee043600bb8348802ee0d1e00bb811a802ee046600bb831c802ee06b600bb8289802ee0b2e00bb8144802ee0a2a00bb807e802ee03b600bb80ec802ee0da200bb82ab802ee0a8200bb808f802ee017606e8800fc0024003f055f000fc0ba4003f0401000fc11a4003f0523000fc12ac003f00cb000fc0a94003f042f000fc0b9c003f03c5000fc11d4003f090f000fc1184003f08d5000fc05a4003f001f0067c0294019f00ab0067c223c019f00cf00cec160c033b055300cec133c033b054300cec1584033b059b00cec1594033b056d00cec153c033b01ed00cec086c033b001d04024007e0abe001f81738007e078a001f80d38007e020e001f841f8007e0372001f80ce8007e0a36001f80ae8007e0366001f83688007e003e06cc80d3c0f1c034f03c900d3c006c06f9019d80bb8067605d2019d82008067608d2019d825580676020e019d82178067605ce019d81e28067608ea019d82b8806760ad2019d82ce80676033a01a780d88069e0da201a783668069e034e01c782cd8071e0aca01c782b68071e0af201c782c18071e0aa601c782678071e0a8601c780e38077e0cfa01df80e98077e11ca01df807d8077e01e601df82428077e01d6001a80e3c0714038f01c900e3c1654038f00ef02a84069e0ac201a782a18069e099e01a780d38071e0cfa01c780e98071e06ee01c7807d8071e01e601c782768071e0b1a01c780758071e0862055680d3c0714034f01c900d3c164c034f00ef01b74067602ee019d827380676073a019d8265806760ef6019d82d88067605d2019d82008067608d2019d8369806760daa019d81f8806760e62019d80c6806760316019d80c280676111e019d82c68067611c6019d821880676046a019d82ab806761072019d80b380676051e076680bbc11a402ef047500bbc153402ef057500bbc15fc02ef02e900bbc10bc02ef02e700bbc0f1402ef039900bbc155402ef058300bbc133c02ef057900bbc150c02ef056d00bbc158402ef056502cd405a60012016982af805a605d201698200805a608d201698291805a6095601698065805a6054a0169841f805a6037201698016805a6014a01698055805a6019e016982c1805a60732016982a9805a602da016980b9805a60fbe016980b48053202e701b100b9c06bc0f75016d81e7805b606d2016d81b0805b608d6053c80b4c160c02d3039900b4c139c02d3039d00b4c154c02d3010700b4c1dec02d305b100b4c0ba402d3040100b4c11a402d3016900b6c1be402db03f100b6c1cc402db02d700b6c05b402e7011f00b9c170c02e706e900b9c031c02e703db00b9c163402e7043102ab405b605ae016d81f8805b605ba016d8368805b60d9a016d83dd805b607a6016d80bb805b60b92016d835f805b607be05ee80b4c0b5402d3058300b4c0e6402d3015100b4c047c02d306d100b4c1b3402d303e100b4c163402d3043100b4c02b40aad015182a9805460fca015181ff81b8a015b05830056c0e64015b04e70056c0e74015b04cb0056c0b1c015b00e70056c03a4015b05510056c1d9c015b01c90056c088c015b08030056c1acc015b06590056c102c0c45) (ReplayFast.packedGroup 3 0x10781f08041e07e2010781e98184a0157083f0055c007c015705230055c143c0157055f0055c0ba4015702e70055c00cc015701b90055c02ac020f00950083c0264020f016d0083c02ec020f01470083c0514020f005f0083c04c4020f005d0083c04cc020f00fb0083c044c020f01190083c1b1c020f05470083c0bfc020f08d90083c14ec020f0795029e403ee02da00fb8366803ee019e00fb837f803ee015e00fb8069803ee0d8e00fb817f803ee0dd200fb81f981fba019f077b0067c11d4019f017f0067c0eec019f070f0067c0224019f01610067c19fc019f07050067c0bac0a7900bb8174802ee085e00bb8173802ee078a00bb823a802ee08d200bb80a7802ee0fbe00bb82c1802ee0af2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e70083c0f14020f077b0083c11d4020f00130083c0054020f05e50083c173c020f00f70083c1224020f00e902fd400b60abe002d8174800b605ce002d8019800b6107e002d80dc800b6078a002d83bd800b6005a010780a38041e028a010780988041e00ba010783808041e0232010780d68041e0da2010783668041e0da60107836a8041e079a) (ReplayFast.packedGroup 0 0x83c0eec020f))))
def a11 : List (Nat × Nat) := [(8,0x1fc0f007202f815807f01680a004001f), (15,0xce04801c40c2051), (21,0x6b10d282000fe06e03081500a004d01f008003e00e), (22,0x3c018007f03701840bc05001f00c005a020), (23,0x5a60b002000c205e0280134092020), (82,0x30417a0ae03f81ec0d602e), (85,0xf0067030015809003f81b80c203001680a004000e), (86,0x65f07783a01c80d606703041600a904881840b2057), (93,0xd285c419c09004001b80c205402800c004000e), (103,0x1a503e01a40c805901d00e406c028), (125,0x34a160067030012008003e01b80d406903201840bc05001e00e806c030014008001c00c), (131,0x6940c205d02c815009e03901b00a002200f), (168,0x69d0d2853819c07b03701a40bc05402800b403e00e), (182,0xd28154074036), (185,0xd6217f04001b80c2054028013c04000e), (187,0x6b00d2833803e00f), (211,0xce02a808803e00f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43818c8010e0aa60043817f8010e0706004381c08010e0a86004382578010e0b06004383638010e051e004382538010a0203083f0080c06e40203050f0080c1b44020306cd0080c0454020309130080c157c02030101004340456079a0115841f804560abe0115817380456078a011583bd8045608ea011580908045601e201158074804560c220115807b8184a0203050f0080c244c0203083f0080c06e40203055f0080c1dec020300bd0080c06ac020300c90080c06bc018100c980c78032607c606e08060c0b1c018303cd0060c157c018302e70060c0f140183077b0060c0304019306070064c184c019300e7037540306059600c181e68030605aa00c1841f803060abe00c1817380306078a00c183bd8030605a600c180918030607e600c18373803060e5200c1834180306020200c182e9803060bd200c1835d80306052a00c1800a80306058a00c18151803060c4600c1817d803060a2600c180e58200a017b03cd005ec1b4c017b06d5005ec0f84017b02dd005ec0f4c017b03f1005ec17bc0d7d008783688021e079a008781738021e078a008783bd8021e0156008783a78021e0e9a008780d78021e0c26008781f881b5200eb083f003ac021c003d00518287801461226005182af8014605d2005181738014600660051823480146085e0051833280146107e005180dc80146078a005183bd8014608ea005182918014600ea0051804380146005a0051804d80146012a0051804c8014602da00518060801460192005180ae8014602b2005180ad80146036600518368801460d9a00518067801460dfe005180498014600a200bd8048802f6017a0115833f8045605d60115829e80456020e011581f08045607be0115837c804560dce011580ba8045607f201158382804560c160115802e8034a020f077b0083c11d4020f0107008ac1c14022b00f1008ac03a40bf9010783bd8041e08ea010782f18041e01d605f88069c0b5c01a703e10069c0f7c0b8d00bd83bd802f608ea00bd805e8034e0bc200d380758034e01de00d382f88034e07c200d381ef8034e0df200d382398034e091a06e68067c05b4019f077b0067c11d4019f03bb0067c033c01a7067f0069c0bac01a7053d0069c05f401a704890069c058401a705d90069c03f40e0900cf81dd8033e0ef600cf823a8033e011200cf82f08033e0e1e00cf807b8033e01d205f08064c148c0193002d0064c0264019300950064c157c019302e90064c0b9c019300330064c20fc019301b90064c0f140193077b0064c11d4019301470064c0514019301350064c04c40193005d0064c04cc019300cf0064c1b34019301190064c047c019301b10064c1bfc019300c90069c19fc01a702eb0069c14f401a7017b0069c1c1401a701630069c182c01a703f10069c0fcc01a706f90069c1b9c01a7072903184032605ce00c981e2803260ef600c980648034e0c0600d381f88034e07e600d3837c8034e0dce00d38394818c2019f02e70067c0f14019f077b0067c11d4019f00cf0069c1bfc01a700d30083c06b4020f0107008ac19fc022b02eb008ac14f4022b0179008ac1c14022b0163008ac182c022b03f1008ac0fcc022b06f9008ac1b9c022b072903184041e035a010780698041e05ce010781e28041e0ef6010780648041e0c06010781f88041e07e60107837c8041e0dce01078394818c201af055f006bc0ba401af02e7006bc00cc01af083f006bc0f1401af077b006bc11d401af0147006bc051401af0131006bc017401af0133006bc035c020f01190083c047c020f06ff0083c1ba4020f03f30083c180c020f07b10083c19fc020f05b50083c1da4020f02eb0083c1e74020f053d0083c05ec0ab900d780b68035e0d9a00d780558035e019e00d7806981bfa018302e90060c10bc018304010060c11a4018303190060c0d4c018303670060c0d7c018304d30060c20c4018307230060c2044018301ed0060c11b4018301e7039e402ae0dd200ab81f981fba010f02cf0043c20fc010f055f0043c0ba4010f042f0043c1004010f04690043c0b0c010f00d70043c0384010f049d0043c0c64010f036f0043c134c010f051f0043c1484010f01c90043c1474010f01fd0043c0744010f01cd0043c144c010f046f0043c0754010f06b5032b401d60a4600758287801d60abe00758174801d605ce00758019801d6107e007580dc801d6003e00758055801d6005a0075804a801d60132007580b6801d6020e007580a3801d6028a0075802f801d602620075802e801d602660075803a8021e0d9a008780898021e02320087837f8021e010e00c18362803060a8e00c1817f8030611b200c1829d803060f2a053c8043c20fc010f055f0043c0b9c010f03c50043c1dec010f04750043c0e84010f03b70043c126c010f070f0043c021c018305ff0060c048c0d11007582af801d6019e0075837f801d6015e0075803a803060d8a00c1846c80306060e00c1829e803060f3a00c180bc80c1200eb083f003ac157c00eb02e7003ac0f1400eb077b003ac11d400eb03a1003ac0ee400eb00c1003ac126c00eb0689003ac01d4022b015f008ac19fc022b0705008ac0bac0a79010782af8041e02da0107841f8041e003e010782918041e05ce010780ae8041e029e010780ac8041e0da2010783668041e020e0115837f804560126011580488045600b60115808a805360a8e014d817f8053611b2014d829d805360f2a053c808ac05b4022b02e7008ac0f14022b077b008ac11d4022b06c5008ac0e84022b03b9008ac1794022b05dd008ac1784022b0689008ac004c022b067f008ac03b4022b0383008ac0bac022b079d01c04041e0abe010780b68041e107e0107800f8041e022a01078083805360a8e014d846c805360a76014d83ca814f2022b03bb008ac05b4022b0469008ac11d4022b054d008ac15d4022b057f008ac1554022b0367008ac0d7c022b04e7008ac11ac022b039d008ac14ec022b053d008ac132c022b017d008ac1c3c022b078d008ac03f40bb1) (ReplayFast.packedGroup 3 0x10181e6804060a1e0101848980406107e010180dc804060abe010183bd804060182010180d7804060da60101836a8040605c2010181e9804060bda07028021c20fc008701b90021c143c008700750021c1b44008706cd0021c04540087055f0021c11a4008704750021c1534008705750021c15fc008703cd0021c1514008705890021c168c008709130021c010c0203047d0080c14ec0203053d0080c1e34020304cb0080c20240203039d0080c06ac020301af0080c139c020300c90080c1554020300c100434010e107e004380dc8010e0a1e0043803a8010e0da2004383668010e022a004384898010e0abe004381748010e0802004383bd8010e08d20043805e8010e034a004380808010e0a66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x430043c021c020303190080c0d9c020303830080c0e04020304af0080c08d40203028f038d4021e0abe008782878021e107e008780dc8021e0d9a008783688021e022a0087805f8021e122600878043804060202014d83a18053607c2014d837380536035e06d2805fc0b9c017f03c5005fc1dec017f03f3005fc02fc029b0607037540406022a) (ReplayFast.packedGroup 1 0x8700750021c157c0087048f0021c143c0087083f0021c06e4008702e90021c1004008704690021c1b44008706cd0021c04540087))))
def a12 : List (Nat × Nat) := [(33,0x5801e00e4067030417c0a904801fc0f806a03481900c204c01f00f006002a014008003c00c), (40,0xf007203381800be05601fc0c203001680a004001e), (58,0x3c019c0be05481840a201e), (85,0x6942c014e04001b80d406903201840bc054028013c04000e), (94,0xbf02000fe07803901b80d205e02e816407c036), (95,0xd281e00d4069032016408e028), (96,0x29c0f0072033815209003e01e00dc06a03481900c205e02e81680b2050027813005000f), (100,0x9d01fc0ba05b01f00f007602a), (103,0x1a503201840ba05901d00e406c028), (105,0x5c40dc06c03581740b602a), (107,0x7170b803c018008003701840bc05002780e806c03001680a004000e), (131,0x1a503e01d40c806102d01640a801c), (138,0x7801e40d406903201840ba059)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd000ac0f34002b00bb000ac0284002b00f5000ac03f4002b0015007fc154c01ff0555007fc160c01ff058d007fc15e401ff0431007fc15b401ff0557007fc159401ff00eb007fc166c09d90015817480056085e0015817380056078a001582348005608ea001582b8800560ad2001582ce800560026001582a38005601fe0015807881212002702e70009c0f140027077b0009c11d4002700150009c004c029b05e500a6c03ac0bf500ff814d803fe091e00ff8174803fe085e00ff8173803fe078a00ff8234803fe08ea00ff82b8803fe0ad200ff82ce803fe0ac600ff8200803fe05e200ff82a3803fe0a9200ff8182803fe095e00ff82b0803fe0b3200ff8242803fe09c600ff8111803fe0e6e00ff82cd803fe01d600ff817a803fe0aca00ff827b803fe0ada00ff8348803fe0af200ff8212803fe0b0600ff8238803fe073200ff821c8155a0143029b0050c0b1c014303cd0050c143c014304690050c0ba40143042f0050c1994014304750050c1534014305750050c15fc014304010050c0b9c014303c50050c028401ff0533007fc0c6401ff0553007fc155401ff02ff007fc150c01ff04af007fc160c01ff04a7007fc1cdc01ff0579007fc0d4c01ff056d007fc13dc01ff0565007fc166c01ff00c1007fc03c401ff00ed007fc03a401ff0593007fc0dbc01ff0557007fc10e40e4100c181c180306070200c18147821d2014302c70050c11a4014302e90050c10bc014306650050c0b9c014303c50050c11d4014305710050c15a40143059d0050c0284018303c10060c03fc018305470060c0304029b00f10242403fe078200ff81d4803fe079a00ff8173803fe078a00ff823a803fe002a00ff8007803fe0ba200ff82f2803fe01fe014d80778053607c2014d81ef805360df2014d824681b9a018302e90060c1004018304690060c0bc4018304af0060403fe078200ff81d4803fe059600ff835d803fe01fe014d82ea80536002a06a28050c0b1c0143048f0050c11a4014302e90050c10bc014306650050c0b9c014303c50050c11d4014305710050c15a40143059d0050c158c014304010050c0284029b02f100a6c151c029b054900a6c0c1c029b04af00a6c138c029b02f500a6c0304029b04f700a6c03c4029b059500a6c0884029b069100a6c08ec0d1d00c1818380306091e00c1817480306085e00c182008030608d200c1818280306051e00c183af81c6a014302e90050c10bc014302e70050c0f14014304690050c11d4014305710050c15a40143059d0050c1b14014300150050c004c0143050d0050c0ee4014305cb0050c150c014304850050c1a24014300f70050c039c0a21004380048010e0abe004382348010e05d2004382178010e0cca004380088010e00ea004380288010e0a1e004384898010e05ce004380198010e107e004380dc8010e08ea004382a68010e0aea004382bf8010e0802004380a38010e028a0043809a8010e00be0043802a8010e02620043802e8010e02660043802180286018200a1808980286023e00a180d8802860142014d8299805360632014d82aa8053605fe014d81c1805360a86014d82578053609ce014d836380536094e014d81ce8053606a6014d8265805360f42014d827b805360ece014d8147821d20143083f0050c06e4014301470050c04cc014301310050c157c014302e70050c017c014301350050c0514014302e90050c00cc014304690050c11d40143054d0050c15d40143057f0050c10bc014303c50050c0284029b07a100a6c0e74029b04e700a6c0e64029b058300a6c15e4029b056d00a6c1594029b059b00a6c1584029b077100a6c151c029b083502a24028605ce00a181e2802860ef600a180a6802860142015f80458057e0df2015f816e8057e07e2015f83008057e0c1a015f835f8057e058a015f81ed8057e0966015f83738057e0e52015f816481a0a029b02e700a6c0f14029b077b00a6c057c029b06c700a6c0054029b001300a6c122c029b03f100a6c0fcc029b014d037c4057e091e015f81748057e0802015f82348057e05e2015f81838057e060a015f817c8057e095e015f81478057e046a071a80a6c1b9c029b072900a6c0b84029b03e900a6c18c4029b0193038140306107e00c1809980306026200c1809a80306001200c182af8030608d200c1817480306085e00c1833280306002200c1803a80306091e00c1828780306122600c1817380306006600c180dc80306080200c18368803060d9a00c1816380306022a00c1806080536035e014d805f805360632014d81c1805360702014d825780536051e014d83af81c6a0183055f0060c11a4018304750060c1534018305750060c15fc018303cd0060c1514018305890060c168c018302c70060c0b2c018302d50060c0b64018302e90060c10bc018306650060c20fc018302e70060c0f140183077b0060c0304029b008700a6c0ac4029b007b00a6c1be4029b02e100a6c0f84029b070300a6c0654029b019700a6c17b4029b060f00a6c1aec029b070500a6c0b14029b02d300a6c0a8c029b053d00a6c18ac029b051300a6c0bb4029b022100a6c14dc029b010100a6c1f64029b04b503274040608d20101811a81cca010f077b0043c11d4010f00870080c1be4020302e10080c0f84020307030080c0644020301970080c19fc020307050080c0bac0a7900c1805080306011600c1804381be2017f055f005fc1b34017f06d1005fc0454017f00bf0060c0f34018306e70060c02ac018303df00604021e05ce008781e28021e0ef60087816e8021e07e2008781e98021e0c1a06be8021c20fc008701b90021c244c008700750021c05140087050f0021c157c008704690021c11d40087054d0021c15d40087057f0021c0ba40087042f0021c0b9c008703c50021c010c010f01130043c06c4010f06d30043c1b54010f084b0043c0e74010f04e70043c0e64010f05550043c160c010f05790043c15b4010f05650043c166c010f05610043c150c010f05470043c14340d8d) (ReplayFast.packedGroup 3 0xa382178028e05ce00a381e28028e099600a381ce8028e09ce00a381cc8028e0b0600a382bc8028e0ada00a382b28028e0b3600a382cf8028e0ac200a384818028e0a8600a382b78028e105600a38051802a6015200ff82bb803fe0616057c8050c1da40143028f03b34010e0abe004381748010e0802004382348010e0956004381738010e00660043841f8010e028e004380a28010e0162004380988010e022a0874800ac0024002b055f000ac11a4002b02e9000ac10bc002b0665000ac0044002b0075000ac0144002b050f000ac244c002b083f000ac06e4002b0475000ac1534002b0575000ac15fc002b02e7000ac0f14002b0043000ac0574002b014f000ac056c002b01b3000ac1b44002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b3007fc056c01ff03cd007fc0f8401ff03df007fc03dc01ff06f9007fc1b9c01ff0473007fc177c0919008b82af8022e05ce008b81e28022e0ef6008b82f68022e0c26008b84228022e02ca008b837c8022e05c2008b804581c0a015300a1043a4028e0abe00a384118028e05d200a382008028e08d200a382558028e091e00a3823a8028e0a9a) (ReplayFast.packedGroup 0 0x1ff))))
def a13 : List (Nat × Nat) := [(9,0x1a503081680b2054027807002200f), (10,0x7f03c01c80ce05f02b012007f01800b4050020), (33,0xe2e170078030417c0b0054824410007c03701840ba05902800c005a028), (67,0x6942fc08003f81f00f006e03501a40c805e02e8164074036), (69,0x5f81e008003f81f00f206e03501900bc05a02b01500a0030), (80,0x74108083040f8078), (81,0x3a01c5c25c0fe07803901c00c105f02a412207f02780c005a01e), (84,0x7410d2830417c0b005482800f8078), (95,0xb005381e00e406702a412008003e01b80d406903201840bc0500278130050020), (96,0x34a0ce06082f81600a905001f00f004e), (127,0x17104001fc0dc06102f01740b60500278120068018), (128,0xd986941fa0fa07603701820bb)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e70051c0b64014701350051c017c014705810051c095c014702510051c14c4014705190051c10a401470411034040146008600518291801460abe005181748014605ce0051801980146107e005180dc80146078a005183bd8014608ea005180a380146028a0051802f8014602620051802e801460266005180288028e022600a3808c8028e0e0200a3837f8028e012a00a3804c8028e011200a380908028e02f600a383018028e0a7a00a3833f80baa011305230044c1c04011300990044c0254011306ff0044c11d4011300550044c0194011303b70044c1b14011303070044c0c14011308d903ce401560ef60055823a801560112005580b0801560cfe005583828015605d6053c8028c20fc00a301b90028c051c00a301330028c157c00a302e70028c017400a301310028c017c00a301350028c0b6400a301450028c0ba400a300330028c11a400a304750028c153400a305750028c15fc00a3042f0028c0f1400a30051002ac1e8400ab039d002ac139c00ab0399002ac160c00ab0579002ac15b400ab0565002ac166c00ab0771002ac151400ab080b002ac1b4400ab01150366401460086005182af8014605d2005181738014600660051841f80146037200518217801460802005181e2801460ef60051823a8014600a20055816680156020a005580818015600aa00a383618028e079a00a381658028e0bce00a382f58028e0bea00a383098028e0d7600a381698028e024600a381518028e075e00a3823b8028e0a2600a380328028e015e00a380458028e05e200a3817e8028e05f600a382628028e010e00a381268028e04ae00a3820c8028e0cd600a3832e8028e081e06808045c1b14011706c70045c0e840d11008781748021e085e008782008021e098a07368032c148c00cb07010032c1bfc00cb009903874015602060055808280156059a0055841f801560372005582af8015608d20055823a801560a9a005582ba801560afe0055817480156085e005582008015605ce005581e2801560ef6005581e580156058e005582a2801560be60055830980156101600558169801560246005581ce8015608ee0055835e80156099600558150801560772005581dd801560ed200558258801560dfe00558057801560d8a005581788015605fa0055817d80156098a005581268015604f60055812b801560e6e00558214819aa00a305230028c157c00a302e90028c0b9c00a300330028c20fc00a301b90028c1b4400a306cd0028c00b400a300950028c026400a300cf0028c021c00a301ad037f4010e107e004380dc8010e0abe004382348010e08ea004382b88010e0ad2004383bd8010e0b62004381748010e085e004382008010e05ce004381e28010e1042004380878010e0b3e004382d08010e05e2004381878010e0aca004382b08010e01ca004380a08010e0ada004382a18010e0af2004382538010e0b06004383b08010e0f32004381cc8010e00ca004380a38010e028a004382738010e00aa004380988010e073a004383798010e07ea0730800ac0044002b055f000ac11a4002b02e9000ac10bc002b0665000ac0024002b083f000ac06e4002b0913000ac0144002b0075000ac0054008700430045c0574011701470045c0514011701350045c0b54011700490045c1e84011701270045c0e74011707e30045c139c07310049841f80126028e00498099801260abe004984118012605d2004982008012608d2004982558012605ce004980198012608ea004982a6801260aea004982bf8012610ea00498058801260b46004982c4801260a8a004981c580126051e03888021c157c008708230021c0024008700750021c143c008709130021c20fc008701b90021c1dec008704750021c1b44008706cd0021c0f34008700430024c04cc009300f90024c03d4009300fd0024c051c0093015b0024c06cc009300a30024c022c009300490060c03c40bf900a382348028e08ea00a382a68028e0aea00a382bf8028e05d200a382178028e080200a3818c8028e0aaa00a381bb8028e0a4200a382c68028e04ca00a382188028e06de00a380738155a0093083f0024c0024009301b90024c244c009300750024c143c009306d10024c1b34009300430024c04cc009301470024c06cc0093015b0024c055c009300fd0024c03d4009300f90024c157c009302e90024c0b9c009300330024c11a4009304750024c1534009305750024c15fc009303cd0024c1514009305890024c168c009308230024c1004009304ab0024c123c009302cf0024c1dec009300a30024c1d9c009302230024c1a44009300490060c0a6c0183008b0060c17f4018302a10060c03bc018304b10060c10ac018304250060c19f4018301c90060c0c54018305870060c20c4018304710060c0e640183043902ab4022e01d6008b81e98022e07a2008b82ed8022e0df2008b83738022e0e5206308024c056c009304690024c11d40093054d0024c15d40093077b0024c1ba4009307df0024c0f44009305fd0024c03bc009305870024c0a040fc5004382af8010e05d2004381738010e0066004382348010e08ea004382a68010e0aea004382bf8010e079a004382a28010e0b12004382d18010e1046004382008010e09560043803a8010e0a1e004384898010e107e004380dc8010e085e00438021801260092008b818c8022e0aaa008b80608022e0a42008b80768022e01d2008b81b78022e0aae008b81328022e0862008b81bb8022e01e6058c8024c06cc009301550024c055c0093055f0024c0ba4009302e70024c00cc009304690024c11d40093054d0024c15d40093057f0024c0f34009305450024c1624009305a30024c208c009304010024c12ac0093083f0024c06e4009302cf0024c10bc0093077b0024c028c009300a90024c03c4009300ed0024c03a4009300ff0024c17f40093008b0024c0a8c009303c30024c0f04009302d70024c04c4009305130024c11dc009306f10024c0884009301c50024c1acc0093004900a6c243c10d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d0002c050c000b06eb0002c0aec000b05310002c19cc000b02bf0002c0944000b062f0002c1abc000b02b90002c0224000b00ef0002c00140db10089817380226078a008983bd8022605d200898019802260bfe008982918022608ea008983088022601220064802ec0ba400bb02e7002ec00cc00bb005f002ec0174011100af82af802be05d200af8217802be05ce00af81e2802be08d200af823a802be0b0600af82bc802be0ada00af82b2802be0b3600af83b8802be0ef600af8019802be0c0e00af841f802be0da200af8366802be059600af8051802be028600af8375802be01de00af8073802be0c2200af807b8184a0147083f0051c157c014704690051c11d40147054d0051c15d40147) (ReplayFast.packedGroup 2 0xb055f0002c0ba4000b042f0002c0b9c000b03c50002c11a4000b04750002c160c000b05790002c15b4000b05650002c166c000b05610002c151c000b07710002c1dec000b00330002c181c000b06050002c20fc000b01b90002c0b3c000b00af0002c044c000b01190002c046c000b))))
def a14 : List (Nat × Nat) := [(2,0xd3817007803b81c80de068833c1800ac055828412008e03f81f00f006a03301840bc05001800b4050020), (10,0x3f81e00e406702f815807f01800b4050020), (33,0x78039019e0c105f02400fe06101800b404001e), (36,0x2e00f0072030417c0a904882000f006e02800c005a028), (40,0xb803c01c80cf05f02b012007f03701840a003001680a004001e), (42,0x69427207c03c0190074036), (50,0xa004e018008003f81e007803401800a0040018), (67,0x34a0de06782f814009f), (68,0x34a14006002000fe07803501980a803001680a0040018), (69,0x2201080280120060028010006002200c), (81,0x34e03c01c80dc068833c1580ab05082400da02d), (87,0xd381700b003c01c80d106782b01560a104802000f006a03301840bc05001800b4050020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b80468016e0a4a005b803f8016e0fae005b846c81e72000b00430002c0304000b055f0002c11a4000b02e90002c10bc000b06650002c20fc000b01b90002c1004000b02e70002c0f14000b04750002c001400b7015d002dc053c00b70159002dc017400b7005f002dc016c00cb01050032c040c00cb00650045c1b0c011703cd0045c02bc011703990045c160c011705790045c02240117056d0045c15940117059b0045c167c011705610045c03cc011705430045c151c011704cd0045c1d84011704a70045c21ac011704930045c20a4011701ed0045c07fc011706770045c0824011702070045c11dc0117046f0045c091c011701dd033d401960a46006583bd8019608ea006581e58019601e200658057801960bfa006581cc801960122006582c1801960e020065837f8019601120065804c8019602fa006582668019608d6053c802dc148c00b7055f002dc0ba400b702e7002dc00cc00b7083f002dc06e400b7042f002dc0f1400b70469002dc11d400b70571002dc15a400b7059d002dc00b400b706d1002dc1b3400b70095002dc026400b703cd002dc03c400b700ed002dc033c00b706ff002dc024400b7005b0032c149400cb05dd0032c022c0a8d005f80218017e00ba005f80608017e107e005f80dc8017e0abe005f81748017e085e005f82008017e05ce005f81e28017e08ea005f82348017e00be0065808280196020600658032804560d86011581e680456015e011581cc804560b06011582bc804560ada011582b2804560b36011582cf804560ac2011582a1804560a8e011583b080456094e01158435804560926011584148045603fe011580fc804560cee01158044804560412011581038045608ee011582378045601e601158123804560cf6011580ee8133201e705230079c02640a4d008982918022608d20089823a802260a9a0089842e802260aee0089804a81c0200cb01030032c041400cb02cd0032c148c00cb04690032c11d400cb054d0032c15d400cb057f0032c0ba400cb042f0032c0b9c00cb03c50032c1dec00cb03cb0032c0b1c00cb05450032c179c00cb00af0032c202c00cb03990032c0e7400cb05830032c022400cb04cb0032c15e400cb04770032c1d9c00cb056d0032c09fc00cb05650032c166c00cb05610032c150c00cb05470032c1d8400cb04a70032c21ac00cb04930032c20a400cb093d0032c07fc00cb00510032c161c00cb00ef0032c13b400cb0091003240306107e00c182af8030605d200c1821780306080200c1826d81f4a015f05570057c10c40b19008983bd802260796008982f380226058e008982918022608d20089823a802260a9a008982ba8022605d2008982178022605ce008981e2802260b06008982bc802260ada008982b2802260b36008982b0802260a86008982a3802260ec2008982538022610d6008982498022610520089849e8022603fe008980fc8022604020089833b8022600a200898104802260b0e0089842e8022601de0064802fc148c00bf055f002fc0ba400bf02e7002fc00cc00bf083f002fc06e400bf077b002fc11d400bf002d002fc1b4400bf06cd002fc025400bf0099002fc0f3400bf00cf002fc1bfc00bf0093002fc024400bf005b002fc017c0113053d0044c1c14011305e30044c0ee4011306c50044c0c1c0113079d01824017e0ef6005f823a8017e05d6005f846c8017e0cfe005f83628017e077205e0802ec0b0400bb055f002ec0ba400bb02e7002ec00cc00bb083f002ec06e400bb0469002ec11d400bb054d002ec15d400bb057f002ec1dec00bb05b1002ec10bc00bb0401002ec0f1400bb02db002ec050400bb0139002ec04f400bb07d1002ec0e7400bb04e7002ec0e6400bb0583002ec15e400bb056d002ec15bc00bb0565002ec136c00bb059b002ec167c00bb0749002ec20a400bb0771002ec07fc00bb0201002ec151400bb080b002ec1b3400bb02c7002ec014400bb0587002ec03b400bb00ef004440146049208028002c010c000b05230002c0b04000b055f0002c0ba4000b02e70002c00cc000b04690002c10bc000b06650002c20fc000b01b90002c11d4000b054d0002c15d4000b057f0002c1dec000b05b10002c1004000b03c50002c0144000b02db0002c0504000b01390002c04f4000b07d10002c0e74000b04e70002c0e64000b05830002c15e4000b056d0002c15bc000b05650002c136c000b059b0002c167c000b07490002c20a4000b05610002c1dc4000b04b90002c1d44000b01f90002c151c000b05450002c19dc000b080b0002c001400bb0093002ec04cc00bb0143002ec017400bf06d1002fc1b3400bf01150057401760556005d817480176085e005d817380176078a005d82348017608ea005d82bc801760ada005d82b2801760b36005d82b0801760a86005d8291801760a9a005d8200801760226005d808b801760232005d83b0801760de2005d8380801760752005d804a801760a7e005d8103815da000b055f0002c0ba4000b02e70002c00cc000b04690002c11d4000b054d0002c15d4000b057f0002c10bc000b03c50002c160c000b05790002c15b4000b05650002c166c000b07710002c1514000b05890002c168c000b07b10002c1dec000b06050002c20fc000b01b90002c1da4000b0005002ec017400bf06d1002fc1b3400bf02cb002fc045400bf00a300a1401760abe005d817480176085e005d817380176078a005d82348017608ea005d82c1801760af2005d82b6801760aca005d82cd801760ac2005d82a3801760a86005d841f801760a9a005d82ba801760802005d808980176023a005d83b080176001e005d809a8017600be005d8051801760b02005d83628017604ee005d8129801760742005d8259801760d5e005d812281502001f055f0007c0ba4001f02e70007c00cc001f083f0007c11a4001f04750007c1534001f05750007c050c001f01270007c161c001f02570007c0924001f052f0007c1604001f06af0007c18b4001f000f002ec0af40d91) (ReplayFast.packedGroup 4 0x5816080016107e000580dc80016059e000582af8001605d2000582178001608020005817380016078a0005823a8001608d200058021800160a460005806080016000a005f81618017e01ca005f80708017e0fda005f81788017e0a8e005f81808017e05f6005f825c8017e0e92005f82b08017e0926005f82cd8017e05ea005f82b28017e0136005f82b68017e0af2005f82c18017e0732005f80328017e00fe005f81828017e00b6005f80ac8017a00ff055f003fc1dec00ff05b1003fc20fc00ff02e9003fc0b9c00ff0033003fc1f4400ff00c1003fc245c00ff01ad003fc1b4c00ff06d5003fc059c00b9005f82918017e0abe005f81748017e085e005f82498017e05ea005f804d8017e0182005f802d8017e035a005e8032c041400cb010300574017e0abe005f82348017e08ea005f81748017e085e005f81738017e078a005f82a38017e0ac2005f82cd8017e0aca005f82b68017e0af2005f82c18017e0732005f83bd8017e0b62005f841f8017e0066005f83f68017e0fa2005f81808017e0586005f82008017e0da6005f836a8017e0f56005f83eb8017e0f3a005f802e8017e02d6005f80b78017e0e62005f80c68236200bb0557002ec02bc00bb023f002ec062c00bb06b1002ec116c0b5d005b82a38016e0a46005b841f8016e0abe005b81748016e085e005b81738016e078a005b82348016e08ea005b82b88016e0ad2005b82ce8016e0e02005b83838016e0126))
def a15 : List (Nat × Nat) := [(2,0xf0072033c17c0ac04801fc0c203001680a004001e), (7,0xd381700a605101e00ee07203781a20cf04702000f206c02800c005a011), (40,0x3a01c80d8068833c192088), (45,0x2800f907803801800ac04802000a203e01800b4040010), (46,0x1d08e066b107783901bc0d0067832411c07f03d81900ac054), (50,0x6b103f81840be054), (68,0xcbc1a50a0030017408003f80c0050020), (87,0x35881680ac054), (96,0x78033c18008f), (121,0x5a60a0030010007f01b80c005a020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b823a801ee0ada007b8493801ee0aca007b84818167a00df00090037c157c00df04690037c0ba400df042f0037c199400df083f0037c01a400df006d0037c148c00df00150037c01d400df050f0037c244c00df02e70037c015c00df004f0037c01bc00f70061003dc0abc00f701b9003dc100400f703c5003dc11d400f70045003dc0bfc00f702f1003dc151c00f70301003dc130c00f704af003dc158400f700a7003dc166c00f70565003dc15b400f70579003dc160c00f70399003dc01ec012b0095004cc146c0133015d004cc1b44013306cd004cc03c4013300ed004cc03a4013300ff0057402560abe009582348025608ea0095817480256085e0095817380256078a009582a3802560ac2009582cd802560aca009582b6802560af2009582c18025607320095827380256073a00958200802560e6e00958180802560ae2009582b4802560b3a009582b1802560a920095801980256107e009580dc80256059e009583bd802560b620095816a80256024200958093802560e62009582d58025605f60095822c8025601260095836680256058e00958078802561006009580e581652012702df0049c047c012701b10049c0244012700af0049c1634012702c50049c059c012704430049c1be4012704710049c0ffc012704730049c1504012701c30049c07540127062504014024605ae0091806380246031605c2803dc157c00f70469003dc11d400f702e9003dc10bc00f702e7003dc0f1400f70547003dc158400f7059b003dc159400f7056d003dc15e400f70583003dc0e6400f704e7003dc0e7400f704cb003dc100400f70523003dc12bc00f70301003dc002400f7050f003dc244c00f70665003dc20fc00f701b9003dc15c400f70569003dc167400f70305003dc02a400f70223003dc1a4400f7008b003dc01ec0123015d028d401ee0362007b82af801ee08d2007b823a801ee05d2007b8217801ee05ce007b81e2801ee0a8e007b82b0801ee0b36007b82b2801ee0ada007b82bc801ee0b06007b81cc801ee09ce007b81ce801ee0a1e007b8489801ee0066007b841f801ee0372007b83bd801ee0b62007b8200801ee00f600918369802460daa009180c28024607e207308045c1b44011706cd0045c03d4011700fd0045c02bc011700eb0242401ee05aa007b8171801ee0abe007b8234801ee08ea007b8174801ee085e007b8173801ee078a007b82a3801ee0ac2007b82cd801ee0aca007b82b6801ee0af2007b82c1801ee0732007b8273801ee073a007b8200801ee0986007b8257801ee0e6e007b8053801ee0602007b82b8801ee0ad2007b82ce801ee0ac6007b82a4801ee05fe007b8287801ee1226007b8332801ee107e007b80dc801ee0ef6007b82d8801ee023e007b80d0801ee00be007b8057801ee0b1a007b821e801ee0882007b8221801ee08e2007b814f801ee0116007b8048801ee0126007b803d8025603f6009580e580256080a00958236802560962009582a08025608ba009582158025608e6009582d7802560c6a00958062802560cd602fc8049c0b14012702c70049c03ac012705950049c072c012701d50049c1acc01270623035440246053e0091817d8024601ce0091803d80246052e0091820d80246080a06748045c0a7c011702d50045c157c011702e90045c10040117042f0045c130c011700a70045c151c0117050f0045c11a4011706650045c0b3c011702e70045c0f14011704750045c15c4011705690045c16740117066f0045c198c0117023d0045c022c0123007b0048c07ec012301cb0048c11b4012304b10048c11740123042b0048c18d40a31007b8162801ee0abe007b8234801ee08ea007b8174801ee085e007b8173801ee078a007b82a3801ee0ac2007b82cd801ee0aca007b82b6801ee0af2007b82c1801ee0732007b8273801ee073a007b83bd801ee0b62007b8409801ee0d66007b817b801ee0b56007b803d8024607e605bc8045c0b14011702c70045c03ac011705950045c072c011701d50045c1acc0117062303434017e030e005f807a81bf2002b0821000ac043c061d00058008800160abe000582348001605d200058217800160cca0005800480016107e000580dc800160ef6000582d88001608020005817380016078a0005823a80016002a000580028017e09ba005f80928017e0086005f82cf8017e0636005f81878017e0aca005f80a08017e0ada005f82bc8017e0b06005f81cc8017e09ce005f80328017e073a005f82658017e0b6a005f802f8022e0586008b806e8022e01c2008b803b8022e062e008b818a8022e0a46008b80e48022e0136008b84838022e0232008b80ac8022e035a008b83698022e0daa008b83d58022e0ed2008b8045802460aba009180b38024602ca0091805780246031607308045c15e4011705830045c0e64011704e70045c0e74011700650045c0ba4011702e70045c00cc0117077b0045c16c4011704010045c11a4011702810045c1e740117008b0048c02340123007f0048c1b3c012303e10048c02bc0123016b0048c05bc012307310048c153c0123018d0048c11ac0af5008d827380236073a008d802e80236058a008d80b5802360966008d82d5802360496008d812081ac2011704e70045c0e74011700650045c1dec011705b10045c0ba40117093d0045c01fc011706cf0045c0f84011700af0045c16340117016b0045c092c011705ab0045c0904092d007f8163801fe07a6007f8354801fe086a0556802fc157c00bf0469002fc11d400bf02e9002fc10bc00bf02e7002fc0f1400bf0005002fc010c00bf059f002fc159400bf056d002fc15e400bf0583002fc0e6400bf04e7002fc0e7400bf031b002fc019400bf083f002fc049400bf030f002fc050400bf0571002fc15a400bf05a1002fc100400bf04dd002fc199400bf01b9002fc017c00ff0823003fc01dc00ff025b003fc097c00ff0317003fc0c5400ff019b003fc0574005d005f841f8017e0282005f82918017e0136002c8021c12e41061) (ReplayFast.packedGroup 3 0x99801980266107e009980dc80266059e0099808e8026602ba009980d0802660a360099802f8026605aa009982c680266087a009982208026608860099823880266012a0099815d80266039200998132802660cb20099833e802660a5e009981a8802660812009982158026601f2009983608026608de009982cb802660d3a00998403802660c5a0099814c80266056a0099805a81a92012b0583004ac0e64012b04e7004ac0e74012b083f004ac157c012b077b004ac16c4012b02e9004ac1004012b0469004ac14c4012b0671004ac1544012b01d3004ac048c012b0519004ac1cc4012b02d7031a401ee0abe007b8174801ee0802007b8234801ee0956007b8157801ee085e007b8173801ee078a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c5004cc11d401330903004cc15cc01330565004cc166c01330099004dc1b44013706cd004dc20dc013700f50057402660abe0099817480266085e0099817380266078a009982348026608ea009982b9802660aca009982cd802660cca00998200802660a42009984188026609a600998171802660b06009981cc8026600ea00998287802661226) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x583004cc154c01330399004cc0ba401330401004cc11a4013304ab004cc00240133042f004cc199401330075004cc143c0133083f004cc06e4013302cf004cc0b9c0133) (ReplayFast.packedGroup 0 0x133055f004cc00540133))))))
def a16 : List (Nat × Nat) := [(2,0x1fc0f007202f815807f01800b4050020), (10,0x6941c80cf06082f805c01e), (33,0x1a506782f813e091), (47,0xbe02000fe07d03601840b603c), (55,0x3f81e00e405f02b012007f01880b404001e), (61,0x18881fc0f007203801820be04880c405001e), (63,0x6b1074037c1a00c904401dc0b2054), (69,0x1ac4b5057f0b002000fa06102f01500a0020), (70,0x1d08d620ef07203781a00cf066832411c07f03d81dc0c8054), (72,0xb081fc0dc06c035816c09e02a), (73,0xd625540b083a01c80e006f832418c0be054828013e08e04202000fe07903701b00d605e02a014009e02a), (74,0xcbe0fc07803901c00dc06883381940c805602440d202d), (76,0xcbe0fe07803901820be05e82e01600ac04f82440fe07d036015007802e016808003c00c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6650002c0024000b083f0002c06e4000b02cf0002c11d4000b05710002c15a4000b02e70002c0f14000b00110002c0014009f02af0027c01b4009f00690027c0184009f00590027c013c00af00570037c148c00df00150037c244c00df050f0037c01d400df006f003dc01ec012305790048c160c012303990048c154c012300b50048c0264012300930048c16840123030f0048c243c012300330048c1b44012306cd0048c03c4012300e90048c13b4012300f70057400ce05be00338273800ce073a003382af800ce05d200338173800ce00660091841f802460ef6009182d8802460802009182348024602ba0091828d8024605aa0091809080246024e00918398802460b560091818a80246012200b980f8802e608b200b980e4802e6015e00b9832c802e6100600b98162802e6044206248049c157c012702e90049c1004012704690049c12ac012700090049c20fc012701b90049c0b3c0127042f0049c0b9c012703c50049c11d4012709030049c1484012705730049c15940127059b0049c024c017306d1005cc1b34017300f1005cc03a4017304ed005cc03dc015d0093826c8024e0a86009382af8024e1062009381748024e0802009382178024e09a6009382738024e073a0093841f8024e0ef6009382d88024e08d20093808f8024e02ba0093828d8024e05aa009380908024e024e009383988024e069e00938049802e604ca00b9815c802e606a200b9806281b9a01330009004cc0b3c01330523004cc02d401330583004cc0e64013304e7004cc0e74013304cb004cc157c013302e9004cc100401330469004cc12ac0133042f004cc199401330767004cc02a401330223004cc02640d2100b582af802d605d200b58200802d608d200b58255802d6063600b5848180d520133055f004cc005401330583004cc154c01330399004cc002401330469004cc0ba40133042f004cc199401330075004cc143c0133083f004cc06e401330475004cc15c401330569004cc0b9c013303c5004cc0264016b05a1005ac0c3c016b090f005ac0094016b06d1005ac1b34016b0837005ac03d4015d002582af8009605d2002582178009608d20025823a800960ae2002582b48009605ce002581e2800960b42002582b0800960a86002582008009609560025846a8009608c2002582c18009607320025827380096073a0025828780096122600258019800960cca0025841f80096037200258167800960ef6002582d880096023e002580ae8009603420025828d8009600be0025816a80096015e0025816280096015a0025804d80096039200258409800960cb200258359800960622002580f7800960b56002580b7800960a82002581f980096004a05bc804dc0b8c01370583004dc0e64013704e7004dc0e7401370553004dc244c0137083f004dc157c0137077b004dc16c4013702e9004dc100401370469004dc0c5401370123004dc02e401370731004dc1b9c01370185004dc0af4013706fd004dc0b2c0129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3c50027c11a4009f04750027c15c4009f05670027c166c009f06650027c06e4009f04930027c24f4009f08290027c07fc009f01f90027c0804009f06770027c013c00af06d1002bc1b3400af02c7002bc014400af033d002bc039c00af00ef002bc02bc00af00f702764013e0abe004f81748013e127a004f81a28013e107e004f81798013e01ca004f83f48013e0af2004f82c18013e0732004f82738013e073a004f81a08013e0372004f81678013e0ef6004f82d88013e085e004f823a8013e05ce004f80898013e0236004f80ae8013e0022004f83458013e0fa2004f805b8013e025a004f80a28013e009e005782ab8015e00ae0059815d80166049200598375801660d5e005981698016608be0476802bc157c00af02e9002bc24f400af083f002bc0bcc00af00e5002bc10bc00af02e7002bc0f1400af0469002bc11d400af0571002bc159c00af059b002bc158400af0543002bc0b3c00af077b002bc16c400af0401002bc14c400af0673002bc0cf400af02bf002bc094400af0123002bc1dbc00af00e7002bc18bc00af06af002bc16ac00af02b9002bc091c00af06d9002bc0e840a81004f82af8013e05d2004f849e8013e009e0057813680142009f055f0027c0ba4009f093d0027c20fc009f077b0027c16c4009f06730027c0cf4009f02510027c048c009f06af0027c090c0b550011841f800460abe001181738004607d6001181f68050a000b055f0002c11a4000b02e90002c10bc000b) (ReplayFast.packedGroup 0 0x9f))))
def a17 : List (Nat × Nat) := [(2,0xfe078039017c0ac03f80b4050020), (8,0x2e00f004001940a0030), (18,0x197c2c20fe07803bc1c80ce06082e01600af056027812207f03e81b00c205402800f005a01e), (25,0x1ac42c20f007783901c00c105802bc15209e04882000fe07903701b00a805002780b405401e), (39,0x6b10d283c01c80de06782f815e0ac052828812008e03f81e00e206102f01500a003001600a004a020), (77,0x197c2f814e07803901c00d1067032015809e04882000fe07d03601a40bc05702800f005a01e), (90,0x3f81e00e4070030417c0b0048815405c01e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1193 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1193 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1193 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1193 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1193 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1193 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1193 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1193 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1193 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1193 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1193 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1193 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1193 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1193 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1193 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1193 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1193 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1193 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1193 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1193 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1193 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1193 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1193 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1193 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1193 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1193 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1193 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1193 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1193 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1193 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1193 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1193 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1193 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1193 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1193 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1193 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1193 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1193 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1193 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1193 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1193 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1193 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1193 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1193 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1193 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1193 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1193 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1193 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1193 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1193 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1193 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1193 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1193 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1193 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1193 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1193 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1193 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1193 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1193 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1193 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1193 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1193 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 3, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1193 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3971) : outRef i%2≠0 → outRef i/2<1193 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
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
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
      · by_cases he23_27 : i<1728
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
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
  · by_cases he31_47 : i<3008
    · by_cases he31_39 : i<2496
      · by_cases he31_35 : i<2240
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
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
    · by_cases he47_55 : i<3520
      · by_cases he47_51 : i<3264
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
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
      · by_cases he55_59 : i<3776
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3971 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3971 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3971 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3971 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3971 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3971 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3971 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3971 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3971 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3971 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3971 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3971 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3971 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3971 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3971 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3971 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3971 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3971 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 41, newAt (1152+i.val)<3971 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1193) : newAt i<3971 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_9 : i<576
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
