import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2bc4abe0be02ef0ba81db06481870630274063c1eb07a818508ac22a2c8cafb2b941b3043c10c042c212084c0bc02ec0b9082caf9016c1c001001cb00f403c00e81c200e4052014c0540344057050c13704c803102c4ab803b40ec03a00a502900a101f407901d40250088021008001d else 0x85841907c030e0c8441410401a3066034f067439d06883d20d281960e6c19b0e68b742cf0afe0f6c30c046811f047411b0e780d703d80f503d02f40da80f30bc0ac002640c50db40c4030836803043672bf005d0b74060017c2ec0bac0800b94abf0050049012031f0c643180114317) else (if page < 3 then 0x2da0b422c10ad9172052c048c12404a012604945a014680dc03340cc15ec0c915e05772c08519019408814e004f013853c012c5351488b822cfcb010a402910f9c2950a4c2ad11f027a09f83d609dc2800f6027809f02810f68279118427d129827f12f02350e8c3a20e84b81129c203 else (if page < 4 then 0xf883a50eac3a71a3435615b456a0d605690d6456b2fa83112e20be92f0cb872decb452c1c5d70a7029b0a682841728285173028c17342880a2862808f4238168c62616841fa07f856807f0be706e0bd12c60ac706bc56415801ae06b45c7069c56206a859d167055e2f80bd52f04b85 else 0x13184c519004d313544d7136071112b062b12b462d1a48c0f2d24b0a11c0483309cc162f50bcf2e70b4c2bdcacf1bdc445111846711a446a183c6771098c0e2fb0b482c243ea17603ef0fb83ed0ff44081004685101c5ed1ab06830f7c3dc0f845d10f743e3174c3de0f905d40f805d0))) else (if page < 7 then (if page < 6 then 0x225489322487db079486a21ac78b21888601e1c17a05ec17c060017e05f47a51e907a720a87d620647fd1fec0e31ff07f81f407cd1f307cb1ebc06801ac7b41eb47aa1ea47741dcc77200684fc1400657140465813fc502196465b1b2865c1b2c7093044bef2edcb8e2d2cb0c18f04c7 else 0x25703c60f383c70f283c91fc838f0e403930e48911201890f243890d20103620d8c7e91fa09511f9c7e6253894c1f9094b0d087ba24247b924187bb2478902240491f0c5479424a07932480791247479024707500b883080a7c843211083e2104264099426c09a0267099822722687de) else (if page < 8 then 0x142c51123648db26e04ce132c8c625cc971230897225d04b822c08b4258c8af25808b325888ae27189c512644a0127849c126c89d265c954228095311e047711d48882508883250088226a893f114c454115892c21d086d26488702644420214c84f213885225bc85124dc936257484d else (if page < 9 then 0x294485e2160857287085b28e4855285ca16217485c290ca1928dca4417085ba16ec5be16f45bc20e4a3a16605911648595164c59427f89fd28947ee28b87ed28a87eb289ca26287455c1554556155c55a15647c027f07be281079a281ca0628144f913e04f613d44f414485091434510 else 0x1b346d21b606d31b686d629486cf1b506db1b5ca532954aa22a9c97825f4a4a291caa31a50695259c96625b0a4125a096a28fca9d1a2867c19e89442524a242884a23251ca9119b865519386521944650193c8b822ec8b728f48ba28f08b929b8a3b223c88b288088e287ca5a2878604)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x11ac4090f983ad0dd835c0ca42b80a3823e07fc1da06c015004000cf02300511cd49ed27b89f12a149f22a10aad1cbc72e1cb072b1ca871f1c7071a1c6c9d627649dd2a90ab127409cd29c49d129cc7061c1470426f09c227009b126d4a6026d0a611b106c01b0c6c21b046cc1b406d5 else 0x8fc169056c1571c506fc1b905fe16d458e15484ee12584520f0c38e0cfc7640b6826105cc41b0bec2fa30ccc2e30b0aae1bb0aaa1b1c9eb13ec98c10388ff0b907391cc47211c4870b1be46b01a7c6931a24678197464318ec62e188461017c05d616a458315bc54413644c412bc486) else (if page < 13 then 0x17f45aa161c4ec13a84e113804dc136c4da12544921220487114444e112044010fc43d0ee43b20ec03880e103810dec3770cf43390ce03350ccc3310cb832b0ca82d70b582d017042cf0b342cc11602cb0f343440b1825b09602570954254094c24e093424c092c24a091c2430900001 else (if page < 14 then 0x331ccc61814c6f31b8cc531b0cc41710cc233045993300cbf1574c6432f0cbb13e8c6032e8cb91284c5e32e0cb71168c5b10a4c5632d0cb30f3cc5332c8cb10e5cc5032bc3473134c4c0b0ccac3114cab32a826e3100ca708a4ca5079cca0060cc38327c09f30dcc9e0064c361928649 else 0x75c60814f85f417c462c18245f517cc2fd0af82ca0b1c2c508d80ef07dc07f07b807c071807b070c23207c80c702fc0bd02dc0b202a80a8012804100dc0290098023007c02a1cc0cdc1c80cdb1c20c83335ccd631f8cd41a2cc7a31e4cd119bcc77333465f332c65631c8cc91890c70))) else (if page < 18 then (if page < 16 then 0x1ed488121fc7b3219086321841ba06f81bc1d988b11d8c8851d8887c1f847df1f647d71f547ce1f287961e307851e0c7801de87781dc47671d947611d7c77c1d8075e1b7c3720dd468e0c945430c9c67515046700c043030c082c219cc6641980220087457f087862715f41d6150053f else (if page < 17 then 0x20507c704a49ad19ac9a430b45961cf4a8f23f8cbe32f4ca228d495a28d0aa02564a332a78a9c284ca122a40916245c8fd23f0a932a2ca882294a3229c0a3129bca6d21e487621e0a5d2840877296ca0f2964a5c15c057215cc52f14c08f823d88b5200c80222b48ab225c7ff22247b6 else 0x23d48f225a434823a8c30045800f003408d023c2b91d701dc15b85180378017060433a00302e0234c5200028177077417909bc6010b044a2312c02d045c1301db44f2274826218f44600a844631b7470c1bd88f423b040a102c8e710f099e0f0402c04288121dacc893220c86321073a)) else (if page < 19 then 0x310c8d23138c6531b4c6b31a0c61317cc711808c7317c8c5c31746141858a5830fcc3c29186150a3463018c4a7c1d2074a1d3c74326606e81b9c6e61da0c3430bcc3530c82dc04e0134041006d1d2c43a003813c1dc03a80eb066c2ad47441e788f01af48e617545160fa446c24d4957 else (if page < 20 then 0x1cf87450d2c6c81d54741109c9a512b826302ac0431cf07421c607591d1c1701d4c6dc04381e405105cf02b8c491110cce30c487b0488740233473f23b88ef09c013b18fc75d1738c44044075b312802e06e4554163c75805bc5b816b4a452330c4f232c72309a4c753148c48314442a else 0xcdd097425c044c244097c4e609786bf09047f309801b11ad87510e1430d09584e51d581e6052819415603431bfc75a09b4754)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x33c4002361c53f0e987cd0034d8713cc1cd361c2c41b50d870af07ce361cd87361c0d8361c7b0030cd871fe813a361c6c305207be110038e14f830407f00361ec8130361c268361c43d361cd870af4229071c13f05c05710af801e052c0b6033cd870a801e1158853115d81210000021 else 0x361c2a21394323361c03429102a11104463150007b02fc2ab361c838361c1e0048cd87361cd8702f813c361cd871e38d87361c062240c91f361cd8717586f4361c29904ac15103f0d870384d6f361cd870fb806e20f806511883b604e00321f541500a5403322401491fa02e505281ab) else (if page < 3 then 0x361cd87361c1bb26440e3361c7cb361cd871bd418f25a42ec361c13523887580e445d821a0190361c15404f4d872580d87361cd87168c40e1d442eb008c2d80b4c61708bc6490b44d871530d8710c4d87361cd870b300b105542a5152068322482ce111869c04f8d871730790054c1cc else (if page < 4 then 0x361cd87361cd872590d87361c4d7121c2d0361cd87361cd87361cd87361cd87361cd87361cd87361cd87361c3b7133012d361cd87361cd87361c4af24d82c9200c35e188cd87361cd870ac4d87361cd872254d87151c54619c0d87361cd87361cd87361c965361c0c2361cd8722e4d87 else 0x361cd87361cd87361cd87361c1361b24d87361cd87361cd87361cd87361c8b6361cd87361cd87361cd87361cd8704c4d87361c7d90d64d87361cd87361cd87361cb3f361cd87361c6d1361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87))) else (if page < 7 then (if page < 6 then 0x361c1ac361c7d8361c5c7361cd872918314361cd872a0061629c8d87361c3a403b89dc361c5a5361cd87361cd87361cd871d201a50314816361cd87276cd87361c50e361c873361cd87361c4240b0cd8720e4a42361cd87361cd87361c0c0361c55f361cd87361cd87361cd87361cd87 else 0x361cd87361c38f361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361c041361cd871594d87361c2de361cd87361cd87361cd87361cd87361cd87361cd8729941aa361cd871828891361cd872004d87361cd87361cd87361cd87) else (if page < 8 then 0x361cd872b40d870578d870e58d87361cd87361c19e361cd87361c6d20878d87361cd87361cd870794064361cd87361cd87361cd871fc455a361cd87361cd872ba8147361cd87361cd87361cd87361cd87361c225361cd87361cd87361c04c361cd87361cd87361cd87361cd87361cd87 else (if page < 9 then 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87 else 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87 else 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87) else (if page < 13 then 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87 else (if page < 14 then 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87 else 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87))) else (if page < 18 then (if page < 16 then 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87 else (if page < 17 then 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87 else 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87)) else (if page < 19 then 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87 else (if page < 20 then 0x361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87 else 0x361cd87361cd87361cd87361c55e361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87361cd87)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x49421b25081d2819405a025a503280a404b4a02d0148096400a0030010004201e00e006308104042011c202100c80470808403a011c2041010807f0808403e011c202100f80660808403e0198403e019008e1010807c03b0404201f00ec7c2331f088c7c2171e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1e04f017807c01f00d005801df80ec03e01bb603b00f806ed807c03600bec03e01b005f601d00d802ed807c03a01b8c84463009802c00e004001900b0022100f806402f5c06e017003d701b807c02f5c03e017003ee01f00b801f700c805c00f5c03e01900bfc032017003c40120030010004401c00c004440120050010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200e0044f017807c01f3c05e011007de01f008803e7804401e0079e011007802e1a103a204d0088036680b402200d9a01d00880366804401a00bb402200d005c2811404a015006801c00c005c9014806401324052011004c900c804401324032009003c9008802400f48044012007c804401200783021808c02600b0038010007,0xd8b0d750d5f0d300d010cd20c6e0c400c120be40bb60b880b5a0b2c0aff0ad10aa30a8d0a770a6109fd0999093508d108a408760848081b07ee07c007aa0746071906eb06bd068f06620635060705db0577051304af044b03e703b9038b035e0330030202ec02be029002620234020701a301750147011900eb00bd009000640000) else (0xec06602b00dfb01e80ec0670407202900ccd816c07601f00e006e0320137e037019809ff01c80dc0676603701a80cf88104062011e2031014804788104062029e203101680478810406202de203101780478810406202fe203101780a7101780a4023c406202f016e202f0168046080c405e02d9784b65e11f978447f81bc07e02f9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ee206d01880b6580ac03600f006002d0150033680b404a00df405a025006e202d0128037d01880b404bb407a02d015da02b0128037101680ac04b2b081ca815406a01d00b00560220056b01780ac017ac07602f015f602f015802fb01680ac017ac05e02d015de02d015802fb01780b405729088ca015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520260044a015006801c00c00520240046901880a404bc80c4052025a404e025004e202901380964e1039302980cc036014009c044006ce037013801f380bc04e007ce037017809f380dc052027ce02f014809ef014809c00fb80bc052027,0xd9c0d6f0d410d130caf0c820c550c260bf80bca0b9c0b6e0b400b120ae40ab60a890a5b0a2e0a0009ea09d409be0990092c08c808640800079c076e070a06dc06af06820655062705fa05cd05b70553052504f704ca049d046f0442041503ff039b033702d3026f0241021401e701ba01a40140011200e400b60088005a002d0000)) else (if page < 3 then (0xa784a69e11fa784469e107e206f028813e9c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9c0ce037017809e04a023003b881b40a204da603300d805c0280134094044a603300d805c028013409400cd604f025802ed813c09600bd605b027812e7813409600bd604f026812ed813c09a04ba48446900c803401600a00490230112900c803401600a00490230022c812408e009d2059024811f3813c08e007ae04f023801f3815c09e0479e049023801f3813c092047ca04d02481168212fa0847e82111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020c102080fc0438204101f80e7f80fc05e01ffe03f01b807ff80fc06e02ffc06e02f00fff01f80ec03ffc07e03b017fe03b017807ff01d80dc03ffc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fff02080fc0770407e03b00fc081f408203dfa04101e8077e810407a02dfa03d01d80b6080f407602d9d84bff81ec07e03b9d02e80f403e01e00ec05401a,0xe080df20ddc0dc60db00d820d1e0cba0c560bf20b8e0b2a0afc0a980a340a0609d809aa097c094e0920090a08a60842081407e607b8078a075c072e070006d206bc06a60690062c05c805640500049c046d043e041003e203b403870359032b02fe02d102a302750247021901eb01bd018f01600132010400d600a8009200640000) else (if page < 4 then (0xe206f03580bf881b409a02dfa07103680b7881b40ca02dfa07103681af881a4092029f20710348127c81a40ca049e206903280a7881a40ca049e206903380a7881a40ce049b3853ecc0e603b01b80d0067023009aca12fb0853ec2141b084bec212db0847ec2111b0038010006102f01700b0050b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020be057027807ff817c0ae04fbe05b027807ff817c0b604ffe06102f807ff81840be04fc205f02b807f0817c0b601ffe06102f816fe81840ba01dc205d0268077e81840ba04dfa06102e816f081740b604df20590248067c81840b2019f206102c8127081640ae019ab853eac0d603b01780b0057023005aa6147a98456a6103e20610288047881840a2049e205102681278814409e011c20510278047881840a204fa204f02480478814409e049a204f02680478814409e04dc205102781368813c09a049a785369e149a785069e12f,0xb440b160ae80aba0a8c0a5e0a300a0209d409a60978094a091c090608a2088c08760860084a0834081e080807a4074006dc0678064a061c05ee05c0059205640536050804da04ac047e0450042203f403c60398036a033c032602c202ac029602800252022401f601c8019a016c013e011000e200b4008600580042002c00160000) else (0x17e07f02000fe076037017807d7e07f01fc0f4076037017807dfc0ee06f02fff03d817c07ffc0f606f01fff03d81dc07f0207f03d80fe040fe07d03dff03d81ac077fc0f606b02dff03e81ec077fc0fa07b02dff03e81ec0d7790b0de423f79088de01f008003c81d80d005801c7903b81a4073770baddc2c7770a3ddc28b77099ddc24377086ddc2070207f03c81deec0f603c01dc0e406602b00daec0f603f01dc0e406602b00dbf81dc0ae037fe07703380dff81e40ee037fe07903b815ff81e40ee067ba03d00f807803a81c80a8034b88586e214fb8847ee2111b802000e206e03601a00a0030b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030f10388144063e208103880c7c40e2069018f882040e2069f103881bc063e20710378147c4102071037f881c40de069fe06f02780bf7819c09e02ffe06f03380bff81bc0ce04fde06b02780bff81bc0d602ffe06f035813f881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04f,0xc750c110bad0b7f0b510b230af50ac60a970a690a3b0a0d09df09b1099b0985096f090b08dd08c708b1089b0885086f08590843082d07fe079a0736070806da06ac067e065005ec05d605c005aa0594053004cc0468040403a003710342031302e402b502860257022801fa01cc019e01700142011400e600b8008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0x1b60bb04e826f6c13e09d04ddd827c13a09b9f04e826c117b00b8050026412c08800c5f82dc13e097d705b827c12fae09f04b821f5c16e09904beb827c1320979f04c825c10f600a0048823811808800868028012208e0460220021a00b004882381180880086802c01400910470230021a00b0050024411c0880086802c01400910460220021a20910468226c412208d044d8824411e089cf057827c11f9e09f047822ebc13e091047e8833412208db1056824411b980ac04e02341140840066682b412208dad04e824411b9a09d046822f3412208d045d6824411a08b9d0488234117a20c90488226a01300900448218108008c80540260112086042002324152099044e482a4122089c904c824411352099048822724122089043d4824411208799048822410f8c0a604b02381100870034081c40c20418103c81c4083020790388186040fa071020c081f40e20618103f81840830207f0388106040fe071030c081fc0f20618103f81e40e30207f03e8186040fe07d038c081fc0fa079bf8586fe14fbf84eefe12fbf847efe111bf03f810007f03d01d80dc05ebf03f810007f03d01b80bc03e,0xd410d120ce30cb40c850c2f0c000bd10ba20b730b440b150abf0a690a1309bd0967091108e208b308840855082607f707c807990743071406e506b606870658062905fa05a4054e051f04f004c1049204630434040503af03800351032202f302c4029502660237020801d901aa017b014c01360120010a00f400de00c800640000) else (0xc105882bc15b7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177602f01600ad0550290119780b005682a814808c0167602c015a0aa0520230059d80bc05802b415408c0167602f01600ad0520230059da0bd0568296f415a0a5046f682c415a0a5bd05882b414bda0ad0558296b41560a5046f502b81580ab0510228055d40ba05602ac14408a0157582ec15608beb05782ac117d60bb05782aeec15e0ab045f582b415608beb05d82b4157d60af05682aebc15a0ab045dd82bc15a0abe805c02c01520a604400a3a41520a5044f482e41520a5b90548294113720b10548296e41520a7044dc82c41520a7e9054829c14b720a90538296e416e0a9053f302d815c0a8053828804dce0af053821f9c16e0af053db82bc14e087e705b82a414f6e0a9053821f9c15e0a9053d782a414e087b705782a414fc80b405602a014a0a20427202d01500a50510210049ca0a905280978014209e04e0260120020e10508274123820a104f82468413e099048d0827c13a091be050027c134096047007b7814009f04d025811c01ede05f028013e09a04b007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01edc05e028013a09a04600736c17609f04ded827c13608b,0xf680f390ee30e8d0e370de10d8b0d350cdf0c890c330bdd0bae0b7f0b500b210af20ac30a6d0a1709e809b9098a095b092c08fd08ce089f0870081a07eb07bc078d075e072f070006d106a20673061d05ee05bf059005610532050304d404a5044f03f903ca03740345031602e702b80262020c01b60160010a00b4005e002f0000)) else (if page < 8 then (0x30417e0a1020e082fc172041c105f82e4143820bf05e82870417e0bd05cff030017e0ba05b027807dfc0bf05d02d815c09e01f7f82fc16e09fff05f82dc15f7e0bb05b82bf0417e0af04fe082fc16e0afc105f82ec15ff80c005e82e81680ac01e7e82f415a09dfd06082f413bfa0c105e82b70417a0ad04ee082f416a0adfd05e82ec13bfa0bd05d82b6f41760ad04efe830417a0bbc105f82f41777c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075f40be05d82c815409a01d5d82cc15609bfb05f82ec1677e0bb05982aef41760b304dde82ec1660abf806002e416c0b405400e3e01800b905b02d0130038f805c82d81680a804c00e3e41820b904cfc83041720a9c105c82a4133f20b905b82a6e416e0a904cfc83041720b7c105c82dc1537c0b805b82c814c09601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b82dc1660a7f705c82dc12f720b7053825fdc1720b7059dc82dc166097bf05c82dc1676e0b505980cfc41820b1048f882c415a091c105882b4123e20b10578247c41820b1057e082c415e091f105882bc153820b105782a7c41620af056d882bc15a091,0xde20db30d840d550d260cf70ca10c4b0c1c0bed0bbe0b8f0b600b310adb0aac0a7d0a4e0a1f09f009c1099209630934090508af0859080307ad0757072806f906ca069b066c061605c0056a053b050c04dd04ae047f0450042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x8083c41c20d1f10708344123e20d10648247841a20c9048f883841a20c9f10688334123e20e106883374419a0c9048f8834419a0c9e10688334193e20d10678247841a20cf048f883841a20cff1068833c193e20d10678337c41de0d1067f703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e02768833c19608ff1076834419bd80dc06803341940c40266e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099da0cd06583177419a0cb062e8833c19a0cbdb067832c117d60db067832fac19a0cb045f5836c19a0cbcf066832c117d60cf066832f6c19e0cd065f883a41a20c9e806c03401920c60620123601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e90648314113d20d906483172418e0c5044e8833c1920c7d7067831c10fce0d7064831f9c19e0c9063eb833c1920c780030417c0bc05c02c00810006082f81780b80500102000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082e4083820b90508107041720b1020e082f4172041,0xf480f180ee90eba0e8b0e5c0e2d0dfe0dcf0da00d710d420d130ce40cb50c860c570c010bab0b550aff0aa90a530a2409f5099f094908f3089d084707f107c2079307640735070606d706a80679064a061b05ec0596054004ea0494043e03e803b9038a035b032c02fd02ce029f0270021901c2016b011400bd008d005e002f0000) else (0x3c41d20b1038f883a41a20718083c41d2071f107683440e30107883b40e3e20ed07481c7c41da0e9068f883bc162071f107783440e30107883bc0e3e20ef07481c7c41de0e9068f883bc1da0d18083c41de0ed8083fc1e20eff1077833c15ffe0f107782bffc1e20ef067f883bc1ce0cf8083f41e20edf007683a81c80cc05601b3f01da0ea072033015806cfd076833415be20ed06682b7f41e20ed056fe83c41da0cdf1076839415be20ed07582b7c41da0eb066fe83c41da0ebfa07703b01d60ca05501abe01e00e90730390150068f807483981c80c805401a3c41d20c9054fc83c41d20a9f907883a4193e20e90728327e41d20e7064f883a41ce0a9f907883a41cfec0ee074039c18c0a60334001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183f41ba0cd04efe83841ba09de106e833413bfa0e106e8337f41ba0db04efe83741b60cde106e836c13bfa0e106e836f841ba0db066fc83841b2099e106c8324133f20e106c8327e41b20d704cfc83641ae0c9f907083641afc20d906b8327d81bc0d806b831812c056,0xdc60d970d680d380d090cd90caa0c7b0c4c0c1d0bed0bbe0b8f0b600b300b000ad10aa20a730a440a1409be09680939090a08db08ac087d084e081f07f0079a074406ee06bf069006610632060305d405a5054f04f804a2044b03f4039d0346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x16e037b1018d780beb405b5602ba9014d3809e840433e01f9d00ecc80665c02f220118f007c680362c0171200987003c041fc0fc07c03801800808083e41c20c18083f41c20c18083f41e20c18083f41f20e18083fc1e20c18083fc1e20e18083fc1fa0f18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa000fd07d03d01d80dc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83b41ba0bdfd07a83b417b0107e83d417bfa0fb07a83b6020fd07d83d7fc1f60eb05dfe83ec1b60bbfd07d83ac1b7fe0fd07d82effc1fa0fb06dc001f20f607a03a01700788003e41ec0f406c02e00f10007c83d81d00d805c01e3e41d20d905cc041f20e905cfc83d41d20b9f7073835c16ffe0f707382dffc1ee0e706bfc83dc1ce0b7ff07c83dc1af0007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387883441620718083c41620718083c41a2071,0xcc50cb00c9b0c860c710c5c0c470c320c1d0c080bf30bde0bc90bb40b9f0b8a0b750b600b4b0af40ac40a940a640a340a0409d409a4094d08f6089f084807f2079b074406ee069706680639060905da05aa057b054c051d04ee04bf0468041103ba038b035b032c02fd02ce029f0270024101ea0194013d00e6008f006000300000) else (0x9e011807b801200600085402400500109e0480078021f808503e7c02140f10a0738502ae7021409d98085026640214091800850205d02140756c08501b57021405d580850165402140514608585011cf021403d2008500878830416607102080cfd41660a503a80cc04be20b305281c4066025f80707e81b20d2f003641a4fa83d3ea074f883c3e2070e0830382040d982cb66032d282934a024808207fc0fffa07dfb03dfc81e7dc0efde06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ceb815f440a39e04fcd026e5812f240938e047bf01fde80f6ec07772039,0x70806e606b70688065906370615060005eb05c905a7058505630541051f04fd04db04b904a4048f046d044b040203b90370035a0337031402fe02e802d202bc02a60290027a0264024e02380222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 13 then (0x3f80fc055ce02a813b801980600267f03000fc040fc06001f0081e00c0038010380180060020600154081980c00260103201800480207f02e80fc03af805d01e0075900ba02400eb0017404001d7f02d80fc036f805b01e006dc00b603000db2016c04801b6002d8080036ba05b00e806d5c0550176002b808002eb605700d805de00ac03800b2b00aa02ccc0560130059800ac02000b2b815802e0167f02a00fc028a803980a3c0150070014540154051980a802600a3201500480146002a0080028ae05400b8051580a801600a3e00f0023e6023aa023ce051813b3809c023c8024008ee8074023b605180dad806c023ae05180baa0146028a8014008ff813c07e00f7c02780f001e9e039807bc013c07000f7002780c001e9e02a807b3013c04c00f64027809001ec004f010003d7409e01d007ad813c03600f57027805c01eac04f00b003d5009e014007a8c13c01e,0xa860a640a420a1309e409b5098609570935090608d708a80879084a081b07ec07bd078e075f0730070106df06b0068106520630060105d205a3057405520523050104d204a304740445041603f403e003cc03aa0388036603440322030002de02bc029a026b023c021a01eb01bc019a016b013c010d00de00af0080005100220000) else (if page < 14 then (0x36d1b1f6c1b165606b015b631ac44abb10d5e255d886b1d6069b127eb034ec9c0ce02769c344e9a343c980cc02668833ae86339c900c802465e32489072f192f2e19264006001032518d4477928c6f920c6b1d02e80758d8c42237c6c623c686218d816c036c4460d11ac680b401a60e2fc88bf0717ef0617e62e05700bafd179445b7e8bcf7e0bcb1602b0059798ba2229bc85d18a0150028ba45bd111dd02dd888e22051008adf16aede169c43f6f0b536e8b4f0f027803d6a0b2621db4c59387013801cb2457f860130018ad0555840120010aa853f105d542a0c1408a005540295881e9f14ae06043001a950817f81c007e0307e03800f8060,0x7d607be07a60782075d0738072006fb06e306bf06a7068f066b0653063b061705f205da05c2059e0579056105490525050004e804d004ac04870463043e0426040e03ea03c503ad03950371034c0334031002eb02c602a2028a0265024d0235021101ec01d401b001980174015c0138011300fb00d700b2009a0076005e002f0000) else (0x2c815c02fdc0b2057b2057023d902ad480e405a02b01539816ed815ed8156b8157d01a80966407201d00d806803301166023ac0473808ee80f403b0807401b64072019b2019004d90108066100c8026c806402f900b8026100c805f500eea0199602b005cb00d802eb00d802e5803c017b007802e58034017580340171c04e0078e017003c7007801e3802400f3802400f7004801fc012007b003cfc0fe03f7923bfcf80fc03e77e3b5cf00f803c76a3aa89cfab1d0faa1d07a11cb44d7d08e5f3503a80d5cb8e32267e58717133f2c38cccc0e603371838189978b1c0e640720193811bbe600700183771b644b7bb8db72d03680b5b68d8a257,0x7ce07ad078c076b0757071a070606f206de06ca06aa06530640062d061a05f905d905b80597057605560535051604f604e304d004af048e046e044d042e040d03ed03cc03ab038a03690349032a030c02fb02d702bf029b0283025f023a0222020a01e501cd01a90184015f0147012300fe00e600c200aa00860061004900250000)))) else (if page < 18 then (if page < 16 then (0x5c8264113b20a104cdc828413342099044ec826412f7209904bd0826412f6c09e04c025c10c016d605b027813009700b6b02d8130097043005ad410b6a09d9d042da82666410b3a099cb04d822eac13608bcb047822eac11e08b9b047822e6c11a08b8f046822f1c14e087a704b821f1c11e087a7047821e5c11e087c7044821e9c1120878f044821f1410b4a0858d042c482162c10f1608587042f7039eb02580afd81ac057ec0da06bce047013f7033811f7819c04fdc0de067d2067023ef034819f2811404bb40ca025d2065012d880e406a0330190045ac0cfac0cb9c0cbec0b601bb604b00dfb02d812ee816c037ec0ba05bba05b025d7023805fb815c08f7c0ae047,0x827080507e307c1079f077d075b073906f006a7065e06490634061f060a05f505e005be059c057a05580536051404f204d004ae048c046a04480426040403e203cd03b803a3038e03790364034f033b031a02f902d802b70296027502540233021201f101d001af01650151013d0129010800e700c600a500840063004200210000) else (if page < 17 then (0x17c0b005782a814c08eda05d027013608a9684ac14e03701780ba059028013c01db305d82df801b2032e9416bf00d27603841a00cd062027412204caf051024411e084e006c81cbc0051e7432fe7232ed7e2b4fd83ac197de0eb055f783ac197f60ef075f683ac157da0eb065fd83b41d7de0ed075f7839c18fd20e7063f783a41cfca0c5052f4839414bd60a3e7051f5839fac1cbce0e5db065826fec1b60cbfb06f836f7c1b60cbfb06e836f7c1ba0dbf706b825f5c18e097df06b825fdc1be0d7df06b831f641ae097f706c835f641ae0c7df06c835f6c1afb40ce066032c11404aea06d033019608a02575036819c0cb045012b981ac0c8063821808dcc0d6067031c10c046ab051d2828f7417a09ddd04e8236f413a08ddd0508276f414209ddd04e826e7413608dd905c826764132089,0x995094c09100891086e084b0835081f07bc0780075d0747072f071706ff06dd06bb0699067706550633061105ef05cd05ab0589056705450530051b050604f104dc04ba0498047604540432041003ee03cc03aa0388036603440322030002de02c90280023701ee01a5015c01470132011000ee00cc00aa00880066004400220000) else (0x3fc1e20ef072028bc41de0e4067828b4a0e5056e202d014f883bc1c80af0517d03801b2a703380e406e02f01500a004f026812404400ea703380e406e02f01680a80500278088036017007001a04022005001a1808c016007002000d00543011804c016007001a00a92019006802c01400940450202122805401a0070031f00a803881a4093a506081069807b036016c0a004f02680328c077024011c00da00b005782881400910460043a01820b005181e0051c80d40660320088014006b201d00d806803281100490007083701ae0d00505100a804c024011730158090047011002800da00b005002441180870085a82bf8070031a00b0050024411608800855429584b815c06e02f014009e03e01800bc04001fafe055afe25505d00e80458dc4aa0ba01d6222bf888f701780a004f01f009c04001f007001ff815c08003b01b80bc03e01800bc04600ece057027812008f0077302d815c0a7051021a000c105e02dc1600a00204001fa0f407603701797c0b6050027c134098047021803dfc0e006f833813c05ed980ec06fc00c00508278120020bf02000fe076038817809e04101bce4072fc07d83a81b40ba03d7f03e01ee0e606b01dba81cc0e40515d02d81680b30515b02d01660a20195d02d01660a20196082fc1680b3057828b4a035d982ec16bdc0be05802bc14c08604200bb3812006e02f014009e030010005c02200e003c780bc02000f806802c00ebe050027c1340960476b02d813009704379313ff7f13ef6b13cf57139d1022810c084,0x1196115a111e10fb10db109f107c0fe40f320f020eab0e540dfd0de60da90d6d0d4a0ce60ca90c460bfd0ba80b510b070aca0a750a1f09ed099708f008d808990867084207c6073c06f306aa0653060905990550052d04e40473045c041303ca039b035f032302e7029e028802650202016b011400cb008f0077005f0047002f0000))) else (if page < 19 then (0x5a610ec001c20de06683241416fc44792c483a7449fa2449b9d44938dc47788c46fb1c4afb1c0b4056db625b9500a983c46b88046bf00d906b0320130058f807003641ac09802c6d035ac90866b40847fc1be0cff8070036419009802c6c703f817c03fc00dd06d033013805cfc06e836819809c02e7f83841bf6809c04c0213041680a104f8213841820b40508213041680a10488213f01f00f507202d3e01ea0e405a01d2bf81cf8007388810b6f43e11a06970787c2220d9f0004755005e011007d5400f804401f5504382180880140060029010004401d55025c0ae03700f806002f0070034013c20b4050827c1096a8afe09c04c00d6aa002800d550a5604f008803fc41d40e406803241880a2044021fa11c0c1680a505102100d4066016cc80e405a0294144084016f4238c81a80cdf507e83e7841680a10488213a01600a90530290111e20ea07483241450007883b81d80c105c82a40e1e20ed07302b41453509980fe06f027c041c20c1020dc01e008003f81c40d605002680c2f008003c81d80d006102480e34a0ad054ed03301960ab,0xcab0c930c490c310c190c010be90bd10bb90ba10b890b640b4c0b350b1d0b050abc0a730a5e0a460a2e0a0c09c30991094808ff08dd08ae0872083607fa07be0782076a0754073d0725070e06f606df06c90697066505e50565052904ea04c50486041603a3034b031902f602ba0271023501d101950157012700b60052002f0000) else (if page < 20 then (0x33c14409104782131186901c20a10488212e008003881b80d804d02480c0053ea0f103a81c7fc1dc0e807382f816e0b005782133c15e0a20478212bf821406988c3660b58d03800b401dfb835c17c0ba050027c138096045007b701780a004f02680a8034011007002e9c071037017809e04900f801e8813e09104782137817c0a2050027c12c0910426cc34a0fd07d03b01b80bc05a01f3901900c504251027c13a09b04b8213401600a2050027c12208c04200434a0f107483241580a20426941e2071aa811e04f01780b603e010007c03200ef906c030414009904b024410e018aa804f00f803f6381fc0be04fd8e14e03b81b80bc050027803801788845a223b602d015806dd00e07320700365b207c03001720b405682629c071030817809e046017803b3c14409f0478213fc1be09faf051027c11e084e003f41f20c105e82d81680a2c1e1c005a028b639550a5612e05701b80a004f02080c005e02000fc4609e027804401fb1c0fe06102fd7f111887c109b1c0c205f027e22111887f4d895423c0ce04f018407c02000f806801dda0cc06282131108bc447b1c29c06e02f014009e04d007001eac100070834014007602f015c08c0168003841b00d0066832414008d0440122000e106e034019a0c9050023011204cfd07083741b20b40426803341680b005002441120870420043b81bc0d0067826c12e08e0274001dc0e106f034019e0a0047018009dc20df067f0837c13f880447be0cf04fc001fe0ee06f02f816e09b03f4001fe0ee05f028013e08e00f6ef130de4114e22114888ee988a6bf88a4446034,0x125a121e11d21161113210c210861061103c100b0f8e0f120eae0e720e0f0d9e0d6f0d260cb60c5f0c3c0bbc0b4c0b1a0ae80a750a500a210a0909e5098e092a08ee08cc0890082c07fa0753071506e306b1067f065a05cd059e057905060488040a038c034302c6026301e501c301a1018901670103009f0087006f004a00320000) else (0x25507783841a20be054827810207f016808803d4e074034415809e040807ba01a20bf056027810201e9703a01700ae056027810206e03380f803c00ee1068833815c09e03801b80bc03e016807bb81d00d104f020403dc008003f41f20e706082f81680b0054828810807802060027810201e8003e41e20e807383841920c405801c3c41c20d106702b813c06e02f012407c030014807bf41d80e1068033418808cff04f020403d5a013009003081600a004d02480e005e02d00c805a000fd07883b81c80d00580288108070f107203041680b10528288109f80ec06e83681980b005682a80b802caa80ea05701e80d806b027813407c02f015009a7810207100f4001fa0f907b03901820be05b82d01600a505102100f00408003e41c20de06803041680848601f20e105c028012c08800c55402780bc01f55015c0a803701a009203e01c00c005e029013004648074036018c0c40440123bc1ce0b805802a41100288003e41ce0d805c02dc152078e40660314109a5072827803d9e0cb064831c144084,0xc220b890b320adc0a4409ba097108bf08900812076e071806e9064205c4056104e4044a041b035c02f80293026101ba0162010c00a8007900490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1309 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3293 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800200020000400002004000000280000000000000000000200440000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3294 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3294 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3294 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3294 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3294 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3294 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3294 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3294 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3294 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3294 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3294 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3294 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3294 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3294 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3294 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3294 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3294 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3294 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3294 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3294 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 29, refAt (1280+i.val)<3294 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1309) : refAt i<3294 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3294, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1309) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3294, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1309
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ef00adc056c04df09d10137c242c04df09b50137c05bc04df0a270137c0a3404df03e70137c09f404df026f030540f0e0b6a03c3850b80f0e0b8603c3843980f0e145603c3847080f0e0c0203c382ec80f0e0c2e03c382dc80f0e10ea03c3850180f0e143a03c3848180f0e0c0603c381e180f4e081203d382c080f4e116a03d3830480f4e0c3203d3845380f4e110603d3839180f4e0e3a03d3830980f4e12ce03d382ff80f4e0d5603d3835080f4e135a03d3836780f4e0dae03d3836f80f4e10d203d3837380f4e0dda03d3837880f4e0df203d3837f80f4e0e0a03d3838580f4e0b6e03d3803c80f4e0e1a03d3838880f4e0e3203d382c380f4e002e03d3821780f4e0c1e03d3827980f4e0b4603d3851180f4e0c3a03d382e780f4e136203d3843280f4e12b203d3834a80f4e096203d3828d80f4e0e2603d382e480f4e010e03d3847a80f4e0b7a03d3851680f4e113203d3834980f4e0c0e03d3807080f4e04260a0c81e1c1864078708a701e1c220c0787072301e1c1c740787061301e1c259c078705ff01e1c1804078706ab01e1c1a84078709ad01e1c1b3c078706d701e1c1b7c0787086901e1c1b9c078706ed01e1c1bc4078706f901e1c1bfc0787070501e1c1c2c07870a1701e1c170c0787087301e1c280c078705b701e1c16e40787007901e1c1c340787071101e1c1c640787058701e1c185c0787001701e1c10bc0787060f01e1c164c07870a2b01e1c288c0787061d01e1c21d4078705cf01e1c27240787072101e1c1c940787072901e1c221c0787098901e1c1764078709b101e1c21940787095901e1c1a540787057101e1c25140787094701e1c1a4c0787070901e1c00340787029501e1c0a640787072b01e1c186c0787091701e1c12c4078708f501e1c1c4c078705bd01e1c22640787060701e1c24bc078700e101e1c084c0787008501e1c00a4078700d500654005e0b26001783008005e0bb20017850b8005e0c2e001782e18005e10e6001782dc8005e10ea001785018005e14560017850e8005e11c2001785118005e0c3a001783508005e1272001783538005e0d3a001784ad8005e12fe001782db8005e0b9e001782da8005e0c32001784538005e0c26001784b38005e0bfe001783558005e135a001783678005e0dae0017836f8005e10d2001783738005e0dda001783788005e0df20017837f8005e0e0a001783858005e1392001783908005e0e4a001783948005e110e001784c48005e12ee001784d88005e10ca001784ac8005e0d2a001784418005e0e46001785178005e0b52001782738005e11fa0017847b8005e0dde001783038005e13a2001785078005e07a6001784818005e0c060017803c8005e0e1a001783888005e002e03c382c380f0e144e03c3838480f0e052a03c3814c80f0e0e5603c3830d80f0e122e03c381ef80f0e11ea03c382de80f0e145a03c3834980f0e01c203c381e080f0e0ae203c3849580f0e01aa03c380bd80f0e019a03c3806580f0e02de03c383d880f0e010a091881e0c0f7c0783057901e0c22d40783040901e0c227c078303b501e0c0f0c078303c10519c252c1467053f0519c203c06d90a2d82bc828b6128a0a2d845a828b608120a2d844f828b6076a0a2d81e0828b612960a2d816480db2144f06070513c1764144f05ff0513c1804144f06ab0513c1a84144f09b10513c2194144f09590513c11dc144f047d0513c183c144f06930513c0384144d0017850b8005e0b86001784398005e07a6001784818005e0c06001782ec8005e0bfe001783008005e0d56001783508005e1362001784328005e0d2a001784d68005e0d9e0017836b8005e0dbe001784348005e0dce001783768005e12ee0017830b8005e1406001785178005e11fa001783778005e11ee001783038005e141e001785118005e0c3a001783098005e12ce001783788005e0df2001784e88005e0b52001782c98005e0b720017843a8005e14560017850e8005e11c20017849c8005e0d4e001784bf8005e0b6a001784ac8005e0c32001785168005e0c2a001784a38005e08e60017823b8005e08fa001782068005e0c22001783078005e0d26001781ee8005e11e6001780068005e01c20017834d8005e02f60017800b800b2145b0a170516c170c145b08730516c240c145b06030516c181c145b06010516c1764145b06170516c16e4145b08750516c280c145b0a2b0516c2874145b08e10516c288c145b061d0516c1a84145b09390516c1a9c145b069d0516c256c145b097f0516c16d4145b06190516c229c145b06130516c259c145b05ff0516c1aac145b09ad0516c1b3c145b06d70516c1b7c145b08690516c1b9c145b06ed0516c1bc4145b06f90516c1bfc145b07050516c1c2c145b09c90516c1c84145b07250516c1ca4145b08870516c26c4145b08650516c2564145b06950516c0a54145b02990516c1cac145b061b0516c0f7c145b040d0516c1044145b05710516c2514145b03ab0516c1a4c145b06090516c0384145b01290516c0204145b092b0516c0354019503d382ec80f4e0bfe03d3830080f4e0d5603d3835080f4e136203d3843280f4e0d2a03d384d680f4e0d9e03d3836b80f4e0dbe03d3843480f4e0dce03d3837680f4e12ee03d3850b80f4e0c2e03d382e180f4e10e603d3850180f4e145e03d3847e80f4e0dde03d3847b80f4e0c0e03d3850780f4e0b5203d382dc80f4e10ea03d3851580f4e143a03d3847080f4e144603d3830e80f4e0b9e03d382da80f4e0c3203d3845380f4e0c2603d384b380f4e0de203d3837c80f4e0dfe03d3838280f4e0e1603d384e480f4e0e4203d3839280f4e0e5203d3844380f4e131203d3844180f4e0e4603d3838e80f4e0c0a03d3819080f4e123603d3838880f4e0e3203d3851a80f4e146e03d380c080f4e147203d3838480f4e052a03d3814c80f4e0e5603d3830d80f4e076603d3851680f4e082203d3838980f4e07a60a338519828ee0246060a851cc288c1473061d051cc184c14730967051cc17fc1471) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x15b830c8056e114e015b83098056e12ce015b82ff8056e0c02015b83558056e0d42015b84d68056e0d9e015b836b8056e0dbe015b84348056e0dce015b83768056e0de2015b837c8056e0dfe015b83828056e0e16015b84e48056e0e42015b83928056e0e52015b84438056e12ee015b84418056e0e46015b838e8056e0bb2015b84d88056e10ca015b84ac8056e1206015b83018056e00f2015b83868056e0e22015b838a8056e0e32015b838f8056e02b6024382588090e0786024383898090e07be024383958090e04e20243814a8090e0c2a024382398090e08fa024382338090e0c22024383498090e0dde024384e88090e1216024384da8090e144e024384798090e07d2024381468090e0c1202438121809f202b7061900adc229c02b7088300adc1c8c02b7061300adc259c02b705ff00adc180402b706ab00adc1a8402b709ad00adc1b3c02b706d700adc1b7c02b7086900adc1b9c02b706ed00adc1bc402b706f900adc1bfc02b7070500adc1c2c02b70a1700adc170c02b7087300adc280c02b705b700adc16e402b7060300adc01e402b7070d00adc1c4402b7071500adc1c7c02b7071d00adc1c6402b7058700adc185c02b7001700adc10bc02b705a300adc164c02b70a2b00adc288c02b7061d00adc25dc02b705d900adc26c402b7086500adc256402b7061b00adc12fc02b7029900adc092c02b7084500adc185402b7071b00adc11cc02b7047d00adc119c02b7061100adc1a4c02b7) (ReplayFast.packedGroup 1 0x56e0b0e015b850b8056e0c2e015b800b8056e085e015b83078056e0b26015b85158056e1446015b830e8056e0b86015b84398056e1406015b82dc8056e0b6e))))
def a0 : List (Nat × Nat) := [(11,0xe8068827810201e), (173,0x1a20bf056827810201e), (480,0x4001fa0f9076030417e0b405982c015a0a205002100f8040), (1302,0x2000f9076030417e0bc05a02cc1600ad0510244108040)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f10125c1be4049706ff0125c1c140497070b0125c2724049707210125c1c94049707290125c221c04970a230125c18740497061b0125c0a440497072b0125c287c049708f70125c0a64049706150125c251c0497024b0137c012404df05870137c16dc04df03f70137c0f4404df03df0137c0f8404df03f30137c181404df03210137c252c04df00770137c15ac04df015b0137c141c04df084f0137c0d1404df03390137c228404df085d0137c090c04df04930137c267404df095d0137c0bbc05ed024382bf8090e11a6024382518090e0a82024384518090e0fee024384a08090e074a024382e98226a02b7053900adc131402b704a300adc228402b708010504401260c02004982ec80126142e0049830b801260b8600498439801260b720049843a8012614060049851580126143a004984708012614460049830e801260b6a0049830c80126114e004983098012612ce004982ff801260d560049835080126135a00498367801260dae0049836f8012610d200498373801260dda00498378801260df20049837f801260e0a0049838580126139200498390801260e4a0049839480126110e004980248056e0c36015b814c8056e0522015b830a8056e0e56015b84a38056e0816015b82068056e07be015b81f08056e0642015b81d88252a009300170024c1804009305d90024c285c009306170024c170c009308730024c16e4009308750024c280c00930a2b0024c2874009308e10024c288c0093061d0024c16d4009306190024c229c009306130024c259c009305ff0024c1aac009306a10024c26b4009306cf0024c1b5c009306df0024c21a4009306e70024c1bb4009306f10024c1be4009306ff0024c1c140093070b0024c2724009307210024c1c94009307290024c221c009309890024c012402b7015b0121c1cac048702950121c1854048709470121c102c048703b30121c0ed4048703210121c0f741295015b83008056e0bb2015b83098056e12ce015b82ff8056e0d56015b83508056e135a015b83678056e0dae015b836f8056e10d2015b83738056e0dda015b83788056e0df2015b837f8056e0e0a015b84c48056e0c32015b84538056e0e16015b84e48056e0e42015b83928056e0e52015b84438056e142e015b830b8056e0b86015b84398056e1406015b85118056e0c3a015b85158056e002e015b80248056e0b5a015b82dc8056e10ea015b850e8056e11c2015b82db8056e0b9e015b82da8056e122e015b81ef8056e07c2015b84dd8056e11ea015b83028056e0642015b84a58056e0756015b850a8056e0b7a015b803b8056e0976015b82058056e0742015b83fc80d1a009305c30024c21cc009305b90024c21d400930a1d0024c2384009305b50024c1034009304110024c251c009303b30024c1fec009307090024c0c840093094b0024c0a540093080b0024c1cac009304cf0024c22cc0093051b02834005e0c02001782ec8005e142e0017830b8005e0b86001784398005e0b720017843a8005e1406001785158005e143a001784708005e14460017830e8005e0b6a0017830c8005e114e001783098005e12ce001782ff8005e0d56001783508005e135a001783678005e0dae0017836f8005e10d2001783738005e0dda001783788005e0df20017837f8005e0e0a001783858005e1392001783908005e0e4a001783948005e110e001784c48005e002e00498279801260092015b80ad8090e0c3602438121809be081a026f8208809be128e026f83fd809be0a36026f8384809be1296026f814a809be1016026f829d81caa04870a170121c170c048708730121c16e4048705d90121c280c048706010121c21d4048700170121c185c0487015b0121c186c048704bb0121c0c84048700490121c28ac04870a1d0121c238404870a230121c1874048705b50121c1864048708a70121c184c048709670121c17fc048706ab0121c1a84048709ad0121c1b3c048706d70121c1b7c048708690121c1b9c048706ed0121c1bc4048706f90121c1bfc048707050121c1c2c048709c90121c1c84048707250121c1ca4048708870121c0f7c048703dd0121c1cac0487094b0121c0a54048703b50121c18540487094702054056e0092015b850b8056e0c2e015b800b8056e09d2015b82798056e0c02015b82ec8056e0b86015b84398056e0b72015b843a8056e1406015b85158056e143a015b84708056e1446015b830e8056e0b6a015b830c8056e114e015b83098056e12ce015b82ff8056e0d56015b83508056e135a015b83678056e0dae015b836f8056e10d2015b83738056e0dda015b83788056e0df2015b837f8056e0e0a015b83858056e1392015b83908056e0e4a015b83948056e110e015b814c8056e0522015b830a8056e0e56015b84a38056e0816015b82068056e121e015b81ef80c8200930a170024c185c009300170024c10bc0093060f0024c168c009305930024c1804009305d90024c170c009308730024c16e4009308750024c280c00930a2b0024c2874009308e10024c288c0093061d0024c1a84009309390024c1a9c0093097f0024c16d4009306190024c229c009306130024c259c009305ff0024c1aac009309ad0024c1b3c009306d70024c1b7c009308690024c1b9c009306ed0024c1bc4009306f90024c1bfc009307050024c1c2c009309c90024c1c84009307250024c1ca4009308870024c25dc009308830024c1c8c0093071d0024c26c4009308650024c2564009306950024c161c0093015b0024c1814009303210024c246c009304bb0024c12cc009303430024c1c440093061b0024c1c54009307190024c0a640093024b0024c0a440093071f0024c1c4c009306150024c1cac009309470024c11cc0093047d0024c119c009304090024c1844009306930024c1bbc009303d10024c0f84009309d10024c242c009309b50024c05140093060b0024c1a6c009308f30024c28c4009301e70024c0fa4009301e50024c18240093008d0024c248c009300ab0024c012413d5) (ReplayFast.packedGroup 4 0x49700170125c1804049705d90125c285c049706170125c170c049708730125c16e4049708750125c280c04970a2b0125c2874049708e10125c288c0497061d0125c16d4049706190125c229c049706130125c259c049705ff0125c1aac049706a10125c26b4049706cf0125c1b5c049706df0125c21a4049706e70125c1bb4049706f10125c1be4049706ff0125c1c140497070b0125c2724049707210125c1c94049707290125c221c0497061b0125c0a64049702910125c18540497072b0125c251c04970a1f0125c092c05df08b50177c102405df05810177c09bc05df094b0177c0edc05df049f0177c0d0c05df03410177c234c05df04a30177c141c05df05970177c258405df04c50177c133405df058b0177c228405df0a050177c214c0851026f82e1809be10e6026f82dc809be10ea026f850e809be143e026f84a3809be0762026f8401809be0ffe026f8190809be0946026f8252809be099e026f8249809be0936026f8283809be12ba026f8502809be0b46026f8427809be1056026f825f809be0b16042a8125c180404970a170125c185c049705c30125c21cc04970a030125c1764049705b50125c16e4049708750125c28ac04970a1d0125c005c049706190125c229c049706130125c259c049705ff0125c1aac049706a10125c26b4049706cf0125c1b5c049706df0125c21a4049706e70125c1bb40497))
def a1 : List (Nat × Nat) := [(11,0x68827810201e), (36,0x5f027810201e), (173,0x10007e83c41de0ed07203841a00bd05c02c01520a205002640c0028), (289,0x8003f81fa0fa07c03b01cc0e407083701a00ba05c02dc1680a6052828814009903e01d80c0025), (293,0x7c027810201e), (311,0x2000fd07c03c41c80e106803041720a204c82100e0060)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bf0070c173c01c3086b0070c11ac01c309ff01724036e0d3a00db84ad8036e12fe00db8077824aa015307050054c1bfc015306f50054c1be4015306fd0054c1c04015309670054c1c1c0153076f0054c1dc4015306fb0054c20840e050049833e801260dde004984b3801260df206f2801bc152c006f0527001bc2574006f059502404005e01b60017808d8005e019a0017814480a02001f06190007c229c001f06130007c259c001f05ff0007c1804001f06ab0007c1a84001f09ad0007c1b3c001f06d70007c1b7c001f08690007c1b9c001f06ed0007c1bc4001f06f90007c1bfc001f07050007c1c2c001f09c90007c1c84001f07250007c1ca4001f08870007c1764001f05b50007c285c001f05c30007c185c001f08730007c16dc001f05b90007c21d4001f0a030007c288c001f061d0007c28ac001f0a1d0007c005c001f00490007c161c001f024b0007c16b4001f000f001bc0fdc006f03d1001bc0fe4006f00370054c169c015303690054c1814015303210054c01dc015304bb0054c1424015308f70054c2154015303f30054c228401530a070054c2824015305130054c2004015305250054c252c015305370054c2034015308110054c1cac015304d50054c0a540153058f0054c18540153099f0054c284c015304850054c27840153095d0054c20e4089900378024800de145600378007800de07f200378125800de002e00378300800de0bb20037850b800de0c2e003782e1800de10e6003782dc800de10ea00378501800de143a00378511800de0c3a003782da800de0c3200378453800de0c26003784b3800de0bfe00378355800de0d42003784d6800de0d9e0037836b800de0dbe00378434800de0dce00378376800de0de20037837c800de0dfe00378382800de0e16003784e4800de0e4200378392800de0e5200378443800de0a1600378283800de097600378258800de097200378190800de1142003784f0800de07be003781ee800de06ce0037842f800de0e56003784a5800de052a0037830a800de142600378247800de0946003782cd800de106a003784a7800de0b1e044a8007c092c001f00170007c1804001f05d90007c285c001f06170007c170c001f08730007c16e4001f08750007c280c001f0a2b0007c2874001f08e10007c288c001f061d0007c16dc001f05b50007c1864001f08a70007c184c001f09670007c17fc001f06ab0007c1a84001f09ad0007c1b3c001f06d70007c1b7c001f08690007c1b9c001f06ed0007c1bc4001f06f90007c1bfc001f07050007c1c2c001f09c90007c1c84001f07250007c1ca4001f08870007c02a4001f072b0007c0a54001f06150007c251c001f04090007c0ecc001f03b50007c180c001f03210007c252c001f00770007c003c006f050b001bc141c006f04b1001bc147c006f08a1001bc128c006f0861001bc166c006f0495001bc12741435000f85118003e0c3a000f830c8003e114e000f84418003e0e46000f838e8003e0c26000f84b38003e0bfe000f83008003e0d56000f83508003e135a000f83678003e0dae000f836f8003e10d2000f83738003e0dda000f83788003e0df2000f837f8003e0e0a000f83858003e142e000f82e18003e10e6000f85018003e0b6e000f82dc8003e1456000f81258003e0b6a000f84708003e0bb2000f830b8003e10ea000f850e8003e1392000f83908003e0e4a000f83948003e110e000f80548003e0e56000f814a8003e0c2a000f84a38003e0812000f81d98003e0c06000f803c8003e0e1a000f83888003e0e32000f84bb8003e002e000f85098003e132a000f83778003e0e2a000f838f8003e1216000f849c8003e0d4e000f834e8003e12b6000f81da8003e0d2e000f81908003e116a000f83048003e0b3a000f81388003e0092000f82c38003e1362000f84328003e0d2a000f82d38003e0992000f82688003e121a000f838d8003e0c22000f85028003e0962000f85148003e0a12000f83078003e11ee000f8007800de031200378303800de141e00378040800de11e60037850c800de02f200378058800de1246003782ae800de028e0037801b800020153024b0054c0124015305870054c005c015306010054c176401530a170054c185c015305c30054c21cc015305b90054c21d401530a030054c28ac01530a1d0054c2384015305cf0054c16d4015306130054c259c015305ff0054c1aac015306a10054c26b4015306cf0054c1b5c015306df0054c21a4015306e70054c1bb4015306f10054c1be4015306ff0054c1c14015309890054c1c2c015309770054c26c4015308650054c2564015306950054c1864015308a70054c220c015307230054c245c01530a1f0054c23d4015305a90054c23f4015308f70054c16f4015306ef0054c181c01530a0f0054c0a44015304090054c15c4015309450054c251c015306930054c1c24015301970054c0384015305750054c12ec015309030054c141c015306050054c1314015304cd0054c0374015308a10054c1844015305a10054c2824015300190054c24740153055f0054c00bc015300a90177c0354019900e182ec803860bfe00e18300803860d5600e1835080386136200e18432803860d2a00e184d6803860d9e00e1836b803860dbe00e18434803860dce00e183768038612ee00e1850b803860c2e00e182e18038610e600e18501803860b6a00e182dc8038610ea00e1851580386143a00e1800b80386143e00e1847e803860dde00e1847b803860c0e00e18507803860b5200e1812580386009200e182c380386127200e18353803860d3a00e184ad8038612fe00e182db803860c2600e184b3803860de200e1837c803860dfe00e18382803860e1600e1830c80386114e00e18441803860e4600e1838e803860c0600e181908038600f200e1807080bbe099e02ef838680bbe125602ef828380bbe0e2202ef806a80bbe096202ef838c80bbe019602ef804281c4a052305b10148c2874052303b30148c0fec052303210148c133c0781) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x317844080c5e0ada0317825080c5e060a031783ef8112205f30471017cc0b2c05f30567017cc21d405f305b9017cc279c05f309dd017cc0b9c05f30363017cc0ad405f302b1017cc252c05f30881017cc15b405f304a1017cc0be40609031582b380c5608d6031581c880b8a05df08750177c172c05df05bb0177c0e540b790245818980916062a0245818b809161296024582e08091610ea024582e5809160b76024581ca816f2039701cb0122c0a74048b0245045440a56050a0295814680a560056029583a1805ba04e300470138c1e4404e3069b0138c0a0404e3069f0138c0a1c04e3095b0138c275c0d2d024b808c8092e01ca024b802b8092e01ae00cc8070c159c01c308730070c16e401c3) (ReplayFast.packedGroup 2 0x4e60392013980e6804e60e060139841081bea021f020f0087c085412310085809980216021e01388041c0334010700cb0041c020c010b0085019cc248c067300b1048c40c5e08e20317816580c5e0ace0317843a80c5e0b720317817380c5e05c60317815a80c5e0562031781b180c5e1296))))
def a2 : List (Nat × Nat) := [(7,0x27810201e), (11,0x7f02b810007f03d01b80bc04101780b405400e), (27,0x2000ff07e83d81dc0de06c031812c07e), (36,0x3631a6c19c04e), (65,0x1d08e3255409702b80dc03e01800bc05200e), (66,0xa003000fa04101f00e0060020), (84,0xddc6b1), (109,0x5a62aa04400e2050014808002200e), (112,0x7c01e20cf0580244118088), (135,0x74238c81bc09e02f), (156,0x25a12b017c09e01f), (229,0x5f80fe07102b813c082037), (290,0xb7050827c122084), (293,0x5702780e206e02f010405e02a010007c03400e), (312,0x2d415501fc09e04e026010007f03701780b603e010007c03600e), (328,0x2000fd07c83c41c80c105f82e41680b30528288108040), (330,0xbf833812006e02f014009e030010004401c00b), (375,0x70016e0b5), (380,0x34a0fd066832415a0a2050027c122084), (394,0x3c419e0ad050024411c08c), (395,0xd283f41d80cd06482b41440a0048823810804c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1390153c21cc054f09350153c16e4054f06c30153c0c84054f06bb0153c0e3c054f06b50153c18ec054f06ad0153c0464054f06a30153c25fc054d03ff821080ffe083e03ff848a80ffe07f603ff82c580ffe059603ff84d080ffe064203ff827d80ffe0b7203ff82e2821ca02ef084500bbc066402ef05fb00bbc177c02ef02dd00bbc1b3c02ef06d700bbc1b7c02ef086900bbc1b9c02ef06ed00bbc1bc402ef00a900bbc262402ef019500bbc1c2402ef091500bbc25d402ef018d00bbc1ba402ef017701ffc191407ff08a701ffc1c2c07ff09c901ffc1c8407ff072501ffc1ca407ff088701ffc190407ff096701ffc1be407ff06ff01ffc25a407ff096d01ffc188407ff061f01ffc1aac07ff06b101ffc168c07ff02e701ffc0b7c07ff056501ffc279c07ff086f01ffc15f407ff04ff01ffc180c07ff063901ffc171407ff04c101ffc04e407ff087301ffc24d407ff05b901ffc225c07ff06c301ffc0c8407ff098101ffc1aec07ff038f01ffc219407ff06b501ffc18ec07ff069501ffc1ab407ff011901ffc1a8c07ff069d01ffc25fc07ff095b01ffc011c07ff044901ffc12ac07ff04a301ffc10e407ff043701ffc253407ff05b501ffc147407ff055301ffc220407ff070301ffc191c07ff072b01ffc1f2407ff026901ffc284407ff028101ffc019c07ff028704eb4011e093a0047824d8011e09220047834d8011e0e56004783818011e00c2004781518011e021a0047802380ffe026a03ff809f8015a054f05650153c107c054f03fb0153c2284054f04b50153c1c9c054f02a701ffc0ffc081304490204c1274081304910204c1a6c081307030204c0184081300470204c015c0813013f0204c126c081301350204c04340e5503ff82c680ffe088203ff83ed80ffe095603ff841c8206a06f3019901bcc17ec06f302dd01bcc1b3c06f306d701bcc1b7c06f3086901bcc1b9c06f306ed01bcc1bc406f300a901bcc262406f3019501bcc1c2406f3097501bcc063406f306e901bcc25cc06f3019101bcc1b8c06f305df01bcc188406f3037901fcc0fe407f704b701fdc212c07f705c501fdc16e410e503f9843880fe6129603f9815a80fe6091a03f9821580fe610a203f9848a80fe6114203f981fc80fee059603fb84d080fee064203fb827d80fee0b7203fb82e2821ca07f3044b01fcc0b9c07f3043901fcc1f34110103f780b780fde02da03f780af80fde02c603f784b580fde0296092281bcc0b7406f306cf01bcc1b5c06f306df01bcc21a406f306e701bcc1bb406f306f101bcc02a406f3098901bcc25d406f3097301bcc177c06f3019101bcc063406f3019501bcc066406f306e301bcc1ba406f3070901bcc17ec06f3087101bcc252c06f302b501bcc123408450089831c8022601ca008980448032a058705df0161c162c058700e50161c03c4058700e90161c18e4058705fb0161c18dc0587086f0161c23dc0587047b0161c0554058702cb0161c0b24058702c301bcc281406f3094b01bcc220406f302b501bcc0b8406f3091f01bcc1ff406f3034d01bcc10ac06f307d101bc4055610de0155846d8055605ca0155815880556056a01558440805561296015581a5805561012037080a1c162c028701ed00a1c050c02a903f3843580fce11b205c0816ec188405bb06b1016ec187c05bb0985035540b6e0b2202db80ac80b6e11be02db80c3805ba058b02db0162c0b74058b02c501f9c266c110100f38499803ce132200f38366803ce0b7a00f382dd803ce0dae00f3836c803ce0d9e00f3807980fce0d9203f3843c80fce13de06d281f4c171407d3047d01f4c170c07d3059101f4c27fc07d3099501f4c08b407d302e301f4c0b8407d3080f01f4c0b0407d304a701f4c220407d304ed01f4c1f1c08ad022d84ca808b60b22022d82e2808b60b86022d8281808b609e209968079c1b3c01e706d10079c1b2401e706cb0079c03cc0d8d007782db801de00ee05b880b4c171402d3087300b4c23ec02d305a900b4c27fc02d3059100b4c164c02d3045d00b4c214c02d308a100b4c1c4c02d3085500b4c07ac02d3022d00b4c05a407d306e901f4c0b2c07d302e701f4c112c07d3041d04f04066e0b22019b82c98066e08ae019b822c8066e1402019b83718066e033603e9837480fa6086a03e9821880fa6110203e9820c8257207c3095701f0c164407c304dd01f0c153c132d03df834e80f7e12fe03df84ad80f7e0d3603df83f081a5a0313057b00c4c15bc0313017d00c4c06040313005300c4c1d240199017982b1805e60f7a017983f0805e610020179846480b32000301470000c06240003016d0000c05e40001033f820780cfe067e040c81e9c03ac07a700ef01e9c1adc07a70903035840f4601b603d1801480f460d6203d1807580f46120606b68046c119c011b04690046c1714011b06930046c173c011b00070046c21b4011b09c70046c0004011b08a10046c1c44011b008d01e8c1694123103c382cf80f0e095203c384a380f0e07fe03c382df80e92076f059f01dbc11cc076f049b025640ed60f5603b583d3805c2074b087501d2c27c40b9501f18387807c6120a01f183d0807c603e203a5848c80e9602d603a5838881c320743048904ea40e560b16039581a280e5600aa0395839e80e560e6a015281a2c162c068b073301a2c1cec02a5033980e280ce6037e033980e080ce60e5e0339833f80ce61112033984b380ce60e5a0339837b80ce60e520339837e80ce60e4a0339839080ce613920339838580ce60e0a0339838380ce60e020339838180ce6104206fa818fc16b40a4101ef82e880c7a039b079b00e6c07bc039b05b700e6c170c10e500a182ba80286013a00a183cd8028202d7084100b5c210c02d7071300b5c1c6c02d7071f038b401360272004d82b7801360b22004d80c08013601ae004d802a8013600ae004d80e4801360df6004d8410801360e06004d8026805ae0f1e016b8491805ae0e7a016a80e4c16440393078500e4c00ec0393016b00e4c1d2c1245) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2a7817180a9e119a02a7816f80a9e110202a7815a80a9e084202a783ed80a9e129602a7824e8113202ef019900bbc17ec02ef05df00bbc0b7402ef06cf00bbc1b5c02ef06df00bbc21a402ef06e700bbc1bb402ef06f100bbc02a402ef098900bbc065402ef070900bbc245402ef097500bbc063402ef06e900bbc164402ef064500bbc229c02ef070b00bbc272402ef072100bbc1c9402ef072900bbc221c02ef088500bbc190402ef096700bbc1be402ef06ff00bbc25a402ef096d00bbc188402ef061f00bbc1aac02ef06b100bbc0fec02ef037900bbc107c02ef042100bbc0ffc02ef02e700bbc0b7c02ef01770153c279c054f086f0153c15f4054f04ff0153c180c054f06390153c1714054f) (ReplayFast.packedGroup 2 0x5de0332017782fd805de05ba01778367805de0dae0177836f805de10d201778373805de0dda01778378805de0152017784c4805de032a01778384805de12ea017780c6805de0dd2017782ef805de0c42017781fd805de122a017780bb80a9e09ea02a782e280a9e10e602a782dc80a9e064202a7816580a9e06ca))))
def a3 : List (Nat × Nat) := [(0,0x6702180dc05e027813409202600b0038010007), (35,0x9f04b421c070837419a0c004f01c40bc04101f00c003e00e), (38,0xaa825a12b04bc0dc04f01f008003e00e), (59,0x69405a029), (68,0x4b815c0a803881b80ce04101f00dc05000e), (70,0x742381884036410607303841a20cf051021809204601b805801c007), (80,0x4a00ca03801800a404c008), (121,0x64a30687003660b4), (161,0xa401c40ca0580280134092046), (170,0xd006482d01600af05682901440910460210058010), (180,0x99849817007803bc1bc0cf06502b41440a0048821010007102880c0052010), (181,0x74238b83940d4066), (187,0xe906803241680a8038814409e028), (188,0x1b20d006602c01580a004c824411a010), (196,0x29e06e02f00f806002f00f805801c00b), (205,0x498248077037819e0a204702100e2051), (228,0xaa814e03701780ae04f00f806c02e00e), (230,0x1a40ca029), (247,0x1e20e405a02cc1500a505102100e2033), (248,0x1d08e0617804001e40ec06f0350184092038), (278,0xf883841a00cf058828011c060), (353,0x7883901920b405802a01480a20388104062028), (354,0xcd05a02881400910468224108010), (365,0xf606e03601780b6050027813401c00c), (366,0x1888150028), (399,0x2000f907b03a01b00b8), (412,0xd5e27307f01840be01f), (415,0x80030417c0bc0548294140040), (418,0x5200d0058028012401e007), (444,0xec06803101680a8038814409e028), (458,0xa4047813c06802f01600a004901f008003e007), (464,0xf906b830414009904b024410e018), (466,0x188c3800b5), (474,0xa703380ce050027812804e00e), (475,0x4001fa0f107083781b00cd), (481,0x62308003841bc0dc06c030417e084), (488,0x5a62aa08b04501a508802400e2050010004401c008), (489,0x4582280d281c4062011), (495,0x1698038018), (496,0x7f83c41c20d0067828011c060), (500,0x3e20e1067828814009d04882100c0010), (505,0xe8058028c0f0028), (507,0xd8e5540a703380dc06b02f014009e00e), (508,0x7603a41c20d006683241880b405402881220840388130090010), (509,0x3a41ca0c9)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b84b38022e0bbe008b83108022e06de008b81b68022e07ba008b81ea8022e0b82008b831d8022e1182008b82e58022e0232008b80728022e0b76008b82de8022e019a008b80658022e03de008b80578022e0116016a803fc18fc00ff018d003fc18dc00ff0639003fc082400ff06b1003fc188400ff061f003fc1aac00ff056d003fc05dc00ff0865003fc1a5400ff0641003fc259c00ff02dd003fc1b3c00ff06d7003fc1b7c00ff0869003fc1b9c00ff06ed003fc1bc400ff06f9003fc177c00ff08e7003fc1a1400ff0873003fc24d400ff06c3003fc1aec00ff06b5003fc1ab400ff06a3003fc0f7c00ff007f00b2c0db402cb03dd00b2c18ec02cb00e500b2c019c136d007f844b801fe0b72007f82db801fe0c7e007f831b801fe0ada007f8320801fe12ce007f816e801fe0d9e007f836b801fe0dbe007f8434801fe0dce007f8376801fe0de2007f837c801fe0dfe007f84b4801fe0c3e007f82d3801fe06d2007f8182801fe0b36007f824a801fe0e06007f80ac801fe02ca007f80b3801fe11da007f83cf801fe00fe08e880f6c0c6403db056d00f6c010403db049d00f6c134403db030500f6c171403db036900f6c16e410e5017784c1805de0d5e01778352805de1196017783a78260202e3055f015d4011e0c06004783228011e114e0047816e8011e0d9e0047836b8011e0dbe004784348011e0dce004783768011e0de2004780548011e0e16004784e48011e0e42004783928011e0e52004784438011e0c82004784b38011e0df20047837f8011e12d2004783108011e0c3e004783558011e0d62004782e08011e0c76004784dc8011e0232004783618011e008e0171835d805c612fe0171835a805c60d5a06a28020c163c008305670020c0b74008305df0020c1884008305790020c0a9c008309150020c05dc0083004100b8c0b8c02e308cd00b8c220402e307d900b8c1f6c02e3036f00b8c112c02e3084d04f04010602ee0041831e801060322004182ef801060c420041816e80106054e0041848a801060b1e004182b3801060b220041832280106114e00418367801060dae0041836f8010610d200418373801060dda004183788010601520041838580106139200418390801060e4a0041839480106110e00418441801060e4600418473801060d0a0041830f801060d5600418358801060afa004181c080106071e004181c8801060c720041831d801060b8a004181048010610e600418020805c6112e0171847d805c605ce017184c0805c613c201718432805c610e201718225805c6144a0171834a805c61296017182c6805c60e5601718347805c6141e01718156805c6054601718345805c6110201718343805c60872017180a3805c61142017180b8807b60b4201ed811b807b6045201ed8115807b603da01f780fb80ac60e1a02b1848c81c4202ef05df00bbc188402ef02dd00bbc0a9c02ef091500bbc163c02ef056700bbc187c02ef06ab00bbc1ac402ef01770158c0184056303810158c0e3c056303910158c18e4056305c50158c21cc056305b90158c225c056303630158c2604056308650158c1a5405630a0f0158c0b64056302e70158c0ac406a302b501a8c220406a3094b01a8c15b406a3049d01a8c0c1406a307df022440b660c4202d9830f80b660d5602d9835880b660b8202d984dc80b660d8602d9835d80b660d6a02d9835680b660d4602d984bf80b660c7602d982ef80b6600c202d982be80b660b1602d9848a80b660b1e02d9832280b66114e02d9816e80b660d9e02d9836b80b660dbe02d9843480b660dce02d9837680b660de202d9805480b660e1602d984e480b660e4202d9839280b660e5202d9844380b660c8202d984b380b660df202d9837f80b6612d202d984b680b6613ce02d9816c80d460c060351809c80d4602320351802380d460892035183ed80d461102035183e680d46084a0351824180d46091a035184ae80d4612960351841f80d460ada03048153c15e4054f05670153c21d4054f03a50153c27f4054f05c10153c0e3c054f03db0153c0b8c054f08cd0153c0db4054f07d9044040186122a006182c7801860ace0061817180186119a0061816f8018611020061815a801860fb6006184a580186093a04488020c1ac4008306210020c187c008306ab0020c21cc008308970020c2604008308650020c1a54008306390020c283c008302090020c18ec008309350020c1b0c008306bb0020c1ad4008306ad0020c1a8c0083097f0020c177c008308e70020c1a14008306890020c1a440083058f0020c1644008306450020c229c008302dd0020c1b3c008306d70020c1b7c008308690020c1b9c008306ed0020c1bc4008300a90020c1c2c008309c90020c1c84008307250020c1ca4008308870020c1904008309670020c1be4008306ff0020c25a40083096d0020c279c008306030020c04e4008301190020c011c008304490020c1634008307db0020c05bc0083068d0020c0604008301890020c231c008300410030c018407bd017782c5805de0b3e017782c7805de0ace017782c8805de0c8a01778453805de05ba01778367805de0dae0177836f805de10d201778373805de0dda01778378805de015201778385805de139201778390805de0e4a01778394805de110e01778320805de12ce0177837c805de0dfe017784b4805de12da01778310805de0c3e01778355805de0d62017782ef805de0b4601778153805de122a017780bb80d4607f20351820f80d4608420351817380d4605be035182b280d4613ce0351843780d460afa0351827f80d46071e0351830180d460c72035182e280d460c760351809c80d4604120351808c80d46126a0351836180d460d760351835a80d460d5a0351835180d4612fe0351802380d4608920351825180d460b1a035182da80d4602de0351811b808a2054f05790153c159c054f08750153c0e94054f08730153c27f4054f05c10153c1714054f038f0153c0f6c054f09110153c2334054f036d0153c0d441101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xaf830f802be0d5600af82b6802be02ee00af8432802be0d2a00af8347802be0d1600af83f0802be0ace00af8320802be12ce00af816e802be0d9e00af836b802be0dbe00af8434802be0dce00af8376802be0de200af837c802be0dfe00af84b4802be12da00af81c8802be13ba00af8171802be11b600af8466802be05be00af8301802be0aca00af831c802be110200af8343802be02e200af809c802be041200af83ec802be0b1600af84d2802be030200af80c1802be046e00af80d4802be011600af84d4802be09ea00af8486802be015e01378182804de092a013784ae804de09060137820b810b2015f06450057c229c015f02dd0057c1b3c015f06d70057c1b7c015f08690057c1b9c015f06ed0057c1bc4015f00a90057c1c2c015f09c90057c1c84015f07250057c1ca4015f08870057c133c015f072b0057c13dc015f04cb0057c169c015f02090057c1904015f09670057c1be4015f096d0057c1bfc015f09690057c04e4015f059f0057c1fa4015f08850057c1884015f05850057c2044015f03dd0057c0da4015f04a30057c234c015f063b0057c0b0c015f048b0057c1bec015f01190057c0a8c015f07270057c052c015f003b0057c268c015f01370057c09740461008b831c8022e13b2008b83f48022e0c6e008b816e8022e0d9e008b836b8022e0dbe008b84348022e0dce008b83768022e0de2008b80548022e0e16008b83878022e0c8a008b84538022e1106008b83918022e0c82) (ReplayFast.packedGroup 1 0x2be0c6e00af80f6802be0c7e00af80c6802be0bbe00af8473802be0d0a00af8358802be0c42))))
def a4 : List (Nat × Nat) := [(32,0x3b01c20d006682b415009104601c409e028), (35,0xe106e83341800b405402780e205e01800bc05000e), (48,0x3b01c20d006683241680b00510244118084), (63,0xf8053025c0e106602c015c0aa054028013a09a04601c409e02c014007c02000a), (69,0x9703c41d80b005702a815009d04601c40dc02c014007c01c007), (87,0xf107083401500a004e826812208c038813c058028), (184,0x1900a804c022410c084), (187,0x2bf88a444601c), (246,0x70834019a0ad054027413409104601c409e028)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1658434805960d9e01658373805960d9201658376805960d8201658378805960d720165837c805960d66016584d9805960d5a016580e88059603a601658351805960366016580dc8059612d6016580d580f7a028305c500a0c173c0283086b00a0c24c4028306ab00a0c1afc028309a700a0c1b3c028306d700a0c1b7c0283086900a0c1b9c028306ed00a0c1bc4028300a900a0c1c2c0283093500a0c1b14028306b900a0c261c0283093d00a0c229c0283088300a0c1c8c0283087300a0c16dc0283022900a0c08ac0283090700a0c1e6c028301fd00a0c19240283090300a0c23ec028306b100a0c1c34028301eb00a0c24640e21013380ee804ce0282013380e8804ce0ebe013280aec057402cb02a900b2c0a740d05015d833c8057605360672809fc16e4027f05b7009fc23ec027f031d009fc1944027f00770321404d60b72013582db804d611f60135818e804d60c9a0135803b818fa0233030f008cc0c2c023302f50445403960ffa00e583fb80c3a015f05670057c0b7c015f08c901664022e0ace008b815a8022e08f602e4803fc260400ff075100bb4019e0946006782528019e0b360067841a8253a004f05df0013c239c004f06850013c1a3c004f068b0013c1904004f09670013c0b74004f06cf0013c1b5c004f06df0013c21a4004f06e70013c1bb4004f06f10013c1be4004f096d0013c1bfc004f09690013c04e4004f06210013c18dc004f015d0013c18e4004f02090013c159c004f06450013c229c004f00a90013c1c2c004f09c90013c1c84004f07250013c1ca4004f08870013c2624004f09790013c1fa4004f00670013c1714004f09d90013c0e44004f02e30013c2334004f08810013c1a1c004f07d90013c1f6c004f07d70013c02bc004f07090013c0654004f0027003fc132c00ff04d1003fc133c00ff063f003fc1cac00ff0137003fc06dc00ff02a1003fc078400ff01d3003fc01b400ff05bf003fc1b6c00ff05cb003fc0f7400ff05bb003fc16f400ff01ef01b84009e0c7200278013801fe0412007f831b801fe0c82007f84b3801fe05ba007f8367801fe0dae007f836f801fe10d2007f8373801fe0dda007f8378801fe0df2007f84ba801fe0116007f81b6801fe0302007f8408801fe026e007f822481ba200cf056d0033c188400cf06370033c057400cf06390033c009c00cf06410033c259c00cf02dd0033c1b3c00cf06d70033c1b7c00cf08690033c1b9c00cf06ed0033c1bc400cf06f90033c25b400cf06ff0033c25a400cf01390033c082400cf05df0033c239c00cf06850033c187c00cf06ab0033c1ac400cf09350033c01fc00cf06c30033c010400cf06bb0033c1ad400cf06ad0033c1a8c00cf03df0033c039400cf057d0033c0e3c00cf063b0033c046400cf0067009ac0134118d0041816e801060d9e0041836b801060dbe00418434801060dce00418376801060de200418054801061312004184ba80106031a004180ca801060dd20041802081c2201cb056f0072c177c01cb08e70072c1a1401cb06b10072c188401cb061f0072c1aac01cb056d0072c05dc01cb08650072c1a5401cb068f0072c1a2c01cb06370072c057401cb06390072c159c01cb06450072c229c01cb02dd0072c1b3c01cb06d70072c1b7c01cb08690072c1b9c01cb06ed0072c1bc401cb00a90072c1c2c01cb09c90072c1c8401cb07250072c1ca401cb08870072c0b8c01cb08cd0072c220401cb06870072c1f6401cb00330072c0db401cb05850072c0f8c01cb03dd0072c1cac01cb063b0072c046401cb00e5009ac0a8c026b0067009ac0154026b013f009a405760ace015d81c08236a026f09d3009bc25b4026f06ff009bc25a4026f0139009bc1644026f016f009bc2694026f015d0491401fe0ada007f8310801fe0c3e007f8355801fe0d62007f849a801fe0d86007f835d801fe0d6a007f8356801fe0d46007f81ef801fe0c6e007f8439801fe11f6007f84ec801fe0b72007f82db801fe0bbe007f8473801fe0d0a007f80bb801fe10ca007f834a801fe0d1e007f8345801fe0ace007f8322801fe114e007f816e801fe0d9e007f836b801fe0dbe007f8434801fe0dce007f8376801fe0de2007f8054801fe0e16007f84e4801fe0e42007f8392801fe0e52007f8443801fe0c82007f84b3801fe0df2007f837f801fe12d2007f84b6801fe1312007f84ba801fe1106007f8391801fe06ca007f84ee801fe05c6007f846d801fe119a007f8301801fe0aca007f831c801fe1102007f8343801fe0272007f8104801fe0fae007f803f804de026e016583848059603da0165831f80596031a09a4809bc0824026f0033009bc25b4026f06ff009bc25a4026f0139009bc169c026f0591009bc01a4026f0195009bc270c026f016f009bc0fdc026f09a5009bc0534026f014b009bc2464026f06e9009bc25ac026f0711009bc134c026f078f009bc1c34026f072b009bc223c026f079b009bc0a84026f02350117401fe0c6e007f8439801fe0b72007f81b4801fe0ada007f82b3801fe06ca007f8171801fe0bbe007f8310801fe119a007f8440801fe0fae007f8182801fe0b36007f8473801fe0d0a007f8358801fe0c3e007f8355801fe02ee007f8432801fe0d2a007f8347801fe0d16007f8343801fe126a007f8361801fe0d76007f835a801fe0d5a007f8351801fe07be007f84ee801fe0c06007f8019801fe0c82007f84b3801fe05ba007f8367801fe0dae007f836f801fe10d2007f8373801fe0dda007f8378801fe0df2007f84b6801fe0dfe007f84b4801fe0272007f846d801fe0c72007f82b2801fe0152007f84c4801fe12f2007f80f0801fe02fa007f803f804de0e1201378034804de032a0137802a804de03a6013782c3804de0232013782da804de081a06da803fc060400ff0187003fc159c00ff0637003fc21cc00ff05b9003fc0d9400ff02e3003fc177c00ff0621003fc233400ff0881003fc1f5c00ff0561003fc277400ff0603003fc236c00ff0361003fc07b400fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11f808f8196a0373066b00dcc04740cc9018d82c380fd202eb016d00bac1d1c02e9018382bd8060e10e6018382dc8060e0f7e0183843a8060e0b9e018384358060e06ea018381bb8060e0306018d8190806360696018d81a6806361102018d8198822820307087300c1c16e4030707bf00c1c173c0307086b00c1c0c9c0307032500c1c2284030703570440405de0b72017783df805de10ea017781bf805de070a032080b3c16e402cf07bf00b3c27d402cf087500b3c15bc02cf098f00b3c252402cf03eb00b3c0c2c02cf030900b3c277c02cf094b00b3c0bac02cf02ed00b3c220402cf030104ae4059612c601658366805960daa0165836d805960ce2016584bc805960dc2016584b3805960dae) (ReplayFast.packedGroup 2 0x3ef087500fbc21cc03ef05c500fbc1f9403ef07e900fbc15c403ef046b00fbc119c0635005982b7801660e62005983438016608320059837d80166007a0059802a801660e8a005880f6c170403db087500f6c172c03db089500f6c0bbc03db011f00f6c196403db011503324047e0222))))
def a5 : List (Nat × Nat) := [(19,0x2aa03401500a004e824411807102780b005001f), (32,0x1d80d005682a012208c038814409e028), (44,0x95840c11e067831c0bc03e01b808003e00b), (51,0x10007e03841b00d00660280138060), (63,0x15fc452223), (69,0x3c41920b004c824411c08c), (87,0x1a00cc05802b014009c048822010800c), (114,0x3781b209f04d026411c01e), (140,0xde06b028013e09a04c023810c01e), (143,0xc005b00fc07601f), (153,0x97838018008003081780a004101f00c0040019), (154,0xd2839419804c), (155,0x363955029c06e028013c09a01f), (159,0xd283c01ca070), (160,0x5c01e00ae04001fc0e206e028013406002e), (174,0xfe0700300102071), (178,0x11a888c2c00e006002000fe0610280134080020), (179,0x34a0cf06082bc14409f), (186,0xa703380dc05e028013c08c00b), (187,0x34a0e406082c415e0a2), (193,0x7c01dc0e405f02c015e08e), (198,0x1fc0c005f82e816c09e), (220,0x1fc0c005d00fc07401f), (246,0x6002d407e01f), (251,0xd106782d414209e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf100fdc0c6c03f702f500fdc178403f7046500fdc067c03f7007300fdc1f0403f707bb00fdc0a7c03f7040700fdc160403f7059f00fdc098403f701d700fdc04f403f7023300fdc06dc03f7059d00fdc071403f705d900fdc073c03f7059700fdc041c03f7041300fdc121c03f7042900fdc17d403f705a300fdc13d403f7025f00fdc07ec04f7027b01184041e0b2e010782ec8041e0f6a010783f18041e07fa010782028041e0b02010784ae8041e12be010781d58041e0bca010784458041e022e010781868041e0276010781818041e020e05e680e7c1714039f046500e7c1644039f058b00e7c1f04039f07bb00e7c1774039f05c300e7c10ac039f042300e7c104c039f05a300e7c13ac039f04f500e7c2444039f095d00e7c07ec039f043b00e7c08c4039f045900e7c081c039f02d702f1406de08ca01b782c5806de0f8201b783dd806de0bba01b782cf806de03a201b780e9806de0b2e01b782cd806de085601b78211806de082601b7827a806de122201b784ae806de039e01b782f6806de036e034b82fb80d2e0a56053e818ec175c063b047b017e40c6e11c2031b843980c6e0b86031b82f780c6e032a031b80e180c6e040a031b82c580c6e061e031b843280c6e0d2a031b83e080c6e0f76031b82e280c6e053e031b82cf80c6e0636031d827e80c7608f6031d82eb80c7600e6031d800f80c760632031d80eb80c7602f6031d80e880c7602da031d82cb80c760b120426818dc238406370873018dc170c063705ef018dc0654063701c3018dc08140637058b018dc0c3c06370865018dc1a54063707c1018dc1eec0637029f018dc101406370403018dc167c063702fd018dc01cc0637001f018dc0c64063701d7018dc05ec063701d1018dc05b406370597018dc162408550319818780c6610ca0319834a80c660bde0319800f80c660ace0319847080c6610e6031982e180c66040a031982e280c6608020319820180c6600520319801580c66002a0319849180c66000a0319839c80c660bbe031980b680c660766031981d480c66051a031982fa80c660bca03198120822a2004306ff0010c25a40043096d0010c167c004301d70010c05ec004301d10010c21ec03a5001583de800560f7e0015800a800860026002182f6800860bc20021826880daa003f0021000fc007c1245030f849d80c3e12f6030f835480c3e0fc6030f83f380c3e124a09f28180c1594060305910180c17c4060309670180c24ec060305db0180c1674060309b30180c0714060306f90180c1764060306f10180c1bb4060306e70180c21a4060306df0180c1b5c060306cf0180c22fc060308650180c1a540603092f0180c0c240603030b0180c0bb4060304e104cc4073e08ca01cf82c58073e0f8201cf83de8073e0f7601cf82ee8073e0b3e01cf82c78073e088a01cf82258073e0b3601cf82198073e039e0301848880c060b2e042280fdc171403f7046500fdc162c03f707c100fdc1ef403f707bb00fdc177403f705c300fdc07ec060301fd0180c17dc060305ed0180c11140603044b0180c125c060304330180c2574060309110180c104c085102fd83de80bf60f7602fd816f8175a05eb05eb017ac119405eb07c1017ac1ef405eb07bb017ac177405eb07bf017ac15e405eb036b017ac13d405eb090d017ac105408510049831780126009202f5835580bd60dd602f584c880bd60dca02f5836680bd610ce02f5836e81b5205db06230176c1afc05db06570176c1aac05db09a70176c259c05db06cf0176c1be405db06d70176c1bc405db06df0176c1bb405db06e7043440bae11c202eb820180bae10e602eb82e280bae09c202eb81bd80bae06ea02eb840a80bae05ae02eb82ec827d2037b065f00dec06f40cc502e382d780b8e106e08a480ddc160c079d01b582e9822720357082d00d5c20cc0619011382b380b8a01db00e90076c03b40c6d010d80da804360376010d84b580436035603de8085c044c021701170085c1b4c021708790365403ee021a00fb8085803ee07be00fb807d818da05cf05b1029e406ce0b3601b380d980b9e036e02e7838180b9e0e5602e7841d814f205cb044f037440b66126e02d984b280b660d8602d9835d80b660d6602d9835a80b660d7a02d9835880b6600ee06b6816ac10f405ab0821016ac0b5405b3098f016cc115405b30459016cc106c10310127831c8049e00ee0648808ac193c022b00770320404460d9e011184b88044612de0111808880456022a012783698049e10f206ca8034c049c00d301210034c1b2c00d3087903694018e00d20063803180f7a058f05510163c0e2c058f04df028740b0e07ee02c380b780b0e02ea02c380b580b0e02c202c380a4825aa046b09cd011a40b060b2202c184ae80b06083202c1822a80b0608ae02c182c680b06087e081c815dc1a640577007f015dc1a74057706b1015dc1a8c05770077015dc1ab4057706b7015dc1af40d6502b5846280ad612ce02b583148230a0563057b0158c0f9c0563035301bb4013e0ae2004f83f38013e0fc6031a801dc1fcc0fe10039802a800e600ae0039801d800e60072004f80278272a026301990098c06540bf9012f82df804be10d6012f8498804be0d56012f849b804be0db6012f84bc804be0dae012f8367804be0d92012f8360804be0d72012f8359804be0d5a012f8351804be0d3a012f84ad804be117e012f8432804be0d2a012f84e9804be0ac2012f8491804be12b2012f84e6804be130a012f83f0804be0582012f8163804be0d2e012f8349804be0cde012f8032804be0006012f80cc804be07a2012f80bd82692013b0131004ec04bc013b009d0158c028c005102a982bf80aa6112602a981ba80aa60f9203a68153c04b4054f0121033540a8e0ad602a3824780bda054305570150c15641285025d82b7809760b72025d8409809760f7e025d843a809760616025d8184809760602025d817e809761102025d81758252a046b05b9011ac16dc046b08fb011ac0c74046b06b7011ac01dc05b9) (ReplayFast.packedGroup 3 0x107818e8041e00e6010780788041e033e0107818d8041e08ca010780fd8041e04c2010782ef8041e000a010782b28041e0602010784968041e0bb2010784c78041e0612010780db8041e0bb2010784c78041e0b16010782018041e0802010784708041e10e6010782e18041e0b8a0107817a8041e0bc2010782028041e063a010780788041e03be0107811c8041e039e010784148041a000b05670002c0c3c000b08650002c1a54000b00290002c00ac000b0005013dc00541245026182c5809860f82026183dd809860fc6026181d980986097a02618211809860852026182cb80986104a095e80fdc162c03f7040300fdc100403f708e100fdc21cc03f705c300fdc171403f7040500fdc0c7403f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56500cfc24b4033f092f00cfc1764033f05e300cfc263c033f030b00cfc1384033f02eb00cfc0ddc033f030900cfc2664033f039d00cfc118c033f088b00cfc2084033f083100cfc240408a9010781878041e10ca0107834a8041e11c2010784398041e0b8a010782e18041e053e010781fe8041e080a010782038041e0802010782018041e0b3e) (ReplayFast.packedGroup 1 0x33f059100cfc0c3c033f086500cfc1a54033f07b500cfc1f8c033f08e100cfc21cc033f05c500cfc0ff4033f040500cfc100c033f))))
def a6 : List (Nat × Nat) := [(2,0x4401e20bc05802140a0030014808002200e), (10,0x3c41780b0042804401a00b), (15,0x2aa013c02200f), (16,0xd8e11104001b80c205e028013c04000e), (28,0x23c0b604f017807c03b010007c01c007), (29,0x16c0a104f025c10c016), (36,0x363033809c022), (39,0xe00508278120085), (49,0x2d3018404201f), (52,0x4742360d980fc05e01f), (78,0xc105402400d005002080fc060029013004401c008), (118,0xac05401c4082031), (125,0x16981580a803e810407a039), (131,0x3241820b904281fc0c2041), (133,0x4742360d981fc08203f), (134,0xd8e5a603e81840ba059), (136,0x6230d9810407e01f), (137,0x1a00b0050024411c08c), (138,0xd282b0150055), (147,0x1a505702b015002e), (151,0x363869418009d046822c0e206e02f013c08001f), (152,0xe004801c40a204f), (207,0x33c1820b9042810402200f), (213,0x3dc1ae0be050027c13401e), (217,0x27c12d03d01d80df05e01840ba04d), (218,0x7a82d81680b305282880ea025), (221,0x17c0bc05d82c815409a), (222,0x1fc0e005b017c0b6036), (282,0x311088c34a0e5), (302,0x6941bc0db05f028013e08e), (336,0x2020f507203841820b4), (337,0x3e41c20b8050026412c088), (339,0xfe05d00fc05e01f), (340,0x1dc0be05c02dc1640b0057829810802e), (344,0x3b81820bb05802bc11c08b), (346,0x15fc17403a), (349,0xbf457f11186941580a8), (352,0x7703a81bc0da0678238114087), (353,0x74238b9b1caa814e07283380dc05e028013c01c00b), (355,0x3fc1e20ec074030415e070), (362,0xee073036c19e09f045821809c046), (364,0x2e886941580a8), (369,0xfc07d83a81ba0ba), (370,0x9301d80dc068032818804c), (371,0x1fa0fa07a03b01b80bc), (374,0x36302b805c022), (378,0x78833c1780b005682140e2048), (382,0xd0058028010a010), (391,0xafe085), (396,0x110067030417208504001fc0bc05002080c0040011), (398,0x1e20c9058028010a010)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758127801d604a200758129801d604aa0075812d801d611de007583cc801d60e720075839f801d60e7a007580a3801d6012a0075843b801d6005a00758065801d611a2007582b8801d60b76007582b1801d60ec20075806b801d6020a007580f1801d611d6007580fc801d601660075803a802d60e9e00b583b5802d60b0600b58052802d6020200b58060802d60b6e00b58439802d60b8a00b58110802d611aa00b584fc808ea0167056f0029402560ace009582bd802560e720095839f8025600520095806a8032a00fb0767003ec23bc00fb00b5003ec024400fb007d004ac15cc012b0577004ac173c012b0873004ac16dc012b0897004ac0254016700b90059c23a4016707950059c1e4c016708770059c02cc02af08ad0047405460b66015180c0805460512015180b7805460f1a02808068c012401a3059f0068c16cc01a301510068c05b401a307830068c1dec01a3027f0068c0a3c03a1006d810b801b6004a006d80cb801b6029e006d8024801b60b3e006d82d9801b600da00d1801480346005600d1808e80346027600d180688055e02a2015784e18055e0f06015783bd8055e04fe015781478074202a3059f00a8c16cc02a301e100a8c0a3402a301d100a8c1df404fd014f80248053e0b3e014f82d98053e027a014f80b78053e03c2014f81468053e03a6014f83c480a02027b059f009ec16cc027b0787009ec1e34027b01d3009ec0a3c0501013b82bd804ee0e6e013b839c804ee0196013b80c0805b201a3059f0068c15ec01a300730068c18c401a307650068c1d9c01a306330068c22ec01a300d1009dc1ddc027701dd009dc0604027701a5009dc0744027709c3009dc054411b9011d82bd804760e82011d83a180476019a011d80c0805ba00e709230039c23bc00e706950039c068400e708650039c231400e7093f03bb401b60092006d82cf801b6042e006d82bd801b60b66006d80eb801b601aa006d80bd801b6050a006d80e8801b603a6006d8066801b60196006d84e1801b602de006d813f801b60ef2006d83bd801b60ece006d83a6801b60e7e006d83c3801b60f66006d8477801b603420776801ec01cc007b006d02fc4008e0046003d801e80152020f05910083c116c020f04570083c20e4020f095d0083c208c020f042d0083c110c135100f983b2803e60ed200f982c0803e6076600f981d4803e60c6a00f98312803e6048200f88078c220401e307dd0078c0c4401e307f50078c0e74116100e983ff803a60f8a00e9819e80af20177062b005dc1b8c017706ab005dc25cc017708bf005dc21a4017706cf005dc1b7c0dad004984d98012603860049831680122000f08e10003c21cc000f05c50003c170c000f029f0003c1014000f04010003c100c000f059f0003c17c4000f07bd0003c1f04000f05db0003c17cc000f030f0003c2194000f06950003c041c000f05eb0003c0674000f0007005dc17bc01770205005dc070c0177009b005dc02ec01d300730074c007c01d303190074c075c01d3017b0074c08cc01d301d30074c074401d3016d0074c05bc01d308f30074c166c01d3014f0074c163401d305ed0074c08c401d305a70223402ee0bde00bb82f9802ee0bb600bb83de802ee0f7600bb82f8802ee0bae00bb817e802ee05d200bb827c802ee08ea00bb82b2802ee0bda00bb8479802ee046e00bb8051802ee03fa00bb8118802ee13f600bb80f9802ee0bbe00bb81d9817d2014707bd0051c1efc0147036b02f04026e0f7a009b83df8026e01e2009b80748026e05fa009b82f08026e09f2036a8003c2384000f08730003c1714000f05c30003c1014000f04030003c0204000f00730003c03c4000d008182eb8020608d602fc8003c2384000f08730003c170c000f01070003c17ac000f019d0003c17cc000f05f10003c1714000f029f0003c1004000f04030003c1604000f059f0003c067c000f00070040c075c0103005d0040c028c0103013d0040c02040137056f004dc0474013701c5004dc01540137013b004dc074c013701d1004dc015c0137077f004dc1d5c01370763004dc06b40137078b004dc17d401370777004dc0ecc013701a3004dc177c013708e5004dc07d40137000d004dc1db40135008182c08020608060081820080206053e008184708020610e6008182e180206020e008182f580206033a008180cf802060b8a008180038020601aa0081809e8020604660081805d8020607fa00818202802060bb2008184c78020605ae0081804080c22017707bb005dc1efc017705e3005dc046c01770207005dc0334017700cb005dc04ec01770573005dc02ec02af023100abc168c02af01f500abc244c0bbd00bb82bb802ee0f7a00bb83df802ee0b4e00bb805d8055e06e605e08003c159c000f030f0003c2194000f06950003c00a4000f002b0003c001c02af00150491402060bb2008184c7802060b2200818083802060bd6008181878020610ca0081834a802060f76008182ee802060f6a008183df8020611c200818439802060b8a008182e18020607fa00818202802060806008182c0802060616008180ab802061332008182d48020609d6008182708020609b6008182f1802060236008180db8020605e6008182f280206116e00818489802060bbe008180fa8020601020a0c80dbc1644036f095d00dbc20fc036f045d00dbc16241031015782b48055e131e015780cf8055e0b22015784708055e10e6015782e18055e0bd6015780ce8055e0f6a015783f18055e0b8a015781fe8055e0802015782018055e09de015780db8055e12ba015783f68055e107e015781d48055e07560157822a8055e0bbe015782fa8055e11c6015782c48055e000a015780068055e035a015780ab8054a036f08e100dbc21cc036f05c500dbc118c036f05c300dbc13bc036f098f00dbc1644036f05dd00dbc1edc036f07eb00dbc1f9c036f082100dbc20c4036f02f300dbc21f4036f045500dbc160c036f058d00dbc2404036f081d00dbc218c036f03cd00dbc17541139) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7730006c24c4001b086b0006c1aac001b093d0006c15ec001b00750006c0a24001b00cd0006c032c001b05730006c1eac001b073f0006c248c001b08ef0006c233c001b08d70006c1a54001b001d0006c0244001b08770006c2194001b008f0006c22fc001b000d005ac25bc016b0029005ac00b4016b06cb005ac158c016b0761005ac21e4016b08eb005ac02940569007580cc801d60b2200758012801d60412007580b7801d602b2007583c6801d602be007583c7801d602c2007580b6801d601ce007582b3801d60ee6007583b8801d60b660075849e801d61262007582bd801d605020075813e801d6052e0075814e801d605260075814d801d60b56007583d4801d6049200758126801d604b2) (ReplayFast.packedGroup 2 0x1d82cc8007612ba001d83ba80076114e001d8385800761312001d84e4800760e12001d8390800761212001d8239800760e4a001d8469800760e52001d824d80076110e072a8006c0664001b05910006c0094001b02090006c05bc001b01590006c057c001b01610006c05b4001b00e70006c159c001b))))
def a7 : List (Nat × Nat) := [(3,0x1820b904281fc0c2041), (6,0xe0053822007f03881780b604f01f00d805e011), (14,0x6ef07883341820a003e01800b6041), (17,0x23c09e02f015c07c037017808003e011), (30,0x9e0480184082021), (36,0x6701fc0c205f), (54,0x67024010007f038818409e03e01800bc040011), (57,0x5a02b0088014006), (62,0x7c00560270068028012006), (64,0x1e20cf058028010a010), (74,0xdc05002380f806002f010004401c007), (77,0x7882f01600a004281c4082031), (81,0xec05e02c010a02c), (89,0x4780bc03e00f806802c00e), (93,0x2bf8320144048), (104,0x33810007f03701840ae05002780f804000e), (116,0x1720a70480224108008), (120,0x2f81720ab053828814009f047021810801e), (124,0x4d81820b905481fc07c023), (131,0x1dc0ed074034019e0c90630238108048), (142,0x3380dc05e028013c07c030017803801a00b), (157,0x3380dc05e028013c07c0300178038012007), (158,0x10007f03701840bc05b028012c07c020), (167,0x33810007f03701840b605002780f804000e), (168,0x4bc19c08003f81b80bc05b028013c07c00e), (219,0xe606f03581a00cf064026c11c086)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d90037c13bc00df05050037c172c00df08790037c045c00df065b0037c15ec00df012b0037c183400df09bd0037c0ddc00df03750037c0d4c00df03250440400fe0352003f811b800fe030e003f82c8800fe0b26003f8338800fe12ce003f82e0800fe10d6003f8498800fe0d56003f84c8800fe0d9a003f836a800fe0db6003f8370800fe10d2003f8373800fe0dda003f8378800fe0df2003f837f800fe12d2003f82f4800fe11ce003f8342800fe12f2003f836b800fe0d9e003f845f800fe10ca003f834a800fe0d1e003f8345800fe0152003f8385800fe12b2003f849e800fe114e003f8441800fe0e46003f82e2800fe10e6003f82dc800fe10ea003f811a800fe1206003f8325800fe123a003f82d0800fe1142003f8037800fe0456003f8117800fe0afa003f8075800fe01be003f805f800fe0b46003f80f4800fe0f46003f8349800fe0caa003f8336800fe10de003f815f800fe06aa003f8238800fe10fe003f8337800fe140a003f8191800fe064a003f846f800fe0cb6003f8343800fe0e06003f84b5800fe007e008784108021e034e0087840b8021e0b2e04268037c170400df086b0037c24c400df06ab0037c1b6c00df09790037c1b5c00df06cf0037c171400df08730037c24dc00df06c90037c1b0400df06b90037c1acc00df06ad0037c1a8c00df02370037c05ec00df05930037c22fc00df08650037c256400df06950037c264400df06cd0037c1b5400df06e10037c21a400df06e70037c25d400df05e90037c239c00df06850037c031c00df01fd0037c030c00df02290037c1ba400df01e90037c19b400df046d0037c11c400df06730037c1a4c00df09210037c00b400df002b0037c1d6400df006f01ef401e60cea00798102801e60b260079832d801e60b8a00798439801e60b72007982db801e60b820079849e801e6114e00798441801e60e460079835b801e612060079831d801e600f2008783868021e0e220087804c8021e0f5a0087848c8021e0b42008780438025e03d60097804b80792013305c5004cc21cc013305b7004cc08ac0133009901174025e0b12009782e28025e10e6009784818025e0c76009781a48025e0ce6009782d78025e13a20097833a8025e040a009782c98025e12da009782dc8025e0f7e0097843a8025e0b6e009780a48025e0f46009780a68025e028a009784b58025e0df6009781178025e0452009783438025e0cda009782cc8025e0f12009781348025e0b4e009782be8025e01de0097804b804a605e2012980e9804a603aa0129833b804a610fe01298349804a60ae2012982cb804a60eb6012981eb804a60f8a01298238804a6111a0129834b804a605ee012981b6804a6140a01298402804a6077601298505804a612a20129828e814fa02370591008dc170402370931008dc1aac02370991008dc1b34023706d5008dc1b6c023706e1008dc21a4023706e7008dc1bb4023706f1008dc02a40237070b008dc19c402370967008dc1be402370979008dc1b5c023706cf008dc22fc02370865008dc1a5402370235008dc2734023705b9008dc1efc02370875008dc16dc0237093d008dc229c02370883008dc1c8c023703f7008dc05b40237016f008dc1e340237096b008dc052402370919008dc247402370711008dc1adc0237070d008dc240c02370079031d4042e0f7a010b80cf8042e0b0e010b80ce8042e0b32010b84ae8042e0346010b84468042e0faa010b84408042e0aba010b84028042e13ca010b84158042e1046010b84c98042e0ace010b82b18042e0342010b82dd8042e0b7a010b844a8042e0ed2010b81df8042e1296010b83558042e0ad6010b81568042e05ee010b81558042e0ae6010b80d28042e059a010b81688042e05c2010b819d8042e0236010b82e28042e10e6010b82dc8042e0642010b84208042e046a010b81998042e0d9e010b84b78042e0712010b836b8042e12e2010b84bc8042e021606da808dc0e4c0237038d008bc04a4022f011b008bc045c0ca50129832d804a60252065480d2c1e34034b026900d2c1e24034b027700d2c09cc034b05af00d2c159c034b056300d2c161c034b01c700d2c1664034b059100d2c0b2c034b02cf00d2c2544034b02e100d2c164c034b016f00d2c0784034b01d300d2c1a04034b065f00d2c19ec034b011700d2c0b6c034b067300d2c1034034b05a700d2c1554034b09e300d2c171410e501a383de8068e0ade01a384178068e05e201a381858068e0faa088080d0c1e340343078900d0c040c0343027700d0c09cc034305af00d0c067c034307bd00d0c06740343056f00d0c161c0343059900d0c2574034301c700d0c0c240343088d00d0c264c0343082300d0c20ac0343080500d0c1f540343088100d0c1574034301a100d1c172c034708f500d1c21b4034705b700d1c16e40347087500d1c0304034705c900d1c171c0347056b00d1c0ab4034701b500d1c0bdc034702ab00d1c0cdc0347032100d1c0d7c0347036701e6406860b2201a182df806860b9e01a1808b806860b8601a1832f80686032a01a180b78068603c201d280cfc21ac033f062700cfc045c0b7d019d84f38067605a6019d8435806760c46019d808d816fa02c3005703504057e0ad6015f81598057e075a02f680acc199c02b308ad032e4055e0b1a081a80a5c167c029704ad00a5c202c094901058242804160a2205228065c19a4019708ad0330403060b7200c1843a803060f7e094a805cc211c01730849005cc1c4c0173071b005cc1c7c0e2d00b582d9802d611fe00b582a3802d6131600b582a2802d6106600b58413802d6035600b5828a802d6095200b583eb802d6114200b58403802d60a5e09ec8058c15ec016300cb0058c03340163073f0058c02c41245009182bd802460b22009183c0802460296009184918024602c6009180588024602de009180c080332011f098f0047c0fac011f04e10047c0c2c011f09990184401d60b1600758215801d6084a007581fd82812004b02b90012c0ec405ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8782c98021e0152008783858021e0e1e008782f48021e127a008784538021e1106008783918021e0b0e008784ec8021e09de008782828021e0b96008782dd8021e0b7a0087843c8021e112a0087808b8021e0cb6008782bd8021e02560087807b8021e0c1a008784de8021e06ee008781ba8021e06a6008781e28021e06aa008784408021e0662008783e78021e1142008784468021e02d6008782b88021e124e008780f58021e0ce6008780f28021e03a6008780a48021e0f12096a8037c18ec00df05c10037c21ac00df09310037c1aac00df09910037c1b3400df06d50037c1b6c00df06e10037c21a400df06e70037c1bb400df06f10037c02a400df070b0037c1c3c00df05e90037c24f400df08a70037c220c00df07230037c161c00df05b70037c21cc00df05cb0037c171400df05bb0037c21e400df04ef0037c141400df01170037c196c00df057b0037c04ac00df00f70037c03d400df060d0037c26f400df03770037c0dd400df03530037c0d2400df03550037c220400df064b0037c0cc400df08f90037c228400df009f0037c07ac02d5003f8081800fe0cca003f813a800fe04ee003f8139800fe0ce2003f84b3800fe0b82003f8435800fe1262003f8355800fe1322003f8366800fe0daa003f836d800fe0dc2003f8434800fe0dce003f8376800fe0de2003f837c800fe13a2003f82c3800fe00de003f82e2800fe007e008782db821ca00df05e90037c170400df086b0037c161c00df) (ReplayFast.packedGroup 2 0x87801f8021e0c76008780f38021e03c2008780818021e0cca0087813a8021e04ee008781398021e0ce2008784b38021e0b82008784358021e1262008783558021e1322008783668021e0daa0087836d8021e0dc2008784348021e0dce008783768021e0de20087837c8021e13a2))))
def a8 : List (Nat × Nat) := [(18,0x6c03241820a9050026412c018), (31,0x53c1a20c005481fc0f6071035013c08003f), (55,0x4a01a20c005d82a00fe071035010007e024), (58,0x3601a00cc0648318110084), (60,0x3819b1c49022c10c084040c1700b305801e00e407003441800be05d82d815e09f04702000fe07b03b013c08002c), (67,0x53c1e20d106001fc0f6071035013c08003f), (71,0x1e20d0067830415e0a004f823809c01e), (72,0x15500dc06b02b814009e04701f00c005e00e), (76,0xb803c010007103701b00a0029), (88,0x55409701b80d604701f00c005e00e), (90,0x10007f83c41c80e106f035c17c0a2050027c0c001e), (92,0x74238b828c0d4066), (96,0x694138098), (101,0x1b307c02e816c078), (130,0x8003fc1f20f4070835c170078), (133,0xbb05b028013e09104681fc0f605b02780fc04000e), (139,0xc005b02b80fe03f), (141,0x69429c0c005101ec0dc05e028013c08000e), (165,0x2000e106f03601a009d), (171,0xea06d033819608a), (172,0x1b306402e816c048), (175,0x36016e0a9050026412c091), (176,0x10f047813c05e01f008003400e), (206,0x13e09104782100fe03f), (207,0x5b028c0fe03f), (209,0x6b82f81440a004f825c11c08d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc784428031e075e00c783938031e05de00c782f48031e075a00c784a58031e0ada00c784bc8031e0dae00c783678031e020600c783328031e10f200c782e58031e126e00c783648031e0d8200c7835c8031e0d6600c783568031e0d4600c781ef8031e13b200c782dc8031e068600c784368031e11ea00c782e48031e128600c782628031e0a1a00c782878031e08fe00c783398031e035e00c782d28031e07b200c7813c8031e0b5e00c782c38031e0b6600c783dc8031e0f9200c783e68031e018e00eb81e4803ae079a00eb8261803ae05fe00eb817d803ae073600eb82c6803ae08a600eb84ae803ae103e00eb8457803ae0b2a00eb8237803ae12aa04808071c16bc01c705750071c1c6c01c708a10071c1e5c01c7026d0071c12cc01c704af0071c1c0c01c703470071c0e6c01c703ad0071c252c01c703d90071c0bfc079500c782e08031e05de00c780818031e0cca00c7843c8031e10da00c781948031e0f8600c7804f8031e11ea00c782e48031e128600c782e58031e120600c783258031e04ea00c7813b8031e04f200c782d98031e0bd200c784738031e0d0a00c783448031e10d600c784988031e0d5600c7836d8031e12f200c7836b8031e0d9e00c7845f8031e10ca00c7834a8031e0d2200c783dc8031e0d1a00c783e48031e0aea00c782b28031e0afe00c784ac8031e132200c783668031e0daa00c783708031e10d200c783738031e0dda00c784bb8031e108a00c781aa8031e098a00c7832a8031e025a00c783068031e138200c780ce8031e0dde00c783498031e01ba00c780098031e018600c780638038e068e00e381d18038e13b600e384518038e0cda00e380d58038e032600e382b88038e023600e380bd800aa018f05c10063c21ac018f09310063c1aac018f06db0063c25e4018f06d70063c1b3c018f08bf0063c2194018f09590063c1a4c018f09370063c1b24018f06c10063c1ae4018f06b30063c1ab4018f06a30063c1a74018f095b0063c2764018f05b90063c0d0c018f03ad0063c1434018f050f0063c1a5c018f05930063c11fc018f011b0063c19cc018f017b0063c01c4005500c382bf8030e05f600c381e28030e018200c381d680e9a013f0575004fc12ec013f03af01a34025e0b5e009782e08025e0caa009780918025e0cca0097843c8025e11ea009782e48025e025a009783068025e0b86009784398025e12060097836d8025e12f20097836b8025e0d9e009784358025e1262009783558025e046a0097833a8025e0ce2009784b38025e1322009783668025e0daa009783708025e10d2009783738025e0dda009783788025e0df20097837f8025e12d2009782f48025e0b4a009783cb8025e04da009781338025e0f5e009784508025e0e060097833b8025e0966009781818025e012e009f84408027e0fb2009f81e48027e0a6e009f829a8143a012f032b004bc15d4012f07b9004bc1f0c012f07cd004bc0d74012f0347004bc12bc012f039b01e34024e11ee009382bd8024e0692009381bd8024e065e009383e58024e121a009384508024e1102009382d28024e0fb604c28043c0e1c010f03830190401e60db6007984bc801e60dae00798367801e60b8200798435801e6126200798355801e60b8600798439801e6046a0079843a801e60b720079833a801e60bd2007982c3801e6022e0079832d801e611ee00798095801e60c1a007984de801e60306007981c3801e607060320801fc08dc007f0103001fc1994007f0277001fc09cc007f05af001fc19c4007f0967001fc1704007f086b001fc24c4007f06ab001fc2644007f06cd001fc1b54007f06db001fc1b84007f0869001fc1b9c007f06ed001fc1bc4007f06f9001fc1bfc007f0969001fc17a4007f0587001fc00fc00f305a5003cc09b400f30267003cc1eb400f30703003cc19dc00f3006f003cc276400f30501003cc13e400f304ef003cc141400f305cb003cc16f400f30879003cc045c00f3065b003cc15ec00f3012b003cc183400f309bd003cc0c0c00f30377003cc0dd400f30353003cc0ef400f30881003cc14fc00f307cf003cc20d4060d006f8410801be0cee006f8332801be0b26006f82e0801be10d6006f8498801be0d56006f836d801be12f2006f836b801be0d9e006f845f801be10ca006f84ac801be139a006f84c2801be0bd2006f82e2801be0132006f8115801be10e6006f816e801be0afa006f81e9801be10ea006f811a801be1206006f8349801be1142006f8325801be01be006f832a801be10de006f8193801be0306006f843f801be10a6006f81a9801be1102006f82ae801be055e006f8504801be0556006f82c0801be0fea006f82b4801be1296006f81ec801be0932006f817f801be0796006f81cc801be0772006f83f7801be122e006f8189801be0b9a006f8174801be13c6006f81688135a007f01e7001fc05fc007f0237001fc0784007f0103001fc1994007f0275001fc09dc007f0273001fc164c007f05e9001fc239c007f0685001fc1704007f086b001fc24c4007f06ab001fc1b6c007f0979001fc1b5c007f06cf001fc22fc007f0865001fc1a54007f068f001fc1a2c007f0991001fc1b34007f06d5001fc1b84007f0869001fc1b9c007f06ed001fc1bc4007f00a9001fc1c2c007f0671001fc259c007f06f9001fc2564007f09cd001fc26b4007f0973001fc24f4007f08a7001fc220c007f0723001fc161c007f003f0037c18ec00df006f003cc021c00f305c5003cc026400f30873003cc1e7400f305b9003cc21d400f30937003cc08d400f30077003cc1c3400f306c9003cc0c8400f30711003cc1b0400f30715003cc246400f306b9003cc1c7c00f305a1003cc07ac00f306b3003cc1c6c00f30229003cc1ab400f3034f003cc15f400f300ef003cc038c00f30093003cc1a8c00f30693003cc195400f301e5003cc1a7400f3086f003cc0df400f3014d003cc051400f3095b003cc1a1c00f3066d003cc0cb400f30479003cc196c00f30079004bc04ac0d41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9783918025e0206009783328025e10f2009782e58025e11ea009784e38025e10da009782dc8025e13b2009782e48025e0e22009781a08025e12860097838a8025e0e3e009780638025e0e36009780718025e012e00eb83e6803ae0af608928063c040c018f06650063c1704018f02ef0063c17a4018f03ad0063c252c018f08790063c21b4018f03af0063c23d4018f05c90063c250c018f03d90063c16bc018f05870063c21ac018f00c70075c220401d703590075c1f5c079100c782e08031e127a00c784538031e10d600c784988031e0d5600c784c88031e0d9a00c7836a8031e0db600c783708031e10d200c783738031e0dda00c783788031e015200c783858031e139200c783908031e0e4a) (ReplayFast.packedGroup 2 0x9782c38025e075e0097819a8025e0b82009781778025e0ce2009784b38025e10d6009784988025e0d56009784c88025e0d9a0097836a8025e0db6009783708025e10d2009783738025e0dda009783788025e0df20097837f8025e12d2009780548025e0e16009782f48025e127a009784538025e1106))))
def a9 : List (Nat × Nat) := [(31,0x14f06883000fe07b038813c08003f), (55,0x5c01f40f0075036c1a20c005f02000f807103701b008003a), (60,0x1800b603f81c008003f), (67,0x7883901680b10578294144084), (73,0x7d03c41c80be05d82dc1600af056828811e084), (75,0x7883b81800b905b82c015208f03f81ec08003f), (79,0x3e41e20b705802a414c088), (97,0x34a0be05d82dc1560a9053027c136096)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7836c803de01c600f7843c803de01e600f78369803de0d8200f7835c803de0d6600f78356803de0d4600f781ef803de00a600f78491803de0d1a00f7807a803de0b8600f78439803de0b7200f781a0803de068600f78464803de0a1a00f78284803de122a00f782da803de09b2055a807ac159c01eb0655007ac19c401eb0967007ac170401eb086b007ac24c401eb06ab007ac264401eb06cd007ac1b5401eb06db007ac1b8401eb0869007ac1b9c01eb06ed007ac1bc401eb06f9007ac1bfc01eb0969007ac25b401eb0979007ac1b5c01eb06cf007ac22fc01eb0865007ac1a5401eb05e9007ac239c01eb0685007ac035c01eb08c9007ac15c401eb0915007ac013401eb0673007ac0654118d00d782af8035e056e00d783368035e032200d780d88035e03e600d780a38035e13d200d780c28054a00a7056f0029c02b400a7004b0029c033400a700d70029c013400a707530029403be0b8200ef8435803be126200ef8355803be132200ef8366803be0daa00ef836d803be0dc200ef8434803be0dce00ef8376803be0de200ef8054803be0e1600ef8387803be0bd200ef849e803be114e00ef8441803be0e4600ef8103803be042600ef8106803be0b8600ef80b5803be123200ef8439803be0e2200ef82dc803be120600ef848d8192a01cf05c10073c21ac01cf09310073c1aac01cf06db0073c25e401cf06d70073c1b3c01cf09cd0073c195401cf08bf0073c219401cf09590073c17a401cf09ff0073c1a4c01cf00dd0073c19c401cf09670073c264401cf06cd0073c1b5401cf06e10073c21a401cf06e70073c1bb401cf06f10073c1be401cf09530073c025c01cf093d0073c229c01cf00a90073c1c2c01cf09c90073c1c8401cf07250073c221401cf03af0073c1c9c01cf02ef0073c0eb401cf094b0073c159401cf09890073c239c01cf06850073c1a2401cf06950073c1a4401cf09750073c039c01df05930077c119c01df04650077c19cc01df066d0077c0a6401df006b0077c06b401df01d10077c075c01df01dd0077c00a401df092900154039e10d600e784988039e0d5600e7836b8039e0d9e00e784e68039e117e00e784328039e12b200e783498039e01ba00e781d78039e075a00e782c08039e05de00e7800d8038a01bb00dd0073c039c01df06b70077c170c01df090304394006e10d6001b84988006e0d56001b836b8006e0d9e001b845f8006e10ca001b84ac8006e0d26001b82b68006e05de001b80798006e0d82001b835c8006e0d66001b83568006e0d46001b81ef8006e00ca001b84c88006e0d9a001b836c8006e10f2001b83698006e0ade001b82b28006e0d2a001b84e68006e01a6001b84918006e0d1a001b83e98006e0fb6001b80198006e0006001b802a8006e00ba001b802f8006e01ae001b80188006e0052001b80218006e019a001b800d803be035e00ef8052803be0dd200ef8384803be0d6e00ef824e803be09a204488071c172c01c708f50071c21b401c705b90071c276401c705c90071c0d0c01c709430071c143401c704d902844034e0ade00d381778034e10d600d384988034e0d5600d3836b8034e0d9e00d384d68034e132200d383668034e0db200d3843c8034e01e600d383698034e0d8200d380568034e009600d3835c8034e019a00d383598034e01ae00d383568034e02c200d383518034e00ca03de804bc16cc012f0335004bc1704012f086b004bc24c4012f06ab004bc1b6c012f0979004bc1b5c012f06cf004bc26b4012f05e9004bc161c012f00ef004bc025c01a7057b0069c26f401a7037b0069c1a8401a703550069c04940371009780778025e0b4a009783388025e12ce009782e08025e10d6009784988025e0d56009784c88025e0d9a0097836a8025e0db6009783708025e10d2009783738025e0dda009783788025e0df2009784bb8025e01d6009783778025e13a2009782f48025e11ce009783428025e0d12009784bc8025e0dae009783678025e117e009784328025e0d2a009783488025e01c6009783468025e012e00d382c38034e0b6600d3849e8034e114e00d380548034e0e1600d384e48034e0e4200d383928034e110a00d381d78034e0e4e00d381778034e075a00d384a58034e0aca00d384ac8034e110600d383918034e0caa00d38069803d6025a00f58091803d60c1a00f58332803d6033a00f5817d803d610f200f58349803d6018e00f582e5803d6138e00f584e2803d60aee00f5842d803d60b7200f584ec803d60e2200f58325803d6068600f5848c803d601ba00f58286803d60a1e00f5811e803d60b2600f582da803d6050600f58144803d6051a00f58067803d60f5601748077c17a401df05c10077c21ac01df00e30077c220401df07cd0077c161c01df05b30077c0bbc01df03ad0077c252c01df03af0077c0cd401df09310077c1aac01df06db0077c25e401df06d70077c1b3c01df09ad0077c03bc01eb09bd007ac1a8401eb0125007ac06e401eb0879007ac172c01eb08f5007ac21b401eb05b9007ac172401eb08a1007ac0d0c01eb0943007ac168401eb03d9007ac12bc01eb0519007ac0e6c01eb095d007ac0bfc01eb052d01e5403be0b0e00ef82e0803be05de00ef82f4803be075a00ef84a5803be075e00ef8435803be0caa00ef8096803be024600ef8306803be0cca00ef817d803be10f200ef8063803be138a00ef82bb80d7201d705c10075c21ac01d709310075c1aac01d706db0075c25e401d706d70075c1b3c01d709ad0075c17a401d709c10075c27d401d706a10075c04b40ca900e382c38038e0b8200e381778038e0bd200e381d68038e129600e3819a8038e10d600e384988038e0d5600e384c88038e0d9a00e3836d8038e12f200e3836c8038e0fb200e383eb8038e018e00e383698038e024600e381bd81952018f03af0063c0bbc018f05830063c21e4018f05cb0063c23d4018f086d0063c16e4018f09d90063c1724018f03430063c250c018f03d90063c0f24018f05310063c14cc0a1d) (ReplayFast.packedGroup 3 0x93d0081c164c0207047d0081c11ec020704750081c19cc0207066d0081c19bc020702990081c06b4020708f30081c07840207028d0081c07540207027f0081c0a04020707890081c08fc12d500f782b3803de0caa00f782e0803de05de00f782f4803de075a00f784a5803de0ada00f7849e803de114e00f78435803de126200f78355803de132200f78366803de0daa00f7836d803de0dc200f78434803de0dce00f78376803de0de200f78054803de0e1600f784e4803de0e4200f78392803de110a00f781d7803de0e4e00f78338803de12ce00f7837c803de0dfe00f784b4803de12da00f78473803de0d0a00f78344803de12f200f7836b803de0d9e00f7845f803de10ca00f7834a803de0d22))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x125806f80496052e01258113804960d6e0125816480496119a012582b880496122a0125802b804960ce6012580ec80496035e01d08081c17040207086b0081c24c4020706ab0081c2644020706cd0081c1b54020706db0081c1b84020708690081c1b9c020706ed0081c25dc020706ef0081c16cc020706710081c259c020706f10081c1be40207) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1258366804960daa0125836d804960dc201258434804960dce01258376804960de20125837c8049612a6012582b78049612f20125836b804960d9e012584e6804960bd2) (ReplayFast.packedGroup 0 0x12582b3804960ce2012584b3804960b820125843580496126201258355804961322))))))
def a10 : List (Nat × Nat) := [(13,0xc9426012608283801b3078834016e0ae04e826012008f03c81b80bc03e01c00c005e01f), (41,0x15504b425605701b80bc04f01f00ec06002f00f806401c00b), (75,0x3c41dc0c005c82dc1600a904781fc08003f), (99,0xe003c41dc0be05d82e416e0b005502a413a09a), (105,0x19283801b305b82b80dc05e01f00c005e01f00e004401c00b), (107,0xc0054824411207903881b80bc04f020007c032007), (110,0x22c05480c405e011), (113,0x3801b207c03c41dc0d005c82d01600a9), (115,0x1e20ee06783001720b705802b815208f03f81b808001f), (117,0x19e0c004781fc08003f), (119,0x3001680a903f81bc08002f), (122,0x6803001680b005702a412208b03c81c40dc05e027810007c03000f806401c007), (123,0x3f81e20ee06803001720b705802b8152091037017809e04001f00c003e00e), (129,0x78834419c0c004881fc0f206e02f010007c00e), (146,0x3c41a00c005a02c013a09104381fc0f207102000f806202f00f806803200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf78432803de12b200f78349803de135a00f78350803de05de00f784c8803de0d9a00f7836c803de13b200f780cc803de0b9600f7843c803de01e600f78369803de0d8200f78025803de0d7200f78359803de0d5a00f78351803de07be00f78032803de052a00f780b0803de02fa00e6805ec025c017b05b3005ec1704017b02ef005ec17a4017b03ad005ec252c017b056d005ec24f4017b08a7005ec21ac017b0931005ec1aac017b0991005ec1b34017b06d5005ec1b6c017b06e1005ec21a4017b06e7005ec1bb4017b06f1005ec02a4017b070b005ec2724017b0721005ec1c94017b0885005ec0ebc017b0727005ec1594017b08e7005ec1a14017b0689005ec25e4017b06d7005ec1b3c017b08bf005ec2194017b0695005ec1a44017b0671005ec259c017b06f9005ec2564017b0977005ec25d4017b09cd005ec1954017b00ef005ec02f401ef060d007bc270401ef09e7007bc1bbc01ef0693007bc274401ef00dd007bc03dc025705930095c0494025709230095c1a340257013b0095c1f4c025707db0095c1f5c025701290095c170c025708730095c16e4025702350095c240c025703430095c192c025700190095c1ba4025704510095c11cc0257046f0095c143c025709e10095c16d40257055b0095c1284088d0019800c804ae134a012b80bd800b2025305c10094c21ac025309310094c1aac025306db0094c25e4025306d70094c1b3c025308bf0094c2194025309590094c1a4c025309910094c1b34025306d50094c1b84025308690094c1b9c025306ed0094c25dc025306ef0094c1834025302ef0094c17a4025309d90094c0a5c025305cb0094c16f4025300f30094c0e5c025303990094c1b04025300fd0094c1ae4025306730094c1acc0253006d0094c1ab4025300710094c1a8c07bd012582e08049610d601258498804960d560125836d8049612f20125836b804960d9e012584e6804960caa0125806e804960ce2012584b380496132201258366804960daa012583708049610d201258373804960dda01258378804960df2012584e88049605de01258077804960b660125836c80496015a012582e18049610e601258481804960c960125805380496019a012580c0804960512012584e7804960236027c8056c2764015b05cb0056c21e4015b06d30056c02b4024b00cd0092c0604024b02890073403de0b8200f78435803de126200f78355803de0db600f784bc803de0dae00f78367803de139a00f7832a803de117e00f78432803de12b200f782f4803de017a00f78306803de13ce00f78349803de01ba00f78338803de12ce00f784c8803de0d9a00f7836a803de0dc200f78434803de0dce00f78376803de0de200f7837c803de12ee00f784e0803de0dde00f784e8803de05de00f78077803de012e00f781d6803de129600f782b6803de127a00f78453803de015200f78385803de139200f78390803de0e4a00f78442803de075e00f78393803de0aca00f78473803de0d0a00f78344803de0d2a00f78348803de0db200f78071803de0b7600f782de803de10f200f78079803de072e00f781cc803de0da600f78360803de0d7200f78359803de0d5a00f78351803de07be00f7807b80496124601258346804960006012583eb8049601fa012583398049600e2012580cb80496053201258010800a2020302970036403f6132600fd849380c3201ef05c1007bc21ac01ef0931007bc1aac01ef06db007bc25e401ef06d7007bc1b3c01ef09cd007bc195401ef00dd007bc19c401ef0967007bc264401ef06cd007bc1b5401ef06e1007bc21a401ef06e7007bc1bb401ef06f1007bc1be401ef09d1007bc16cc01ef00ad007bc033401ef00d9007bc060401ef0289007bc039c01ef05c3007bc21cc01ef05b9007bc240c01ef0343007bc192c01ef050d007bc142401ef0013007bc169c01ef05b5007bc031401ef00fd01404039e13a200e782d98039e033200e7814b8039e139e027e805ec1704017b02ef005ec1954017b00ef005ec025c017b05b3005ec17a4017b03ad005ec252c017b056d005ec24f4017b08a7005ec21ac017b0931005ec1aac017b0991005ec1b34017b06d5005ec1b6c017b06e1005ec21a4017b06e7005ec1bb4017b06f1005ec02a4017b070b005ec2724017b0721005ec1c94017b0885005ec0ebc017b0727005ec1594017b08e7005ec1a14017b0689005ec25e4017b06d7005ec1b3c017b08bf005ec2194017b0695005ec1a44017b0671005ec259c017b06f9005ec25dc017b056f005ec254c017b00e7005ec1bbc017b08b9005ec159c017b0103005ec038c017b00f7005ec21e4017b00f3005ec1b04017b06b9005ec1acc017b06ad005ec1a8c017b03df005ec02f4020309230080c1a34020301010092c170c024b08730092c16e4024b03410092c0d0c024b08c90092c1434024b05090092c2454024b05b50092c13640ab501018019804060ace010183388040612ce010182e08040610d601018498804060d56010184c8804060d9a0101836a804060db6010183708040610d201018373804060dda01018378804060df2010184a9804060ade010182f480406052e010181138040601ae01018464804060ae20101848a8040600aa010183398040603b2010180d780742017b05c1005ec21ac017b0931005ec1aac017b0991005ec1b34017b06db005ec25e4017b06d9005ec1b4c017b0671005ec259c017b06d5005ec1b84017b0869005ec1b9c017b06ed005ec1bc4017b06f9005ec254c017b00ef005ec16cc017b093d005ec229c017b00a9005ec1c2c017b09c9005ec1c84017b0725005ec1ca4017b0887005ec17a4017b08e7005ec1a14017b06d7005ec1b3c017b08bf005ec2194017b0695005ec1a3c017b068b005ec1cc4017b00ad005ec012c017b0687005ec0494017b05c3005ec21cc017b05b7005ec16e4017b0903005ec0d0c017b064b005ec1434017b0509005ec02f4020305b50080c13640203072b0080c09ac020302810080c0a2c0201) (ReplayFast.packedGroup 3 0x57849e8015e114e005780548015e0e16005784e48015e0e42005783928015e110a005781d78015e0e4e0057834a8015e0db2005783988015e01ee005782e18015e10e60057849b8015e1206005783648015e0c96005783608015e00260057835c8015e0d66005783568015e0d46005781ef8015e00ca005780558015e0b26005780158015e00ba005780bd8015e00ae012b802a804ae13ae08f08055c170c015708730055c16e4015703430055c240c015705610055c15ec015703af0055c0cd4015702ef0055c21ac015700e30055c1434015705bd0055c21e4015703970055c1b4c0157037b0055c02ac0257085b01ad403de13a200f78435803de126200f78355803de0dae00f78367803de117e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5784b38015e0b82005784358015e1262005783558015e1322005783668015e0daa0057836d8015e0dc2005784348015e0dce005783768015e0de20057837c8015e12ee005783778015e13a2005784bc8015e0dae005783678015e117e005784328015e12b2005783498015e135a005783508015e05de005782f48015e075a005784a58015e0ada) (ReplayFast.packedGroup 0 0x15e0ce2))))
def a11 : List (Nat × Nat) := [(12,0x6c704801b80bc050027813406002d0088038010007), (43,0x1e20ee06703001720b705802bc15209e04801fc0dc04001f00c001c00b), (85,0x23a0e003c41dc0d005c82dc1600af05481c005a00b), (86,0x6c711d07001e20b705701fc0f2071037013c07c030017804401c00b), (94,0x3c41dc0c005c82dc1600ae054823c0fe040), (115,0x36385f829c07f03c81c40dc04f01f004401c00b), (126,0x7082f816809f04d025810801e), (128,0x6702400fe079038818409e03e01800bc040011), (146,0x1e20c005b82b815207f03c814009e04001f004401c00b), (148,0x7883381800b905b826812007f03c81c408003e01800bc03c01c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318393800c6066a003182c0800c60aca00318387800c611ce00318342800c60d2a00318347800c60d1600318338800c612ce0031837c800c60e6200318343800c60f86003183e6800c600620097804b802f60b8600bd8439802f6126e00bd811a802f6120600bd8364802f60c9600bd8360802f6002600bd835c802f60d6600bd8356802f60d4600bd81ef802f600ca00bd805e803de0b2600f78233803de08ca00f78231803de005600f78339803de0cda00f78337803de00ba00f780d7803de144200f7801a803de12d600f780df8275a017b05c3005ec21cc017b05b9005ec0d0c017b03af005ec0cd4017b02ef005ec21ac017b00e3005ec1434017b045f005ec16f4017b0859005ec0e6c017b08a1005ec1684095d009784ab8025e127a009784538025e1106009783918025e10d6009784ec8025e0406009780ff8025e0b96009780b58025e0b7a009781cd8025e072e009782a28025e0a860097827d8025e0a02009782578025e08be0097843182282006305c10018c24f4006308a70018c21ac006309310018c1aac006309910018c1b34006306d50018c1b6c006306e10018c21a4006306e70018c1bb4006306f10018c02a40063070b0018c2724006307210018c1c94006307290018c1cb4006308890018c1cbc006309770018c1bbc006309570018c25e4006306d70018c1b3c006309cd0018c1954006308bf0018c2194006309590018c1a4c006300dd0018c0bbc006305e90018c0eb40063094b0018c15b4006300970018c170c006308730018c16e4006309370018c08d4006309030018c0d0c006306c90018c192c006306c10018c029c006300130018c1ae4006300cd0018c1acc006300d50018c1ab4006306a30018c0f7c006300650018c00c4017b002b005ec002c017b0593005ec19b4017b050d005ec117c017b0429005ec110c1409009782e08025e127a009784538025e10d6009784988025e0d56009784c88025e0d9a0097836a8025e0db6009783708025e10d2009783738025e0dda009783788025e0152009783858025e1392009783908025e0e4a009783948025e0e5a009784448025e0e5e009784bb8025e0dde009784ab8025e0caa009783388025e12ce0097837c8025e0dfe009784b48025e12f2009784ec8025e0b96009782de8025e01a6009781cd8025e072e009782a28025e0a86009782808025e0a9e0097822f8025e0ce60097841e8025e037e0702802bc170400af02ef002bc17a400af03ad002bc252c00af056d002bc0ebc00af0335002bc159400af0671002bc259c00af086b002bc24c400af06ab002bc264400af06cd002bc1b5400af06db002bc1b8400af0869002bc1b9c00af06ed002bc1bc400af06f9002bc25e400af06d7002bc1b3c00af08bf002bc219400af0959002bc1a5400af0977002bc26b400af06d9002bc025c00af00bd002bc15ec00af09f5002bc26f400af086f002bc1bbc00af06a1002bc1a4c00af09d1002bc015c01ef00f70096c248c025b055d0096c224c025b03ed0096c0e5c025b06d30096c16f4025b09ef0096c172c025b09c50096c038c025b06c90096c16dc025b064b0096c164c025b06c10096c02fc025b06b90096c1acc025b06ad0096c1a8c025b03df0096c0194025b00030096c00cc025b002f0096c017400a900f782e0803de05de00f78435803de126200f78355803de132200f78366803de0daa00f7836d803de0dc200f78434803de0dce00f78376803de12ee00f78377803de025600f784bc803de0dae00f78367803de117e00f78432803de12b200f78349803de135a00f78350803de0bd200f781d6803de129600f782b6803de127a00f78453803de0de200f78054803de0e1600f784e4803de0e4200f78392803de110a00f781d7803de0e4e00f78338803de12ce00f7837c803de0db200f78073803de0b8600f78439803de126e00f78481803de0d9200f78325803de0d8200f78009803de015600f7835c803de0b2600f78359803de0d5a00f78351803de07be00f78032803de01ee012d8339804b60532012d8068804b6029e096a807bc170401ef086b007bc24c401ef06ab007bc1b6c01ef0979007bc1b5c01ef06cf007bc22fc01ef0865007bc256401ef0693007bc019401ef0593007bc19c401ef0967007bc264401ef06cd007bc1b5401ef06e1007bc21a401ef06e7007bc1bb401ef06f1007bc1be401ef0695007bc11cc01ef0477007bc19bc01ef066d007bc04dc01ef000b007bc05ec005d00e784e88039e10d600e784988039e0d5600e7836b8039e0d9e00e784d68039e0d4200e781778039e132200e783668039e0db200e784ec8039e0b9600e7843c8039e01e600e783698039e0d8200e780258039e0d7200e783598039e0d5a00e783518039e07be00e780328039e02c200e780be8039e050e00e6802bc170400af02ef002bc21ac00af0931002bc1aac00af0991002bc1b3400af06d5002bc1b6c00af06e1002bc21a400af06e7002bc1bb400af0977002bc1bbc00af012b002bc19c400af0967002bc1bc400af06f9002bc274400af0979002bc1b5c00af06cf002bc22fc00af0865002bc1a5400af06d9002bc17a400af00f7002bc015c1245012b82e0804ae10d6012b8498804ae0d56012b84c8804ae0d9a012b836a804ae0db6012b8370804ae10d2012b8373804ae0dda012b8378804ae0152012b8385804ae0e1e012b82f4804ae127a012b8453804ae1106012b8391804ae040a012b8105804ae0422012b82e1804ae02d6012b848c804ae10e6012b8388804ae0b72012b8481804ae1236064a807bc21ac01ef0931007bc1aac01ef08bf007bc219401ef0959007bc1a4c01ef09ad007bc1a8401ef057b007bc0bbc01ef03ad007bc252c01ef056d007bc0ebc01ef0335007bc157401ef0893007bc0fb401ef0397007bc1b4c01ef05bd007bc27bc01ef00e3007bc1b2401ef0593007bc1b0401ef06b9007bc1acc01ef06ad007bc1a8c01ef03df007bc019401ef0003007bc00cc01ef0029007bc017400a9) (ReplayFast.packedGroup 3 0x671004bc259c012f06f9004bc25d4012f09d9004bc172c012f05bd004bc0e6c012f0397004bc1514012f0501004bc153c012f001b004bc19cc012f01c1004bc06fc12d5003182e0800c610d600318498800c60d560031836d800c612f20031836b800c60d9e003184d6800c60bd2003184c8800c60d9a0031836a800c60dc200318434800c60dce00318376800c612ee00318377800c6138200318350800c6127a00318453800c60de200318054800c60e16003184e4800c60e4200318392800c60e5200318396800c611120031802b800c60e5e003184ab800c6139a0031832a800c6117e00318432800c612b200318349800c601ba00318177800c6075a003184a5800c60ada00318442800c6075e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93d004bc229c012f0991004bc1b34012f06d5004bc1b84012f0869004bc1b9c012f06ed004bc1bc4012f00a9004bc1c2c012f09c9004bc1c84012f0725004bc1ca4012f072d004bc2224012f072f004bc255c012f0655004bc0bbc012f094b004bc1604012f0989004bc239c012f0685004bc1a24012f08bf004bc2194012f0695004bc1a44012f) (ReplayFast.packedGroup 1 0x12f05c1004bc21ac012f0931004bc1aac012f06db004bc25e4012f06d7004bc1b3c012f09ad004bc17a4012f09c1004bc1a84012f))))
def a12 : List (Nat × Nat) := [(24,0x1e20ee06002e416e0b005702a412008f027010007c00b), (43,0x1e20ee06002e416e0b0054823c0fe040), (75,0xf1077033c1800b905b82b813009004781f80f2071037010007c030), (115,0x36399283800f105b82780fe07903881b809e03e00e004401c00b), (149,0x3001680a903f81bc09e040)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8442800b6075e002d8393800b61312002d8473800b60d0a002d8344800b60d2a002d8348800b60db2002d804b800b60b86002d8439800b6126e002d8481800b60d92002d8325800b60d82002d835c800b60d66002d8356800b60d46002d81ef800b6005a00d98491803660d1a00d98001803660fb200d983eb80366018e00d9836980366014a00d980668036601aa00d98062803660e1200d9807e803660a9e00d981cf81512018b01970062c01c40051002d8435800b61262002d8355800b612f2002d836b800b60d9e002d84e6800b6117e002d8432800b612b2002d8349800b601ba002d8009800b6014e002d8066800b601aa002d806c800b6017a002d82c9800b60056002d83ac800b2017b05c3005ec21cc017b05b9005ec0d0c017b0903005ec0ebc017b02ef005ec24f4017b08a7005ec21ac017b0931005ec1aac017b0991005ec1b34017b06d5005ec1b84017b0869005ec1b9c017b06ed005ec1bc4017b00a9005ec1c2c017b09c9005ec1c84017b0725005ec1ca4017b0887005ec25e4017b06d9005ec038c017b050d005ec1424017b0879005ec169c017b04d9005ec1b4c017b00c5005ec04240e55009782e08025e10d6009784988025e0d560097836d8025e12f20097836b8025e0d9e0097845f8025e10ca009784ac8025e0d260097832a8025e127a009784538025e1322009783668025e0daa009783708025e10d2009783738025e0dda009783788025e0152009783858025e1392009783908025e0e4a009783948025e0e5a009784448025e0e5e009781778025e0ce2009784b38025e0df20097834a8025e13b2009780cc8025e0b96009782de8025e01e6009781cd8025e0d82009782a28025e0d72009782da8025e0a9e009783598025e0ce6009783568025e135e009783518025e07be009780388025e035e009780108025e03a2009780158025e0052009780ee824a2006305c10018c21ac006309310018c1aac006306db0018c25e4006306d70018c1b3c006309cd0018c1954006308bf0018c2194006309590018c1a4c006300dd0018c24f4006308a70018c2644006306cd0018c1b54006306e10018c21a4006306e70018c1bb4006306f10018c02a40063070b0018c2724006307210018c1c94006307290018c1cb4006308890018c015c0063072f0018c0bbc006305e90018c0eb40063094b0018c15b4006308850018c0ebc006307270018c1604006305650018c239c006306850018c1a24006306950018c1a44006309770018c26b4006306ef0018c2704006309570018c1a8400630031004bc248c012f068d004bc1f4c012f07d7004bc025c017b00bd007bc170c01ef0873007bc24dc01ef0903007bc1b2401ef064b007bc1b0401ef06b9007bc1acc01ef06ad007bc1a8c01ef03df007bc00cc01ef00f70096c164c025b04670096c1194025b04630096c19cc025b066d0096c19bc025b01af0510403de0b8200f78435803de126200f78355803de12f200f7836b803de0d9e00f7845f803de10ca00f784ac803de0d2600f784d6803de0d4200f782b6803de0b8600f78439803de126e00f78364803de0d8200f7835c803de0d6600f78356803de0d4600f781ef803de00ca00f782dc803de068600f78481803de127a00f78453803de132200f78366803de0daa00f78370803de10d200f78373803de0dda00f78378803de015200f78385803de139200f78390803de0e4a00f78394803de0e5a00f78444803de0e5e00f781d7803de05de00f78443803de0db200f78071803de0a1a00f78284803de0b7a00f7843c803de09b200f782a7803de073600f781cb803de0da600f78395803de115600f782a1803de021200f7842b803de07ca00f7817180c12017b05c1005ec21ac017b0931005ec1aac017b06db005ec25e4017b06d7005ec1b3c017b08bf005ec2194017b0959005ec1a4c017b093d005ec229c017b0991005ec1b34017b06d5005ec1b84017b0869005ec1b9c017b06ed005ec1bc4017b00a9005ec1c2c017b09c9005ec1c84017b0725005ec1ca4017b072d005ec2224017b072f005ec0bbc017b05e9005ec252c017b056d005ec1604017b09d9005ec0874017b05cb005ec16f4017b00f3005ec0e6c017b0397005ec1b04017b0545005ec1ae4017b054f005ec1acc017b0673005ec1ab4017b006b005ec1a8c017b03df005ec000c017b0033005ec06bc017b0029005ec01140085009782e08025e10d6009784988025e0d560097836d8025e12f20097836b8025e0d9e0097845f8025e10ca0097834a8025e0062009784918025e135a009782f48025e1322009783668025e0daa009783708025e10d2009783738025e0dda009784bb8025e0dde009784e08025e0d42009784e68025e0caa009784ac8025e0d260097806e8025e00ae009781778025e075a009784a58025e0ada0097849e8025e114e009783788025e0152009783858025e1392009783908025e0e4a009784428025e075e009783938025e0b020097804b802f60b8600bd8439802f6126e00bd8481802f60d9200bd8325802f60d8200bd835c802f60d6600bd8356802f60d4600bd81ef802f6006600bd805e803de0b2600f78233803de08ca00f78231803de0ce600f78336803de0cde00f780d782882017b05c3005ec21cc017b05b9005ec0d0c017b05c1005ec21ac017b0931005ec1aac017b06db005ec25e4017b06d7005ec1b3c017b09cd005ec1954017b08bf005ec2194017b0959005ec1a4c017b00dd005ec24f4017b08a7005ec2644017b06cd005ec1b54017b06e1005ec21a4017b06e7005ec1bb4017b06f1005ec02a4017b070b005ec2724017b0721005ec1c94017b0729005ec1cb4017b0889005ec015c017b072f005ec2214017b03af005ec1c9c017b02ef005ec17a4017b03ad005ec252c017b0581005ec2624017b08e7005ec1a14017b0689005ec1a54017b0691005ec19c4017b0967005ec1be4017b0975005ec038c017b001b005ec1424017b054f005ec19cc017b01c1005ec06fc12d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3184bc800c613b2003182e5800c601e600318360800c60d7200318359800c60d5a00318351800c60ce2003184b3800c6132200318366800c60daa00318370800c610d200318373800c60dda00318378800c60df20031837f800c612d2003184b6800c602720031832a800c60bd200318473800c60d0a00318344800c60dae00318367800c6117e00318432800c60d2a00318348800c600a600318491800c60d1a0031807a800c60b260031823e800c60ce600318031800c6009a08c68016c1954005b05c10016c21ac005b09310016c1aac005b09910016c1b34005b06d50016c1b6c005b06e10016c21a4005b06e70016c1bb4005b06f10016c02a4005b070b0016c1c3c005b093d0016c229c005b08830016c1c8c005b00310016c00b401b30209006cc043c01b30215006cc083c01b305c3006cc1c4401b3016b006cc21cc01b3070d006cc16dc01b305b9006cc240c01b3007b0325400b60b82002d849e800b6114e002d8435800b61262002d8355800b61322002d8366800b60daa002d836d800b60dc2002d8434800b60dce002d8376800b60de2002d8054800b60e16002d84e4800b60e42002d8392800b60e52002d8396800b61112002d802b800b60e5e002d82b2800b60062002d82c8800b61172002d81f8800b6137e002d82b7800b612f2002d836b800b60d9e002d84e6800b60caa002d845f800b610ca002d84ac800b60d26002d806e800b605de002d82f4800b6075a002d84a5800b60ada) (ReplayFast.packedGroup 0 0xc60b8200318435800c6126200318355800c60db6))))
def a13 : List (Nat × Nat) := [(22,0x7883b81800b905b82c015c0a9048023c08003e), (24,0x1e20c005a02c015c0a904881e40e206e027810007c03b018007c03200e), (75,0x3c41dc0de06002f81720b705702400fc07903881b809e04001f00c003800e), (94,0x90438012c07883b81a00b905b82c015207001800b405400c), (98,0x110048018409e03000c804401c008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1184ff800460dde001184bc800460dae0011836780046135a001184f3800460d420011809c800460caa0011849e80046114e00118054800460e16001184e4800460e4200118392800460e52001183968004611120011802b800460e5e0011817780046075a001184a5800460ada0011844280046075e00118393800460b02001182b280046117e00118432800460d2a00118004800460b8600118439800460b6e001182dc80046126e0011848180046068600118364800460c9600118360800460d7200118359800460d5a001183518004607be0011801880046016e0011805f80046006a00118284800460022003382a7800ce124600338339800ce00660055803180156035e0055802a8016e009a005b802f8016e0192005b839b8010a006b0671001ac259c006b05c1001ac21ac006b0931001ac1aac006b0991001ac1b34006b06d5001ac1b6c006b06e1001ac21a4006b06e7001ac1bb4006b06f1001ac1be4006b06ff001ac25a4006b096d001ac25e4006b06d7001ac1b3c006b09ad001ac1a84006b0139001ac22fc006b0865001ac1a54006b0593001ac11f4006b0475001ac19cc006b066f001ac018c006b0137001ac05f4006b0055001ac275c006b003504b5400460ac2001182e08004605de001182f480046075a001184a5800460ada0011843580046126200118355800460db6001184bc800460dae00118367800460b860011843980046126e00118364800460d820011835c800460d6600118356800460d46001181ef80046127a001184538004611060011839180046132200118366800460daa001183708004610d200118373800460dda0011837880046015200118385800460b720011811a8004612060011832580046123600118388800460e2a0011838f800460686001183388004612ce0011837c800460dfe001184b48004612da001184bb800460dde001184d6800460d420011809c80046139200118390800460e4a0011844280046075e001183938004612ea0011836c800460dba00118433800460dca001183758004601c600118286800460a120011843c800460b6a001182a7800460da6001183398004600960011803180046035e001184d58004603b20011802d8004603a20011800880296031600a580b1802960dd200a5826381c6a006305c10018c21ac006309310018c1aac006306db0018c25e4006306d70018c1b3c0063002d0018c0024006305c30018c21cc006309370018c1b24006306c10018c1ae4006306b30018c1ab4006306a30018c240c0063064b0018c16e4006303410018c19c4006309670018c2644006306cd0018c1b54006306e10018c21a4006306e70018c1bb4006306f10018c1be4006306ff0018c25a40063096d0018c25dc006305e90018c27fc006306ef0018c26b4006309e70018c1a84006301390018c1954006305650018c239c006306850018c1a24006308bf0018c2194006306950018c1a44006306d90018c00c4014b068d0052c1f4c014b00a5006bc164c01af047d006bc19cc01af0063006bc0134118d00a582b380296075e00a581778029601c600a5816f8029610f200a582b8802960da600a5802680296014a00cc8018c1704006302ef0018c17a4006303ad0018c252c0063056d0018c0f7c006306710018c259c0063086b0018c24c4006306ab0018c2644006306cd0018c1b54006306db0018c1b84006308690018c1b9c006306ed0018c1bc4006306f90018c1bfc006309690018c25b4006301390018c1954006303af0018c02a4006309890018c25e4006306d70018c1b3c006308bf0018c2194006306950018c029c006300530018c0334006306650018c0134006308790018c018c006300e30018c11f40e11000983388002612ce000982e08002610d600098498800260d56000984c8800260d9a0009836a800260db6000983708002610d200098373800260dda00098378800260df20009837f8002612d2000984b68002612ee000982f48002613fe000983778002612f20009836b800260d9e000984d68002613ce00098350800260272000982b3800260caa0009817780026075a000984a5800260ada0009849e80026114e00098054800260e16000984e4800260e420009839280026110a000981d7800260e4e000982b280026117e00098432800260d2a000984e6800260db2000984ec800260b96000982dd8002610f200098079800260da600098360800260d7200098359800260d5a000983518002607be000980188002601be0009811380026044a0009835b8002605920009807b800261246000982ae8002600660009806b8002601b20009816f8002608fa0009823d8002608ea00098339800260cda000983378002600c600098004803fe117a0000806cc19c401b30967006cc170401b3086b006cc24c401b306ab006cc264401b306cd006cc1b5401b306db006cc1b8401b30869006cc1b9c01b306ed006cc1bc401b306f9006cc1bfc01b30969006cc25b401b30979006cc1b5c01b306cf006cc26b401b306a1006cc04e401b30655006cc22fc01b30865006cc1a5401b30571006cc036401ff004d007fc22f401ff00ff0064403de0ce200f784b3803de0b8200f78435803de126200f78355803de132200f78366803de0daa00f7836d803de0dc200f78434803de0dce00f78376803de0de200f7837c803de0dfe00f784b4803de12da00f784bb803de0bd200f784ff803de0dde00f784bc803de0dae00f78367803de135a00f784f3803de0d4200f7809c803de0ace00f782b2803de11ce00f78342803de117e00f78432803de0d2a00f78347803de0d1600f7836e803de10ce00f78372803de0dd600f78398803de009600f78343803de0f8600f7806c803de05be00f7823e803de08ea00f78339803de0cde00f78031803de135600f780be804da01b305c1006cc21ac01b30931006cc1aac01b306db006cc25e401b306d7006cc1b3c01b309ad006cc17a401b30571006cc245401b30161006cc19cc01b301d9006cc06bc03a1) (ReplayFast.packedGroup 3 0x2d82948151a002306550008c17040023086b0008c24c4002306ab0008c2644002306cd0008c1b54002306db0008c1b84002308690008c1b9c002306ed0008c1bc4002300a90008c1c2c0023070f0008c25dc002305e90008c24f4002308a70008c220c002307230008c00b4002309ff0008c1bbc002300110018c08240063010f0018c08540063020f0018c170c006307110018c05ac006308730018c1c34006305b70018c16e4006309030018c01ec0c95001183388004612ce001182e08004610d600118498800460d56001184c8800460d9a0011836a800460db6001183708004610d200118373800460dda00118378800460df20011837f8004612d2001184b68004612ee001182f480046005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8370800b610d2002d8373800b60dda002d8378800b60152002d8385800b61392002d8390800b60e4a002d8394800b60e5a002d8444800b60e5e002d84bc800b60dae002d8367800b6135a002d8368800b60db2002d82f4800b61382002d84ab800b60d42002d8090800b600d2002d8332800b611ea002d8436800b60b92002d84a1800b60a9a) (ReplayFast.packedGroup 1 0xb60b0e002d82e0800b6127a002d8453800b610d6002d8498800b60d56002d84c8800b60d9a002d836a800b60db6))))
def a14 : List (Nat × Nat) := [(4,0xf106002e416e0b005702a412208f03881b808003e), (8,0x3c41dc0c005c82dc1600ae054823c08003e), (22,0x3e01e20ee067830016808f03f010007e02f), (26,0x2d303c41a20c004f02440dc04f02000f803200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4582bd80116066a004581f78011606f600458177801160bd2004581d6801161296004582b680116127a0045845380116132200458366801160daa004583708011610d200458373801160dda004583788011601520045838580116139200458390801160e4a0045844280116075e00458393801160db2004582e18011610e6004582dc80116126e0045811a801161206004581a1801160d92004583258011613ee0045836080116015600458450801160d72004582c98011610b6004581aa801160d6600458287801160da600458356801160b6a004582a780116009600458351801160ce6004581ef8011600d6004580d78011602c2004580ec80742006706ff0019c25a40067096d0019c21ac006709310019c1aac006706d70019c1b3c006709ad0019c1a84006701390019c22fc006708650019c2564006706930019c0bbc006709910019c1b34006706d90019c2764006701990019c172c006708790019c03cc006706d30019c1b040067004b0019c1ae4006706b30019c1ab4006706a30019c0f7c006700650019c0584006702630019c01740067017d0019c273c0067016f0019c1d0c0067002b0019c00bc006702250019c088c0067075d012f400460b820011849e80046114e001184358004612620011835580046132200118366800460daa0011836d800460dc200118434800460dce00118376800460de200118054800460e16001184e4800460e4200118392800460e52001183968004611120011802b800460e5e001181d78004605de001184bb8004612f20011836b800460d9e001184d6800460da20011836c800460bd20011832a800460022003382c3800ce005a00338377800ce0086003380198011613ce0045835080116024200458034801160cca004582e58011611ea00458436801160b72004584ec801160b92004581a1801161286004582a6801160a5200458287801160a9200458262801160a2e08a08021c17040087086b0021c24c4008706ab0021c2644008706cd0021c1b54008706db0021c1b84008708690021c1b9c008706ed0021c1bc4008700a90021c1c2c0087070f0021c24f4008708a70021c220c008707230021c08240087010f0021c08540087020f0021c170c008707110021c05ac008708730021c1c34008705b70021c16e4008709030021c01ec0c95003382b2800ce0b8200338177800ce075e0033802b800ce0caa00338008800ce005a0033845c800ce10d600338498800ce0d560033836d800ce12f20033836b800ce0d9e003384e6800ce117e00338432800ce12b200338349800ce01ba003384c8800ce0d9a0033836a800ce0dc200338434800ce0dce00338376800ce12ee00338377800ce0b0e0033849e800ce114e00338378800ce015200338385800ce139200338390800ce0e4a00338394800ce0e5a00338444800ce0e5e003382f4800ce075a003384a5800ce0ada00338442800ce0e4e003382c0800ce11ce00338342800ce0d120033834a800ce0d2200338338800ce12ce0033837c800ce0db2003380198010e1246004383468010e0fb2004383eb8010e018e004383698010e13de004383648010e0d820043835c8010e0d66004383568010e0d46004381ef8010e00060043802d8010e0ce6004380cb8010e135e004380d78010e00e2004380628010e1122004380228010a00b709bf002dc15bc00b700fd002dc153c00b7039f02a2400ce0b820033849e800ce114e00338435800ce126200338355800ce132200338366800ce0daa0033836d800ce0dc200338434800ce0dce00338376800ce0de200338054800ce0e16003384e4800ce0e4200338392800ce0e5200338396800ce11120033802b800ce0e5e003382b2800ce05de003381d7800ce0caa00338008800ce005a0033845c800ce137e003384bc800ce0dae00338367800ce139a0033845f800ce10ca003384ac800ce0d260033806e800ce12ee00338377800ce0b0e003382f4800ce075a003384a5800ce0ada00338442800ce0e4e00338473800ce0d0a0033834a800ce0d1e00338345800ce0ce2003384b3800ce0df200338441800ce0e4600338398800ce0d0e003383e4800ce0062003382e1800ce10e6003382dc800ce126e0033811a800ce120600338364800ce0c9600338360800ce123600338009800ce014e0033835c800ce0e2200338359800ce0d5a00338351800ce07be003380198016e0b26005b802a8016e0ce6005b84d78016e00e2005b80158016e01aa005b80bd8016e019e005b80ba8016e07ee005b83d58246200ab09bf002ac15bc00ab00fd002ac153c1319003382e0800ce05de003382f4800ce075a003384a5800ce0ada00338435800ce126200338355800ce0db6003384bc800ce0dae00338367800ce0b8600338439800ce126e00338364800ce0d820033835c800ce0d6600338356800ce0d46003381ef800ce120600338325800ce0b72003381a1800ce127a00338453800ce132200338366800ce0daa00338370800ce10d200338373800ce0dda00338378800ce015200338385800ce139200338390800ce0e4a00338442800ce075e00338393800ce0ce2003384b3800ce0df200338284800ce017a003382da800ce0a9e003380ed800ce0ce6003380cb800ce135e003380d7800ce00e201d08018c17040063086b0018c24c4006306ab0018c1b6c006309790018c1b5c006306cf0018c22fc006308650018c2564006306930018c2644006306cd0018c1b54006306e10018c21a4006306e70018c1bb4006309770018c1bbc0063093d0018c229c006306f10018c02a40063070b0018c2724006307210018c1c94006307290018c1cb4006308890018c1cbc006302ef0018c19c4006309670018c1be4006309d90018c0664006305cb0018c16f4006300f30018c0e6c006306c10018c1514006306b90018c16d40063054f0018c1acc006306730018c1ab4006309af0018c1a8c006303df0018c06bc006300710018c0744006300210018c07840063002b0018c1d0c02dd) (ReplayFast.packedGroup 3 0x72f0019c0fbc006708930019c1574006708bf0019c2194006709590019c1a4c006702ef0019c0eb40067094b0019c15b4006708850019c0ebc006707270019c16040067057f0019c1b64006700450019c2764006701990019c00cc009705cb0025c087c0097021b0025c0864009702010025c16f4009708790025c03cc0097039b0025c1b4c009706c10025c012c00b706b9002dc1acc00b706ad002dc1a8c00b703df002dc019400b70161002dc098c00b7005d002dc05f400b7002b002dc00a400b70743002dc1d7400b7000b002dc05cc00b7025f002dc237400b70783002dc095c048d004582e08011610d600458498801160d560045836d8011612f20045836b801160d9e004584d6801160d42))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d50019c1b6c006706e10019c21a4006706e70019c1bb4006706f10019c1be4006706ff0019c25a40067096d0019c25dc006706ef0019c25e4006706d70019c1b3c006709ad0019c1a84006701390019c0cd40067057b0019c17a40067093d0019c229c006700a90019c1c2c006709c90019c1c84006707250019c1ca40067072d0019c22240067) (ReplayFast.packedGroup 1 0x6706710019c259c006705c10019c21ac006709310019c1aac006709910019c1b340067))))
def a15 : List (Nat × Nat) := [(8,0x1e20ee06002e416e0b005702a411e040), (24,0x1e20ee06f03381800be05c82dc12007e03c81c40dc040018007001c00b), (25,0x7883b819c0c005c82dc1600af054827812007e02000f801c00b), (33,0x1800a9037813c08002f), (42,0x3fc1e20ee07082f816e0b404f825810807e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318432800c612b200318349800c60caa003182f4800c611ce00318342800c60d120031834a800c60d2200318338800c612ce00318378800c60df20031836c800c6015a00318094800c60fae068c8017c21ac005f09310017c1aac005f06d70017c1b3c005f08bf0017c2194005f09590017c1a4c005f05a90017c15b4005f02ef0017c1a54005f08ff0017c138c005f09bf0017c0fc4005f086d0017c08d4005f05bd0017c03cc005f08730017c0e64005f06c10017c170c005f06b90017c13bc005f01990017c1acc005f06ad0017c1a8c005f03df0017c00a4005f059f0017c26bc005f02a50017c01c4005f01af0017c0084005f01d10017c0314005f002b0017c07741251002982b7800a60e1200298493800a601fa002984038129a002306550008c16a4002305c10008c0bbc002305e90008c252c0023086b0008c24c4002306ab0008c2644002306cd0008c1b54002306db0008c1b84002308690008c1b9c002306ed0008c1bc4002300a90008c2624002308e70008c1a14002306890008c25e4002306d70008c1b3c002308bf0008c2194002306950008c1a44002306710008c259c002306f90008c25d4002309ad0008c2704002308fd0008c1374002304610008c1a840023086d0008c19e400230953000d4002e0b82000b81778002e0bd2000b81d68002e1296000b82b68002e127a000b84538002e10d6000b84988002e0d56000b84c88002e0d9a000b836a8002e0db6000b83708002e10d2000b83738002e0dda000b83788002e0152000b83858002e1392000b83908002e0e4a000b84428002e075e000b83938002e066a000b82c08002e0aca000b83948002e0e5a000b84448002e0ce2000b84b38002e0df2000b837f8002e12d2000b84b68002e11ce000b83428002e0d12000b84bc8002e0dae000b83678002e117e000b84328002e0d2a000b83488002e12b2000b84bb8002e135a000b836c8002e1106000b83918002e00ae000b83978002e0022000b82bd8002e07de000b84fa8002e137a000b84378002e06f6000b83778002e0d42000b83498002e0fb2000b809c8002e0d1a000b80198002e001600298014800be0b86002f8439800be0b72002f849b800be046a002f8481800be0686002f8364800be0c96002f84fb800be0d82002f848d800be0156002f8450800be0d72002f8388800be0b26002f82d2800be10b6002f8359800be1232002f8287800be0d5a002f83d2800be0f42002f82da800be0a9e002f8351800be0ce6002f81ef800be00d6002f80d7800be03a2002f81328097a005306710014c259c005305c10014c21ac005309310014c1aac005309910014c1b34005306d50014c1b6c005306e10014c21a4005306e70014c1bb4005306f10014c1be4005306ff0014c25a40053096d0014c04e4005309790014c1b5c005306cf0014c22fc005308650014c2564005306930014c24f4005308a70014c02a40053070b0014c2724005307210014c1c94005307290014c1cb4005308890014c1cbc005302ef0014c1b64005309d90014c06640053021f0014c086c005305cb0014c16f4005308790014c03cc0053039b0014c1b4c005306c10014c0114005300510014c1ae4005306730014c1acc0053006b0014c1ab4005306a30014c0f7c005301af0014c0744005301d70014c0764005300290017c1d54111d000b83388002e12ce000b82e08002e10d6000b84988002e0d56000b84c88002e0d9a000b836a8002e0db6000b83708002e10d2000b83738002e0dda000b83788002e0df2000b837f8002e12d2000b84b68002e12ee000b83778002e0272000b82bd8002e066a000b849e8002e114e000b80548002e0e16000b84e48002e0e42000b83928002e0e52000b83968002e1112000b83978002e07de000b81bd8002e0aee000b84bc8002e0dae000b83678002e117e000b84328002e12b2000b83498002e05de000b82f48002e075a000b84a58002e0ada000b81d78002e12ea000b836c8002e0062000b82e18002e10e6000b82dc8002e126e000b811a8002e1206000b81a18002e0d92000b83258002e13ee000b83608002e0156000b80098002e1142000b835c8002e0b26000b842d8002e06aa000b83598002e0a1e000b83698002e0d5a000b82da8002e0a9e000b80288002e0d46000b83398002e13d6000b81ef8002e00d6000b80108002e0dd2000b80178002e08de000b8005819b2006306710018c259c006305c10018c21ac006309310018c1aac006309910018c1b34006306d50018c1b6c006306e10018c21a4006306e70018c1bb4006306f10018c1be4006306ff0018c25a40063096d0018c25dc006306ef0018c04e4006309790018c1b5c006306cf0018c22fc006308650018c2564006306930018c24f4006308a70018c02a40063070b0018c2724006307210018c1c94006307290018c1cb4006308890018c1cbc006308850018c1c9c006305810018c0bbc006306d90018c2764006301990018c172c006305bd0018c21e4006300f30018c0e6c006306d30018c1b04006300510018c1ae4006306b30018c1ab4006306a30018c0f7c006300650018c00c4009702250025c088c009700450025c19cc009701af0025c0744009702650025c0784009709cf012f40116129a004582a781512006305c10018c21ac006309310018c1aac006306db0018c25e4006306d70018c1b3c006308bf0018c2194006309590018c1a4c006302ef0018c2764006305cb0018c03cc006306c10018c1ae4006306b30018c1ab4006306a30018c0f7c006300650018c2644006306cd0018c1b54006306e10018c21a4006306e70018c1bb4006309770018c1bbc006301990018c19c4006309670018c1bc4006306f90018c1bfc006309690018c25b4006301390018c24f4006308a70018c02a40063070b0018c2724006307210018c1c94006307290018c1cb4006308890018c1cbc006300310022c2534008b06730022c0a94008b01af0022c0084008b00c50022c0744008b07550022c0764111d) (ReplayFast.packedGroup 3 0x9d10019c25e4006706d70019c1b3c006709cd0019c1954006700dd0019c1594006702ef0019c17a4006708e70019c1a14006708bf0019c2194006706950019c1a3c0067068b0019c25b4006700a90019c2624006709750019c1cc4006701250019c029c006706870019c164c006701970019c064c0067018f0019c0334006707cd0019c1c240067066d0019c1ba4006702890019c264c006709270019c10940067097d0019c120c006705b50019c1bec0067023f013f400c60aca0031845c800c60ade003182e0800c610d600318498800c60d56003184c8800c60d9a0031836a800c60db600318370800c610d200318373800c60dda003184bb800c60dde003184bc800c60dae00318367800c6117e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b836a8012e0db6004b83708012e10d2004b83738012e12ea004b82c98012e0326004b80c78012e0cda004b83748012e093a004b84be8012e09ca04488019c19c4006709670019c17040067086b0019c24c4006706ab0019c2644006706cd0019c1b54006706db0019c1b84006708690019c1b9c006706ed0019c1bc4006706f90019c19e40067) (ReplayFast.packedGroup 0 0x4b82e08012e10d6004b84988012e0d56004b84c88012e0d9a))))
def a16 : List (Nat × Nat) := [(5,0xf107703001720b705802a411e040), (8,0x1e20ef067830016e0ae04c024011e07902000f8070030), (20,0x9802000de06802f816809f04e8258108060), (23,0x36399284c01c007f83c41de0b905b82b813e09d04802100f204f01f00c005e00e), (24,0x7883381800b905b82b812008f03f81e40e206e02000f806001c), (25,0x1fc0f1074030016e0ae054827c11e08803c81b809e04001f00b402200b), (34,0x3fc1ec0f1077038417c07e), (37,0xf107783841bc0ca060028013a08c028813c080011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3837c8000e12b2000384bb8000e139a000383498000e01ba000380088000e0b0e000380178000e0dde0003845c8000e00520003833c8000e13a2000380918000e0cca0003843c8000e05f6000382e58000e138a0003849b8000e0c96000383648000e0d820003835c8000e0d66000383568000e0d46000381ef8000e0026000384918000e0d1a00038001800ae0fa6002b83ed800ae0096002b8339800ae032e002b814c800ae00e2002b801080312002706710009c259c002705c10009c21ac002709310009c1aac002709910009c1b34002706d50009c1b6c002706e10009c21a4002706e70009c1bb4002706f10009c1be4002709d10009c15bc002709790009c1b5c002706cf0009c22fc002708650009c2564002706930009c1594002705e90009c239c002706850009c1a540027068f0009c1a2c002707310009c004c005706870015c1f24005700fd0015c19cc005701970015c0a64005700710015c0084005500298435800a6126200298355800a60dae00298367800a6117e00298432800a612b200298349800a60b52002982b6800a605de0029834a800a6127a00298453800a6110600298391800a611fe00298271800a6137e00298436800a6046a002982de800a601e600298439800a6073200298360800a60b860029835c800a609de002980cc800a60d6600298014800ce0d5a003382cf800ce135e00338152800ce0d46003381ef800ce00e2003380d7800ce0042003380e8800ce018a003380f0800ce0006003381618248a005f04dd0017c03ac0cf1001182e08004610d600118498800460d560011836d8004612f20011836b800460d9e001184e6800460caa0011845f8004610ca001184ac800460d260011806e800460b5200118177800460bd2001181d6800461296001182b680046127a0011845380046132200118366800460daa001183708004610d200118373800460dda001183788004601520011838580046139200118390800460e4a0011844280046075e00118393800460b02001182b280046131200118473800460d0a00118344800460d2a00118348800460ce2001184b3800460df2001184bb800460022002f8377800be1172002f8017800ce0cf2003384e8800ce0062003382e1800ce10e6003382dc800ce126e00338481800ce0682003381a1800ce0d9200338325800ce0d820033835c800ce0d6600338356800ce0d46003381ef800ce006600518491801460d1a00518001801460fa6005183ed8014600960051833980146032e0051814c8014600e20051801080312009705c10025c21ac009709310025c1aac009706db0025c25e4009706d70025c1b3c009708bf0025c2194009709590025c1a4c009705a90025c19c4009709670025c2644009706cd0025c1b54009706e10025c21a4009706e70025c1bb4009706f10025c1be4009709750025c17a40097059f0025c264c009709270025c012c00a300190028c1ba400a304730028c127400a304a70028c13940891) (ReplayFast.packedGroup 1 0x383878000e1312000384738000e0d0a000383448000e12f20003836b8000e0d9e0003845f8000e10ca0003834a8000e0d22000383388000e12ce))
def a17 : List (Nat × Nat) := [(1,0x1c0cdde6b134e89044461c007c03c41de0c005c82dc1680ae054827413009004782100f206e02000bc03800e), (9,0x6002f816809f04d024011e07f03c81b809e04001800b403200b)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1310 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1310 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1310 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1310 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1310 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1310 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1310 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1310 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1310 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1310 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1310 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1310 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1310 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1310 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1310 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1310 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1310 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1310 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1310 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1310 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1310 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1310 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1310 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1310 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1310 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1310 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1310 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1310 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1310 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1310 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1310 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1310 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1310 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1310 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1310 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1310 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1310 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1310 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1310 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1310 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1310 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1310 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1310 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1310 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1310 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1310 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1310 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1310 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1310 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1310 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1310 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1310 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1310 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1310 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 7, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1310 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3463) : outRef i%2≠0 → outRef i/2<1310 ∧ newAt (outRef i/2)=i := by
  by_cases he0_27 : i<1728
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
    · by_cases he13_20 : i<1280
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
        · by_cases he16_18 : i<1152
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
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
      · by_cases he20_23 : i<1472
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
  · by_cases he27_41 : i<2624
    · by_cases he27_34 : i<2176
      · by_cases he27_30 : i<1920
        · by_cases he27_28 : i<1792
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
        · by_cases he30_32 : i<2048
          · by_cases he30_31 : i<1984
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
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
    · by_cases he41_48 : i<3072
      · by_cases he41_44 : i<2816
        · by_cases he41_42 : i<2688
          · have h := routePg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases he42_43 : i<2752
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_46 : i<2944
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3463 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3463 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3463 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3463 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3463 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3463 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3463 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3463 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3463 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3463 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3463 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3463 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3463 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3463 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3463 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3463 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3463 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3463 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3463 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3463 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 30, newAt (1280+i.val)<3463 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1310) : newAt i<3463 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
