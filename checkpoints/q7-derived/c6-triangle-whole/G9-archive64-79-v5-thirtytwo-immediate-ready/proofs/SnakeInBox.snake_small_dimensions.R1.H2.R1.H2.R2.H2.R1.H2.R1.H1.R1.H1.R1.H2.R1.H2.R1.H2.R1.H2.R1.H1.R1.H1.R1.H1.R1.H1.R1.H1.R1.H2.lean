import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4a806d01b006b03340cc032c0ca03f40f903e00c703180c50310022008001f007801d007001b006801900600a50280068019c06601940640058014004c0120044010003800d003000b00200070018004008c01700280020084015003c00900140031ee019527545fe26885830004000 else 0x4041a4068c10006881a103fc1a002e80bb02f021103540d4034c0d2083020b034408906740aa02a419b06680a80660197029c196016405a063c05b076407501d01d228141b906d01a8067c03506cc04201041a70694040067819c00fc19900900860390088021c13b01b80cf033812e) else (if page < 3 then 0x293ca2004602df047011b2af4a952a340e70acc0eb03a82cb0b242c803680d90cec33a0ce4a942a30a7a293408b0ac808e02342c30af42bc017407a01e42ea01e02e901dc2e80b082c10b00028009c026009417707c4228096817407bc2262a2ca4c0448113071011604540e50698102 else (if page < 4 then 0xe742640e7c2650e8025e10502610e70454098c39e104822b08b837108a822d0dc045208b036f08043430f7032707d01f70c981f30fb4325104032407202f50f5c1ac06c81ab06c41aa06c01af06a41ae06b419006441920f581820c8417c0c7c36c05fc36a0e6431d0da0ad12af8a96 else 0x16105770634187140818a14ec4fe063055b14005392cfcae22a70a5504841202b580f003000c114780e203840e0146451603745142b54ac228880930248b28018006113800820204080136c07e135807d134c03a00ec03c00a4adf2b50ac12a644aa09c42730a2028b0a30467097c416))) else (if page < 7 then (if page < 6 then 0x9bc26915845ab15745c6157c23108d023014fc5c508cc22f14f8232171053d0870219147421b163c51c086858e146c58d07e81fd07e450616a81fc07e050516a450407281e507884df079058a13781e316204dd161c1b806d41b706d8b2f2848595164458c064c590162c5891618585 else 0x1890ac60b842f80bec4e30be84e218242f9138460718182d50b604c90b5c4c8180c2d618046002ca8abb29b0610182c6050a682a90aa060f0a9c60a18202a6181060217fcb5c2d20b352c84b042b94ad82b14a9f2a40a7d296056809e827909e026a16b026c099c55e171c26e09a0560) else (if page < 8 then 0x16f4635106441c16bc6260fcc61f0f80594164c5922df8b7a2db4b422cdcb052ba4ac72a88a91296c3ad15a43b20ec43b015ec57e1920630160063219183a40ea8566189456418f06490de43730de0543187837618ec3310d183491484348148060e0d1c51f183460c0ca432e142c61d else (if page < 9 then 0xb402c00ac02a127c4a412944a619a4b8a2e24b852e04b7c2dc0b5f2d38b392c9cb152c1caec2b70aca2a94a932978a3b176847711d847511d04731214b842e00b6f2c98aa429745cc118045f117864a116045b172863d2e0cb7b2db8b062b20aa316c44221084420107c43116f0434 else 0x1c5c7531c347831be06f71bd873e1cf473c1dd41471bd46f41bcc73b1ce873903d075c1d607571cdc7351cd07331b886e11b806df1b786dd1b706db1b686d91c847201c647161c546f21bc46ef1bb86ed018c6d81b5c6d61b546d41b4c6d21b446d01b3c6ce1b346cc1b2c6ca00bc02e)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x204424e093c252094425008907c41d887611f0c7c21d807c11f0075f1efc204081420808182071d087fd1ff073f07b47be1c7c71e1ef47bc1c747bb1ee871c1ee41cb07301cf07341ce1f706fc1bec7d41f4c6e9070c1bd06f01c207041bb07001bf06e81be1b8c165059816905a0167 else 0x1f2c7c51f287c91ed83cf0f403d10f907a80e3438e0e443900d847671d987691da085d1d903360ccc3340cd47481d188950c403140c4c7251c9c7220b982e30b907021c006ff219c2b70ae42de0b742dc21506e71b986e51b9079f1fbc2971e64798204c79b208879e1e747ee1fb4812) else (if page < 13 then 0x12f44be12fc6e820e049612bc4b612b04b812b44b412e44ae23384b512dc824209482d22fc82623cc82922ec90d20ac8bd23c446320648ad11c08e9242c81722ac8e8113444b112844811248081fd488b10d88e723bc7f322248e5102c4091018408101c3e91f207ce1f1c7cd1f187cc else (if page < 14 then 0x2690953268c7d21f3c7d11f407b7166c59a1664598165c5961ed47af25807b21ec497e1eb095b1ed07b326247ad257495c25f097b153c550154c55214d052f14c853124fc76f24f0511143450e143c510148c74b25a84f813c84f313d472e13404cc13344ce133c7081c184e51c14945 else 0x21949432190942275c86325049d62134614184c61a18486191860611185c61618545ed17c05ef17b89b1176c5df20c882f20dc831263c833262c81017345d0207c81b260881d260080f203097720389a825d880d269c97526985b31fec7f725907f925887ec1fa49551fac9a525507ea))) else (if page < 18 then (if page < 16 then 0x1b2092c24c093124c86bd1aec6ba1ac46af1ab86a523ec69c1a686991a388e326ac9aa26a48ca19cc67019c467819d067219e467519dc651230c8c9265064022c48b626188a1229097a228c97927748a225e09dc276c629223889325a087a21f495821f0957276887b25589d92760862 else (if page < 17 then 0xbfc2fe0bf42b1095823808dc16c05481511bb00540b4cb8e2e30b8d2e2c9fa1a149f6199c92b12788da0f4c84f0aec6c01ad06a0196464c18e05fd17945d91700582159c544148850c13904ca121c471117043710743ce0eac37a0d2832f0bf029809c021d079818e052011102e06c5 else 0x305cbdd1748c123040bd415c0c0d302cc0a2f1447e2f08466301cc052edc3b92ebc3373004bff2ff4b9f0824bfa2fe4b9504a06be1ac869d17d45a5155c53613e844f10343950d6c35a0d643650d5c3640d503530d4834e0d3434b0c3830d0c303180c283080c5c3070c183050c04300)) else (if page < 19 then 0xfa8c423104c402ec4c3e2ec0c3d30f03662eb4c3a2eb0c3930e03192ea4ba82e9c29b30c4ba430c0c2f095cba130b4ba030b0c2b0894b9d2e70c2930a01ee2e68b992e601942e58c25309016d2e48c2330880c22e40c210188b8f00f4c202fe06c7307cc1e3074c1c2fb06443068c19 else (if page < 20 then 0x188cbe22f84c66319461c2f7cc6331885f62f70c602f6cc5f170cbda3174bd93170c5b16a0bd82f5cbd61670bd33160c5731585582f44c553150c5314dcbce3148c5131404fb2f28bc92f204ba2f1cc4f3138c4d1274bc03130c4b31284502ef4c493120c471038bbb2ee8c452ee4c44 else 0x31f0bf731ecbf631e8bf431e0bf231d467a31c8c712facc6e2fa8c6d18e8be62f94c6a2f90c69)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1bb077631e467a0d3012c00006721718405182859d0ff46981e700d203280c803080c002f40b902dc0b502c48c118ac9c1201c001230c19a019c05f0174055014c05001280480114041008c01b0054013036806f00b4004032c060012c01a005001226b48e9309c840237c54a1aac730 else 0x3e420208000f707941e403d81e202980a702a0c7931e4c791bf4c7931e4c7931e4c79072c09702581c3070409406881a1024c19f00d8037066c03831e4c7931e4c7916ec57c2830c7907500090f6c027007c20e0818018073c1c7005c1be2ff4c7931e4c7931e4c791d8474c1b00057) else (if page < 3 then 0x31e4c791540bf931e4c792fdcc7931e476231e4c7910fc1b000146ad31e46ac05588ed31e4c7931e403531e476b31e4c7931e4b9e0b2017d31e4c79136c6b031e417c31e4c790bb4c79043c28109f827c09ecc7919cc8172018c791c50bf131e4c7931e404c31e4c7931e4c7908280fa else (if page < 4 then 0x23b8c79094cc7931e4c7931e4c7931e4c7931e4c7931e4a0d31e4c7931e47150590c790158c7919e447231e4bfc27a0c7931e4bfb31e4c6931e4c7931e457e04702b80f682b70f542b60f4c3bc0ac83bb0ee827609dc27823d4c791abc6b1045893917b4c7919c43d8146c10b31e4c79 else 0x15b8c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7902b00ad31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7900f003d31e4c7931e4c7931e4c7931e4c7931e400e003c01031e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79))) else (if page < 7 then (if page < 6 then 0x31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7907d01f1141c1f3169850607c85a414145a231e4c7931e4c7931e4c7931e4c7931e4c7931e41b406c44ca06cc58713241b216104c8160857612c857115bcc7931e465b16b058d15b05a9162858515d4570 else 0x31e4c7931e42e00b8c4cd0b884cc17d42e1132c5f217c02bb0af84b40af44b3179c2bc17905e231e4c7931e461617e45ec09e428d0a2c6130a285f617cc28917a05e51784c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79) else (if page < 8 then 0x31e4c7931e4c7931e4c7931e4c790f1c655194c65231e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c790cac32e142832d14246120cb0508184060e31e4c7931e4c79 else (if page < 9 then 0x1b2c6ba1ad46b331e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79 else 0x31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e47371cbc72d1c9c7251c8871f1c7471a31e4c7931e4c7931e4c7931e4c7931e4c7931e47161b906dc1b686d41b486cf1b286c81b146c11af46bb1ad86b431e46dd)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x31e4c7931e4c7931e4c7931e483920e07fe1d447501fd87f41d387e01f7c74d1f741da31e41de31e4c7931e4c7931e41db07707d31c087011f2c7c91bfc7ae1eb46fe1eac194065419931e4c7931e4c7931e4196065c6ae1af86bc20087fa1ae07d71f3c6b71f18c7931e4c7931e4c79 else 0x21588e2235c85523588d520d83b331e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e43b40ed483b20e8c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79) else (if page < 13 then 0x12e04b912e84a731e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7912a04a921608e8215c8e5 else (if page < 14 then 0x25687c426cc9591f0c9b025609ae25149ab26a49a731e49b131e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e49ac26a89a813f04f731e4c7931e4c7931e4c7931e4c7913e04f913e84bc12dcc7931e4c7931e4c79 else 0x27b8872256c9eb27a48592170948216c947279085a25189e120dc83f31e483e31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e49ec20f4c7927889df1fc47ee25f07f02718c7931e4c7931e4c7931e497b1fbc9c425e89c21f147c2))) else (if page < 18 then (if page < 16 then 0x31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c513140c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c523094c24282ca0a2824898226c97f2268c7931e4c7931e497e27e889925f49f827d887121d095d21cc95c else (if page < 17 then 0x31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79 else 0x31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e468731e4c7931e4c7931e4c7931e4c7931e4c7931e4c790b00c7931e4c7931e4c79)) else (if page < 19 then 0x31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c792104c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79 else (if page < 20 then 0x31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79279c9e631e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79 else 0x31e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c7931e4c79)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xbc03e011007cf008803c00f7804401e007f804401e0078f008803c0173c02200f005de011007802fe011007802e680b402200d9a01d0088036d00e804401b3402200d005da011006802fa011006802e1408a02500a803400e006002e580ac0160039601b005800eb00d802c0072c01e00b001d600f005800f600f005800e58034016003ac01a00b001ec01a00b001f8034016003920290088026900c80440134806401200792011004801e9008802400f9008802400f06043011804c016007002000f1c04e007001c700b801c0073805c00e0038e00f003800e7007801c0077007801c0071c012007001ce009003800ee009003800fc012007001c500a80140072805400a003a803400a003a802400a0038b041802c0070e083003800e14106005001c08084022009002800c004001c1808c01600383011801c0070600b003800e0c046005001c1802c00a003830038014007294e2c5a54a0a,0xac80a9b0a6d0a400a1409e509b7098a095e0930090208d508a7087a084e07ea07bc078e07610733070606da06ac067f0653062805fa05cd05a005720545051904b504870459042c03fe03d103a50377034a031e02f302c50298026c0240021101e201b3014f012000f100c2009300640035002d0028002000190011000a00020000) else (0x1e807402a00dba02100e8057d010807402b0807402a00dba01d00d8057d00e806c02bd00d805401b080740360158d02680b401e00e006c02400a8d02680b403a00e006c02400a8d02680b403a00f006c02400ab603b00f806ed807c03600bec03e01b005db00e806c017d807403600bb601f00e806fb00f8074037f00e806c0171804c016007002000c80580116407201900ad900c8054013c806402a009b202100c80579010806402b0806402a009b201900b8057900c805c02b900b80540130806402e0158b025806c01e00c005c0240068b02580ac01e00c005c0240068b02580ac03600f006002e0128b02580ac03600c005c024006ae03700f805eb807c02e007dc03e017003ee01f00c805e2a103d504a815402b6a09501a80567412a01d00acc82540320158a015006801c00c00540240049502a80d402b2a05500a80165406a015002ca815403a0159501a807402b2a01d00a8016540aa01900aca80d40320159500c805400b2a01d00c8056980540260038802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a00300100044018008be04f00f803ef00f803c00f3c03e00f005de01f007802e780bc02200f,0xe1d0df00dc20d950d680d3a0d0d0ce10cb40c500bec0b880b5a0b2c0aff0ad10aa40a760a490a1d09b9098b095d0930090208d508a8087a084d082107f40790072c06c806640636060805db05ae05980569053a050b04dc04780449041a03eb03bc038d035e032f030002d102a20274021001ac014800e400b60089005b002e0000)) else (if page < 3 then (0x25e11197841e5c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a12996847e5a11d9602b007803001680a804800c9602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01800b404800cf406202d012fa02d0158097101680ac04bd80bc05600bd602d015802f580ec05a02bd602f01680afb01780b40572908fca423b2908cca42232805400e006002901300900112805401a007003001480980492805401a007003001480980112805401a00700300148090011c80c4052025e4052027012e202901380964c0a603300b8050027011001b7017809c00f9c052027003e701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027a501680a404b9405a029012ea02d0148097180cc046003c602b011800f1809c046003c6025011800f08104042011c204101080670810404201dc2041010807e0808403e0118202100f80660808403e01d8f84763e1118f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e02700b803c010007403400cba03d00e8056e807402a00d,0xe6e0e580e420dde0d7a0d160cb20c9c0c860c700c0c0ba80b440ae00ab30a860a590a2c09fe09d009a20975095f09490933091d08b9085507f1078d07600733070606a206750647061905ec05be059105640535050704da04ac047e0450042203f403c60398036a033c030e02e002ca02b4025001ec0188012400c0005c002e0000) else (if page < 4 then (0x1fc07e037017ff01f80ec03ffc07e03b017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bfd01e80b403bf408203d00efd02080f405b0407a02d00efd01e80ec03bf407a03b016fd02080f40770407a03b00ec101e80ec05b3a05d01e807c03c01d80a8035f80ec06602bfc07a03b019dc81e4072029f20390148067c8104072019f204101c80a6080e4052019f204101c80d7c80e406e029f204101c80de080e406e0299b02d80ec03e01c00dc04c016ee037019809ff01c80dc067d406a02500af501e80d402be80d404a015ea03901a8057901a809402be80e406a015ea03501980575019809402be80d4066015e406a03300acc80e403a01b00d00660220094c816407201b00d00660220094c816407201d00d00660220095980ec06a033e20410188046c40e2031014f101880a4023c4082031014d881c406202de203101680478810406202de204101880bf880c405e029e203101780b65e12d9784a65e11f,0xc410c130be50bb70b890b5b0b2d0aff0ad10aa30a750a470a1909eb09bd098f09610933090508d708a9087b084d07e907bc078f07600732070406d606a8067a064c061e05f0058c055e0531050304d504a8047a044d042003f203c50398036b030702a3023f021001e201b301850157012800fa00cc009e00700042002c00160000) else (0x69815c0aa053d103881840a3c40c2051008f10288124023c40c2051024f10288134023c40c2051026f10288134093c40a204f008f1030814409fc40a204f024f1028813c09b4f0a6d3c25f4f08fd3c2234e06701b80bc050027812801d4e06701b80bc050027811801d4d096d3019806c02e014009a04a00652819406a02d013009604200552819406a02d01380960420056581ac0b604bd605b025802f5813c09600bb604f025802f5816c09e04bd605b026812e7813409600bb604f026812e9212da484a692107a403200d0058028012408c008a403200d00580280124088008a385168c0c60330158090047021001a8c0c6033015809c047021001b1c0ce057023e702b811c00f9c09e047003d7027811c00f9c0ae04f023d7024811c00f9c0ae049023cf024811c00f5c09e049023d10188054026012008a04200251018806402a012008a04200251018806402a013008a04200263029810c00741097d0425b41094d0423f01060820408340040010407c03c01c00c004140060020008203c01c00c00418204101c80870408203d010e0810407e021c102080fc07bfc07e02f00fdf81fc07e037,0xd470d180ce90cbb0c8d0c5f0c310c030bd50ba70b790b4b0b1d0b070af10adb0ac50a6109fd09e70983091f08bb088c085e0830080207d407a60778074a0734071e070806a40640062a05c605620533050504d704a9047b044d041f03f103c3035f02fb029702690253023d0227021101e1017d011900ea00bb008c005d002f0000)))) else (if page < 7 then (if page < 6 then (0x3f81840be01fc205f027807ff81840be04ffe06102f815f0817c0ae04ffe06102f816f0817c0b604ffa05d0268077e81840ba01dc205d0268077e81840ba04ddd03e81740b7f40ba05b00edd02d813403bf40ba05b026e102e816c03bf40c205d02de102e816c09bec0b605300ddb029812c037ec0b6053025df02d814c037ec0be05b029df02d814c097740b605300dfb02e816c0a7740b6053025df02e816c0a7e40b204900cf90308164033840b204900cf90308164093b207902c815fc81640ae019b20570248067c81640ae049f206102c815f081640ae049ab03580ec05e02c015c08c016ee057029805eb814c08e017ee057029811ef815c0a6017ee05f02b814ef815c0a6047b2057029805fb81640ae053b2057029811ef81640ae053ea0550298056a814c08a015ba0550298056c81540a6015a9851ea6103f306981cc0a7b60d302d814f5c1a6057029d480e405a02b01500a60420096981cc0b6053d3039815c0a7a605b02b814f4c0e6055029e9816c0aa053,0xbc60b980b6a0b3c0b0e0ae00ab20a840a560a2809fa09cc099d096f0941091308e508b70889085b082d07ff07d107a307750747071906eb06bd068f06610633060505d605a8057a054c051e04f0048c045e0430040203d403a60378034a031c02ee02c0029202640236020801f201dc01ad017e014f00eb00bc008d005e002f0000) else (0x7903881a40cf67094d981cc07603701a00ce04601367031811c04fdc0ce063013f7033818c08fbc0ce063013ef033818c08fdc0de067031e9033818c04fa40ce063023f7034819c0c7bc0d2067031e5031811404bd40ca063012f5032818c08bb40ca063012ed032818c08bd40da065031e9032818c04bd40d2065031ed03481940c7630a2d8c24f6308af5838c0d6063e7071819c0c7ca0e3032818ec407203501980c8063021008b8c0e6063011f181ac0c6023e303981ac0c7c6067031808f8c0e6067031f181ac0ce063e3032818c047c6073032818f8c0d6065031f1819c0ca063b0855ec214fb08526c2141b084dec212fb084b6c2129b0847ec211db08466c2111b0038010006102f01700b0050b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f027807f7c0fe05f02bff02f815c03f7c0ae04f00fff02f815c09fbe07f02f816ff817c0b601fbe05b027807ff817c0b604f,0xb530b250b0f0aab0a7d0a4f0a2109f309c509970969093b090d08df08b108830855082707f907cb079d076f0741072b071506ff06d006a10672060e05df05b005810552052304f404c50496046704380422040c03f603e003ca03b4039e03880372035c0346033002cc0268020401a001720143011500e700b9008a005c002e0000)) else (if page < 8 then (0x1e40ee07502cf903b81d40d3fc0ee05701bff03c81dc06ffc0f207702bff03c81dc0cff40f207501afd03c81d40cbcc0c6053019fb039818c0a7dc0e6063029f5039818c0a7710b5dc42cf710b0dc429b710a4dc426f71097dc42537108fdc423b71088dc010007103701b00d00500185c01e008003881b80d80680285c01e008003881b80d80680185c01e008003881b80d80500185c01e008003881b80d00500187881c40d2051f103881b40a3e208103881b7c40e206d034f881c40de051f103881bc0d3e207103781b7881bc09e02ffe07103780bff81c40de04ffe071037819f881bc0d604ffe07103781afc41da071036f681c40da02de206d02680b7e81c40da02dfa0710368137e81c40da065e206d03580b7e81c40da06bb503a80f406e03601ac09402ad606302580afd81ac0c602bf606b031812f781ac0c602bde06b031812fd81bc0d6063da06b03180af681ac0c604bf606d035818f781b40d6063e206902480a7c81c40d2029f20710348127c81c40d2065,0xbc50b970b690b3b0b0d0adf0ab10a830a550a2709f909cb099d09870971095b0945092f0919090308ed08d708c108ab084707e3077f071b06b706880659062a05fb05cc059d056e0540051204e404b60488045a042b03fc03ce03a003720344031602e802840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 9 then (0x45821c106003a3042820c00716085041800e1c10a083001c081c40c20418103c81c40830207d0388106040fe071020c081fc0f2071bf85f6fe179bf85c6fe16bbf859efe161bf855efe14fbf8526fe141bf84eefe137bf84befe12dbf84a6fe11fbf8476fe111bf842efc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbf81ec0ee03fbe85c6fa16bbe8586fa141be847efa111be03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cfa07b03a81b7f81ec0b603bfe07d03d80eff81f40f605bfe07d03d81aef2171bc859ef2161bc84def2129bc847ef00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81dc0b2039f20770348167c81dc0ea039,0xbcb0b9c0b6d0b3e0b0f0ae00ab10a820a530a240a0e09f809e209cc09b609a0098a0974095e09480932091c090608f008da08c408ae08980882081e07ba075606f2068e062a05fc05e605d005ba05a4058e0578051404b0044c03e803ba038c035e0330030202ec02d602c002aa0294027e021a01b6015200ee008a005c002e0000) else (0x1a20a104882268412208f046c8823c11a089cf057827c11f9e0af047821f3c13e08f043d7827c11e087cf057823c1179e09f047822ebc13e08f045e7827c12208f91047821c01f9e091047821ebc12208f043cf824411e087cf048823c1175e091047822e7c12208f045e602b013808d04502100199a0ad04882373413a091046d6827412208dcd04e82341179a091046822eb412208d045ce824411a08bcb055822c1079609b045820eac13608b041e5823c116083ab047822c1073608f045820f2c11a08b041d582341160839b046822c1071e08d045820f64192099044e482a4132089c90548244113920990488226a4132091044e482a4112087c904c822410f92091044821ea4122089043cc8244112087c6053025811c088043801b1c14e087041e3825c10e083a704b821c1078e08f043820e9c11e087041cb823c10e083c7044821c1074e089043820e5c112087041c7822410e083c504a82141074a095042820e5411a085041ca822410a083c20510248114086042020e8c116083001d1821c106003,0xc350c060bd70ba80b790b4a0b1b0aec0abd0a8e0a5f0a300a0109d209a309740945091608e7089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c0346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x1820a104f8276f814009f04d025811c01ede050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01edc05e028013a09a04600737417a09d04aee827412a08dbd04e825411bba0a104e8256f414209d04ad0827412a08ddd04e826c12b7a09d04d825674136095046d08274136095ba04f0270136092045006b6813c09c04d824811401ada05d027813809b049006b6817409c04d824811401ada05d0278136092045006aec13e09b045ed827c13a09bbb04f82741373e09d04d822f601700a004c8258110018d905c826412bb209904a8226e4132095044ec8284132095b9050826412b4209904a82276413209704adc826412e0959904b82541134209904b8256d813c09804b824810c016d604f026012e092043005b5816c09e04c025c124016d605b026012e092043005b5816c09e04b824810c016d705b827c12f6e09f04b821f5c132097043eb827c132097b704f826412fa80b404e026012a0920426a82d412a015d504a821402b6a09504280575413a09500ada827412a0159d04a821402baa09904a8056d413209500acc825410a0159d04c825402ba6095049820f401400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e0440043401600a00488230110010,0xf410f120ebc0e660e100dba0d640d0e0cdf0cb00c810c520c230bf40bc50b960b670b380ae20a8c0a3609e0098a095b092c08fd08ce08780849081a07eb07bc078d075e072f070006d106a2064c05f605a0054a04f404c5049604670438040903b303840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000) else (0x7a82d4166095b5059829412b7a0b50598256e416a0b304af902e816c0b40598288125e40b605a02cc1440920197902e81680b30510248065e40ba05b02cc1440920195d82dc166033c105882bc1237c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805dd80bc05802b415408c0167682b414a08dbd056829411bda0ad0558236f415a0ab046f682b41560a5ad055829411bd40ba05702b01560a20157502b81580ab0510228055d40ba05602ac14408a0157502e815c0ab0510228055760af055822eec15a0ab045dd82bc15a0abb805802a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41520a5044f482a414e089a90538294113cc0b605702a014e0a20137302b81500a7051021804dcc0b6054029c1440860135b82bc14e087b7054829c10f5e0a9053821edc15e0a9053f202b01500a50510210049c80b405602941440840127282d414a025e5056829404bca0a90528096d415a0a9052f182cc146083e3055828c107c60a7051820f8c14a0a3041f08304142091e1060828413342099048808784142099048e08284132091e1060828413b820a104e8247841820a104ff0828413e091c1050827c123c20a104f82670414209f04cf0828413e09d,0xef30ec40e950e660e370de10d8b0d350cdf0cb00c810c2b0bd50b7f0b290ad30aa40a750a460a1709e809b90963090d08b708610832080307d4077e072806d206a30674064505ef05990543051404e504b60487043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 13 then (0x1a80cc06403141840840227203501900c50610210089c80d4066031418408402271834c18608380030417c0bc05c02c0141820be05e02e01600a00204041820a1020c041820b9020e082e414204180830417a041c105e8284083820bd05c8106020c105f81070417e0a1020c041820bf058e082fc172041c105f82f40837e0b7057827efc1760af04fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ff80c005e82d015809c01e7e830417a09dfd06082f415b820bd05a80f7f41820bd05afe830417a0bbc105e82ec13b820bd05d82b70417a0bb05afd02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075f40bc05d82c815409a01d7d02f81760b205502680757e0bb059826fe41820b904cfc83041720a9c105c82d4073f20c105c82d7e41820b905be082e416e099c105c82dc153820b905b82d7d817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036f405e02e016a0b205200d3d416a0a504afa82f416a095bd05a829412bea0b905a8256e416a0a504ade82e416a095,0xe5d0e070db10d5b0d2c0cd50c7f0c4f0c1f0bf00bc00b910b620b320b030ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f0870084107eb07bc078d075e072f070006d106a20673061d05c70571051b04c5049604670438040903da03ab037c034d031e02c80272021c01c60170011a00eb00bc008d005e002f0000) else (if page < 14 then (0x1ee0d906b834f641ae0d3063ef83641ae0d3f506a834c12baa0d30628257741aa0d304aec83541a6095f206d03581a80d3061024bcc1b60d3029f9835c1a6053db06b834c0a7e60d5069814f6c1aa0d3029eb83541a6053f10708344123e20d10648247c41c20d1064f8834419a091e10688334123e20e106883374419a0c9048f8834419a0c9f1068833c123c20d10678247c41c20d1067e8833c192091f1068833c193c20d10678327c41a20cf066f0834419e0cdde068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eec06e034019a0ca0620133b01a00cd065031011804cec06e034019a0ca0460133b01b80d0066831011804ced06e833418bba0cd06582377419a0cb062f5036819c0cc0658308095b40ce066032c18408a0257503381980cb0610228095d40da066032c18408a02575036819c0cb06102280959e0cd065812f3c19a0cb045ed833c19a0cbe806c03401920c60620123601a00c90630310110048e8068032418c0c40440123a01b00d00648310110048d9064831c113cc0d6067032018e0c20236b03381900c7061021808dcc0ce064031c1840860237303581900c7061021808dcc0d6067031c1840860236b833c18e087d7064831c10f9e0c9063811f3c1920c7043eb833c1920c7,0xf410f120ee30eb40e850e560e270df80da20d730d440d150ce60cb70c880c590c2a0bfb0bcc0b9d0b6e0b3f0b100ae10ab20a830a540a2509f609c70998094208ec0896084007ea0794073e06e806b9068a065b060505af0559050304ad047e044f042003ca0374031e02c80299024301ed0197014100eb00bc008d005e002f0000) else (0xf5072838c14bea0e50718317b41ca0e3052f683941c60c5f507683941c7d20e50718297a41ca0e3062fa83a41ca0e3f207503981c80e3061028bcc1c60a3031f5838c146063f3075838c0c7ce0e3051818fcc1ce0e3031f5839c1c6063e5071828c0c7e60e5071818fac1ca0e3031f383941c6063e106f03701b00d00500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1c20df06e8367801be0da06b033813c05efe070037c1b40d604f017bfc1be0cf04fef835c19e09fff070837c13fc20df067827ffc1c20df067f0837c1ae09fe106f835c19ff80e006e83681a80cc04e7003741b40d406602700b9f80e006e83681a809c02e7e83841ba09de106e833413bfa0e106e8337841ba0db04ef083741b60cdfb06d834c137b60d3065826fec1b60d3065ef836c1a609bfb06f836c1a7be0db069832f741b60d304dfd83741b60d3dd06d834c197be0dd06d834fe01b20d606a0320130058f90708364133c20d90648267e41c20d9064f083641ae099e106c835c193ee0d7069825f5c1a60c704bfb835c1a60c7df06b834c12fee0df06b834f7c1ae0d3063ec835c1a6097,0xd700d410d120ce30cb40c850c560c270bf80ba20b730b440b150ae60ab70a880a590a2a09fb09cc0976091f08c80871084207ec079607670738070906da06ab067c064d05f705a1054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a0234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 18 then (if page < 16 then (0x4041e20c1040c041e20e1060c041f20f1060c041fa0f1060c041fe0f1060c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f9fc0fc07d83c81d40da03d4001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c7f03e01ee0f207303580ede60e306982cfec1e60e3069fb83cc1c60d3f5079838c1a70007883b81d80e806802c2020f106881c7c41d20d1038f883b41a20718083c41da071f107683a40e3e20ef06881c6020f107781c7c41de0e9038f883bc1da071fe07803bc1d40e605701bbc41de0cf057ff83c41de0afff07883bc19ff80ed07503901980ac0367883b419a0adfd07883b415bfa0f10768337ac1c60cb055fd83ac1c60abfb075838c197de0eb07182afbc1d60e3065fd83bc1d60e3ed075838c157da0eb071832fec1da0eb071f783b41d60e3f807483981c80c805401a3c41d20c9054fc83c41d20a9f907883a4193ce0e3063829fdc1ce0e3053fb839c1c60c7ef073838c14fde0e7071831fdc1de0e7071f4839c1c60a7e9073838c18fee0e9073838fbc1d20e7071f2838c18a0a5,0xe430e130de30db30d830d530cfc0ca50c4e0bf70ba00b490af30a9c0a4509ee09970941091208e308b40885082e07fe07cf07a007700741071206e206b30684062e05ff05d005a1054b051c04ed04be048f04600431040203d303a403750346031702e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 17 then (0x5b02a006c028ae05400b8051580a801600a3cc047e609e00f56027805801ea804f00a003de6090008560240058010a804800a0021e6085f3002f8830414a0710208097e01c1f806cc349f40d90697801b20d27d41e9f503a7c41e1f1038704181c10206cc165b3019694149a50127f81fff40fbf2079ef037f681b7a40d3c2061df02fee8177640b3a2051cf027e681372c09792049c7023e28116fc07f7a03dbb01ddc80e6dc06f62031af017d680b6ac05752029a7013d080867c03f3601b9700bc880463c01f1a00d89004c041fc0fc07c03c0180080,0x6bb068c065d062e061905f705c80599057705480519050404ef04a60490046d044a0427041103fb03e503cf03b903a3038d03770361034b03360321030c02f702e202cd02b802a3028e02790264024f023a0225021001fb01e601d101bc01a70192017d01680153013e0129011400ff00ea00d500c000ab00960081006c00570000) else (0x47022ec5c22389765c06e01722310ce19107e0f10244a32803400a10207ebfa0f87e01e6f983b711fc7c0be01f76c3a111ec780bc01e74038de306f3bc0d8c4631802c0061b10d344571502a8055a60ce738192e48311c405f621b86813401abe85cf730b4ed2107c1c08e0077f03cc0fdf80f303e7c03cc0f1e60e0030798157cc19c04ef30660133cc190048f305d00ebcc16c036f305700bbf815807e0167e02b00f802cf805601e0059e60ac0167802b00e002cd505600b2b00aa02cce0560138059980ac02600b3001580400165d02b007402cae05600b8059fc0a803f00a3f015007c0147c02a00f0028f305400a3c01500700147002a00c0028d505400a2a00aa028ce0540138051980a802600a3001500400145d02a0074028,0x8e708cf08aa0886086e08560831080d07f507de07c707a3077f075b07370720070906e506c1069d06790662064b0634061005ec05d505be05a705830561053f051d04fb04e604c404a20480045e043c041a03eb03bc038d036b033c031a02f802c9029a026b023c020d01de01af0180015e012f010000de00bc008d005e002f0000))) else (if page < 19 then (0x4680b401a60e2fde0c2fce0a2fbdfa2f288b6fd179efc178c45b7e0bcb7d8bc71602b0059798ba2229bcc5d3bc85cf114de42e8de22e7c500a80145d22de888ee816ec447738b72223888144022b785a9b745a510fdba2d3db82d2c3c09e00f5a82c98876d41656d3164443b698b27690b230e0270039650afe219b2457d10cd922bfd902bec3009800c5802b5884ebf15a44275f0ace213848124012ad0553108d682aad662a9c2009000855429f882eaa1506a914fe0a045002aa014ac40f4f8a5703021800d4a840b0202100094568a13fc5034004001013f89d73a89af35898730895f2b893226d9b01d806c930485908471,0x79f077b0763074b0733070e06f606d106b906a1067d06580640061b060305eb05c705a2057d05580534051c04f704df04c704a3047e046604410429041103ed03c803a3038b0373034f032a030502e002bc0297027f02670243021e020601ee01ca01a5018d01690151012d012200fd00d900c100a9009100790054003000180000) else (if page < 20 then (0x266073019b8d1c144cbc60e06265e30705e2c7039901c8064e086ef130f04378f02377cc00e00306f036d896f781b77771b644b7bb8db72d03680b5b70d8e257db86c9db46c512beda363ed8362cac0d602b6c83598957631ac44abb10d5e2559501a8054d6469d127eb234feb034eeae34dc9c0ce02769e34489374f1a2f4e1a274d1a1e4c06601334519d4493a28cefa20ceba18ce72403200919d8cc2243ce865f121e7232e890e42061010b30192c483980c9b978c97970c93200300081930c6e23bc98639c94637c906358e817403ac7062311be38312e36311e34310c6c0b601b62430788d711183446b888c1f880c16235c4060d,0x7ba07960771074c0734071c06f806d306bb06a3067f065a0642061d060505e105bc05a4057f0567054f052b050604e104bc04980473045b0443042b040703e203ca03b2039a0376035103390321030902e502c0029b02760252022d021501fd01e501c1019c0184016c01540130010b00f300db00c3009f007a0055003d00180000) else (0xf53ea0f2627ff50795f2877f13ef943c0f803b589e7c01db7b61d5c4e7db0eb33903c80e5d60e8bd58e87d10e5e26be88731e8472d135f42397cd40ea03573038d899f971c644cfcb8e37cb0e2e267e58719,0x2900285026002480223020b01e601ce01a90191016d0155013d0118010000db00c3009f007a0055003d00180000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1302 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3197 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3197 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3197 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3197 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3197 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3197 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3197 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3197 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3197 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3197 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3197 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3197 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3197 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3197 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3197 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3197 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3197 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3197 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3197 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3197 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 22, refAt (1280+i.val)<3197 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1302) : refAt i<3197 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3197, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1302) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3197, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1302
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3033e418260cf6000380038000e00160003833c8000a0c0f060b0007418160c12000e8301c181c001d060183028003a0bff06030007417f60c02000e82fdc17fc001d05f982fe8003a0bef05fb0007417d60bf2000e82f9c132c0bed05f18265817d20b4304cb02f94167e099605f082cec000c0b3b05a100054166e0006059b82cf8002a0ae3000302b8c16740015056f8001815be0b36000a82b6c15c4001d056b82b78003a0ad3056d00074159e0ad6000e82b2c15a4001d056382b38003a0ac3056500074157e0ac6000e82aec1584001d055b82af8003a0ab304cb02ae4155e0996055a82aac132c0ab1054982658155a0a8f04cb02aa415160a92000e82a1c151c001d054182a28003a0a7f05430007414f60a82000e829dc14fc001d0539829e8003a0a6f053b0007414d60a72000e8299c14dc001d05318265814d20a5f04cb0299414b6099605308290c132c0a5d051f8265814b20a3b000f028ec132c0a41000d8007800360a3e000c828dc003c0a37051d000641466001e0519828d800320a2f000f028bc1464001905158007814560a2e000c8289c003c0a270515000641446001e05118289800320a1f000f0287c14440019050d8007814360a1e000c8285c003c0a17050d00064132e001e04cb80018132e0a1600068264c132c000504c782648000a098b04c700014130e098a00028260c130c000504bf82608000a097b04bf0001412ee097a0002825cc12ec000504a1825c8000a093f04a1000141276093e0002824dc127400050499824d8000a092f0499000141256092e00028249c12540005049182498000a091f0491000141236091e00028245c000c0917048d0007412260006048982458003a090f00030243c1224001d0485800181216090e000e8241c121400050001800180006090600008240c000c090304810000411fe0006047f823f8000208fb0003023ec11f40001047b8001811ee08f60000823cc000c08f30479000040fbe001203ef81f78001207db000901f6c0fb4000903eb800480fae07d6000481f4c002407d303e9000240e6e0736000881ccc0e640011039781cb80022072b0395000440e4e0726000881c8c0e440011038f81c780022071b038d000440e2e0716000881c4c0e240011037981bc8002206ef0377000440dd606ea000881b9c0dcc0011037181b88002206df036f000440db606da000881b5c0dac0011036981b48002206cf0367000440d9606ca000881b1c0d8c0011036181b08002206bf035f000440d7606ba000881adc0d6c0011035981ac8002206af0357000440d5606aa000881a6c0024069b034d000540d2e0012034b81a58002a0693000901a4c0d2400150347800480d1e0436034681a2c0024068b0345000540d0e0012034381a18002a0683000901a0c0d040015033f800480cfe067e000a819ec0024067b033d000540cee0012033b819d8002a06730009019cc0ce400150337800480cde066e000a819ac0024066b0335000540cce0012033381998002a05b702db000240b6605b20004816bc0b5c000902d5816a8001205a702d3000240b4605a200048167c0b3c000902cd816680012059702cb000240b26059200048158c0ac4000902af815780012055b02ad000240aae055600048154c0aa4000902a7815380012054b02a5000240a8e054600048150c0a840009029f814f80012053b0005014ec0a740019029b800280a6e0536000c814cc001405330299000640a5e000a0297814b80032052300050148c0a44000d028f800280a3e051e00068146c0014051b028d000340a2e000a028b810d80a2e0126028a8144c001405130289000340a1e000a028781438001a050b00050142c0a14000d0283800280a0e050600068140c0014050302810003409fe000a027f813f8001a04af021b012b4095604360254811bc086c046d0235810d808d20443021b01104087e0436021e810ec087404370005010dc00240437021b0000406d6036a000c80d9c06cc001901b180d880032035f01af0006406b6035a000c80d5c06ac001901a980d480032034f01a7000640696034a000c80d1c068c001901a1804980682033f009300cf406760126019c8094c00040253012900044049e00020127809380022024b00010092c04940011012380008048e024600088081c040c0019010180808003201ff00ff0006403f601fa000c807dc03ec001900f9807c8003201ef00f70006403d601ea000c8079c03cc001900f180788003201df00930077403b6012600ec8075c024c01d500d7806b8003201ab00d500064034e01a6000c8068c0344001900cf806780032019b00cd00064032e0196000c8064c0324001900c7806380032018b00c500064030e012600c28060c024c018100bf8049802fa017b0093005e402c6001a00b180588003a015f000d0057c02bc001d00ad8006802b6015a000e8055c0034015700ab0007402a6001a00a98049802a2014f000d0053c029c001d00a5800680296014a000e8051c0034014700a3000740286001a00a180508003a013f000d004fc027c001d009d800680276013a000e804dc00340137009b000740266001a0099804c8003a012f000d004bc025c001d0095800680256012a000e8049c0034012700010049c024c0009006180308000200bf005f00004017600ba0000802dc016c00010059802c8000200af005700004015600aa00008029c014c00010051802880002009f004f0000400fe007e0000801ec00f40001003b801d80002007300390000400de006e0000801ac00d400010033801980002006300310000400be005e00008016c00b40001002b8000800ae0056000c8014c00040053002900064009e00020027801380032004b00010012c00940019002380008008e004600028010c00040043002100014007e0002001f800f8000a003b001d00004006e0002001b800d8000a00330001000cc00640005001780008005e002e0002800ac0004002b001500014004e0002001380098000a002300010008c00440005) (ReplayFast.packedGroup 3 0x68383c1c74000d0705838d8001a0e07070d000341c060e160006837fc1c24000d06fd83838001a0df70705000341be60e060006837bc1c04000d06f5837f8001a0de706fd000341bc60df600068007c001c001f06f9000741bbe000e06ef837b8003a0ddb00070376c1bd4001d06eb800381bae0de6000e8374c001c0dd300030374c132c0de100058003800160dde00048373c001c0dcf06ed000241b96000e06e58375800120d5b00070356c1ba4000906ab800381aae0dce00048354c001c0d5306e5000241a9e000606ac8352c000c0d550693800181aa20d230003035341a3e000606a48346c000c0d25068b800181a420cff00030347419f60006068c833dc000c0d1506798001819fa0c17))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb0393c1d7400110725800581c960eb600088391c1cb4000d072183958001a0e3f0729000341c760e4e0006838dc1c94000d070d83918001a0e170721000341c260e3e) (ReplayFast.packedGroup 0 0x72d800581cb60ec600088395c002c0e570761000441ca60016072983af800220e4f))))
def a0 : List (Nat × Nat) := [(0,0x14608b), (1,0xc3), (2,0x1e60db), (6,0x1aa0b5), (7,0x1ea0d5), (8,0xe005), (9,0x16005), (10,0x46005), (11,0x16007), (12,0x46007), (13,0x4600b), (14,0x408084022009002800c004), (15,0x10a005), (16,0x10e007), (17,0x11600b), (18,0x12005), (19,0x1a005), (20,0x4a005), (21,0x8a005), (22,0x3c012007), (23,0x5c012007), (24,0x9c012007), (25,0x11c012007), (26,0x5c01e007), (27,0x9c01e007), (28,0x11c01e007), (29,0x9c02e007), (30,0x11c02e007), (31,0x11c04e007), (39,0x3c01a00b), (40,0x6c01a00b), (41,0xac01a00b), (42,0x12c01a00b), (43,0x6c01e00b), (44,0xac01e00b), (45,0x12c01e00b), (46,0xac03600b), (47,0x12c03600b), (48,0x12c05600b), (73,0x13), (74,0x3a019), (75,0x32005), (76,0x6a019), (77,0xaa019), (78,0x3a005), (79,0x6a01d), (80,0xaa01d), (81,0x6a005), (82,0xaa005), (83,0xaa035), (84,0x22805401a0070030004), (85,0x132019), (86,0x13a01d), (87,0x16a035), (88,0x1aa055), (94,0x45812c05601b006002e006), (95,0x45812c05601b0078030017), (96,0x45812c05600f006002e006), (97,0x45812c03600f006002e006), (98,0x84032017), (99,0x6402e009), (100,0xe4032017), (101,0x164032017), (102,0x84032009), (103,0xe4042019), (104,0x164042019), (105,0xe4032009), (106,0x164032009), (107,0x164072019), (117,0x46813405a01d007803600a), (118,0x46813405a01d007003600a), (119,0x46813405a00f007003600a), (120,0x8403a01b), (121,0x7403600d), (122,0xf403a01b), (123,0x17403a01b), (124,0x8403a00d), (125,0xf404201d), (126,0x17404201d), (127,0xf403a00d), (128,0x17403a00d), (129,0x17407a01d), (145,0x4a023), (146,0x4e023), (147,0x56023), (148,0x66023), (206,0x4c816407201d00d0066022), (207,0x4c816407201b00d0066022), (208,0x4c80e403a01b00d0066022), (209,0xe406a033), (210,0xf406a033), (211,0xd4066025), (212,0x1d406a033), (213,0xf4072035), (214,0xe406a025), (215,0x1d4072035), (216,0xf406a025), (217,0x1d407a035), (218,0x1d406a025), (269,0x43), (270,0x51018806402a013008a004), (271,0x51018806402a012008a004), (272,0x510188054026012008a004), (282,0x51818c06602b013808e006), (283,0x51818c06602b012008e006), (298,0x52819406a02d013809600a), (299,0x52819406a02d013009600a), (319,0xae055), (320,0xb6055), (321,0xe6055), (322,0xb6057), (323,0xe6057), (324,0xe605b), (325,0x15203901680ac054), (326,0x1ae057), (327,0x1b605b), (328,0x1e6073), (331,0xb2055), (332,0xba055), (333,0xaa045), (334,0xea055), (335,0x17c0b2057), (336,0x1640ae047), (337,0x1dc0b2057), (338,0x1640ae017), (339,0x17c0ae047), (340,0x1dc0be057), (341,0x17c0ae017), (342,0x1dc0ae047), (343,0x15c08e017), (344,0x1dc0ae017), (356,0x17c0ba05b), (357,0x1740b604b), (358,0x1ec0ba05b), (359,0x1740b601b), (360,0x17c0b604b), (361,0x1ec0be05b), (362,0x17c0b601b), (363,0x1ec0b604b), (364,0x16c09601b), (365,0x1ec0b601b), (409,0xce065), (410,0xd6065), (411,0xe6065), (412,0xca023), (413,0xd6067), (414,0xe6067), (415,0xce023), (416,0xe606b), (417,0xd6023), (418,0xe6023), (419,0x2c407203501980c8022), (420,0x1ca065), (421,0x1ce067), (422,0x1d606b), (426,0x1b40d2065), (427,0x1d40d2065), (428,0x1a40ca025), (429,0x1d40da065), (430,0x1b40ca045), (431,0x1b40ca025), (432,0x1d40ca045), (433,0x1d40ca025), (434,0x19408a025), (435,0x1bc0d2067), (436,0x1dc0d2067), (437,0x1a40ce047), (438,0x1a40ce027), (439,0x1dc0de067), (440,0x1bc0ce047), (441,0x1bc0ce027), (442,0x1dc0ce047), (443,0x1dc0ce027), (444,0x19c08e027), (452,0x1bc0da06b), (453,0x1ec0da06b), (454,0x1b40d604b), (455,0x1b40d602b), (456,0x1ec0de06b), (457,0x1bc0d604b), (458,0x1bc0d602b), (459,0x1ec0d604b), (460,0x1ec0d602b), (461,0x1ac09602b), (500,0xea073), (501,0xee073), (502,0xf6073), (503,0xe6033), (572,0x10e085), (573,0x116085), (574,0x146085), (575,0x116087), (576,0x146087), (577,0x1840a2049022810c084), (578,0x112085), (579,0x11a085), (580,0x14a085), (581,0x18a085), (582,0x23c112087), (583,0x25c112087), (584,0x29c112087), (585,0x31c112087), (586,0x25c11e087), (587,0x29c11e087), (588,0x31c11e087), (589,0x29c12e087), (590,0x31c12e087), (591,0x31c14e087), (592,0x23c11a08b), (604,0x26c11a08b), (605,0x2ac11a08b), (606,0x32c11a08b), (607,0x26c11e08b), (608,0x2ac11e08b), (609,0x32c11e08b), (610,0x2ac13608b), (611,0x32c13608b), (612,0x32c15608b), (613,0x93), (645,0x13a099), (646,0x132085), (647,0x16a099), (648,0x1aa099), (649,0x13a085), (650,0x16a09d), (651,0x1aa09d), (652,0x16a085), (653,0x1aa085), (654,0xd405a0270130084), (655,0x1ac0b604f025c10c016), (656,0x1ac0b604c025c10c016), (662,0x1ac0b604f026012e016), (663,0x1ac09e04c025c10c016), (664,0x16c09e04c025c10c016), (665,0x284132097), (666,0x26412e089), (667,0x2e4132097), (668,0x364132097), (669,0x284132089), (670,0x2e4142099), (671,0x364142099), (672,0x2e4132089), (673,0x364132089), (674,0x364172099), (675,0x1b40ba04f026c11401a), (676,0x1b40ba04e026c11401a), (682,0x1b40ba04f027013601a), (683,0x1b409e04e026c11401a), (684,0x17409e04e026c11401a), (685,0x28413a09b), (686,0x27413608d), (687,0x2f413a09b), (688,0x37413a09b), (689,0x28413a08d), (690,0x2f414209d), (691,0x37414209d), (692,0x2f413a08d), (693,0x37413a08d), (694,0x37417a09d), (695,0x14a0a3), (696,0x14e0a3), (717,0x1560a3), (718,0x1660a3), (719,0x1e40ba05b02cc144032), (720,0x1e40ba05a02cc144032), (760,0x1e40b605a02cc144032), (761,0x1e40ba05b02d01660a2), (762,0x2e416a0b3), (763,0x2f416a0b3), (764,0x2d41660a5), (765,0x3d416a0b3), (766,0x2f41720b5), (767,0x2e416a0a5), (768,0x3d41720b5), (769,0x2f416a0a5), (770,0x3d417a0b5), (771,0x3d416a0a5), (772,0x1c80d40660314108044), (773,0x1c80d40640314108044), (828,0x1a80cc0640314108044), (829,0x1cc0d6067031c10c046), (830,0x1cc0d6064031c10c046), (831,0x1cc0ce064031c10c046), (837,0x1ac0ce064031c10c046), (838,0x1cc0d6067032018e046), (839,0x1d40da067032c11404a), (840,0x1d40da066032c11404a), (841,0x1d40ce066032c11404a), (850,0x1b40ce066032c11404a), (851,0x1d40da067033019604a), (852,0x1ae0d5), (853,0x1b60d5), (854,0x1e60d5), (882,0x1b60d7), (883,0x1e60d7), (884,0x7903681ac0d4), (885,0x1b20d5), (886,0x1ba0d5), (887,0x1aa0c5), (888,0x37c1b20d7), (889,0x3641ae0c7), (890,0x3dc1b20d7), (891,0x3641ae097), (892,0x37c1ae0c7), (893,0x3dc1be0d7), (894,0x37c1ae097), (895,0x3dc1ae0c7), (896,0x35c18e097), (897,0x3dc1ae097), (898,0x37c1ba0db), (899,0x3741b60cb), (900,0x3ec1ba0db), (901,0x3741b609b), (902,0x37c1b60cb), (909,0x3ec1be0db), (910,0x37c1b609b), (911,0x3ec1b60cb), (912,0x36c19609b), (913,0x3ec1b609b), (914,0x1ce0e5), (915,0x1d60e5), (916,0x1e60e5), (917,0x1ca0a3), (918,0x1d60e7)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16380b08058e0a06016382828058e02b60163828e8058e1286016382a08058e03ba0163833a8058e0c92089a80b0c163402c30591028e405760006015d82658057609be015d82728120a02b7000300adc132c02b7083500adc135c02b704cd00adc26ec02b7048300adc09c402b704e500adc26c402b704a902814056605c6015981738056605d20159844f8056612860159826b81ad2025f09310097c2164025f08650097c24dc025f07630097c26a4025f08630097c212c025f084d0097c1694025f05a70097c222c025f06e90097c213c025f03ef0097c2864025f0a1d0097c2854025f09ab0097c27e4025f09f10097c27a4025f09df0097c04a4025f09590097c00a4025f04890097c245c025f09190097c2474025f09230097c24ac025f07ad0097c24ec025f09450097c2544025f095b0097c069c025f05a90097c25fc025f07750097c1dbc025f08510097c04bc02b3088900acc223c02b3089300acc225402b3089700acc258402b309cf00acc11bc02b303a700acc259c02b3097100acc25ec02b3098700acc263c02b3099900acc268c02b307d900acc26d402b309bf00acc272402b309d300acc276c02b309e500acc27bc02b309f700acc229402b307e900acc27cc02b309eb00acc278c02b309d500acc272c02b309c100acc26dc02b307b100acc269402b3099b00acc264402b3099300acc262402b3097d00acc25d402b3096b00acc257402b3095300acc251c02b3094900acc24f402b307af00acc24b402b3092700acc056402b70a0b00adc283c02b70a0300adc27fc02b7037f00adc0ecc02b703f500adc056c02bb046900aec11b402bb03cd00aec0f3c02bb016500aec063c02bb083500aec109c02bb086d00aec0b8c02bb02e700aec0ba402bb088500aec250c02bb04d7035a4056e111e015b844a8056e074e015b844b8056e08de015b80b18056e088e015b82228056e05ea015b81808056e060a015b81838056e0592015b84138056e13da015b84438056e10e6015b82138056e0872015b81e68056e079e015b80c38056e031a015b80c78056e0322015b841a8056e10fa015b84418056e10da015b827c8056e0b16015b82bc8056e0aee015b82828056e0a4a015b82ae8147202b3088f00acc225402b303a700acc225c02b3046f00acc0ebc02b3016100acc058c02b3015900adc0f9c02b7043700adc109c02b7042b00adc0b2402b702e300adc0b9c02b702e900adc111c02b7088500adc250c02b703fd00adc0f3402b703cf00adc063c02b7083500adc21b402b704d7035a40566112e015980ac8056e088e015b82208056e07f2015b84138056e1316015b82f78056e1102015b80ad8057603da015d80fd8057603fa015d81ce805761106015d843e8057610e6015d81258057604a2015d829580576110e015d84908057609f2015d83a4805760aea015d82bb805760a9a015d82c18147202b302d100acc0bd402b3030100acc0c1402b3030700acc0e7402b309ed00acc221c02b3087300acc057402b3081700acc056403b7015b00edc248403b7087d00edc220403b704f100edc154c03b7065b00edc15e403b7062f00edc160403b7058b03224058e112e016380ed8058e03c2016380f28058e1102016384418058e1286016382f78058e10fe016381fc8058e088e016382228058e05ea016381808058e060a016381838058e03fe016381008058e13da016384438058e10e60163843e8058e0b1e0163827c8058e0a9e057880b0c225c02c3088f00b0c0ebc02c3089500b0c0e9c02c3046f00b0c119c02c3046d00b0c058402c7042700b1c058c049302490129c0e7404a702d1013e4058608d20161823380586111e016181d38058605c6016181738058605d20161816580586110a016184a180586073a016180ae8058602c2025384908094e0796025382698094e106a06b48124c11a4049304670124c223c049303a70124c0794049301630124c0594049309430124c0e74049303cb0124c092404a702530201c20d4080708850201c1cd40d75027d8236809f608ce027d844b809f6111e027d81d7809f6112a027d81d3809f608de027d8446809f605be027d8201809f6084e027d8136809f604e6027d813d809f604fa06a380f281a8e02c606a3844381a8e110a06a3843681a8e128606a381ce81a8e0d4609ad826b81ae213570a0d04d5c280413570a0704d5c283c135709ff04d5c0cec1415040384468100e111e0403844a8100e074e0403844b8100e08de04038201826ae110209ab82f7826ae10fe09ab81fc826ae088e09ab8234826ae08da09ab81e5826ae02ca04268452c1074114b041f0452c282c114b09e30452c283c114b09eb0452c2804114b09f904f84100e074e040382378100e03b6040382108100e084e0403821a8100e0872040382368100e0632040381e78100e080604468445c222c114b012f0452426a610be09a98426826a610c209a983b982172126f056f049bc1674126f084d049bc214410bd09358508824ce142e0933850d824c6143e07dd851181f6e14560a2683d8c26bc0f6107d984d681ec20faf09ab03d8c086c0f63000304d44002e126e000a83d7c24d4001507ad84998002e0126000b8265824c2000f000b0003c1f74000d07ab800581eae0fb6000683d4c002c0f5307d9000341e9e001607a783eb8001a0f4b07b1000541e8e0f5e000a83d0c1eb40015079f83d58002a0f2b07a9000541e4e0f4e000a83c8c1e940015078f83d18002a0f1b07a1000541e2e0f3e000a83c4c1e540015078783c98002a0f0b0791000541e0e0f1e000a83c0c1e340015077f83c58002a0efb0789000541dee0f0e000a83bcc1e140015077783c18002a0eeb0781000541dce0efe000a83b8c1df40015076f83bd8002a0edb0779000541dae0eee000a83b4c1dd40015076783b98002a0ecb0771000541d8e00160763800181dba0013000b0004c1db400110761800581d860ed6000883afc002c0ebf0769000441d760016075d83b3800220eb7000b03adc1d940011) (ReplayFast.packedGroup 3 0x20300ba4059610120165845580596115e016581fa80596114e016582378059610f6016581c280596115a0165842c8059610ca0165849b805960a060165840e8059602ca018782f68061e1002018784cf8061e03c6018780e38061e041a018782048061e023a0187808a8061e106e018784f68061e129e018783a081d5202cb002100b2c21ec02cb089900b2c04d402cb037b00b2c20ac02cb04a300b2c16ec02cb05ef00b2c265402cb01dd00b2c07ec02cb015f00e94058e08da016382348058e115a016384538058e10b2016384328058e126e016381e68058e079e016380c48058e0326016380ca8058e032e0163841a8058e11320163844e8058e1252016380ac8058e084e016384128058e02ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x165840280596115e0165845680596114e0165843d8059610b20165843280596126e016580ac8059609a20165826b80596090601658490805960a3a016584a1805960a4e0165807180596094a0165809a8059602ca018782c88061e0b2a018784cf8061e03c60104809ac1394026b04e9009ac138c026b0899009ac21d4026b0189009ac04d4030f) (ReplayFast.packedGroup 0 0x1658001805960996))))
def a1 : List (Nat × Nat) := [(3,0x1e60b3), (4,0x1e60a3), (5,0xb0056b), (151,0xfe07e03e01e40f007503981b402d), (154,0x4b8158091047821c0fe071037019c058029), (172,0x4380ec068031015809103e81740b602c), (173,0x24c12402c015e0a2050027412208d04201c40a2010), (174,0xaf051024411e084), (176,0x1a80c105a0284122084), (177,0x24c124087042017f07e03c01d80d406202d015808404001e80dc06c034016c058029), (178,0x130090047421e10e08282f01660a004e825c11c07f03f01f00f007603981ae0d406803341880b405982b015009104682100f406e033816c06602c), (941,0x1e60e7), (942,0x1ce0a3), (943,0x1e60eb), (944,0x1d60a3), (945,0xf207503981c80a2), (946,0x3d41d20e5), (947,0x3a41ca0c5), (948,0x3a41ca0a5), (949,0x3d41da0e5), (950,0x3b41ca0c5), (951,0x3b41ca0a5), (952,0x3d41ca0c5), (953,0x3d41ca0a5), (954,0x39418a0a5), (955,0x3bc1d20e7), (956,0x3dc1d20e7), (957,0x3a41ce0c7), (958,0x3a41ce0a7), (959,0x3dc1de0e7), (960,0x3bc1ce0c7), (961,0x3bc1ce0a7), (962,0x3dc1ce0c7), (963,0x3dc1ce0a7), (964,0x39c18e0a7), (965,0x3bc1da0eb), (966,0x3ec1da0eb), (967,0x3b41d60cb), (968,0x3b41d60ab), (969,0x3ec1de0eb), (970,0x3bc1d60cb), (975,0x3bc1d60ab), (976,0x3ec1d60cb), (977,0x3ec1d60ab), (978,0x3ac1960ab), (979,0x1ea0f3), (980,0x1ee0f3), (981,0x1f60f3), (982,0xaf8567), (983,0xafc569), (984,0xcec661), (1003,0xce465d), (1004,0xce865f), (1005,0x795), (1006,0x781), (1093,0xd505602a014a025), (1106,0x1d08db60ea06d01fc0fa07b), (1176,0x76d), (1177,0x745), (1178,0x731), (1179,0x3800a3), (1236,0x7003640e5), (1237,0x3a11c641d40e6)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4984c7801261332004984d1801260fb2004984da80126137e004984e48012613a6004984ed8012613ca004984f78012613ee004984aa8012613d6004984f18012613e60049845680126115e00498452801261386004984c9801261372004984ce80126114e004984558012608de0049843d80126070a00498374801260eea004983b7801260ed20049842880126026a004980b1801260092004b80ac8012e0096007780b2801de05ea00778180801de060a00778183801de13da00778450801de129e00778275801de0b120077803b806e60a3a01b980dc8073e0de601cf837b8073e0d7a01cf82bd8073e0aee01cf83e08073e0a9e01cf832e817ca0373058900dcc20240373075500dcc1d640373080100dcc15ac0373056100dcc14140373066302bc401de10b200778432801de126e00778388801de0a4a007783aa801de0af6007782bb801de100200778314801de0ca205f28025c000c009704cb0025c012c00ef09ed003bc09b400ef0273003bc09dc00ef08a1003bc227c00ef09b1003bc1a0400ef0699003bc12a400ef04b1003bc120c00ef051d003bc1a8400ef04d3035c4012e0006004b82658012e107a004b8025801de11420077803b806e60e7e01b98138806e6113e01b980c3806e60a3a01b982c9806e60e2201b983ac806e6037201cf82688073e0d6201cf82418073e09ce01cf834481b0a0373000300dcc132c0373080900dcc1ae4037306a100dcc120c037304e700ed4061e09ae0187839a81ad2009700030025c132c009702690025c09ac0097089f0025c26c40097070f0025c1a74009706970025c1a1c009704b10025c120c0097051d0025c134c00970735035a401261156004980b180126114e0049843d80126070a0049845780126115a00498437801260092004b80b28012e04f6004b813c8012e04de004b84f68012e00ee08a08024c000c009304cb0024c21ec009308ab0024c229c009303850024c22bc0093046f0024c21bc009301870024c10e4009303e10024c0f64009303d30024c0654009308ad0024c2164009308650024c24dc009302d10024c0bd4009303010024c0c14009303070024c0b24009309ed0024c22840093094f0024c01dc009302790024c01240097039f0025c0e9400970a0b0025c227c00970a0f0025c012c03730a0300dcc14940373058500dcc27fc037303f500dcc11140373082700dcc15dc037304ef00dcc13d409050049845380126115e004984558012608de004984568012600920426803bc26c400ef0681003bc1c3c0d39004984538012610f60049843780126032a004984578012611560049823780126070a0049845680126009200778025801de0a1600778388801de0a4a007782c2801de1286007783aa801de03ba0077807d801de01fe00778400801de113600778047801de0c9600778403815da009708310025c1474009709390025c1cd4009705810025c012c00ef06b5003bc1d6400ef0805003bc157400ef04d3003bc1bdc00ef0091003bc248400ef007702bd4012613760049812c8012600d200498036801261242004984a18012608fe00498277801260a16004982a6801260b020049848d801261272004982bc801260af600498024806e6039601b98413806e60a5601b980a4806e6088a01b980dc8262a02c708a700b1c22bc02c7046f00b1c21ec02c7038500b1c22b402c7083500b1c059402c702d100b1c0bd402c7030100b1c0b2402c7016300e7c27b4039f08a100e7c21bc039f06c500e7c1b24039f019500e7c26ec039f09b100e7c0f24039f03a500e7c0134039f03d900e7c0f7c039f03e100e7c0964039f006900e7c01b4039f092100e7c250c039f047f00e7c142c039f091b00e7c24e4039f01cb00e7c0b1c039f014900e7c00fc04790165823780596088e016582208059607ea016581fc8059613fe016584c5805961406016582f780596141e016584ca805961416016580e78059603a2016581cf80596079e016581f3805960872016581ce805960596042680b1c0bd402c7030100b1c27b402c706d10450404d600520135848b804d612320135842c804d610ca0135849b804d60252013584ac804d612da013580d3804d612fe013584d5804d613f2013584f8804d613d2013584ef804d61146013584e7804d613aa013584e5804d61382013584db804d60f62013584d2804d61336013584c8804d61312013584be804d612ee013584b2804d612ba013584a9804d6128e0135849e804d60f5e01358496804d6124a0135848f804d6123a01358493804d6124601358497804d61256013583d6804d6127e0135849d804d61292013584a2804d612a2013584ad804d612c6013584b9804d612f6013584c3804d6131e013584cc804d61346013583ec804d6136a013584df804d61392013584e9804d613b6013584f2804d613de013584fb804d612aa013584f5804d613c6013584f9804d6115a01358457804d6114a013584e6804d61386013584dc804d6133a013584d3804d6114e01358455804d608de0135843d804d6070a01358226804d608aa0135822c804d608b601358232804d608d201358235804d602c6013581cf804d6074a01358505804d6113e01358507804d61406013584ff804d607ea0135809a80596106a016581e480596032a016580a280596125201658204805960db60165836b8059613da01658160826c2026b0003009ac132c026b08ab009ac22bc026b03f5009ac227c026b08a7009ac11bc026b087b009ac0e14026b08ad009ac2164026b0865009ac24dc026b0187009ac24a4026b0159009ac0594026b06b9009ac1ad4026b01d3009ac120c026b013500f2c076c03cb051d00f2c24e403cb073500f2c072c03cb09ed00f2c0b14081101db82858076e094a01db839c8076e0b26050880e9c11fc03a706a100e9c246c03a709c500e9c04ec03a7022f01bd40646105a069c80c3c229c030f019500c3c0f24030f027b00c3c09e4030f026f00c3c27b4030f09b100c3c2284030f068100c3c1c3c0d39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7630024c26a4009308630024c212c0093084d0024c1694009305a70024c222c0093084f0024c04a4009309590024c00a4009304890024c245c009309190024c2474009309230024c24ac009307ad0024c24ec009309450024c25440093095b0024c258c009303ef0024c286400930a1d0024c2854009301a70024c16a40093097f0024c04bc009308a30024c229c009308af0024c25b4009309cf0024c25cc0093097b0024c261c0093098f0024c2664009309a30024c1f64009309b50024c26fc009309c90024c274c009309db0024c2794009309ef0024c27dc009300490025c0ebc009703b30025c282c009709ff0025c283c1405004984988012610b20049843280126126e004983b1801261352004984318012610960049801480126109a0049824480126122e0049848c80126109e004980948012612b2004982d380126025e004984b680126034e004982d48012612fe004981f78012614320049850e80126142a004984d58012613f2004984f88012613d2004984ef801260b4a00498445801261146004984e78012613aa004984e5801261382004984db801260f62004984d2801261336004984c8801261312004984be8012612ee004984b28012612ba004984a980126128e0049849e801260f5e0049849680126124a0049848f80126123a0049849380126124600498495801260f5a0049849f801261276004984a480126128a004984a88012612b6004984b18012612e6004984bd80126130e) (ReplayFast.packedGroup 0 0x9309310024c2164009308650024c24dc0093))))
def a2 : List (Nat × Nat) := [(36,0x7f03f01f00f207803a81cc0da), (195,0x7603841a00cd062027412204c), (200,0x1d00d8068032418c0c4)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86100e9c051403a7085700e9c216403a707c700e9c1f1403a707a900e9c1f8c118101d180038074610a201d183d38074610ba01d184308074610be01d1842a80746118601d183218073e000e01cf84288073e0f4e01cf842e8073e10c201cf80a28073e10ae01cf842c8073e0f8e01cf83e18073e0f5601cf83f68230a039b000700e6c2144039b07a700e6c2174039b086100e6c0514039b085700e6c2164039b07c700e6c1f14039b085f00e6c2154039b07a900e6c2304039b062503f14072e126201cb849a8072e126601cb84fc8072e038201cb850a8072e143a01cb80e68072e13fe01cb85038072e141201cb80e58073e142601cf84fe8073e143201cf83948073e0ebe01cf84fa8073e066a0a0a80e6c24c4039b093300e6c0704039b0a1500e6c2874039b033300e6c0cec039b033d00e6c2864039b072900e6c1d7c039b09f500e6c282c039b09fd00e6c284c140901cb849a8072e126601cb81a08072e066e01cb84fc8072e140e01cb85048072e142601cb84fe8072e141601cb8393827d2038309f900e0c280403830a0d00e0c283c03830a0500e0c27f4038301c100e5c1c940397072d00e5c27d403970335050540706141a01c1850380706135601c184ff807060e4e01c18199827d2037309e900dcc27ac037309e100dcc278c037306e504eb406de106601b7812e806de04be01b78150806de059601b784eb806de0dca09e280cdc213c033705ef04284065e0b06019782bf81472032b059700cac163c0a39018f842f8063e10c2018f84258063e06c6085a80c4c02bc0313082300c4c066c0b41016581578059610560165801e8059605160165814a808da02c7021b00b1c024c02c7025d00b1c097c02c702af00b1c017c02c7028b00b1c0a4c003901598426805660bf2015983038056610a20159842e82182028b086500a2c218c10bd014180c78050604f603ca809dc1a0c027704a9034c404e6107a013983aa804e60eae0139838a804e60e62051c809ac063c026b027501e5404be110a012f834f804be0e5e06ba803bc24c400ef0049003bc1b9400ef0859003bc219400ef0937003bc1d8c00ef09a9003bc213c00ef03ef003bc286400ef0a1d003bc285400ef09ab003bc27e400ef09f1003bc27a400ef09df003bc218c00ef084b003bc213400ef05a5003bc169c00ef088b003bc04a400ef0959003bc00a400ef0489003bc245c00ef0919003bc247400ef0923003bc24ac00ef07ad003bc24ec00ef0945003bc254400ef095b003bc258c00ef01a7003bc16a400ef097f003bc1dd400ef076f003bc1da400ef0851003bc228c00ef087b003bc229c00ef08ab003bc22b400ef08af003bc25b400ef09cf003bc0e1400ef046f003bc25cc00ef09d5003bc25ec00ef09cb003bc261c00ef09c1003bc263c00ef09b7003bc266400ef07b1003bc268c00ef09a5003bc1f6400ef099b003bc26d400ef09b9003bc264400ef0993003bc26fc00ef0989003bc272400ef09cd003bc25f400ef09d3003bc25dc00ef09db003bc278400ef0965003bc279400ef09d7003bc257400ef09ef003bc27cc00ef03f7003bc254c00ef0955003bc27dc00ef07df003bc251c00ef093d003bc24fc00ef07af003bc24b400ef092f003bc249400ef091f003bc012c00ef012f003bc282c00ef0a0f003bc280c00ef09ff003bc04d400ef0077009cc10840273089b009cc17bc0273098b009cc070402730139009dc050c027709b1009dc04ec0283083500a0c0504028b037b00a2c08ac028b02a100a2c2284028b040900a2c1b34028b041b00a2c21bc028b019501e44050607ca0141820c80506079e0141821281032027708ab009dc21ec02770385009dc050c027709b1009dc04ec0283014100a2c2714028b069700a2c08ac028b083700a2c0dec028b041902044050e044e0143815c8050e06f60143820c81022028308ab00a0c21ec0283038500a0c26c40283013b00a0c1a5c0283069900a0c20dc0283068500a0c10240283041901bd404ee1156013b843d804ee070a013b8401804ee0276014181bd8050604620141815080506123601418204805060952014182098050610de014180ca8052202770803009dc0e140277037d009dc106402770149009dc102402770195009dc0af402770929009dc12c4127100778455801de115e007781fb801de114e00778237801de088e0077803b804ee05f2013b8184804ee074a013b84f6804ee1142013b844f804ee0d3e013b8362804ee0e5e06ba809ac0e14026b0465009ac11a4026b046b009ac04d402770409009dc072c02770143009dc051402770939009dc0dec027703c9009dc089c02770233009dc20d4027709b1009dc1a74027704b7034c404d608d201358232804d6070a01358150804d605720135815e804d6057e013581bd804d613620135849c804d602820135809d804d607920135848d804d6106a0135825581a5a025f08ab0097c22bc025f03f70097c229c025f046f0097c21ec025f03850097c2164025f08650097c24dc025f039f0097c1074025f00770097c11a4025f046b0097c0f3c025f03cd0097c20d4025f01890097c064c025f01950097c065c025f01450097c2264025f089d0097c24a4025f04090097c0574025f01610097c0ae4025f02bd0097c140c025f09b10097c12c4127100778455801de115e007781fb801de114e00778237801de10f6007781c2801de10b200778432801de126e00778223801de088a0077817c801de061200778186801de061e0077814f801de104e007784f6801de1142007784a7801de025e00778204801de0836007781e7801de079a0077841a801de032a0077803b824a2025f08270097c21ec025f01b70097c071c025f01cb0097c0734025f01430097c262c025f089d0097c24e4025f05970097c148c025f05770097c1844025f04f50097c13e40b7100778275801de0b12007782bb801de0af2007782a8801de0e160077828e801de0a7207588025c0ebc009703b30025c282c009709ff0025c283c1405) (ReplayFast.packedGroup 4 0xe380038038e10a200e383d38038e10ba00e384308038e028a00e3842b8038e04ee00e3842f8038e10a600e3823b8038e107a00e3843b8038e10f200e380048038e12b200e3845e8038e0d5a00e384e78038e03ca00e384e98038e139200e384df8038e136a00e383ec8038e134600e384cc8038e131e00e384c28038e12fa00e384ba8038e12d200e384af8038e12ae00e384a58038e10d600e384348038e122e00e3848c8038e123a00e384918038e125600e383d68038e10aa00e3849f8038e128200e384a68038e0f5e00e384a18038e125a00e381708038e03be00e384938038e124200e380718047e020a011f818f8047e062e011f81898047e1076011f81798047e0582011f82bb8047e1176011f835e8047e0cc201d2808ec21e4023b0009008ec2564023b08bd008ec1ab4023b09cf008ec0794023b09d3008ec2724023b09bf008ec26d4023b07d9008ec268c023b0999008ec263c023b0985008ec25f4023b0975008ec25a4023b095f008ec255c023b086b008ec21a4023b0917008ec2464023b091d008ec248c023b092b008ec1eb4023b0007008ec2144023b07a7008ec2174023b0861008ec217c023b0853008ec0474023f011f00fdc250c03f7093900fdc2534127d01e583ad80796039601e584f88079613d201e58002807960dce01e584ed8079613c201e584f58079613ae01e581428278a03bb080d02a44076e09ba01db82688141203a7000700e9c214403a707a700e9c217403a7))
def a3 : List (Nat × Nat) := [(37,0x1d08e2e0ea07301fc0e206f), (59,0x7f03f01f00f207803a81cc02c), (113,0x10c83cc1a00c6050027012c08e04501840b6049016808003c00c), (142,0xf304e02600c2021), (151,0xec070836c1a00cf06202a0098028), (154,0x17007802000e206e036013405a011), (156,0x2000e106f036c1a80d006482d0140084), (157,0x74034019e0c9062024410e048), (160,0x17007802000e206e036018405a011), (161,0x7c039810007903b01b80d006702b8124070026), (162,0x3e01a4), (172,0x34a0b5), (177,0x53819c07203701780b4054028013c04401b00b803800c004), (178,0x1c80cc05a02a012008e017), (196,0xf20598288076035), (199,0x700364065), (202,0x1c20d406082d0142084), (203,0x1a80c105a028413e084), (205,0x6cc1760b7), (219,0x4b42560a701b80bc05d02c814009e00e), (220,0x6f036d9b1c0b4056), (224,0xe84705), (229,0xe0a0e6), (230,0x7983bc152078), (231,0x7983bc17807c), (232,0x7983bc13a07c), (233,0x7983bc170078), (237,0x6803341600a004f8244116010), (238,0xda05d027013608a), (242,0xd8e0f3)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b70071c224401c702710071c064c01c703870071c038c023b051d008ec1354023b055d008ec22a4023b057d008ec0ea4023b0827008ec192c023b0651008ec1954023b0659008ec22d4023b08b3008ec22c4023b08c5008ec055c023b0131008ec11c4023b03b7008ec05e4023b03db01e84038e116e00e380038038e10a200e383d38038e10ba00e384308038e028a00e3842b8038e112200e381c38038e117200e381388038e10ee00e384028038e10be00e3842a8038e10a600e3842c8038e10d600e380578038e0a2a00e380e28038e09b600e38071804760c1a011d8433804760bae011d82f08047603de011d8333804760caa011d832c80476023a01fd8458807f6076e08c480f7c21dc03df000700f7c1eac03df000500f7c15f403df080d00f7c152403df0823031940476000e011d8428804760f4e011d842e8047610c2011d80a28047610ae011d842f8047610a6011d8448804760326011d842a804760f56011d833b804760ca2011d832c804761166011d846280476037a011d823880476028e011d81ec8047607a2011d81d2804760fda08c28071c145401c701c50071c22dc01c700070071c214401c707a70071c217401c708610071c051401c708570071c224401c703870071c217c01c708530071c064c01c708770071c215401c708590071c1eac01c7075b0071c1ca401c700050071c188401c706230071c19c401c706610071c186401c7079d0071c15f401c708b30071c203401c705490071c208c01c706330071c205c01c705c90071c177401c708b10071c1f5401c701ef0071c04c401c708430071c052401c7018300bc40386000600e182658038610ee00e18404803860a0600e1840180386100a00e180038038610a200e183d38038610ba00e184308038610be00e1842a8038610a600e180a28038610b200e1842b8038610d600e183d580386001200e183568038603b600e1826c8038609ae00e1824180386115200e1825480386094e00e1825280386092600e1824780386031a00e1845b80386112200e1828e80386070e00e180578038601c200e3845f8038e0ffa00e3807180476118a011d823880476023a01fd841d807f60e8a01fd845d807f6076a01fd808f807f6038a01fd8306807f60c4201fd830c807f6118201fd8459807f607f201fd80f9807f6087e01fd8234807f604d601fd81e8807f6075601fd81d3807f60fda08c280e2c21dc038b000700e2c2144038b07a700e2c2174038b086100e2c217c038b085500e2c214c038b000500e2c18d4038b065f00e2c07740af9011f80038047e10a2011f83d38047e10ba011f84308047e10be011f842a8047e10a6011f80a28047e10b2011f842b8047e10d6011f80048047e0e52011f8433816b2023b0877008ec001c023b0851008ec1e9c023b085d008ec2184023b085f008ec2154023b0005008ec15dc023b057b008ec192c023b080d02a44038e0cb200e383a3815da01c308910070c22dc01c308310070c21dc01c308790070c002401c309590070c22f401c306ad0070c273c01c301e50070c274c01c309c90070c26fc01c309b50070c1f6401c309a30070c266401c3098f0070c261401c3097d0070c25d401c309690070c257c01c309570070c252c01c3086b0070c21a401c309170070c246401c3091d0070c248c01c3092b0070c1eb401c300070070c214401c307a70070c217401c308610070c217c01c308550070c214c01c301450070c215c01c3075b0070c072c01c309f10070c001401c306e70070c20f401c304770070c09dc01c3011d0070c038c01c309e30070c27ac01c3011f0070c24e401c3093f0070c250401c309470070c253401c307af0070c254c01c309430070c24b401c3095d0070c077c01c309270070c259401c309210070c25c401c3097b0070c260401c3098d0070c265c01c309a10070c1f5c01c309b30070c26f401c309c70070c274401c309dd0070c275c01c302b50070c04b401c303130070c0c7c01c301050070c203401c300e100e2c15f4038b064b045a404b6000e012d8428804b60f4e012d842e804b610c2012d842f804b610aa012d80a2804b610b2012d83d5804b61072012d8177804b61186012d83fc804b60f6607ee808fc0474023f08b7008fc001c023f0851008fc1e9c023f085d008fc2184023f0145008fc215c023f0277008fc217c023f0853008fc11dc023f083d008fc0e1c023f0877008fc21ac023f0869008fc245c023f0919008fc2474023f0923008fc24ac023f07ad008fc24ec023f0855008fc21e4023f0009008fc2564023f08bd008fc1ab4023f09cf008fc1b9c023f0095008fc0714023f02c3008fc250c023f0949008fc254c023f095d008fc2594023f0971008fc25ec023f0981008fc2634023f0997008fc2684023f07d7008fc26cc023f09bd008fc271c023f09d1008fc2774023f09d7008fc047c025b03150096c20ec025b02f90096c15dc025b065904624047e063a011f81968047e01b2011f8157808f201c704cb0071c000c01c7011d0071c22dc01c700070071c214401c707a70071c217401c708610071c051401c708570071c09dc01c7085f0071c214c01c704770071c224401c703870071c063401c700090071c21ac01c704830071c008401c708bd0071c21e401c708690071c0a4401c702850071c038c023f0939008fc0714023f02c3008fc07ec023f0323008fc0cb4023f011f0096c051c025b01490096c08f4025b023b0096c04b403fb037300fec20a403fb021d00fec08e403fb035300fec08d403fb03b101a3407ee107a01fb8189807ee05920314808fc22dc023f02c3008fc001c023f0851008fc1e9c023f085d008fc2184023f085f008fc214c023f0891008fc0714023f0145008fc215c023f0277008fc11dc023f0387008fc0634023f08bd008fc21e4023f0869008fc0a44023f0323008fc0cb4023f03e3008fc051c023f0149008fc08f4023f023b008fc0f44023f035f008fc0de4023f0829008fc0e84023f021d008fc0d4c068d) (ReplayFast.packedGroup 3 0x45300e2c10fc038b03f900e2c1f8c1181011d80038047610a2011d83d38047610ba011d843080476028a011d842b804760752011d842f8047610a6011d80c68047610ee011d842a80476095e011d8258804760a6a011d844880476116e011d82be80476070e011d813880476104e011d8325804760ca2011d832a804760cb2011d845a804761166011d845880476118a011d80ab804760262011d823880476076e011d80bc8047607b603d08071c038401c708b90071c21dc01c708090071c140c01c708030071c001c01c708510071c1e9c01c7085d0071c218401c7085f0071c215401c708530071c051401c708570071c21ac01c706ad0071c11fc01c704a90071c129c01c704a50071c123c01c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x85f00b6c214c02db08a900b6c063402db087700b6c215402db085900b6c1ea402db057d00b6c15ec02db082700b6c199c02db065f00b6c198402db064b00b6c194402db065500b6c196402db083b00b6c183402db08b500b6c22cc02db08b100b6c231402db086700b6c047c02db01d500b6c055c02db047100b6c0edc02db016d00e2c1704038b) (ReplayFast.packedGroup 1 0x2db00af00b6c001c02db085100b6c1e9c02db085d00b6c218402db014500b6c215c02db))))
def a4 : List (Nat × Nat) := [(112,0xf306803341600a0048823811a01e), (113,0xf306802c0140091047023410e01e), (142,0x1e60a004d026412208e044813405a01e), (143,0x7982b01500a5), (150,0xf306681840ba01d), (182,0x1e60b50560280134096047022403c00c), (253,0x58010006102d81600a0020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86100b8c217c02e3085300b8c075c03cd016f8003805be0f52016f8309822ca011300030044c132c0113086b0044c21a4011309170044c2464011308790044c0024011309590044c22f4011306ad0044c273c011301e50044c274c011309c90044c26fc011309b50044c1f64011309a30044c26640113098f0044c26140113097d0044c25d4011309690044c257c011309570044c07fc011307af0044c24b4011309250044c247c011306e70044c203c0113050f0044c038c011308050044c001c011308510044c1e9c0113085d0044c21840113085f0044c2154011307a90044c1d6c011304830044c1344011304bb0044c12e4011304bd0044c133c011308b90044c246c0113008900b7c00ec02df00b700b7c22cc02df061900b7c047402df064f00b7c184c02df01c502dc4022610d60089843480226122e0089848c8022610f2008980048022612b20089845e802260d5a008984e78022603ca008984e9802261392008984df80226136a008983ec802261346008984cc80226131e008984c28022612fa008984ba8022612d2008984af8022612ae008980ff802260f5e0089849680226124a0089848f802261236008980038022610a2008983d38022610ba0089843080226028a0089842b802261152008981d48022610be0089842980226031a0089837380226101e008982878022601c60089828a80226015e0089840180226123a00898491802261256008983d68022612760089842a8022610b2008983ad802260396008984f8802260f520089800280226039a00898413802260cce0089832f802260cc2008983068022610ce0089808f802260b820089825980226116e00898138802260402008980ea8022602ce008980b78022602e2008981218022603ce008984a1802261292008984a68022612a60089849f8022612ba0089849c8022612ca0089808b8022612e2008984bd802261302008984c680226132e008984d0802260fae008984d980226137a008984e38022613a2008980448080e01d2020384f18080e13d6020384ee8080e13ae0203815d8080e04520203811e8080e0706020383f1823020113080f0044c001c011308510044c1e9c0113085d0044c2184011301450044c21640113010b0044c043c0113083b0044c0224040700870101c22ec040706bf0101c1efc116101e780038079e10a201e783d38079e10ba01e784308079e10be01e784298079e022a01e780f38080e01ba01048100c001c040307ab0100c18b4116901e780038079e10a201e783d38079e10ba01e784308079e10be01e784298079e10aa01e7832f8079e0cce01e783d58079e107201e781788079e0fd608c280e6c21ac039b086900e6c245c039b091900e6c21e4039b000900e6c2564039b08bd00e6c1ab4039b09cf00e6c0794039b09d300e6c2724039b09bf00e6c26d4039b07d900e6c268c039b099900e6c263c039b098500e6c25f4039b097500e6c25a4039b095f00e6c255c039b01ff00e6c1ebc039b092d00e6c2494039b091f00e6c246c039b000700e6c2144039b07a700e6c2174039b086100e6c0514039b085700e6c22a4039b03a900e6c200c039b085f00e6c214c039b011d00e6c07f4039b08b300e6c079c039b01e900e6c12cc039b08b700e6c09c4039b01cd0100c204c0403013d0100c05b4116101ff828a807fe0a1e01ff84a5807fe127a01ff84a0807fe129a01ff849c807fe012a094280e6c22cc039b000700e6c2144039b07a700e6c2174039b086100e6c0514039b085700e6c217c039b085300e6c22a4039b018d00e6c2164039b017900e6c206c039b05e700e6c210c039b07bd00e6c073403ff08c500ffc11d403ff038300ffc06fc03ff03f900ffc0f4403ff03dd00dd405e6000e01798428805e60f4e0179842e805e610c20179842f805e610a601798454805e603aa017980a2805e610ae017980c6805e610aa0179842c805e60f56017983d4805e61162017980ab805e602d2017980c2805e602f201ff8421807fe076e01ff8462807fe0fee07f280fec001c03fb07ab00fec18ac116901e98459807a6112201e980f7807a6115201e98003807a610a201e983d3807a610ba01e98430807a610be01e98429807a603aa01e880f7c204c03df013100f7c05b4116101e98448807a6000e01e98428807a60f4e01e9842e807a610c201e9842f807a610a601e98459807a6037a01e980a2807a610ae01e98454807a6031a01e9842c807a6001201e983ad807a60b6e01e980b6807a6116201e980ab807a602d201e980b9807a6030a01e980a4807a6077a017880b6c206c0bd5011d80038047610a2011d83d38047610ba011d84308047610be011d842a804760f52011d840f804760c3206148071c202c01c7048f029740386000600e1826580386101200e1828180386100600e1840280386000e00e18428803860f4e00e1842e8038610c200e1842f8038610aa00e1842980386028a00e1842c8038610ae00e18435803860f5200e18004803860eb600e18373803860d5a00e1843b8038601c200e3845c8038e01c6011d8241804760976011d825c80476099e011d8266804761152011d80c680476023a016d828e805b6015e016d80b6807a6101601e98290807a6103e01e9830c807a60ca201e9830b807a60af201e98409807a6107601e980e2807a6112201e9808f807a60b7201e98306807a6103601e9831a807a60c7a01e982f3807a6116a01e98461807a6108601e980e9807a60f7a01e98239807a6070a01e980e3807a6118a01e980a4807a6084201e980f6807a608a2044080e2c204c038b000700e2c2144038b07a700e2c2174038b086100e2c217c038b085500e2c1864038b00af00e2c22e4038b014500e2c215c038b08a900e2c0ea4038b085300e2c0634038b085900e2c1d7c038b072900e2c16fc038b05bd00e2c16bc038b060d00e2c22c4038b063500e2c18f4038b063f00e2c19b4038b08b500e2c1ee4038b01e900e2c055c038b07d500e2c05a4038b084300e2c061402f1) (ReplayFast.packedGroup 3 0x97d005ac25d4016b0969005ac257c016b0957005ac07fc016b07af005ac24b4016b0927005ac2484016b0515005ac143c016b00af005ac2014016b0923005ac24ac016b07ad005ac2154016b0859005ac1ea4016b0667005ac197c016b0661005ac1834016b0867005ac047c016b05d7005ac1364016b08b9005ac05bc016b01bd005ac051c016b0151005ac054c016b00db005ac250c016b094d005ac24fc016b0939005ac02d4022f011700e2c0364038b083700e2c0b1c038b07e104604036e000e00db84288036e0f4e00db842e8036e10c200db842f8036e10a600db842a8036e0cbe00db84078036e000a00db80b88036e01b601c582ab8080202e3000700b8c214402e307a700b8c217402e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x851005ac1e9c016b085d005ac2184016b0145005ac215c016b085f005ac214c016b0891005ac064c016b0387005ac21ac016b0869005ac245c016b0919005ac2474016b0879005ac0024016b0959005ac22f4016b06ad005ac273c016b01e5005ac274c016b09c9005ac26fc016b09b5005ac1f64016b09a3005ac2664016b098f005ac2614016b) (ReplayFast.packedGroup 0 0x5ac001c016b))))
def a5 : List (Nat × Nat) := [(68,0x1e60d005a82c012208e046822410c01f), (90,0x7982fc16a0a8053025812208d045012403e008), (112,0x7983401600a0048823811a01e), (113,0xd604f026012e089), (142,0xf305f02dc16a096), (182,0x17c0b005782a814c08e), (183,0xf305c029812c036), (184,0x11c07982fc13804d01d807c03a00c), (188,0xf305f02b815806c01f00ec04c00c), (244,0x1e60be05b02c01580aa054023810c06c01f00ec018008), (247,0x7982f81600aa04700dc052027), (254,0xf305f02a813403a), (255,0x16a0afe0b5), (256,0xf305e02a813403a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ad00b8c20a40c11015380038054e10a2015383d38054e10ba015384308054e10be0153842a8054e10d6015383568054e0c4e015383108147201c300070070c214401c307a70070c217401c308610070c051401c308590070c1eac01c308c30070c1ed40fd900db80038036e10a200db83d38036e10ba00db84308036e028a00db842c8036e10ae00db83d58036e075a00db81d28036e0fda08c28059c001c016708510059c1e9c0167085d0059c21840167085f0059c214c016701450059c215c016708b10059c062c016707ab0059c22a40167012b0059c0804016701d50059c055c016701770059c0614016701690059c0eac016703a70059c1fb4118500858265802160006008580038021610a2008583d38021610ba0085843080216028a0085842b802160012008584358021602ba00858458802160942008582418021609ce0085845d8021607720085842f8021610a6008582718021610ee008580fa8021603160085840380216100a0085826a8021609ae008584548021602560085845c802160752008581008021603aa008580ab8021602d2008580c2805da00c700030031c132c00c708050031c202400c700070031c214400c707a70031c217400c708610031c217c00c708550031c214c00c701450031c215c00c7086b0031c1ea400c700090031c1b9c00c705030031c200c00c700e10031c203c00c700630042c02140167050b0059c1354016704d70059c13340167055d0059c15a4016700e30059c22a4016708b90059c120c016703a90059c12a4016704a70059c1244016708b70059c2244016703870059c09c4016700b3006dc22cc01b7016f006dc19840c1d00b38095802ce040200b38448802ce000e00b38428802ce0f4e00b3842e802ce10c200b380a2802ce10ae00b3842f802ce10a600b38454802ce031a00b3842a802ce03e200b380de802ce016600db80a48036e01b6015383308054e02da01788095c001c025708510095c1e9c0257085d0095c21840257085f0095c2154025707ab0095c00240257075f0095c205c025705d30095c1744025708230095c19240c6100b38003802ce10a200b383d3802ce10ba00b38430802ce028a00b3842b802ce10be00b38429802ce115200b380c6802ce10aa00b383d5802ce001200b383af802ce026200b38458802ce0166012b840b804ae0ba2012b8411804ae0c9206308059c04c4016708b10059c001c016708510059c1e9c0167085d0059c21840167085f0059c2154016708530059c0514016708570059c0804016701ef0059c17a4016706610059c195c016708430059c0744016701d30059c2314016704730059c1084016703f90059c0f4401670469022240216000600858265802160436008580498021610060085840280216000e00858428802160f4e0085842e8021610c20085842f8021610aa0085842980216028a0085842c8021610ae0085845e8021610f2008584358021610d200858004802160d5a0085828e8021601560085825780216096200858252802160a820085829a8021611220085845b802160906008580c980216070e008580118021609a20085825d80216097200858267802161172008584548021604e2008581d480216010a00b38413802ce0cbe00b38100802ce011200b3840f802ce037a00b3805a802ce01b600b380a3802ce029200b38095802ce026e00b38098802ce003a00b38458802ce0bd200b380598054e0cae015384218054e0f7e015380e98054e039e015380548054e118a0153845d8054e07f2015382108054e02e2015381888054e089a043c806dc001c01b70851006dc1e9c01b7085d006dc218401b7085f006dc214c01b708a9006dc075401b70145006dc215c01b70173006dc0f6401b70169006dc055c01b708b1006dc17a401b70843006dc074c01b7047501e8402d6001200b583ad802d6102605b68044c001c011308510044c1e9c0113085d0044c21840113085f0044c2154011300090044c1d6c011308b30044c05bc0113064f0044c204c0b71008580038021610a2008583d38021610ba008584308021610be00858429802160f52008580fe8021603d6008580f480216103e06148031c203c00c708030031c201400c708790031c002400c709590031c22f400c706ad0031c273c00c701e50031c274c00c709c90031c26fc00c709b50031c1f6400c709a30031c266400c7098f0031c261400c7097d0031c25d400c709690031c257c00c709570031c001c00c708510031c1e9c00c7085d0031c218400c7085f0031c214c00c701450031c216400c708570031c21ac00c708690031c245c00c709190031c247400c7075f0031c001400c706e70031c143c00c705150031c038c00c701ff0031c1ebc00c7092d0031c249c00c700890031c11fc00c704a90031c129c00c704910031c248400c708b70031c224400c703870031c064c00c700b50031c047400c708b30031c07c400c701bd0031c045c00c701510031c208c00c700e50031c036c00c701490031c04c400c701ef0031c22c400c705e50031c205c00c708430031c1ef400c707bf0031c174400c708c50031c22ec00c704d90031c176c00c704710031c0c4400c700850031c22e400c701cf0031c091c00c704210031c018c02a7044902204036e000e00db84288036e0f4e00db842e8036e10c200db80a28036e10ae00db842f8036e10a600db80c98036e070e00db80048036e0ebe00db80c18036e07b200db806d8054e102e015382e88054e0b9e0153826c8054e0bb60153840d8054e1172015382f28054e04e2015384218054e039e015382398054e074a03d080a8c001c02a3085100a8c1e9c02a3085d00a8c218402a3085f00a8c215402a307ab00a8c22d402a3063503184045e101a0556806dc001c01b70851006dc1e9c01b7085d006dc218401b7085f006dc214c01b701f1006dc051401b70857006dc064c01b7080f006dc001401b7016d006dc07bc01b708b1006dc020c01b7017b006dc057c01b7005d006dc155c03f9) (ReplayFast.packedGroup 4 0x9a30042c2664010b098f0042c2614010b097d0042c25d4010b09690042c257c010b09570042c21a4010b09170042c2464010b091d0042c0a44010b0085006ec073401bb04d9006ec22e401bb01c5006ec0f5401bb03d7006ec0f6c01bb0177006ec205c01bb0201006ec057c01bb0921006ec007401bb0927006ec0a4c01bb092d006ec1ebc01bb093d006ec253401bb0943006ec045401bb01d7006ec0374021f01050087c043c03a3010900e8c0b9403a302ab014540736000e01cd8428807360f4e01cd842e8073610c201cd80a28073610ae01cd845880736077201cd842f8073610a601cd80fa80736031601cd842a8073610b201cd845480736025601cd805980736040201cd83fb807360ff201cd83ff8073602ae01cd846280736118601cd80bb80736062201cd82108073608aa044080e2c2014038b000700e2c2144038b07a700e2c2174038b086100e2c217c038b085500e2c0514038b085900e2c215c038b086b00e2c20c4038b026900e2c136c038b017100e2c05cc038b01c500e6c0f44039b03a500e6c036c039b07f9046140716000e01c58428807160f4e01c5842e8071610c201c5842f8071610aa01c5842980716028a01c5842b80716042201c582398038202e7000700b9c214402e707a700b9c217402e7086100b9c217c02e7085500b9c051402e7085700b9c20fc02e7017300e2c0e1c038b038300e2c2244038b08c100e2c18940b890173834c822da02e3086b00b8c1ca402e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90042c21ac010b015d0042c22c4010b04a10042c120c010b04e70042c22ec010b03b90042c217c010b08530042c138c010b08770042c07d4010b018b0042c125c010b04990042c0084010b04fb0042c201c010b08050042c21e4010b09590042c22f4010b06ad0042c273c010b01e50042c274c010b09c90042c26fc010b09b50042c1f64010b) (ReplayFast.packedGroup 1 0x42c132c010b00030042c086c010b00930042c001c010b08510042c1e9c010b085d0042c2184010b01450042c215c010b))))
def a6 : List (Nat × Nat) := [(49,0x3cc1a00b0050024411c08d), (66,0x7983401780b004d024411e08d), (68,0x3cc17e0b8054025810c036), (89,0x4001e60bc05702b013408a03700f801c00c), (90,0xf305b02a014e086), (109,0x10007982f00da04d), (112,0x10007982f015a07c), (139,0xda04f027013608a), (149,0x1e60bc05602ac13408a), (168,0xf305f02d413403a), (169,0x7c83cc17209c), (184,0x3cc1980c5), (185,0x79834018c0c40580298110069)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83842e8020e10c20083842f8020e10aa008380b08020e03fe008383d78020e125a008384928020e123e008380a28020e10b20083842b8020e10a6008383358020e0cde008380578020e0c1a008384338020e0b320083845f8020e08ee008382c38020e10ee008383328020e0ce6008382c68020e0b22008384088020e00c6008384048020e0dce008382838020e1006008380718020e023a008384598020e03e2008380418021e11520087808f8021e031a008782538021e0b82008782de8021e00060087848d8021e01ba008780b68021e11620087809e8021e010e014d80a38053603aa014d80ab805360256014d842080536074e014d80e781f52028f000700a3c2144028f07a700a3c2174028f086100a3c217c028f085500a3c214c028f066b00a3c1994028f07ab00a3c18cc1169012b80bd804ae030a016a806ec001c01bb0851006ec1e9c01bb085d006ec218401bb0145006ec215c01bb085f006ec214c01bb08a9006ec063401bb0859006ec002401bb075f006ec205c01bb04c5006ec054401bb0823006ec075401bb05d5006ec206c01bb05e5006ec210c01bb07bd006ec074c01bb01cf006ec231401bb01bf006ec108401bb03f9006ec083c01bb045b02224020e10ee008380038020e10a2008383d38020e10ba008384308020e10be008384298020e03e2008380a28020e10b20083842b8020e10aa008380578020e0c1a008384338020e01c2008382d18020e1122008380c98020e037a00838041803760bb200dd80598037603b200dd810780376042a00dd80a380376107e00dd81c28037603a607d48059c0014016708b50059c0544016705cb008b4020e000e008384288020e0f4e0083842e8020e10c20083842f8020e10a6008384488020e037a008380a28020e10ae008380c98020e0f56008380f78020e029a0083810a8020e041e008380ec8020e0c6608b48031c21e400c700090031c256400c708bd0031c1ab400c709cf0031c079400c709d30031c272400c709bf0031c26d400c707d90031c268c00c709990031c263c00c709850031c25f400c709750031c25a400c7095f0031c255c00c700070031c214400c707a70031c217400c708610031c217c00c708550031c214c00c701450031c216400c708570031c21ac00c708690031c245c00c709190031c247400c700050031c201400c700630041c2044010701610041c16440107058d0041c19cc010706650041c161c0107066b0041c19bc010705990041c13f4010700af0041c07fc010708770041c22fc0107060d0041c1ebc010704770041c219c0107092d0041c2444010709250041c249c010700930041c247c0107090f0041c24340107090b0041c2424010700850041c0544010701eb0041c23a4010700dd0041c2484010700e50041c233c010700b30041c1364010700e10041c175c010705e10041c168c010708b90041c211c010703a50041c0764010702eb0041c2414010708910041c09cc0107073d0041c2394010708fb0041c241c010708f30041c240c010709010041c23fc010708fd0041c23e4010708f70041c23d4010708f10041c23bc010708ed0041c23ac010708e70041c238c010708e10041c064c010708dd0041c237c0107012b0041c020c03a3015f00e8c231c03a308d900e8c232403a308db00e8c232c03a308d700e8c233403a308d500e8c234c11a1012b8448804ae000e012b8428804ae0f4e012b842e804ae10c2012b842f804ae10a6012b80a2804ae10ae012b8458804ae0bce012b80b6804ae1086012b80e9804ae1026012b80e3804ae070a012b80a5804ae07b203d08059c00240167086b0059c000c0167012b0059c047c016700b300e8c22c403a305b100b6402ce000e00b38428802ce0f4e00b3842e802ce10c200b380a2802ce10ae00b383d5802ce0f5200b3840d802ce010600b3805980746108601d181db807460fe608c480e6c28ac145101c583ed8289202f307dd0510405ce12620a1c808ac24cc14250093848a8244a000704cb0001c000c0905001d8049800760436001c806ec21dc01bb0007006ec214401bb07a7006ec217401bb0861006ec217c01bb0853006ec07ac01bb0145006ec216401bb0857006ec215401bb0867006ec201401bb06e7006ec11fc01bb04d1006ec12ec01bb04cf006ec246c01bb08b9006ec22a401bb011f006ec036c01bb018d006ec075401bb0167006ec085c01bb020f006ec0374022b016d008ac22c4022b0179008ac00ec022b013d008ac14bc02dd00dd80038037610a200dd83d38037610ba00dd84308037610be00dd842980376102600dd80bc80376103600dd82d7803760bce00dd845980376037e01d28042c12e4022d006380018018e0996006384358018e0012006380028018e00c6008582508021609060085827180216010a00dd82ae8045a010b04cb0042c000c010b00070042c2144010b07a70042c2174010b08610042c0514010b08570042c0024010b086b0042c018c010b015d0042c22c4010b04a10042c120c010b04e70042c22ec010b03b90042c217c010b08530042c138c010b08770042c07d4010b018b0042c1254010b04970042c1264010b04fb0042c201c010b08050042c2154010b08590042c1eac010b06ad0042c021401bb0669006ec19b401bb0825006ec197c01bb0569006ec05bc01bb00dd008ac1364022b08a9008ac043c022b0177008ac0614022b0327008ac05a4022b03ab008ac0f0c022b03c5008ac0e9c022b08c3008ac18f4022b07ef008ac1474022b0733008ac02ac022b054b008ac22fc022b0837008ac046c022b02fd018a4043e102e010f80ab807f201bb0569006ec001c01bb0851006ec1e9c01bb085d006ec218401bb085f006ec214c01bb0855006ec19a401bb0145006ec215c01bb08b1006ec0ee401bb018b006ec201401bb086b006ec22e401bb04db006ec05c401bb0269006ec177c01bb0641006ec05cc01bb08c3006ec11cc01bb03a5006ec0f4401bb03db006ec05d401bb0131006ec171c1121) (ReplayFast.packedGroup 3 0x16b80c5805ae100e016b842a805ae0cca016b8408805ae0982016b825f805ae028e016b8087805ae03aa016b80438083a029b080b00a6c12540a5d00dd80038037610a200dd83d38037610ba00dd84308037610be00dd842a8037610a600dd8337803760ce600dd80a28037610b200dd83d480376118200dd83cc81f8a010f08590043c215c010f02170043c0864010f016b0043c0eec02ed008384358020e10d20083848b8020e12320083843c8020e0012008384ac8020e117a008383568020e139e008380f28020e13a6008384e48020e137e008384da8020e0fb2008384d18020e1332008384c78020e130a008384be8020e12ea008384b48020e12be008384ab8020e000e008384288020e0f4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8070043c2164010f08550043c19ac010f066f0043c02bc010f060d0043c219c010f06650043c2044010f00050043c22a4010f011f0043c0374010f01bf0043c05ac010f01170043c0544010f010f0043c0754010f00870107405ae1152016b8003805ae10a2016b83d3805ae10ba016b8430805ae10be016b8429805ae028a016b842b805ae1162) (ReplayFast.packedGroup 1 0x43c001c010f08510043c1e9c010f085d0043c2184010f085f0043c214c010f08770043c22c4010f01f50043c0514010f08570043c062c010f))))
def a7 : List (Nat × Nat) := [(1,0x51022810c084), (14,0x102011002800c004), (49,0xf306802c012208d), (65,0x1e60d0058028412208e), (66,0xda04f027013608d), (67,0x1e60b505702b014209e04e023c100037), (73,0x9fe281), (89,0x7982f816a0ad055827813803a), (138,0xe5e26b), (149,0x5702b00d803e01e00c005e02d015009804800e), (163,0x7982a814203a), (166,0xd604f026012e08f), (185,0xeae273), (188,0xed6279), (226,0xefe27d), (230,0xf2627f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb83e98036e0dba00db845c8036e0dc600db845f8036e023600db83698036e0f9200db80878036e117600db806e8036e10be00db84298036e08ee00db83708036e116e00db841a8036e10aa00db818c8036e082e00db806d80546104201518312805460c3601518460805461166015181c18054607f20408806dc018c01b70007006dc214401b707a7006dc217401b70861006dc051401b70859006dc1b8401b708b7006dc217c01b70853006dc215c01b706e3006dc22fc01b70477006dc1b4c01b707c9006dc1f4c01b7010f006dc22ec01b703b5006dc1f3c01b706dd006dc22e401b7011b006dc052c01b703a5006dc054401b703e3006dc205401b700dd006dc036c02d707d100b5c20d402d7085500b5c21ac02d706ad00b5c047c02d7067700b5c0e0c02d7016100b5c13fc02d703d100b5c170c02d7018d00b5c168c11510151821a8054607c60151842380546106a015180038054610a2015183d38054610ba015184308054610be0151842a8054610a6015180a28054610ae01518412805460cd20151821380546023e015182108054607060151845a8054607a20151831b80546031a08a880a5c22e4029708bf00a5c046c0297000700a5c2144029707a700a5c21740297086100a5c217c0297085500a5c1eac0297000500a5c1ab4029708c300a5c1fb4029707ef00a5c190c0e75011b83d58046e0f4e011b841c8046e05d6011b83f78230a01b70007006dc214401b707a7006dc217401b70861006dc217c01b70853006dc051401b70857006dc22fc01b70477006dc216401b707d3006dc1f4401b70835006dc215401b707ab006dc197c01b70661006dc036c0237011b00a5c047c0297038300a5c052c02a3031900a8c20e402a302eb00a8c1fac1185014b84138052e1092014b80038052e10a2014b83d38052e10ba014b84308052e10be014b842a8052e10a6014b80a28052e10ae014b81f18052e08c6014b821f8052e07f2014b81e88052e1166014b80c58052e0c9e08b0808fc001c023f0851008fc1e9c023f085d008fc2184023f0145008fc215c023f0859008fc1f4c023f07d1008fc1ea4023f07e304604046e0f52011b83d38046e106e011b81608046e0fce08c08087c22ec021f08bf0087c0374021f00070087c2144021f07a70087c2174021f08610087c217c021f08550087c1eac021f07a90087c0014021f06e70087c2314021f07f30087c1fd4021f065903a7403760f5600dd83d480376107600dd817d803760fea08c48043c203c0af9008384058148200c708090031c001c00c708510031c1e9c00c7085d0031c218400c7085f0031c215400c708530031c051400c708570031c21ac00c708690031c245c00c709190031c1ea400c700090031c1b9c00c700630041c020c010f05010043c1414010f048d0043c201c010f015d0043c000c010f08b10043c1374010f04e10043c062c010f08770043c22ec010f01f50043c0ee4010f0087006ec12cc01bb04af006ec0374021f08b70087c038c021f00af0087c22cc021f026b0087c1ebc021f061b0087c24b4021f06150087c05bc021f09250087c194c021f08130087c247c021f08c50087c05d4021f091b0087c0c44021f02650087c089404b9008780038021e10a2008783d38021e10ba008784308021e028a0087842b8021e11620087845d8021e07720087842f8021e10a60087843b8021e03ea008780c58021e10060087842a8021e10b2008783d48021e1122008780878021e037a008780988021e02ea008780c18021e010e011b80a48046e117e011b841f8046e070a011b81c38046e0ffa011b84608046e116e011b838981f92021f08b30087c22c4021f00070087c2144021f07a70087c2174021f08610087c217c021f08550087c214c021f086b0087c21a4021f09170087c2464021f07a90087c0024021f075b0087c1b9c021f08910087c043c023700e3008dc02bc023707af008dc24b402370925008dc247c0237091b008dc04cc023705b9008dc05bc0237066103074043e1166010f80038043e0f52010f82a08043e0a6a010f80448185201bb0007006ec214401bb07a7006ec217401bb0861006ec051401bb0857006ec22c401bb03b9006ec217c01bb0853006ec07d401bb018b006ec200c01bb086b006ec21a401bb0917006ec246401bb04b3006ec12bc01bb08b7006ec02bc01bb07af006ec24b401bb0925006ec247c01bb091b006ec02dc01bb013d006ec089401bb0175006ec05f4008100af843c802be001200af84ac802be117a00af8356802be139e00af80f2802be13a600af84e4802be137e00af84da802be0fb200af84d1802be133200af84c7802be130a00af84be802be12ea00af84b4802be12be00af84ab802be129600af849e802be128200af80ff802be128e00af849c802be12a600af804c802be12ba00af84bf802be12ca00af84c3802be12f609708043c21dc010f08bb0043c0bf4010f00070043c2144010f07a70043c2174010f08610043c0514010f08570043c09b4010f085f0043c214c010f011b0043c22f4010f08790043c21a4010f02910043c0604010f02650043c041c010f01090043c097c010f00b70043c0b6402c5008380038020e10a2008383d38020e10ba008384308020e10be0083842a8020e10a6008380a28020e10b20083842b8020e10d6008383d48020e0012008383738020e0d5a008380b08020e0b22008382c68020e0ce6008383328020e0b0e008383358020e0cde008382cc8020e015e0083843b8020e117e008383068020e08ee008384338020e0106008784038021e02ba008784588021e0316008780fa8021e029a0087808e8021e1166008780438037601c200dd82d180376112200dd80de80376026200dd806e8043e0296010f841f8043e070a010f83f18230201bb0007006ec214401bb07a7006ec217401bb0861006ec217c01bb0853006ec051401bb0857006ec22c401bb018b006ec204401bb0183006ec085401bb017b006ec083c01bb0817006ec0764028d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdd832a8037609f200dd82f2803760d7a00dd841580376093e067c806dc1eac01b707a9006dc1fd41189006380038018e10a2006383d38018e10ba006384308018e10be006384298018e028a0063842c8018e10ae006380318036e106a00db83698036e0dba00db83708036e0dc600db83e48036e0f9e00db83e88036e0fa600db845d8036e117200db845b8036e117e00db823b8036e01ba00db80878036e076a00db808d8036e029600db81d28036e02a200db818c8036e01b6016b81f1805ae1122016b80c9805ae070e03d080a8c1ea402a307a700a8c20dc02a302c100a8c1f94118100db80038036e10a200db83d38036e10ba00db84308036e028a00db842b8036e10b200db80318036e0f9e) (ReplayFast.packedGroup 2 0x6dc001c01b70851006dc1e9c01b7085d006dc218401b70145006dc216401b708c5006dc1eec01b5012d8176804b6025a08b8808dc142c02370515008dc24e40237009904bf40376117600dd80038037610a200dd83d38037610ba00dd84308037610be00dd842a803760eb600dd8373803761162))))
def a8 : List (Nat × Nat) := [(49,0x3cc160091), (65,0xd605b026012e086), (67,0x17c0a004f826812c08e), (87,0x15fc1e6098), (109,0x100079837819e07e), (110,0xf307703781a00c8058027c09c02e), (135,0x2000f3077038019c07e), (141,0x8d043009d), (143,0x798344170078), (150,0x7981840ba01d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d180f480742030b006300c2c22fc030b087100c2c001c030b085100c2c1e9c030b085d00c2c2184030b014500c2c215c030b027b00c2c217c030b085300c2c0484030b017b00c2c05ac030b089100c2c20b4030b032d00c2c0c6c030b019900c2c2154030b07ab00c2c1ea4030b018500f5c075c03d701e700f5c20ec03d701e900f5c231403d700db00f5c1fc403d708bb00f5c196403d702fd043b407a6107601e98435807a610d201e9848b807a6123201e98057807a60f5e01e98496807a602a201e98193807a6063601e98003807a610a201e983d3807a610ba01e98430807a610be01e98429807a600c601e98438807a6024201e980a2807a610ae01e9813d807a6033201e9842c807a605f601e9817f807a6117601e9843b807a6021e01e98047807a600a601e98034807a6031a01e980c9807a6117201e983638037203cf08bf00f3c018c03cf01d100404075e105a01d780238075e011a01d7801c808f203a3006300e8c039403a3032700e8c0c8403a3031b00e8c001c03a3085100e8c1e9c03a3085d00e8c218403a3085f00e8c214c03a3087100e8c048403a3014500e8c215c03a3027b00e8c066403a3086b00e8c21a403a3091700e8c246403a300af00e8c1ebc03a3092d00e8c249403a3091f00e8c215403a3015100e8c246c03a3010f00e8c023c03a3005300e8c014403a3018d00e8c064c03a308b100e8c13dc03a305b100e8c179403a3082700e8c195403a30109043b4064e000e019384288064e0f4e0193842e8064e10c20193842f8064e10a6019380a28064e10ae0193840d8064e076e019380fb805da031b000700c6c2144031b07a700c6c2174031b086100c6c217c031b085300c6c0514031b085900c6c210c031b07bf00c6c22c4031b01f700bb4062e000e018b84288062e0f4e018b842e8062e10c2018b842f8062e10aa018b80a28062e10b2018b83d48062e1182018b83cc8062e0c4a07e280c2c001c030b085100c2c1e9c030b085d00c2c2184030b085f00c2c2154030b014500c2c215c030b07a900c2c20fc030b038300c2c2304030b062503f14043e100e010f80318043e10e2010f84358043e10d2010f848b8043e1232010f80578043e0f5e010f84968043e124a010f848f8043e000e010f84288043e0f4e010f842e8043e10c2010f842f8043e10aa010f80a28043e10b2010f80a88043e1236010f80398043e00e2010f84588043e10ee010f83df8043e0b62010f832a8179201cb08710072c02bc01cb07af0072c24b401cb00070072c214401cb07a70072c217401cb08610072c051401cb08570072c21ac01cb08690072c245c01cb09190072c22ec01cb03b50072c0394021f00750087c01f402a100e5845d80396065e00e5818d80396000e00e58428803960f4e00e5842e8039610c200e5842f8039610a600e5843880396024200e580a28039610ae00e5813d80396033200e58057803960f5e00e584968039610d600e5843480396122e00e5848c8039604ba00e5804680396011e00e5812f80396006600e5802a805420103032f0040c0c840103031b0040c001c010308510040c1e9c0103085d0040c21840103085f0040c214c010308710040c22fc010301210040c0514010308570040c09ec010301990040c02bc010307af0040c24b4010308590040c21ac010308690040c245c010309190040c2314010300e50040c22ec0103010f0040c210c010307bd0040c22c40103008100c2c0974030b008d00c2c023c030b025f00c2c00cc030b005500a840396118a00e58057803960f5e00e5849680396000e00e58428803960f4e00e5842e8039610c200e5842f8039610aa00e580a28039610b200e584358039610d200e5848b80396123200e583d5803960f5200e5806d803960f7600e583a5803960fe600e5843b80396104e00e5832b803960ca600e5832680396116200e5845980396116a00e5803f80396020e00e5808480396016e00e58072805420307000700c1c2144030707a700c1c21740307086100c1c05140307085900c1c1eac030708c300c1c1ecc0fdd017d841c805f6000e017d8428805f60f4e017d842e805f610c2017d80a2805f610b2017d83d5805f605be017d816e805f61186017d845c805f60f6607ee80bdc001c02f7085100bdc1e9c02f7085d00bdc218402f7085f00bdc214c02f7014500bdc215c02f708bf00bdc11dc02f7085500bdc216402f7075b00bdc072c02f709f100bdc22f402f706ad00bdc273c02f707ab00bdc1ea402f7000500bdc1b9c02f7031500bdc0c4c02f701fb00bdc20ec02f7012d00bdc278c02f7014b00bdc27ac02f7098d00bdc265c02f709a100bdc1f5c02f709b300bdc26f402f709c700bdc274402f709dd00bdc275c02f702f900bdc0bdc02f708c500bdc22ec02f707f700bdc1eec0fe9016b8438805ae009a016b8003805ae10a2016b83d3805ae10ba016b8430805ae028a016b842b805ae070e016b8416805ae10be016b8429805ae0242016b813d805ae0332016b8057805ae0f5e016b8496805ae10d6016b8434805ae122e016b848c805ae0636016b8196805ae011a016b8045805ae047a016b8027805ae007201508057c21e4015f00090057c2564015f08bd0057c1ab4015f09cf0057c0794015f09d30057c2724015f09bf0057c26d4015f07d90057c268c015f09990057c263c015f09850057c25f4015f09750057c25a4015f095f0057c255c015f093d0057c07fc015f00af00b5c251c02d7094d00b5c142c02d7095300b5c250c02d7095d00b5c027c02d7096500b5c25fc02d7097100b5c261c12f50151848e80546124a0151849380546123e015184908054608fe091a80a5c21e40297000900a5c25640297086b00a5c21a40297091700a5c24640297091d00a5c248c0297092b00a5c1eb40297093b00a5c25140297095100a5c256c0297096300a5c25bc0297097900a5c26040297098300a5c25ec0297097100a5c25940297095d00a5c254c0297094700a5c25240297093f00a5c046c1285) (ReplayFast.packedGroup 3 0x16780358059a0297087900a5c00240297095900a5c21ac0297086900a5c245c0297091900a5c24740297092300a5c24ac029707ad00a5c24ec0297094500a5c25440297095b00a5c258c0297096f00a5c25e40297098100a5c260c0297014b00c2c25ec030b009500c2c027c030b097100c2c25fc030b096500c2c143c030b095d00c2c24e4030b095300c2c251c127d016b8031805ae10e2016b8003805ae10a2016b83d3805ae10ba016b8430805ae028a016b842b805ae117e016b813d805ae10be016b8429805ae0242016b80bd805ae065a016b818d805ae0332016b842a805ae10b2016b8416805ae02d60185844880616030a01d183fb807460ff601d1846280746118201d181c18074603ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86b00c2c21a4030b091700c2c2464030b008b00c2c023c030b010500c2c00b4030b005700a84059e000e016784288059e0f4e0167842e8059e10c20167842f8059e10aa016780a28059e10b2016783fc8059e1186016784298059e03c60167804f8059e0cda016783388059e10ae016780cc8059e0c1a016784338059e0b46016784548059e074e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x700c2c2144030b07a700c2c2174030b086100c2c217c030b085300c2c21c4030b012100c2c0514030b085700c2c09ec030b019900c2c02bc030b07af00c2c24b4030b) (ReplayFast.packedGroup 0 0x30b012d00c2c02b4030b031f00c2c0c6c030b))))))
def a9 : List (Nat × Nat) := [(64,0x5842000f307002400fc05e), (87,0xafe0f3), (114,0x5841e60ce04801fc0c205e), (135,0x1e60cf05802a401e006), (165,0xc400f3), (168,0x2aa14ac014006), (179,0x4b02020f305a82a403a011), (181,0xf307002c00b0049), (189,0x2c00f307001600a0020), (190,0x10007981840ba05b), (193,0x100079837019a07c), (194,0x5841e609003080f003a00c), (197,0x8003cc152078), (198,0x9703cc1de0cf03f80c005400e), (201,0x4b81e607f01800bc05400e), (235,0x52022009003401600a00490180080022007), (243,0xb084001e60e005802a40bc006)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9970021c2684008707d70021c26cc008709bd0021c271c008709d10021c1d6c008701cb0021c27c4008700050021c1b9c0087008d0021c010c03a3003300e8c00bc03a309e300e8c27ac03a309dd00e8c275c03a303f701594010e02fa004380e48010e064e0043818d8010e000e004384288010e0f4e0043842e8010e10c20043842f8010e10a6004380318010e10e2004380908010e028a0043842b8010e04f60043823b8010e03320043842c8010e011a0043802180746006201d180e8807a60faa01e98420807a603ce01e983d9807a60f6a01e9845c807a600de08a880f3c212403cf046300f3c10d403cf000700f3c214403cf07a700f3c217403cf086100f3c217c03cf085500f3c214c03cf014500f3c215c03cf08bd00f3c21e403cf086900f3c0a4403cf08c300f3c107c03cf042d00f3c109c03cf03f300f3c0fc403cf020500f3c02a403cf044100f3c0d3c03cf03af00f3c0ecc068d01d180038074610a201d183d38074610ba01d184308074610be01d1842980746028a01d1842c80746108601d183df80746116201d180fb805d2039308bd00e4c1ab4039309cf00e4c052c0393098d00e4c265c039309a100e4c1f5c039309b300e4c26f4039309c700e4c27440393075b00e4c072c039309f100e4c0014039306e700e4c20ec039300db00e4c0be4039302f500e4c275c039309e300e4c27ac13b9018d806c80636117e018d80318063610e2018d80038063610a2018d83d38063610ba018d843080636028a018d842b8063604f6018d842f8063610a6018d80908063602f6018d818d80636021e018d842c8063602d6018d845b806360f36018d8193806360332018d800b80636009e018d80298063600ce018d80348063603ce018d8454806361172018d841d806360f6e018d836a806360faa018d80b3806361176018d80c68036a02cf08bd00b3c1ab402cf09cf00b3c052c02cf098d00b3c265c02cf09a100b3c1f5c02cf09b300b3c26f402cf09c700b3c274402cf075b00b3c072c02cf09f100b3c001402cf06e700b3c0bcc02cf02f700b3c278c02cf09d700b3c27ac13b900d9845f8036600c600d9843880366000e00d98428803660f4e00d9842e8036610c200d980a28036610ae00d9813d8036610be00d9842980366024200d980bd80366063600d980878036602d600d9845b80366086a00d9820b80366065600d9819380366063a00d980b380362021f00070087c2144021f07a70087c2174021f08610087c217c021f08530087c018c021f08710087c0484021f01450087c215c021f027b0087c0664021f00af0087c1ebc021f092d0087c21ac021f08690087c245c021f09190087c022c021f008f0087c00b4021f010f00e4c054403930075045d40366000e00d98428803660f4e00d9842e8036610c200d9842f8036610aa00d980a28036610b200d983fc80366118600d983fb80366118a00d98429803660cda00d9842b803660f9a00d980318036610e200d980cc8036610d600d9843480366122e00d9848c80366123a00d98057803660f5e00d9849680366124e00d984028036601b201c980f08072603b201c9845480726116a01c982f180726102e01c982e5807260b9201c9849080726116201c980278064a01b30007006cc214401b307a7006cc217401b30861006cc217c01b30855006cc051401b30859006cc1fec01b308c1006cc1fdc01b308c5006cc214c01b30671006cc1e6c01b30815006cc018c01b30871006cc048401b30857006cc09ec01b30477006cc066401b3086b006cc21a401b30917006cc246401b300af006cc1ebc01b3092d006cc249401b3091f006cc22f401b306ad006cc273c01b301e5006cc274c01b309c9006cc26fc01b309b5006cc1f6401b309a3006cc266401b3098f006cc247401b30923006cc24ac01b307ad006cc21e401b30009006cc256401b301d1006cc07a401b30943006cc142c01b30515006cc25fc01b30987006cc25ec01b30971006cc259401b3095d006cc254c01b30947006cc24fc01b30939006cc0364039301c900f5c246c03d7020f00f5c12b403d701f700f5c171403d705b10458407a6000e01e98428807a60f4e01e9842e807a610c201e9842f807a610aa01e980a2807a610b201e983fd807a6118201e98429807a60cda01e98338807a610e201e98090807a610ae01e9813d807a6033201e98057807a60f5e01e98496807a610f201e98004807a612b201e9845e807a60d5a01e984e7807a603ca01e984e9807a6139201e984df807a6136a01e983ec807a6134601e984cc807a6131e01e984c2807a612fa01e984ba807a612d201e984af807a612ae01e98435807a610d201e9848b807a6123201e9848e807a6124601e98495807a60f5a01e9849d807a6129201e984a6807a612a601e9849f807a612ba01e984b2807a612e201e984bd807a6130e01e984bf807a60a1e01e98306807a601b201e982d1807a602a201e98033822a203a3000700e8c214403a307a700e8c217403a3086100e8c217c03a3085500e8c051403a3085900e8c1fec03a308c100e8c1fe403a308c300e8c1fdc03a308c500e8c214c03a3085700e8c070c03a303f300e8c083c03a3040700e8c102c03a303c100e8c10ec085500d9849c80366039200d980218036601b201d1801a8023202cf000700b3c214402cf07a700b3c217402cf086100b3c217c02cf085500b3c051402cf085900b3c1fe402cf08c300b3c214c02cf066d00b3c19c402cf085700b3c1f3402cf07d300b3c05ac02cf08b700b3c1e6c02cf081500b3c018c02cf087100b3c22fc02cf027b00b3c048402cf017b00b3c0c9402cf086b00b3c21a402cf091700b3c246402cf091d00b3c02bc02cf07af00b3c24b402cf092700b3c002402cf072900b3c001402cf06ad00b3c02b402cf012d00b3c078c02cf073900b3c059c03a3051d00e8c12d403a305c300e8c219c03a305ab00e8c206403a3018500e8c201403a3006500e8c01b403a305e300e8c248403a308b900e8c13240d6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x43842b8010e117e0043813d8010e10be004384298010e0242004380bd8010e0636004384358010e10d20043848b8010e12320043848e8010e015e004383d78010e125a004384938010e10aa0043842c8010e000a004383568010e021e004384028010e01b2004380c68010e1242004380e88010e0d9600438021807a6015a01e98096807a600d601e98036807a6115201e9845c807a60d4201e983db807a60d6e01e9839c807a6108e01e983208038203a308bf00e8c22ec03a3016700e8c03940101004384358010e10d20043848b8010e12320043848e8010e015e004383d78010e125a004384938010e031a004384908010e02a20043806c8010e03160043845f8010e00c6004384388010e000e004384288010e0f4e0043842e8010e10c2004380a28010e10ae0043813d8010e10be004384298010e0242004380bd8010e0636004380878010e10b2004380b58010e116e004383cd8010e06520043842a8010e0d96004380e48010e01020043802180746100e01d1803d8074600f201d1801b80746006a01d184588074610ee01d183df807460caa01d182f3807460bca01d182e6807460b5e01d1845a80746116601d180f680746037e01d181fc806ea008701c90021c0cc40087031b0021c001c008708510021c1e9c0087085d0021c21840087085f0021c214c008700630021c21c4008701210021c0514008708570021c09ec008701990021c22f4008706ad0021c273c0087014b0021c26340087) (ReplayFast.packedGroup 1 0x4380b58010e116e004380318010e10e2004380038010e10a2004383d38010e10ba004384308010e028a))))
def a10 : List (Nat × Nat) := [(33,0xf307002c0152058), (179,0x7981840be04f), (228,0x100079833c0c205f), (232,0x2c2100079838019c090), (243,0xb083f01e608003f81e40d805e02e016c038018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b70032c22dc00cb09d70032c1b2c00cb09dd0032c0194016b09eb005ac278c016b017d005ac02d401b308c3006cc036401cb043f0072c110c01cb03b70072c108c01cb08b10072c22d401cb06490072c18ec01cb07ed0072c1fac01cb06310072c1ecc01cb0561039d40366118600d9845f80366000a00d983ad80366039600d984f880366117a00d9835680366139e00d980a580366131a00d984cb80366134200d983eb80366136600d984de80366138e00d984e8803660dce00d9815b8036613ae00d984ee8036613d600d984f18036602fa00d980038036610a200d983d38036610ba00d984308036610be00d9842980366028a00d9842b8036608ee00d9842a8036610b200d983d580366080a00d981fc80366041e00d9845980366104a00d98070803660fda00d983f580366115200d983d98036603aa00d9839d80366116a00d982b0803660c8e0630805ac2124016b0463005ac001c016b0851005ac1e9c016b085d005ac2184016b0145005ac2164016b0857005ac211c016b041f005ac079c016b03bb0220401ae0086006b8003801ae10a2006b83d3801ae10ba006b8430801ae10be006b8429801ae00c6006b8438801ae117e006b8090801ae028a006b842b801ae04f6006b823b801ae117a006b8356801ae139e006b80a5801ae131a006b84cb801ae1342006b83eb801ae1366006b84de801ae138e006b84e8801ae10aa006b842c801ae0eb6006b80e5801ae13e2006b8002801ae0dce006b83fb801ae0ff2006b83fd801ae118a006b8461801ae1182006b815b801ae13ae006b84ee801ae13d6006b84f1801ae05ea006b816f801ae083e006b818b801ae01ca006b821a801ae08c6006b8096801ae0882006b8221801ae0776006b81ff810b2008700070021c2144008707a70021c2174008708610021c217c008708530021c018c008708710021c22fc008701210021c0514008708570021c09ec008704770021c06640087086b0021c21a4008709170021c2464008700af0021c1ebc0087092d0021c24940087091f0021c2154008708590021c1ea40087017b0021c0c8c008704170021c010c00d708910035c01ac016b07f7005ac1fec016b0667005ac19c4016b08c5005ac2304016b01c7005ac0e14016b0409005ac0fe4016b08b3005ac1854016b0617005ac204c016b049b005ac0524016b0045048d401ae0086006b8448801ae02d6006b845b801ae00c6006b8438801ae000e006b8428801ae0f4e006b842e801ae10c2006b80a2801ae10ae006b845f801ae04f6006b842f801ae10a6006b8090801ae02f6006b8195801ae064e006b818d801ae10b2006b80e8801ae0392006b8040801ae01b2006b805a801ae1162006b83df801aa016b0007005ac2144016b07a7005ac2174016b0861005ac217c016b0853005ac21c4016b0121005ac0514016b0857005ac09ec016b0199005ac02bc016b07af005ac24b4016b086b005ac21a4016b0917005ac2464016b00b500c2c0544030b004500c2c01ec011900b58027802d600a601928035c05ac00d708b70035c010c00d708910035c043c00d700070035c214400d707a70035c217400d708610035c217c00d708530035c051400d708570035c22fc00d704770035c018c00d708710035c048400d7027b0035c05ec00d7032b0035c066400d701d10035c072400d700810035c04b400d7020f0035c0c6c00d700d90035c212400d708590035c1b2c00d708330035c215400d7086b0035c002400d700050035c1b9c00d708b10035c01ac016b00b500c2c000c030b068300c2c13dc030b06bd00c2c179c030b065503a6402d6116200b58003802d610a200b583d3802d610ba00b58430802d610be00b5842a802d608fe00b58278802d60bd200b582f3802d60c9e00b48035c21ac00d708690035c245c00d709190035c247400d700af0035c1ebc00d7092d0035c249c00d700070035c214400d707a70035c217400d708610035c217c00d708530035c01ac030b08a900c2c019c030b01d500c2c2484030b05cd045a404b6000e012d8428804b60f4e012d842e804b610c2012d842f804b610a6012d80a2804b610b2012d8435804b60012012d8413804b603e6012d80fc804b603ee012d80f6804b61166012d843b804b61162012d845a804b60f7e012d827c804b60bca012d82f3804b60b6a012d82e68000a021f00070087c2144021f07a70087c2174021f08610087c217c021f08530087c0514021f08590087c1ea4021f08210087c071c021f08c10087c1e5c0fc500d980038036610a200d983d38036610ba00d9843080366028a00d9842c803660d9600d984198036610be00d984298036600c600d9843880366024200d9842b8036604f600d9823b80366033200d984358036610d200d9848b80366123200d98057803660f5e00d9849680366124a00d9848f8036610aa00d983d5803660ebe00d9800280366011600d9804780366008a00d984038036602a200d9848d80366004600d980398036600e200d9802d803660d0600d984588036610ee00d983df803660caa00d982f3803660d8200d982f2803660d2200d982da80366116600d980f980366037a00d9810780366104a00d9803580366115200d980f080366118600d983d981fb200d708250035c001c00d708510035c1e9c00d7085d0035c218400d7085f0035c214c00d700e10035c172400d701d9045a4019603a20065845f8019610e2006580038019610a2006583d38019610ba006584308019610be006584298019600ca006b80c2801ae104a006b80ef801ae03c6006b8070822a200cb08bf0032c04b400cb00ad0032c21ac00cb08690032c245c00cb09190032c247400cb00af0032c1ebc00cb092d0032c249c00cb00070032c214400cb07a70032c217400cb08610032c217c00cb08550032c051400cb08590032c001400cb06ad0032c201400cb00650035c01ac01b3006d006cc248401b308a9006cc22e401b306a1006cc1edc01b306b7006cc1ce401b30847006cc190401c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6580e4801960102006580968019600ca008b84608022e0316008b83f28022e0fc2008b84488022e107e008b83cb8022e1042008b830f8022e116e008b84598022e009a008b80468022e011600b580a4802d6009e00b5809b8054200cb08bf0032c074400cb01c90032c020400cb08490032c118c00cb032b0032c001c00cb08510032c1e9c00cb085d0032c218400cb085f0032c214c00cb08710032c048400cb01450032c215c00cb04770032c066400cb08bd0032c1ab400cb09cf0032c052c00cb098d0032c265c00cb09a10032c1f5c00cb09b30032c26f400cb09c70032c274400cb08550032c216400cb075b0032c072c00cb09f10032c1eac00cb00050032c1b9c00cb02c10032c0b1400cb) (ReplayFast.packedGroup 2 0x19600d60065802180196106e006580038019610a2006583d38019610ba006584308019610be006584298019600c60065843880196117e0065809080196028a0065842b8019604f6006580cc80196015e006583d780196125a0065842a8019610b2006584358019610d20065848b801961232006583d4801960636006581918019603a2))))
def a11 : List (Nat × Nat) := [(33,0x798380160058), (50,0xb083cc1c00b0), (53,0x8083cc1c00b0), (135,0x1000798324072029), (150,0xf306782c00fe03f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85f00bec214c02fb087100bec066402fb00af00bec1ebc02fb092d00bec21ac02fb086900bec245c02fb091900bec023402fb008f00bec011c02fb006900a8405ee118a017b8003805ee10a2017b83d3805ee10ba017b8430805ee10be017b842a805ee028a017b842b805ee0f56017b83d4805ee1086017b81dc805ee0fe6017b832b822c201cb08370072c001c01cb08510072c1e9c01cb085d0072c218401cb085f0072c215401cb01450072c216401cb00430072c1ff401cb06cf0072c047401cb00db0072c04b401c900db80038036e10a200db83d38036e10ba00db84308036e10be00db842a8036e028a00db842c8036e0ffa00db84628036e0e8600da808ec20f4023b058b008ec1d140ea900e580038039610a200e583d38039610ba00e584308039610be00e5842980396028a00e5842b8039608e200e5802180396106e00e580358039610aa00e5842c803960ffa00e5841e8039600c600e5843880396033200e58435803960f5200e583568039610ee00e5808c8039601ca011d84598047602d6011d80bd8047602fa011d8107804760426011d810c80476016a011d84058047602de011d830a80476023a01858337806160c3a018583a9806160a3a0185841c806160e6e0185839a8061611860185845c80616083e018581d28109a02df08b300b7c001c02df085100b7c1e9c02df085d00b7c218402df014500b7c215c02df085f00b7c214c02df019900b7c215402df066100b7c193c02df016f00c2c22c4030b081300c2c0edc030b007f00ba405f61166017d8021805f6106e017d8035805f6000e017d8428805f60f4e017d842e805f610c2017d842f805f610aa017d80a2805f610b2017d83fe805f610ae017d8429805f600c6017d8438805f60332017d8435805f610d2017d848b805f61232017d8057805f60f5e017d8496805f6124a017d848f805f60f52017d8410805f60102017d80e3805f6080a017d8448805f60216017d8227805f608aa017d805a805f61016017d830a805f602de017d8327805f61026017d82d9805f61162017d848d805f6076e017d803d805d202f7004300bdc20dc02f700e500bdc22cc02f7016b00bdc001c02f7085100bdc1e9c02f7085d00bdc218402f7085f00bdc214c02f7006300bdc21c402f7087700bdc046402f7014500bdc215c02f7047100bdc01ac02f7019900bdc10cc02f7046d00bdc036402f7020f00bdc10140215016b8003805ae10a2016b83d3805ae10ba016b8430805ae10be016b842a805ae028a016b842c805ae0ffa016b841e805ae0f56016b8412805ae02ce016b845a805ae0242016b8323805ae0c62016b82b0805ae0ab6075280b3c209402cf000700b3c214402cf07a700b3c217402cf086100b3c217c02cf085300b3c075402cf01d900b3c03841151012180038048610a2012183d38048610ba012184308048610be0121842a804860f560121800280486116a01218323804860c660121831880486098a01168085c001c021708510085c1e9c0217085d0085c21840217085f0085c214c021701450085c215c021704710085c2124021708550085c2164021707fd0085c1eac021700050085c10fc021704430085c0edc0217041f0085c108c021708b10085c230c021708b50085c19240217063b0085c18cc021706310085c1fac021705cd0085c1cdc022d00e580038039610a200e583d38039610ba00e584308039610be00e584298039600c600e584388039610ee00e5808c80396028a00e5842b8039608e200e5842480396008600e580358039610aa00e5842c803960ffa00e580cc803960f5600e5800280396016e00e5810980396089e00e5806c80396037e00e581fc80396041e00e5821f80396088600e5841280396076e00e5820f80396084600e5845880396118600e5845a803960c9200e583f5803960c6600e58318803960e6e00e582e68045a01b30007006cc214401b307a7006cc217401b30861006cc217c01b30855006cc051401b30859006cc010c01b307fd006cc20f401b30857006cc214c01b30063006cc21c401b30199006cc1eac01b308c1006cc020401b30821006cc19bc01b30661006cc19a401b30153006cc083c01b30753006cc1cdc01b30561006cc230c01b301d9006cc18c4116900b78003802de10a200b783d3802de10ba00b78430802de10be00b78429802de10ee00b7808c802de015e00b783d7802de125a00b78435802de10d200b7848b802de123200b7805a802de016e00d980a88036600e200d9807380422016b0007005ac2144016b07a7005ac2174016b0861005ac217c016b0853005ac21dc016b0119005ac02bc016b07af005ac24b4016b086b005ac21a4016b0917005ac2464016b010b005ac041c016b0057005ac01e402a1008b80038022e0f52008b83738022e1166008b830a8022e0c2e008b84058022e0936052e8040c1ea4010307a70040c1f841181006b8003801ae10a2006b83d3801ae10ba006b8430801ae10be006b842a801ae028a006b842c801ae0ffa006b841e801ae1076006b8032801ae1176006b8367801ae01b6006b83aa801ae060a006b82c5821da00cb083b0032c001c00cb08510032c1e9c00cb085d0032c218400cb085f0032c215400cb07ab0032c1ea400cb03010032c0c0c00cb08c50032c21dc00cb065903f84010e00c6004384388010e117a004383568010e139e004380a58010e131a004384cb8010e1342004383eb8010e1366004384de8010e138e004384e88010e000e004384288010e0f4e0043842e8010e10c20043842f8010e10a6004380a28010e10ae004383ad8010e0396004384f88010e000a004383738010e117e0043823b8010e04f6004380908010e0086006580358019600ca008180408022e13ae008b84ee8022e13d6008b84f18022e02fa008b818b8022e02ce008b80e4822ea010308370040c001c010308510040c1e9c0103085d0040c2184010301450040c2164010307a90040c0adc010302b50040c2304010308b70040c1e5c0fc9) (ReplayFast.packedGroup 4 0x21b00070086c2144021b07a70086c2174021b08610086c217c021b08550086c0514021b08590086c010c021b07fd0086c22ec021b017b0086c018c021b08710086c215c021b026f0086c01ac021b083d0086c214c021b01990086c02bc021b07af0086c24b4021b086b0086c21a4021b09170086c2464021b075f0086c1d6c021b07290086c097c021b025d0086c0934021b02cb0086c0b64021b02d70086c092c021b02450086c0544021b0a0b0086c22e4021b00330086c00f4021b022f0086c0454021b06d90086c27fc021b0a070086c27ec021b09f50086c04340393058b00e4c06340393075300e4c21240393047100e4c1ccc039308c300e4c0e8c039301c900e8c023403a3020700e8c082403a3044100e8c11b4084d01c981d18072607a601c982178072607a201c981ab810b2021b00070086c2144021b07a70086c2174021b08610086c0514021b08570086c217c021b08530086c21c4021b01990086c21dc021b01190086c043403930111004640636118a018d80038063610a2018d83d38063610ba018d84308063610be018d842a80636028a018d842c806360ffa018d83d5806360f52018d832c806360e8e07f080c2c203c0219017b8003805ee10a2017b83d3805ee10ba017b8430805ee028a017b842b805ee076a017a80bec001c02fb085100bec1e9c02fb085d00bec218402fb014500bec215c02fb))
def a12 : List (Nat × Nat) := [(33,0x3cc1c00b0), (50,0x100079817c0b604f), (53,0xf307083600be05b), (64,0x1000798360170078), (69,0x1e60be05c0278130036), (90,0x4781e609e02f00f802c011), (91,0x8f03cc13c05e02d80f806e011), (108,0x14007983601a00b004001e007c020), (109,0x79838419e07e), (114,0xf306782c00b6059), (133,0x17e079838413c07f03b01780b603e), (134,0x38185381e60d806702c00b600e), (142,0x4001c20d8068033c18209f), (144,0x1e60bc05b827813803a), (179,0x8003cc07a03b), (181,0x3cc1c20d806802dc13c03d), (183,0x12e07982fc12c07f01f00d803e011), (189,0x8003cc0de04f), (190,0x8803cc120050026812404000e), (194,0x4780bc02000f806802c00e), (198,0x79838413e07e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d0032c0194028f030b00a3c278c028f09d700a3c27ac13b9012d8438804b6000e012d8428804b60f4e012d842e804b610c2012d80a2804b610ae012d845d804b604de012d803a804b610be012d8429804b610ee012d808c804b6020e012d8458804b60332012d8057804b60f5e012d8496804b610d6012d8434804b6122e012d848c804b6117a012d843c804b60522012d805a804b60212012d8086804b602a2012d8073804b600ba012d80b1804b604ca01768086c00bc021b003d0086c0234021b0261012e4041e1162010780038041e10a2010783d38041e10ba010784308041e028a0107842b8041e10be010784298041e10e2010780cc8041e015e010783d78041e125a010784358041e10d20107848b8041e1232010780888041e0302010780478041e011a010780ba8041e02ee010780188041e00a601508072c231401cb00070072c214401cb07a70072c217401cb08610072c217c01cb08550072c051401cb08590072c1eac01cb07a90072c195c01cb07bd03f9401f6118a007d8003801f610a2007d83d3801f610ba007d8430801f610be007d8429801f6028a007d842c801f60f56007d83d4801f6104e007d80fa801f60fe6007d83de822c200d300070034c214400d307a70034c217400d308610034c217c00d308550034c051400d308590034c010c00d307fd0034c018c00d308710034c22f400d306ad0034c273c00d3014b0034c263400d309970034c268400d307d70034c26cc00d309bd0034c271c00d309d10034c214c00d308570034c1eac00d307a90034c1b9c00d308370034c039400d309dd0034c275c00d302a10034c0a9400d302a30034c0a7c00d3007d0034c01a4020f08330083c09bc020f017b0083c0974020f02630083c117c020f00b30083c2314020f018d0083c21dc020f00b50083c209c020f01f50083c1fcc020f07bd0458402ce000e00b38428802ce0f4e00b3842e802ce10c200b3842f802ce10a600b380a2802ce10ae00b38424802ce08e200b380e8810fa00d308370034c01f400d306e70034c22f400d306ad0034c273c00d3014b0034c263400d309970034c268400d307d70034c26cc00d309bd0034c271c00d309d10034c039400d309dd0034c275c00d3029f0034c0a8c00d302a50034c001c00d308510034c1e9c00d3085d0034c218400d3085f0034c215400d301450034c216400d300430034c1ff400d3083d0034c215c00d308530034c018c00d308710034c066400d3086b0034c21a400d309170034c246400d300af0034c1ebc00d3092d0034c249400d3091f0034c22ec00d306cf0034c036c00d3011d0034c212400d304710034c04b400d308770034c02d400d301190034c044400d302130034c113c00d300d90034c10fc00d304430034c0ae400d308430034c0efc00d303b70034c22dc00d3008f0034c023400d308b10034c200c00d301070034c005c00d300670034c01a40167091b0059c22a4016708b90059c1a0c016704f70059c1b040167069b0059c1abc016707530059c060c016706650059c06540167058f0059c1084016700b302f34041e10060107845b8041e000e010784288041e0f4e0107842e8041e10c20107842f8041e10aa010780a28041e10b2010780218041e0ffa0107841e8041e00c6010784388041e10d6010784348041e122e0107848c8041e123a010780578041e0f5e010784968041e124e010780a88041e1242010780228041e1122010783cd8041e0faa0107834b8041e02e2010783d98041e0d66010784618041e0ea6010782108041e028e010782e6822d200fb0007003ec214400fb07a7003ec217400fb0861003ec217c00fb0855003ec051400fb0859003ec010c00fb07fd003ec018c00fb0871003ec02bc00fb07af003ec24b400fb086b003ec21a400fb0917003ec246400fb0075003ec22ec00fb06cf003ec047400fb0877003ec01e400fb007100a8401d6015e007583d7801d6125a00758435801d610d20075848b801d612320075803e801d600ea01508072c20dc01cb00630072c21c401cb00af0072c1ebc01cb092d0072c21ac01cb08690072c245c01cb09190072c1d6c01cb01cb0072c27c401cb00050072c279401cb09eb0072c27bc01cb09e30072c0394020f08bb0083c01ac020f007d0083c01d402a1006b8031801ae10e2006b8003801ae10a2006b83d3801ae10ba006b8430801ae028a006b842b801ae1176006b8137801ae0086006b80358041e10be0107842a8041e10b2010783fe8041e10a6010780cc8041e0f56010783d48041e021a010781308041e04c6010780e48041e118a010780c68041e10ee0107808c8041e011a0107808380756104e01d580fa807560fe601d583de822c2020f08770083c02bc020f07af0083c24b4020f086b0083c21a4020f09170083c2464020f010700eac042403ab002f00eac039c02a101c9822f8072604ce01c980038072610a201c983d38072610ba01c984308072610be01c9842a80726028a01c9842c80726008601c983fe8072602f601c980318072610e201c9842b8072604de01c98429807260f5601c984248072608e201c980e48075603a201d5822080756083e01d5821180756059a01d5846180756116a01d5831d807560fda01d5807080756108201d583d980756115201d5845c8075600de025880e8c001c03a3085100e8c1e9c03a3085d00e8c218403a3085f00e8c214c03a3086b00e8c1ea403a3000900e8c209c03a301f300e8c07e403a301f700e8c07b403a308b300e8c21dc03a308b100e8c074403ab000300eac14a403ab05b5030740746116a01d182e6807460aa601fc80e4c001c0393085100e4c1e9c0393085d00e4c21840393085f00e4c214c0393014500e4c215c0393047100e4c21240393086b00e4c21a40393091700e4c24640393091d00e4c02bc039307af00e4c24b40393092700e4c0934039302d700e4c24840393044100e4c209c039301f900e4c07dc039301ed00e4c21dc039308b100e4c22d4039305cd00e4c154c03f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb9006dc02cc01b70151006dc115401b7005d00bb401f6117a007d8356801f6139e007d80a5801f6131a007d84cb801f61342007d83eb801f61366007d84de801f6138e007d84e8801f60eb6007d80e5801f613e2007d8002801f60dce007d8186801f6060a007d84eb801f613c6007d84f58277200cb00070032c214400cb07a70032c217400cb08610032c217c00cb08550032c051400cb08590032c010c00cb07fd0032c018c00cb08bd0032c1ab400cb09cf0032c052c00cb098d0032c265c00cb09a10032c1f5c00cb09b30032c26f400cb09c70032c274400cb075b0032c072c00cb09f10032c001400cb06e70032c036c00cb018d0032c22ec00cb08770032c05ec00cb007d0032c039400cb) (ReplayFast.packedGroup 2 0x6dc018c01b70871006dc21dc01b708b1006dc01fc01b70065006dc01f401b70007006dc214401b707a7006dc217401b70861006dc217c01b70853006dc046401b701d1006dc051401b70857006dc066401b700af006dc1ebc01b7092d006dc21ac01b70869006dc245c01b70919006dc02d401b70109006dc0ac401b7))))
def a13 : List (Nat × Nat) := [(50,0x3cc16007e), (52,0x3cc160059), (53,0x1c0c1e60d806702c00b600e), (58,0x79813c02200f), (62,0x7981fc0be01f), (89,0x2fc0f303f81d80dc05e), (109,0x4781e60b005702780dc057), (131,0x11f07982b812006e02800f804000e), (134,0x6702400dc05e028013c06002000b804401c007), (232,0x3cc0fe03f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f820f8023e0882008f81df8023e076a008f80468023e1176008f80268023e0d9e008f806c822da00ff08c1003fc001c00ff0851003fc1e9c00ff085d003fc218400ff085f003fc215400ff0145003fc216400ff07fd003fc215c00ff07ab003fc1ea400ff08c3003fc1fac00ff07ed003fc1cdc00ff07cb003fc054c0fc500798003801e610a2007983d3801e610ba00798430801e610be00798429801e600c600798438801e610ee0079808c801e600ca007980e8801e600fa00798033801e6000a00798023801e613c600798435801e610d20079848b801e6123200798057801e60f5e00798496801e602a200798073801e6021200798227801e6124a0079848f801e61236007980a2801e610ae00798238801e610920079842a801e610b200798021801e60ffa007983d5801e600e200798220801e6083e00798211801e611860079845a801e60c76007983f5801e60e6e01208038c019400e300070038c214400e307a70038c217400e308610038c217c00e308550038c051400e308570038c210c00e303b50038c0edc00e308bb0038c22c400e304f70038c193c00e305b502f24019e015e006783d78019e125a006784358019e10d20067848b8019e12320067803c8019e00e201508023c1b9c008f08bd0023c1ab4008f09cf0023c052c008f098d0023c265c008f09a10023c1f5c008f09b30023c26f4008f09c70023c2744008f075b0023c072c008f09f10023c27ac008f09dd0023c275c008f00670023c001c008f08510023c1e9c008f085d0023c2184008f01450023c2164008f00430023c0194008f08570023c01fc008f03b50023c22ec008f06cf0023c0ef4008f03bf0023c217c008f08530023c018c008f08710023c21dc008f01190023c0664008f008d0023c011c011f08030047c22dc011f008f005cc084c01730411005cc02e4017700d9005dc0fdc017500d980328036603a200d980038036610a200d983d38036610ba00d984308036610be00d9842980366028a00d9842b8036608e200d9802180366118200d983898036201770065005dc001c01770851005dc1e9c0177085d005dc218401770145005dc215c017703b7005dc22c401770859005dc0ef40177085f005dc214c01770471005dc01a401770855005dc010c017707fd005dc211401770409005dc2084017701bf005dc043c017708b3005dc2244017705af02e2402e6000e00b98428802e60f4e00b9842e802e610c200b9842f802e610a600b980a2802e610ae00b98032802e608e200b98034802e610b200b983cb802e60f3600b98460802e6112200b981fb802e6038e04088047c018c011f08710047c001c011f08510047c1e9c011f085d0047c2184011f01450047c2164011f08570047c01fc011f03bf0047c217c011f08530047c21dc011f01190047c0664011f00670047c023c01730065005cc01f4017301d1005cc02bc017307af005cc24b40173086b005cc21a401730917005cc2464017300b5005cc0424017300b9005dc014402a1006780328019e000e006784288019e0f4e0067842e8019e10c2006780a28019e10ae0067803f8019e076e006784588019e10ee0067803e8019e03a2006780318019e10e2006784358019e10d20067848b8019e1232006780578019e0f5e006784968019e124a0067848f8019e0f52006780888019e02fe0067805a8019e10160067805d8019e0172006784598019e02de0067848d8019e0b6a060e8023c1ca4008f08bd0023c1ab4008f09cf0023c052c008f098d0023c265c008f09a10023c1f5c008f09b30023c26f4008f09c70023c2744008f09d90023c279c008f09ef0023c1d6c008f00070023c2144008f07a70023c2174008f08610023c0514008f08570023c0194008f06e70023c072c008f09f10023c27ac008f09dd0023c275c008f007f0023c0ecc008f09ff0023c1d7c008f03af0023c282c008f01150023c281c008f09fb0023c27d4008f03b70023c22c4008f03b50023c22ec008f08590023c0ef4008f03bf0023c210c008f08770023c01f4008f085f0023c214c008f00630023c21c4008f01190023c0744008f04710023c01a4008f08550023c010c008f07fd0023c0664008f086b0023c21a4008f09170023c2464008f00af0023c1ebc008f092d0023c2494008f091f0023c023c008f008d0023c011c00cf004d0033c054400cf091b0033c224400cf00510033c019c01b704f7006dc062c01b705b1006dc042401b708a9006dc211401b703f7006dc179401b70411006dc103c01b7065f006dc0fc401c1007f8032801fe10ee007f803e801fe000e007f8428801fe0f4e007f842e801fe10c2007f842f801fe10a6007f8031801fe10e2007f808c801fe0086007f80a2801fe10b2007f803f8036e106a00db836f8036e0d9e00db836c8036e116e00db845d8036e117200db81118036e00ea00db80be8036e04c2025c803fc019400ff0877003fc01f400ff01d1003fc018c00ff0871003fc21ac00ff0869003fc245c00ff0919003fc02bc00ff07af003fc24b400ff0925003fc247c00ff0007003fc214400ff07a7003fc217400ff0861003fc217c00ff0855003fc1ea400ff007f006dc036c01cb00b50072c202c01cb00bb0072c02e401cb08b30072c246c01cb064f0072c16d40c1d00db803f8036e00ca00db843b8036e00fa00db80038036e10a200db83d38036e10ba00db84308036e10be00db84298036e00c600db84388036e023200db80e88036e028a00db842b8036e08e200db80218036e10aa00db81098036e089e00db80598036e07ee00db81fd8036e118200db806c8036e116600db830f8036e0e2e00db83278022a00ff0065003fc21dc00ff007d003fc001c00ff0851003fc1e9c00ff085d003fc218400ff085f003fc214c00ff0063003fc21c400ff0119003fc074400ff0145003fc215c00ff0471003fc010c00ff08b1003fc01fc01b700db0072c084c01cb044f0072c041c01cb00b30072c09e401cb03f70072c22dc01cb08c10072c1c4c01b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1990047c02dc011f01110047c0554011f044f0047c042c011f03f90047c062c011f08910047c06f4011f00450047c04dc011f008d0047c0f1c029100798002801e600c600798438801e610ee00798033801e6008e007984f1801e600ca0079803e801e6000e00798428801e60f4e0079842e801e610c20079842f801e610a60079808c801e603a2007980a2801e610ae00798238801e610920079842a801e610b200798021801e60ffa007980cc801e6015e007983d7801e6125a00798435801e610d20079848b801e61232007980a8801e601ce00798084801e6022200798109801e6089e00798085801e600f2008f84598023e07f2008f80c58023e1122008f80de8023e041e008f84128023e00fe) (ReplayFast.packedGroup 2 0x47c01e4011f00050047c018c011f08710047c21dc011f00670047c011c011f09e30047c0194011f007d0047c001c011f08510047c1e9c011f085d0047c2184011f085f0047c214c011f01190047c0744011f08550047c0514011f08590047c010c011f07fd0047c215c011f))))
def a14 : List (Nat × Nat) := [(35,0x25b07982c013c00e), (51,0x79807c02200f), (56,0xf305b82c010e06f), (60,0x7982c013c006), (63,0xf307082f00f8078), (71,0x7982c013c037)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a70020c2174008308610020c217c008308550020c22cc008306510020c0194008300690020c0514008308590020c010c008307fd0020c018c008308710020c21ac008308690020c245c008309190020c02bc008307af0020c24b4008309250020c247c008308570020c1ea4008300090020c1d6c008306e70020c0fdc008302ad0020c23040083018b0020c187c008307e30020c1f84008307130020c2244008306150020c185c008301d30020c047c0083083f0020c22dc008305290020c204c008302790020c0134008300030020c246c0083067d0020c16e40083023d0020c206c008304ed0020c08fc008305e70020c010400fb04c9003ec01d400fb06c1045d401e6000e00798428801e60f4e0079842e801e610c20079842f801e610aa00798021801e6008e007982c5801e600ca007980e8801e610a6007980a2801e610ae00798238801e610920079842c801e60ffa00798435801e60f5600798356801e60ca200798038801e608820079820f801e6084600798461801e6116a0079831d801e60cee00798318801e60c3a0079830c801e60a9e051c8038c011c00e300070038c214400e307a70038c217400e308610038c217c00e308550038c194400e300650038c010c00e301450038c216400e308570038c21ac00e300090038c210c00e303b50038c0edc00e30071003cc22ec00f308b1003cc000c00f306cf003cc1d1400f304f9003cc1afc00f304c902f3401b6000e006d8428801b60f4e006d842e801b610c2006d842f801b610aa006d8021801b6008e006d82c5801b600ca006d80e8801b610a6006d80a2801b610ae006d8238801b61092006d842c801b60ffa006d833b801b600da0079845a801e6084600798220801e6088600798421801e6076a007981db801e607f20079845d801e6118200798040801e6023e007983a2801e60e2600dc8036c019400db01d10036c001c00db08510036c1e9c00db085d0036c218400db085f0036c214c00db01450036c215c00db04710036c212400db08550036c216400db00430036c1ff400db086b0036c1ab400db06390036c18ec00db06350036c230c00db051d0036c107c00db04430036c0fe400db08c10036c1c5c0101006780038019e10a2006783d38019e10ba006784308019e10be006784298019e037e006780de8019e031608908023c0194008f01d10023c001c008f08510023c1e9c008f085d0023c2184008f085f0023c214c008f01450023c215c008f04710023c2154008f08590023c010c008f07fd0023c20f4008f00630023c21c4008f01990023c22f4008f06ad0023c273c008f014b0023c2634008f09970023c2684008f07d70023c26cc008f09bd0023c271c008f09d10023c0794008f09d30023c2724008f09bf0023c26d4008f07d90023c268c008f09990023c263c008f086b0023c21a4008f09170023c2464008f091d0023c248c008f092b0023c1eb4008f093b0023c21e4008f00090023c2564008f00050023c1b9c008f08770023c0464008f007d0023c019c008f00470036c278c00db02850036c275c00db09dd0036c279400db09ef0036c01e400db00210036c023c00db08b30036c022c00db00890036c202c00db00b50036c14bc00db01130036c084c00db04310036c113c00db050b0036c143c00db05970036c14e400db006b0036c1b3c00db016b0036c1d4c00db020f0036c20e400db01c30036c25fc00db09870036c25ec00db09710036c259400db095d0036c254c00db09490036c250c00db00df0036c041400db006d0046c22e4011b07330046c230c011b041f0046c10a4011b0401008540226000e00898428802260f4e0089842e8022610c20089842f8022610aa0089804780226116600898044802360c36008d80028023600c6008d84388023610ee008d803380236008e008d84f18023600ca008d803e8023610a6008d808c8023603a2008d83d4802360c2a008d83238023602de008d845a802360302008d807480422011300430044c01e4011300210044c023c0113008b0044c0014011300630044c21c4011308770044c019c011300470044c278c011300650044c01f4011300070044c2144011307a70044c2174011308610044c217c011308530044c0464011301d10044c0514011308570044c11c4011308490044c0664011308590044c2244011301c70044c0114011303850044c0224011b003b0046c0524011b014f0046c0554011b04510046c0234016f0109005bc0efc016f02db022040226000e00898428802260f4e0089842e8022610c20089842f8022610aa0089804780226116600898044802de0c3a00b78429802de0cc200b78021802de00f200b78010802de011600b780a2802de10ae00b78448802de070a00b78031802de10e200b78022802de038e00b78032802de10ee00b7803e802de03a200b780cc802de0f5200b78373802de016a00b78297802de02aa00b78307802de102601488044c010c011300790044c00840113008f0044c022c011300070044c2144011307a70044c2174011308610044c0514011308570044c2244011303850044c018c011308710044c01140113085f0044c214c011301c70044c22cc011300650044c21dc0113007d0044c0744011301990044c1ea401130089005bc1854016f0617005bc202c016f0813005bc02d4016f015500a440226011e008984598022600f20089801080226000a008980318022610e20089843b8022600ce008980238022613c6008980328022600fa008980e880226000e00898428802260f4e0089842e8022610c20089842f8022610a6008980a28022610ae008982388022610920089842a802260c9e0089832380226011200b78458802de116a00b78405802de076e00b78211802de016a00b7822781102011708b30045c001c011708510045c1e9c0117085d0045c21840117085f0045c2154011701450045c2164011707fd0045c1b9c011708c10045c062c0117061f0045c0204011707170045c022c016f0089005bc202c0a5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x70035c214400d707a70035c217400d708610035c217c00d708550035c010c00d700470035c162c00d7080f0035c018c00d708710035c21ac00d708690035c245c00d709190035c02bc00d707af0035c24b400d709250035c247c00d701450035c216400d700090035c000c00d7091b0035c153400d700810035c204c00d701330035c00dc00d708b10035c13b400d7016d0035c179400d705790035c12ec00d707bf0035c15cc00d707510035401ee08ba007b822a801ee08a2007b8459801ee00e2007b8023801ee000e007b8428801ee0f4e007b842e801ee10c2007b842f801ee10aa007b8328801ee00ca007b80e8801ee028a007b842b801ee10a6007b8031801ee10e2007b80cc801ee10d6007b8434801ee122e007b848c801ee015e007b83d7801ee125a007b8492801ee123e007b83d4801ee0c2a007b830b801ee0a52007b8409801ee1236007b803e801ee0102007b82d7801ee1162007b803d805d2010300070040c2144010307a70040c2174010308610040c0514010308570040c217c010308530040c0664010308910040c071c010303850040c01140291007d8034801f6000e007d8428801f60f4e007d842e801f610c2007d842f801f610aa007d80a2801f610b2007d8021801f60ffa007d8031801f610e2007d842b801f60f52007d8460801f60316007d8040801f60fc6007d8389801f61122007d841f801f6116e007d8022801f604f2023c8020c011c008300070020c21440083) (ReplayFast.packedGroup 0 0xd700ad0035c224400d7))))
def a15 : List (Nat × Nat) := [(32,0x1e60b003b815c06c016), (35,0x3cc16009e), (51,0x8003cc072037), (53,0x1c0c2500f305f02f01600a804e82180f205b), (54,0xbf03cc17c0b805801780b6037), (56,0x7982dc16006f), (60,0x2fc0f305b82c00bc05b), (61,0x2fe0f305c02c008c036), (64,0x4a01e60a803c8098022007)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b0039c21a400e709170039c246400e700af0039c1ebc00e7092d0039c249400e7091f0039c115400e704570039c117c00e7046b0039c06ec00e704090039c204c00e7083f0039c0ef400e703c70039c0e0c00e7037f0039c0e0400e703850039c22dc00e708910039c01cc00f70661003dc195400f705c5003dc22c400f704ad003dc04f4123500738448801ce102600738032801ce03a200738003801ce10a2007383d3801ce10ba00738430801ce028a0073842b801ce10be00738429801ce00c600738438801ce033200738435801ce10d20073848b801ce123200738057801ce0f5e00738496801ce124a0073848f801ce10aa007383d5801ce00f60073840d801ce027a007380a8801ce123600738039801fe095a007f80bb801fe0b8a007f840b801fe02be007f8334801fe0c6608b4803dc204c00f70047003dc018c00f70871003dc001c00f70851003dc1e9c00f7085d003dc218400f70145003dc216400f708b1003dc01ec00ff07bf003fc13e40bc9007b8409801ee015e007b83d7801ee125a007b8435801ee10d2007b848b801ee1232007b843c801ee0522007b845d801ee00ea007b812f801ee04ba007b801f801ee02a2007b809f801ee049e007b81a880d1a00db00070036c214400db07a70036c217400db08610036c217c00db08550036c051400db08590036c010c00db07fd0036c019c00db00470036c215c00db08530036c018c00db08710036c066400db086b0036c21a400db09170036c246400db00af0036c1ebc00db092d0036c249400db091f0036c062c00db08910036c01ac00db00790036c22dc00db02790036c013400db007d0036c01b400f7044b003dc114400f7045f003dc052400f70813003dc04c400f70137003dc22c400f70151003dc246c00f70655003dc13cc00f705e5003dc1efc00f708bb003dc01d400f7025f003dc01540121006d8021801b600f2006d803e801b600ca006d80e8801b6000e006d8428801b60f4e006d842e801b610c2006d842f801b610a6006d80a2801b610ae006d8238801b61092006d845e801b60d5a006d84e7801b60296006d84c6801b6132e006d84d0801b60fae006d84d9801b6137a006d84e3801b613a2006d842a801b60eb6006d80e5801b613e2006d8002801b60dce006d8059801b60882006d81fd801b613ae006d84ee801b613d6006d84f1801b600f6006d820f801b600da007f8334801fa00fb0047003ec019400fb0043003ec001c00fb0851003ec1e9c00fb085d003ec218400fb0145003ec216400fb0857003ec210c00fb03b5003ec0edc00fb08bb003ec1b3c00fb0745006e401ee008e007b8032801ee03a2007b8003801ee10a2007b83d3801ee10ba007b8430801ee10be007b8429801ee028a007b842b801ee08e2007b8424801ee0086007b842a801ee0cbe007b832a801ee00fe007b8458801ee083e007b81db8110200f308c1003cc001c00f30851003cc1e9c00f3085d003cc218400f3085f003cc215400f30145003cc216400f307fd003cc1ea400f30713003cc1e5c0fc9006b8003801ae10a2006b83d3801ae10ba006b8430801ae10be006b842a801ae028a006b842c801ae0ffa006b80c5801ae1122006b8460801ae10ae006b83d4801ae107e006b81c3801ae0fca006b8389822da008300470020c0194008300690020c001c008308510020c1e9c0083085d0020c21840083085f0020c2154008301450020c2164008300430020c1ff4008300630020c21c4008308bd0020c1ab4008309cf0020c052c0083098d0020c265c008309a10020c1f5c008309b30020c26f4008309c70020c27440083086b0020c21a4008309170020c2464008300af0020c1ebc0083092d0020c24940083091f0020c1b9c008308b30020c01c4008300450020c2774008309d70020c010400d700b30035c114400d704550035c118400d7007b0035c01f400d702b30035c246c00d7022d0035c08a400d7003f0035c22ec00d708b70035c020400d706cf0035c047400d70713046040116008e004580038011610a2004583d38011610ba004584308011610be0045842a801161166004583288011600d2004580a28011610b200458021801160ffa0045842b8011610a6004580318011610e2004580cc8011610d60045843480116122e0045848c80116015e004583d780116125a0045849280116123e004583ad801160396004584f8801160f52004580028011613ca004584f58011613de004584f18011600f2004582258011608a20045822a8011608ba0045803e8011612360045803d8011611220045803580116008a00898460802260c3e008983f1802260fc200898389802260c2e0089841f80226116e008984098022604f2008980a480226041601d6803dc21ac00f70869003dc245c00f70919003dc02bc00f707af003dc24b400f70925003dc247c00f70455003dc01f400f7091b003dc22cc00f70071003dc011c00f70007003dc214400f707a7003dc217400f70861003dc217c00f70855003dc194400f70065003dc074400f70145003dc215c00f70853003dc018c00f70871003dc066400f707a9003dc186c00f70617003dc01ec011308130044c16bc011300390044c05d41161006b8435801ae10d2006b848b801ae1232006b8057801ae0f5e006b8496801ae124a006b848f801ae1236006b8023801ae000e006b8428801ae0f4e006b842e801ae10c2006b842f801ae10aa006b8459801ae0ca2006b8031801ae10e2006b8429801ae0f52006b8356801ae0102006b8409801ae0c2e006b8334801ae0c3a006b830c801ae00d6051c803ec22cc00fb0071003ec011c00fb0007003ec214400fb07a7003ec217400fb0861003ec217c00fb0855003ec194400fb0065003ec074400fb0145003ec215c00fb0853003ec018c00fb0871003ec066400fb00af003ec1ebc00fb092d003ec21ac00fb0869003ec245c00fb0919003ec1ea400fb0021003ec14a400fb0151003ec183c00fb0813003ec16d400fb08b1003ec01cc02e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x683004140106008e004180328010603a2004180038010610a2004183d38010610ba004184308010610be0041842980106028a0041842b8010608e2004180348010610aa0041842c801060086004183fe8010600820073840f801ce00ce00738036801ce108a007381fc801ce00e6007b8059801ee1086007b81de801ee076a007b81db801ee0812007b845d801ee1162007b820a801ee09f2007b832a801ee0376007b84098179200e700410039c019400e7006d0039c0fe400e708450039c001c00e708510039c1e9c00e7085d0039c218400e7085f0039c215400e701450039c216400e700430039c1ff400e700670039c207c00e700470039c074400e708530039c215c00e704710039c01a400e7) (ReplayFast.packedGroup 2 0x38c001c00e308510038c1e9c00e3085d0038c218400e3085f0038c215400e300430038c011c00e3058b0038c203c00e300650038c051400e308590038c1ff400e308570038c1b9c00e308430038c0ed400e303b70038c01c400e7007d0039c22ec00e708b10039c1b7c00e7011d0039c13e400e706bd0039c195400e707150039c15dc00e7))))
def a16 : List (Nat × Nat) := [(32,0x7982c00bc016), (34,0x6db07982c00bc036), (53,0x7983840f0069), (54,0xf305801e00bc037), (56,0x79837816006f), (60,0x798384192078)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x7183fe801c6107a00718032801c6000a0071845d801c60d9e007183ab801c61072007180388022603a2008984298022610ae008982388022610920089803480226108a008980448022e0ca2008b83258022e1166008b845a8022e00ce008b81fc8022e02ce008b80378022e108e008b82108022e088a008b82358022e08da008b82048022e078204268037c001c00df08510037c1e9c00df085d0037c218400df085f0037c215400df01450037c216400df00430037c1ff400df00470037c192c00df08b50037c059c00df08530037c197c00df00650037c001400df08bb0037c01f400df083b0037c162c00df083d0037c1b3c00df07570037c20e400df00730037c215c00df00630037c21c400df01990037c1eac00df08c30037c073c00df00e10037c1fb400df07330037c1afc00df08a90037c210400df08b90037c20bc00df01570037c09d400df006f0045c09640117025b00b440226008e00898032802260082008980028022611760089803e802261076008980038022610a2008983d38022610ba008984308022610be0089842a802260086008982c580226028a0089842c802260ffa0089841e802260d9e008983ab80226023a008984078022600d20089842b802260dce00898356802260aee0089803d802260a72008983e2802260e3200898416802260112008b83418022e091e008b834c8022e0d86008b8357805c2011306ad0044c001c011308510044c1e9c0113085d0044c21840113085f0044c2154011300430044c0514011308590044c1ff4011300650044c0104011300050044c22ec011306cf0044c011c0113011d0044c01f40113058b0044c203c0113083b0044c15dc011305390044c21ac0113083d0044c1d5c011305790044c15840113051d0044c215c0113007b0044c1f14011300730044c206c011307a90044c00240113075b0044c1b9c011300030044c1484011304c70044c207c011306190044c1b0c011306170044c19dc011306950044c204c011306030044c16e400ff081502e1401f610d6007d8004801f609de007d827a8000a00f70007003dc214400f707a7003dc217400f70861003dc051400f70859003dc010c00f70065003dc001400f708bb003dc1b3c00f7083b003dc217c00f70855003dc011c00f7058b003dc203c00f7086b003dc002400f70579003dc15dc00f706bf003dc1af400f704c7003dc127400050005845e800160d5a000584e7800160296000584c680016132e000584d0800160fae000584d980016137a000584e38001613a2000583ad800160396000584f880016000a007b8373801ee0602007b8184801ee13c6007b84eb801ee13d609dc8039c011c00e700070039c214400e707a70039c217400e708610039c217c00e708550039c22c400e706550039c010c00e7058b0039c203c00e701450039c216400e7086b0039c002400e708330039c1b3c00e707bf0039c13e400e706bd0039c037400e705e70039c15e400e706830039c13140005) (ReplayFast.packedGroup 4 0x3850039c275c00e703f70039c02cc00e7046b0204401c600ca00718026801c6117600718002801c6008200718405801c6000e00718428801c60f4e0071842e801c610c20071842f801c610aa007183d4801c6118200718036801c611660071830f81852009b00410026c202c009b00070026c2144009b07a70026c2174009b08610026c217c009b08550026c010c009b00470026c162c009b080f0026c1d14009b007d02bb40106000e00418428801060f4e0041842e8010610c20041842f8010610aa0041802180106008e004182c580106101e0041803280106028a0041842c801060ffa0041841e801060082004d841d80136000a004d845d801360d9e004d83ab8013600fa004d8038801361182004d8026801ce0af20073803d801ce0ac2007380a98074a009b00630026c21c4009b00070026c2144009b07a70026c2174009b08610026c217c009b08550026c0514009b08590026c010c009b07fd0026c01c4009b018b0026c2244009b00790026c22dc009b004d0039c215c00e702790039c01ac00e700470039c019400e700410039c001400e708bb0039c01f400e7083b0039c01cc011306cf0044c01a4011308530044c0664011306610044c1944011301d30044c22cc011306bd0044c019c011301310044c20ac011301490044c0904047900718020801c6107600718003801c610a2007183d3801c610ba00718430801c610be0071842a801c6008600718023801c60b16007180a2801c610b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8550022c0514008b08590022c010c008b07fd0022c0134008b08bb0022c05ec008b00650022c0014008b08530022c215c008b04710022c01a4008b08bd0022c1ab4008b09cf0022c052c008b098d0022c265c008b09a10022c1f5c008b09b30022c26f4008b09c70022c2744008b06e70022c207c008b061b0022c011400e708910039c277400e7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x738204801ce007a007381c1801ce06fe007380a8801ce049a01648022c2084008b00710022c2114008b00070022c2144008b07a70022c2174008b08610022c217c008b) (ReplayFast.packedGroup 0 0x1ce1166007381fc801ce01660073822f801ce08d60073812f801ce04ba))))))
def a17 : List (Nat × Nat) := [(2,0x7981fc0be04f), (32,0x3cc160016), (34,0xf305f02e416e0b0), (38,0x79833c17c0b0), (55,0xf305f82c00f805f), (56,0x7982f8160078), (57,0x2aa14ac1f00f306702d810007f03c81c80e206e02f01600a805002780e002e00e), (62,0x79833c13e08f), (63,0x1d00b805802a4148088)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1302 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1302 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1302 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1302 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1302 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1302 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1302 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1302 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1302 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1302 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1302 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1302 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1302 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1302 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1302 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1302 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1302 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1302 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1302 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1302 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1302 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1302 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1302 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1302 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1302 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1302 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1302 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1302 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1302 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1302 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1302 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1302 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1302 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1302 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1302 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1302 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1302 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1302 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1302 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1302 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1302 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1302 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1302 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1302 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1302 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1302 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1302 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1302 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1302 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 57, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1302 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3193) : outRef i%2≠0 → outRef i/2<1302 ∧ newAt (outRef i/2)=i := by
  by_cases he0_25 : i<1600
  · by_cases he0_12 : i<768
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
        · by_cases he9_10 : i<640
          · have h := routePg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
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
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
  · by_cases he25_37 : i<2368
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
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
      · by_cases he31_34 : i<2176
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
    · by_cases he37_43 : i<2752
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
      · by_cases he43_46 : i<2944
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
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3193 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3193 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3193 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3193 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3193 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3193 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3193 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3193 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3193 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3193 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3193 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3193 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3193 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3193 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3193 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3193 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3193 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3193 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3193 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3193 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 22, newAt (1280+i.val)<3193 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1302) : newAt i<3193 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
