import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x455d1091e7423508c878a07a41e807fc84f070484d441c1631e2016605947a805107a71e4836314cc3550d685300d7860c441821c088821e42fc18f15601ba4410439058018105f817d42f8115119c46604e81d5056816f05c825d094825004c01af07d41f306901a305e017705d8121 else 0x44346f626347072638a52263ca532b186e325ac6e029006e125a0ab21b8896a28f4615237c611278c6132374ab123789e246d919b463115a1510845152454714e483a14d49e114dc83828f053820e49e0466915944ac458117045b442878b114c79a26684501e609980db43680da436b) else (if page < 3 then 0x3391220468c7a143311fe47311ba468916144c51131c087001bf86fd1bacbda1ba0be01bc86ea2f8cbdf475c5ba1870b891868c5e472d160152854014f0b4c14f8c43478113b432037e0dd83780ddc3720dd115e4440241099c2682da4bd62f4cb642da8b652cad1bf46dd19c456d12d else 0x45991182b0cac22b04ac02ae0aba318cab72aecc6533f922d488d1cf47151bc445ca4f2930a4b2928a443124a47312ccea279d22248011ce47111a5465517e45911162628987261498425c4bea2fb497025e4bee2fa4bec23948e423a0b8e2398b8c33e51a4211883e210cb512100b4f)) else (if page < 6 then (if page < 5 then 0x3e74f9a3e6082a20ac82c20b4f7c3df47a23e08f783ddcf393ae4f133cdc6d23aa4602180c6043ca8f273cb0f293c98f251498529117845f11804613c14efd3bf0ea60924ead3a9123b48e923848951d1471d1be46a1198459d11931d8ad92b5cad648e5237489121847411c646f5197 else 0x2ff101140c0f512c0cb082bfcb0b2c00b052c34b012c18b092b10f3d3ea8f3a3cecfa83f8cf3c3ea4aaf2aacf2d3c68f8f3c5cfcc3c60f8d3f44f193e38fcb28e4a3628d0f073c30f08275c9d83b00f8b3af0fa63e24fb53e28fa5259095e25689593abcfab233c8d13e6c847212084a) else (if page < 7 then 0x4011000400d0054018da4368cd9642190884228ff23600fea3fb10ad35f4d7c35ecd7a41e10a53f5cfd941c50a134f0d3a41690593404d023ec8fb13ec0cf633c0f953e50f93426cce132eccb941ccc6b3d10f433d0907c316cc51313cf203c7906a3034ec9411cea02f30bf73ad0c03 else (if page < 8 then 0x13604d013244c312d84ab127c49310c443610804110fec3c70ee03a60e54bd2401cb163fecaeb36b0d9b361cd683584d403440d0733fccf533b0cc031d4c663164c4c3050ace2af0a5d29209e8267499325f08e9216c8441edc6f3187856515044780e040010418ffd3ff90013ffd002 else 0x267894b251493f254c931248090023d48eb23088bc22d48c822a489721e486f21a4863207c819204882520348051fe07e11f5c7d11f287bd1dec7761dc077f1da875f1d247231c586c11aec6b51b186af1a9c69819e466d1988659191c63b18b05f416745861470516143c52114044f1)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x294531b4c693174c592754c49274213126e49b530b1e992694c213071e3d26149947044c052fe4bf12fb49141f13620d7035a8d9e354cd8f3538d75351cd253480d1a34b4cab3290c9d32ccc963238aa22a70a952a9ca8e2a18a7428a4a2328b8a11280c9ec27349c827089ba26c09a4 else 0x4e8139f32fd2c24e78c5c4af139c4e6cc414aecc164e613974abcb7e4a9cb424e3d38e4a5138d4e30ab04e2d38a28e92884e25388277d27b4e1d38625952784e15384235d2714e0d38220c9267499870c497937d1b7537a4ddd24c0e1d37336b93704dbd36d4cbd29e2b712982b1528f) else (if page < 12 then 0x21687b52cccce31c2ccfd1d94ce91590b6e11dcb2f2cb4c440e1840c102cc45081818a046c0201c6c70e1c343e60e643890e201c7069814a0490dab4bd93ae36692f14eb53ac35f92ea4ba4d424b953a94ea13a734fd2da4e992d94e953a433dd2d54b513a34e88ce24b4d2d233052cf else 0x2794be827912f84bdd2f24bad2db4be4005429905d3a00f2248fd3924e40fca42d90b542d0fa342acfa142a50a73e1cf86405d09c4268f6342b10a04274f363cccf3441f4f113c38f0f41ad0143b5508241c106c2d54b1337fcdfc37d0df33760dc73704dbf375cdc63700dbe3510d43)) else (if page < 15 then (if page < 14 then 0x3b380130060248091ca3f3d84d333b4035d04b02171e0cb481cd053234ecce81bd4e092fbc9742e20022232482417f85fc374cf623d80bf2412cffc3be82363694ff33e90fc609acef93b3cfc73d7cb103fbc95b3d5c26a25746ff001cb2e23481d608840102b484382384ab43618a4d else 0x3024de62f74c3c2f5c5fb00790564b412c34ac12bd495d25d4a592734a3527d4a292a949e89884e652e842e0d5c0d08e082f70e051b1cded0d102133674d4130ece0737dc8532f9c36e1b90ddb31a05420830ff60dc0d8e20ece012748df8378434108dc01f1e8023d20a0c553818ce0) else (if page < 16 then 0x3a7882617fcdfd37c4dfa1bb0e021bbc8ca2380bca095ce0009603f52970e0319c836f34b0de4274c9e62144dd42b308dc1f74e042be90b72f10b9f003c82937348b63d4cec1230c7f9005c0192260dee3730d9037c0dd2377cde21520deb37a4dea3740dce3774ddc4238c371be836a else (if page < 17 then 0x8f8dca28ec4f23370eb50d84dc237b04572b4c36637583433778cdf1070dd925d4bf01ba46e62b60dfe183c52417e420a0d5036037247b81ee470f1488c3d30f8bf42ab4bf10d7c37a2b3c2141bec22a2b982550dc4be20d943790df43590890ab537ec97208345fd37542343bd8225 else 0x13af0ad420925ec228304cd9c0a4823b3794218210824008f05251e00ae92b9cde82b94ae42f2483c2cc0dcb1eb423f2b44251044820b088096d00382391800536)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4eb482b0d893ad4eb53ad2010dd01ef87e40d853ad4eb4ddd20a87b41ed48f00da4994233435037d83763394cb82b60ddb4eb4ddc4eb53ad21ac11338293ad2020bfa0ce03531b4c3602fe46b92fe13ad4eb42134eb48061edc7bd1ae13ad2034ded4eb48054eb400f4eb400000047e8 else 0x4eb53ad4eb453e4eb53ad4eb53ad4eb53ad4eb53ad2b553ad1e613ad4eb53ad4eb435f4eb4af04eb4dd44eb53ad4eb489c4eb4e034eb53ad21dd3ad4eb53ad3768df24eb53ad4eb53ad209ca6018c0844373cdd220b13ad37d4d7a2ba13ad4eb53ad375cbed4eb53ad4eb53ad4eb53ad) else (if page < 3 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad32993ad4eb53ad4eb53ad1f693ad4eb53ad14393ad4eb53ad27413ad1b493ad4eb46ab4eb53ad4eb53ad4eb53ad1bad3ad4eb53ad1f013ad4eb53ad4eb53ad31093ad1b553ad2b5c3564eb53ad4eb53ad1bc13ad0d613ad4eb4366 else 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad)) else (if page < 6 then (if page < 5 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad else 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad) else (if page < 7 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad else (if page < 8 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad else 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad else 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad) else (if page < 12 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad else 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad)) else (if page < 15 then (if page < 14 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad else 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad) else (if page < 16 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad else (if page < 17 then 0x4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad else 0x13ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad4eb53ad)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x12f08fcbc2232e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801d2c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019680ac04a00dd603b01680aef01680ac017d80bc05a02b948446500a801c00c00520260120022500a803400e00600290130092500a803400e00600290130022500a803400e00600290120023380bc052027bc052027003ee02f014809f501680a404b84082021008e1020808403304042019008c101080740230404201d00cc1010807c0230404201f00ec7c2231e04f017804001f00d005801d1e04f017807c02000f806801d1e04f017807c02000f805801d1b081c6813405a01d00700360120055b01d807c037d807c03600b8c84463009802c00e004001900b00523009802c00e004001900b0022c80e4032009b201900b8027900c805c01317081c5812c05601b006002e0120035700f806402fb807c032017f806402e0078802400a0030010004401c00c8802400a0030010004401c0088402200d004c20110078026780bc03e00f9e01f008803ef00f804401f3c02200f003cf008803c0173405a011006da01d0088036d0088034017d008803401724052011004c900c804401348064022009c8044012007,0xec50eaf0e990e350dd10d6d0d090ca50c410c140be60bb90b8c0b760b120aae0a4a09e609b8098b095e0931090308d508a70879084b081d07ef07d90775071106ad06970633060505d805c2055e04fa04cc049e0471045b03f703c9039c0370030c02a8027b024e022001f201c501970169013b010e00e100b500870059002c0000) else (0x282111a0020008203e01e00e0060020c102080e40638204101e80870408203d018e0810407a039c102080fc0638204101f80e70408203f01eff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bfd02080f403bf408203d016c101e80b403bf408203d01ac101e80d403b0407a035016fd02080f40770407a03b016c101e80ec06b3b09bcec25f3b096cec23f3a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c80353a05d01e807c03c01d80a8035e408203900cf902080e40530407202900cf902080e406b0407203500cc101c80d4053e408203901bc101c80dc03304072037014c101c80dc06b37097cdc23f3708ccd816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601f00e006e02600b4d42233405a01d007803801a80c8049d407a03500af501c80d404bd407a035019fa0350198057901a80cc04bd80dc06a033e20410188046080c4052011820310168046080c405e011,0xc920c7c0c180be90bba0b8b0b5c0b2d0afe0acf0aa10a730a450a1709e909bb098d095f0931090308d508a70879084b081d07ef07c107930765074f07390723070d06a9064505e1057d054f052104f304c504970469043b040d03df03b1039b0385036f030b02a70243022d01c9019b016d013f011200e500b8008a005c002e0000)) else (if page < 3 then (0xf2071034819ece161b384becc0e603b01b80d0067023009ac6103b0853ec2141b084dec212fb0847ec2119b08446c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083f817c09e01ffe05f02b813ef816c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02d813eba145ae03700f805d02d015009801cfa06102e8077e81840ba04dc205d02d8077e81840ba05bad8506b611fad03680f405e02e016c09401af206102c806708164092019f206102c8127081640ae019f206102c815ea6147a9846ea6103e206102880478814409a011e205102780470814409e011a204f02480468813c09a011a7847e9e111a701b80bc050027812808c00ecf027811c01f9e04f025803f3c0de04f025e781bc0a204fcf02f814409f9e051027812f3c19604f025eb02d813c0979e0c7027811e8213ba084de8212fa0847e82119,0xb100ae20acc0ab60a520a3c0a260a1009fa09e409ce09b809a2093e08da0876081207e407b60788075a072c06fe06d006a2068c062805fa05cc059e0570055a054404e004b204840456042803fa03e403ce03b8038a035c032e030002d202a4028e0278021401e501b601870158012900fa00cb009d006e00580042002c00160000) else (0x2fa11fbe8446f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f81ec0b603bfe07b03580eff81ec0d605bfa07b02d80eff81f40f603bfe07d03d816ff81f40f606bbc859ef2161bc8506f213bbc84def2111bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038fe07702b80dff81dc0ce057fe07903b80dff81e40ee057fe07903b819fe81e40ea035b88586e214fb88506e213bb884bee212db884a6e211fb88446e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3f81bc09e02ffe06f033813ff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce04fe206f035813fe81b409a02de206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137e81c40da06bb584bed40ea03d01b80d806b02500ab881a4092029f207103480a7c81c40d2049e206903380a7881a40ce049,0xc8e0c780c620bfe0b9a0b360ad20aa40a760a480a1a09ec09be0990097a0964094e09380922090c08a8084407e0077c074e072006f206c4069606680652063c0626061005fa05e405ce05b805a2053e04da0476041203e403b60388035a032c02fe02d002a202740246021801ea01bc018e0160014a00e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x1d60bb05782afac1760ad055f582bc15a0abb805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548290110028e905c82a414fd20e7054829ed815c0a8053828810c026e705b82bc14fce0af054829edc15e0a9053f0830414209dc10508274123820a104e82670414209f04eef02f814009f04d023803d3e09b04b823f7014009d04d025011801cdc05e02741340940460073701780a004e825011801cdd05e8274137ba0a104e826f6c17609f04ded82ec13a09bdb04f82741377609f04e826ee014009904b0250110018d805c02801320940440062d813c09804b824810c016d604f026012e092043005b5816c09804b824810c016d605b027812e092043005b5c16e09f04beb827c132097b704f826412fa20b1048823eb813c090047822810c00ecf057827c11f9e09f048823efe17dbf85e6fe171bf8586fe141bf84eefe137bf84befe12dbf847efe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be8586fa15bbe8506fa13bbe84defa12d,0xd290cfa0ccb0c9c0c460bf00b9a0b440b150ae60a900a610a320a0309d409a50976094708f108c2086c081607c0079107620733070406d506a6065005fa05a4054e04f804a204730444041503e6039003610332031c030602f002da02c402ae02980282026c0256024001dc0178011400b0009a0084006e00580042002c00160000) else (0x68833c18e04fef068833c18fd60db067832e000c105f02f01700b00504041820a1020c041820b1020e082c4142041808304172041c105c8284083820b90588106020c105e81070417a0a1020e082f4162041c105e82e4083f80bd05d02d015809c01e7e830417a09dfd06082f415b820bd05682770417a0b504ee082f416a0adfd06082f4177820bd05d82770417a0bb056fd02f81780bb05902a8075f40be05e02ec15409a01d5d82cc15609bf906082e4133f20c105c82a7041720a904cfc83041720b5c105c82d4133820b905a82a7e41820b905be082e416e099c105c82dc153820b905b82d7d817c0b805b82c814c036f605f02e016e0b204b00dbd817c0b7059029812c036b7059829c12fee0b905b825ee416e0a704bfa02e016a0b20520250069e80bc05a82c814809401a788304162091f106082c4153820b10548247c41820b1056e082c415a0a9f106082c415f820b105782a7041620af056f702f81600af055029805ddc0be05802bc15408e0177702f81600af053023805ddc0be05782a814c08e0175782ac14e08ffd07682f415b780b005682a814808c0167602f01600ad0520230059da0bd05682aee815c0ac055828811402aea05702b01560a204500aba81740ae055828811402a,0xe830e540e250df60d9f0d6f0d3f0d100ce00cb10c820c520c230bf40bc50b6f0b400b110ae20ab30a840a550a2609f709a1094b091c08ed08be088f08600831080207d307a40775074606f0069a0644061505e605b70561050b04dc04ad047e044f042003f103c20393033d02e70291023b020c01dd01870131010200ac00560000)) else (if page < 7 then (0x2020fd07c8306020ff0708306020ff0788306020ff07c8306020ff07e8306000ff07d03b81bc0be03f4001fe0f6077037817c07e8003f41f40ec06e02f00f9fa0f50768376020fd0768376020fd07a8377f41f60ed05efe03ec1e40ea06d02e80f5fe0fb06d82effc1f60eb05dff83f41f60eb8003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c4001f20f607403601700788083e41d20d98083e41ea0e9ff07b835c16ffe0f707382dffc1f20f706bff83e41ee0e78003c41dc0ec07402c00e10007883b81d80d005801c2020f10748347c41da0e9068fe03b41d40e406602b00d9f80f007683901980ac0367e83c41da0adfd07683ac15be20ed07582b7e81dc0ec075832815406af807803a41cc0e406401a3e41e20e9054fc83a41ce0a9f1074839c153f20f1074839fd81dc0e8073831814c0668003841bc0dc06c02800c10007083781b80d00500182020e106e8367f01c00dd06a033013805cfd070837413bfa0dd06d8277841ba0db04efe83841ba0dbfa06f03701b60ca04d016be01c00d906b0350190058f806c83581a80c804c0163e41c20d904cf083641ae099f907083641afe00e0068833019009002870834419e091f1070834419fdc0de068033c1940c60477703781a00cf065023809dde0cf047813fbc19e0c7047f7834419e04f,0xf7e0f4e0f1e0eee0ebe0e8e0e370de00d890d5a0d2a0cfa0ccb0c750c460c170be80b910b3a0ae30a8c0a5c0a2c09fd09ce099f0970091908c208920863080d07b707880759072a06d4067e064f062005f105c2056c051504be048e0438040903da03ab037c032602d0027a024b021c01ed01970168013900e3008d005e002f0000) else (if page < 8 then (0xba04c0214074018b604c021406c018b404c0214068018ae04c021405c018ac04c0214058018a804c021405001898042808c0313c0980428078031fc08503f004fcc10a013f004281c0027c0085030004ee810a03a009d402140500139e04280780273808500e004e6010a018009f3c09dc706371c08dc1060704081fe07ffd03efd81efdc0efea075f1038f781bfb40dbd606be9034f3819f840c3ba05ddb02dec81675c0afa2051bd01edd80eee40736e037b501ad980cec40635e02fad016d580aea40534e0279f00fce80766c037320199700bc880463c01f0a0058083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c1,0x7d40798075c072006e406a8066c063d060105d205b005810552052304f404c5049604670451043b0425040f03f903e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a02550240022b0216020101ec01d701c201ad01980183016e01590144012f011a010500f000c00090006000300000) else (0x2d816808501b00d3f815c08503f00bbf015c08503e00bbe015c08503c00bbcc15c0850177802b810a0700177002b810a0600175d02b810a03a0175b02b810a0360175a02b810a0340177f02b010a07e0167e02b010a07c0167c02b010a0780167982b010a02cf005602140e002ce005602140c002cba056021407402cb6056021406c02cb4056021406802cae056021405c02cfe05402140fc028fc05402140f8028f805402140f0028f305402140515008503980a3c015008503800a38015008503000a2e815008501d00a2d815008501b00a2d015008501a00a2b815008501700a2b015008501600a3f810a07e011fe02140f8023f804281e0047e6085011f802140e0023e004281800477408501d008eb010a02c011d40214050023fe04f02140fc01efc04f02140f801ef804f02140f001ef304f021403d3c085039807bc013c085038007b8013c085030007ae813c08501d007ad813c08501b007ad013c08501a007ab813c085017007ab013c085016007aa013c085014007a7810a02300f7f027010a07e00e57027010a02e00e54027010a02800e7f026010a07e00c7e026010a07c00c7c026010a07800c79826010a018f004c02140e0018e004c02140c0018,0xe160dda0d9e0d620d260cf70cbb0c7f0c430c070bcb0b8f0b530b170ae80aac0a700a3409f809bc09800944090808cc089d086e083207f607ba077e0742070606ca069b066c063d061b05ec05bd058e055f053004f404b8047c044d041e03e203a6036a032e02f202b6027a023e020f01d30197015b011f00e300a70078003c0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x23805c00e38a1bbf10375dd86c7ba0d87621a688af621a7ec034b115c540aa01569c339113e98337113e9433789814c026ce0646225ce064b9b0c8e24052009324187888722110c400a001061c2fbbe85cf730b4ed215fd7c20d83011800cfe07e02140fc07cfe07c02140fc078fc07c02140f8078fe07982140fdfc08503f01cff01e608503e7e02140f8073f807982140f1f008503c01cff81e008503f01c3f01e008503e01c3e01e008503c01c3cc1e00850387f038010a07e0307e038010a07c0307c038010a07803079838010a060e004281cc0c1e00e004281c00c1fc0ba04281f8075f80ba04281f0075f00ba04281e0075e60ba04280eae810a07301d7802e810a07001d7002e810a06001d7f02d810a07e01b7e02d810a07c01b7982d810a036f005b02140e0036e005b02140c0036ba05b0214074036fe05a02140fc034fc05a02140f8034f805a02140f0034f005a02140e0034e005a02140c0034ba05a0214074034,0xb3e0b1a0b030aec0ad50abe0a9a0a830a5f0a3b0a1709f309dc09b80994097d09660942091e090708e308cc08b5089e08870870084c081007d407980769073a070b06dc06ad067e0642060605ca059b055f052304e704b80489044d041103d50399036a033b02ff02c30287024b021c01e001a40168012c00f000b40078003c0000) else (0x1c08ddfc00ddb3003800c1bb8db225bddc6db9681b405adb46c512beda363ed8362cac0d602b6c635889565406a0153581a77571a6f4e1a1c49b260330099a20ce6249920190048cbc64bcb8649c9463511de4a31be4831ac740ba01d636311e34310c6c0b601b62230688d711183f1018363405a00d30717e445f838bf7830bf31702b805d7e8bca22dbf45e7bf05e58b015802cbcc5d1114de62e9de42e8c500a80145d22de888ee816ec4471102880456f0b4e21fb745a787813c01eb4c593b2457fafc569109c240920095682aad001000404fe275cea26bcd6261fbc3cbf2876a23f8f817c03eed073e23d8f017803ce78712239,0x7b107990781075d0738072006fc06d706bf06a70683065e063a0622060a05e505c1059c0578056005480523050b04f304cf04b7049f047b0456043e0426040203dd03c503ad03890364034c0334031002eb02d302bb02970272024d0229020401ec01c801b001980173014f0137011300fb00e300cb00b40090006c004800240000)) else (if page < 12 then (0x7b03580afb819c04fdc0ce047de069033d880e406a0330190045cc0d79c047cc0cfec0b601bf605b025f702b805fb815c08f7c0ae047ee05902bd480e405a02b01500256c0275c0276c0af7409a00db2049004d180cc056027012008e006a201900a804c0240012b011ce023940479804f6013b804ea0139602b005ec01a00b8e027003dc0120079f81fc07ef2477d13ef923bfcf80fc03e77e3b489e7bf1dafbe1da67807c01e3b51d544e7da0ea62739c81e4072eac741138f563a1f543a0f5239fce00f003874239689afa11cbfa01cac4d7d00e5bcf8e573503a80d5cb8e32267e58717133f2c38cf2a38bccc0e603371838189978b1c044cb3203900c9c08dda261,0x81f07fe07dd07bc079b0751073d0729071506f406d306b206910670064f060505f105dd05c905a80587053004e604d304c004ad049a04880476046404430424040303e403c0039b0383035f033a0322030a02e602c1029c02780253023b0223020b01e701c201aa0185016d01550131010c00e700cf00b70093006e004900250000) else (0x2f80fc04001f40f4079036010406b2d09580fe05f027de01f008003e81e40ec05802080d7c989ffbf89f7b589e7ab89cf9789ae7f8a0604022009002800c004e5e0f20757e03e01ea0f20720353b01600ad0550290119f40be05d82c815409ae7071b3a197f391977cc167f60f3f7079fa83cfec1d60abfb07783afb41d60abfb07683afbc1da0ebef073829fa41ce0a7e9073831fdc1d20e7ef074839fc81d40e6072028bcc1d7e60e7eb073fd836c137b60cb04dee836c137f60dd06dfb835c12fae0c704bec835c12fee0d906bec835c18fe40da06b0350125e60dbf306bed835fa81b40cc0658228095cc0d6064031c10c046e5042ea82173410b92085a5042ca82163410b12085a3042c982162c10b0e085ee073ea073,0x8c60855081707a6078e0776075e0746072e071606cc06a7065e061505cc05b6059e05860571055c05470532051004ee04cc04aa0488046604440422040003de03a2038d037803630341031f02fd02db02b9029702750253023101f501e001cb01b6016d0124010f00fa00e500d000bb00a60091007c00670052003d002800140000))) else (if page < 15 then (if page < 14 then (0x8003ec1ee0f207883841bc0d4067828012555025c0ae03700f806002f01680a401c004aa804f017803c0093509984b42560a701fc0f6077028013c01d2d095829c07f03d81dc0dc067028013c01d3509984b42560bf03f810007f02780f806fe40f1077839019e0a29c02000f2072034019e0b005682a4144070ff07d83dc1e40e406a032c14409288014009e04d01800b404001f008c4012005001800a4040011007001e20090024811c060020008803b8183c81d40e4011f102881265c0ae03700f806002f011d80100071030817809202000cce010007703b01a00b00387f037819e8007f038810407c03c01c00a4041cc0ae054029c1440869a84cc071037813e6a13301bc09e02fba0260060828410a05d02d81376c19c0850026082f01760af05682140591403a01600a604280a21c06d82f014008500e6d82f014009d0428073b41d40c105e827410bfe0f2077839019e0a28003fc1dc0e406f035c17c0bb0514d426603f81bc09fc706b833e020ff06e83681a80cc060f982f81700b704b4b815c06e035810407c02f016803a000ff079837817c07e8003fc1d60de06d833c17de00ed07503901980ac8003c41dc0e806802c37813c01fec0be05c02dc164096f205d02d01660a204979438b0e082c7c81de0e406782bc1453087be0d106781b80bc04f025011a000fd07d03d01d80bc8b81dc0be058029811c02e8003841bc0d80680282f813c01fdc0e706082f815e0a904700bac008003081780b005001055400500180099c0ae0478b01d60bc058029011802c88014006002000880380190005e02080f8078038018008003e01a0074b815c072037019007c03b01b80c005e02200900380097e07f02000fe07a03b013c07d2d09580277007802000fa071037014008202dbe03f010007f03e81d00b804101df2d07903a80fe07d03dff03e010007f03d01e40e8071037019c0bc038,0x15a8151d1490145113c5133912ad126411d8116810f7108610220fe30fc20f6b0f070eaf0e8e0e1d0dd40d960d580cf20cc30c6d0c220bd70b8e0b450afc0a8b0a4d0a2a09d30997092608dc0885083c07f207d10788073f070e06c50652060805b00566054504e2048b0459043803e0038902ff024d01e901c5015400e300970000) else (0x2600b0038010005e02e01600a1fa0f207883ac1a00cf05802176383800be05a027ec702d015b398330190071028813ee8027010a01cd620d403501980c80540260120044004d8e2650e383c819fbbc4c3b6c4b7a2449bb1c4af64843369843b9204777904538d046f83045f88046ba184937e045ba702e00f0066032010007d03c81c40dc0500186ec357ec71396c7079ec7039e7830415a0a00428043620217f81c0085039017c0b404fd8c673042dd004f021403de80bc05c02d410b9e0b0050021402110028010406002d00e804401d0007f83e81bc0be04281fb8183f810a07e0396ee36281680ada6810be40e706702162c05e02c010a03b01780af7817c09fe00ac0428104062011ba05b021408203f00ff302d81500a7042c001f80fb07b83c81bc0dd068028010a05cfe078033c1740b8056028013c09004282000fc06c027810407801f00d47813c07f027810403e01a008803a000ff07d03b81bc0beb803c010007f03881b009e041008f1c1f80f2073033c10a07cf30428104072029fc07803b41d4085f305c0214069e60ce042f903c41d40c105e82c015e0aa042c802140219cc4d426612d09582fc08504001fc0c204f02080f806002f00755409701b809e03e01d80c005e02d0027302000fe06e034019c0bc05701f009b3989a84cc25a12b05f829c08503f81b80c204f02080f801d1403dc1ce0b004280a21805c028010a07903081673a8217a11c640d4066,0x10a2103d0fda0f9b0f760f2a0ef80e780e390e210e090df10dd90dc10da90d910d790d610d490d310d190d010c670c4f0c370c1f0c070bbe0ba60b500b2b0af90abd0a810a1d09c609870955093d090e08b60895084c080307c7073c065705e6059c052b04d40498045c042d040b039b037902ab022b01ae00ed00a2004a00320000)) else (if page < 16 then (0x37817c0a004f825811d1403a01700b004280a2e803701780a00428073f01c00dd06d0216fc10b9cc19c085fe042817c09e01fe383a810bb1c0be04f00fc580bc05d02c015c0850165d02d010a03d016e73042813ab810a04f008803f8e0f20738217cc13c085008803ed816808501c804f0682d816808501cf1c1e6085b605a027810a03900f7f02140fe07a03881b00bc04f01f0047a083c81e00850387e83c415a085f304280d3f01f008503e81e80f2076036016006be60bc04281ac05a02bfd079837013a085f304281f407be60cf04280c405be60af04280e4051c0042e08214102041ddc6c5079ff02140fc04ef207002140c004eaa8110048014006002d014808002200e0024500f9078830410a028f906c0304140099042fe83e01e20c104281e00590007883841b00d70678282000e106f036019e0c1048ff03f41e20c104281f8059f20f1070030410a060014554027804401e004aa8110028013c0820300168074022004fd078838018208503000b3f41f20c105a8217e01b20d604c02178e0fc04281f2000ff07e83ec19e0be042de02e814009e04e8216f01600ad0550217a81740ae0558216740ba05b02d015808503d00f807802c00d7e03d41e40b4042de02e016a0b2042f902e816c0b3042ed02e813c09b042de028013a09a042f803a41cc0a8042f302d815c0a7042f0313883c81ce0e48502aff038010007f03d01b80c205e02e016007c020b801fc0fa071027810405a011,0x10de1095104a0ffe0fc20fad0f880f4c0f290ef70e9f0e630e3e0e020dd20d960d5a0d1b0cf80caf0c320bf30bc40ba20b250adc0aa00a710a3509f909e309b4098f096009240897084c080307ad075606ff06a9065306140594053e050204c60496043f03f603ba037e02f302b7027b023f020301c7018b014f011000fb00640000) else (if page < 17 then (0x9a84cc25a12b04bc10007f03701780a004f01f003abc14009f04b0216f00f804001fc0f206802c00e006fc00d805c028010a06000c4281974419e08f9802c00e004001780b004f0100047c41c20d7068033c13e08e042de02ec16e0b5042dd008f027810a05e01f0080034016bf02000fe07a03b015c07d7401780bb0428084023760b705a828410b9e0af0500214021dc0cf05782b4154085ce6085035019bac10a066009fc82c01520a6042ce612e07c83c01d60cf05702140e004f017f1707f03c01d608503b81bc09f3509982fc0fe04281fc0ec05e027807e480b083ac19e08502f013803f7e04001fc0e605e01f6f821739858010a06102f015c0a002000eec02f413208500c5d006e026810a01c880140082029010006402200ef204f026010a07f03081780ac05002780f803e018008cf02140fe06e02f01740b604f01f007c023b00b804c825810b8301e40ee05c02c011c08501700b00517441e40b8058024010a02e01600a2e016008501b00b8050023ba009804280624905882140c205d02b67312482140c205d02b4001e60cf04281f809fe60be05e02ec13403ae320ea07301fc0de04fddc26a13305f81fc09e04281fc0bc05002780f803e011d38085028813c0237e08083f81e40e004f02140c205e02780fa2005002080b403a0110076c60b0040410a06102f013c0417e07f03c813c08503081780a004f01f008003c00efe07903b816009e047021407f3c085027804401fa7010a061028811c0237f08083f81e40e004f02140bc04fe004f0214042011f007002140a204f008ce017007802140fe07d035813c0236004001f40c205e027808003a011ba011e04f02140bc03e010006801d3f09a84cc25a12b05f81fc08503d013c0770007f83c81ce0de06b833c10bcac1e40f007502140de04f017dd011b04b823c0f606b82c415c0a604281b807c02f014806802200eba010006f031c1780ad05002140399c0a0042f802b810007103701b00a003e01800bc05400ede05f028013e09a04b5041d80eb06502e815c0aa01f00f007603001780a803400e,0x17d0172a16ee167d1627161215f0157e151b14df146c141513c9138d1351130812d612a7126b11df117910fa1095104b10360fc30f870f480ee40e330da90d6d0ced0c7a0c240bf20ba70b5b0b110ac80a7c09c8098908fe08a70841079c073906fd06b10640060405bb054904d8046503d90375030f023401c1019f010800bf0000) else (0xc685d02610c8c47e23d08003781b60cf05f02e015c0ac051028012e08a04281f80dc04f01780b4052010007dd006d82c410a07e0108043c81b60b105702140fc020008003bc81e00db05882140fc06f017c781e40b1057027810a02d00e803bc81620ae04281476383c816208503f7903401620ae04281fc0320109a84cc14104001fc0dc05e01f00c005e00ece60f205882b810b1006d82c41580a8042814005001100767304281c40da069014cd426612d09582e208003f814009e03e0076c707903c01620ae04281fc0a002f0075d006c02c410a018ce6085011d8821407f8d01ae0ae04b821407ffe0f205d82c410b740ae04281fc07ffc0ba04f02140fc03fb1042813b1a027c12e08501c80a796039810a05a023d8825810bd044d42660b803c81e0085037014006002b013cd426612d095822208003f814009e03e0075f810007f039813c07da00cf042813803e011007cac08503901680ac012005001b4e08b045011005882140a0019008803a7810006102f015c0a003e010007c03200eba04f021407e02faa811002800c005a02000c804401c0049a84cc11107802b8100071037014007c030017803ae8036c16208500e5d007903c01620ae05602a013c08503f813c05e019,0xe580cfb0ca20c320bcf0b5e0b220ae30a8009f409b5093708eb085f07df07a0077b0759070d06d10695064c062a05de059f057d04e30457040d03b7035202d20248020c018c00e600a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1125 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5039 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x10000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000010000000048008000410050050080042040004000000080000000a20000018000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5040 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5040 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5040 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5040 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5040 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5040 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5040 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5040 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5040 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5040 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5040 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5040 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5040 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5040 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5040 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5040 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5040 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 37, refAt (1088+i.val)<5040 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1125) : refAt i<5040 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5040, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1125) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5040, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1125
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x627008fc0904023f0699008fc21cc023f0399008fc1a7c023f032b008fc21d4023f0635012e401ae0e92006b830d801ae10ee006b82c1801ae0f8a006b81eb801ae07aa006b83e1801ae02b6006b844f801ae1152006b810c801ae1126006b82d4801ae0ce6006b82d2801ae116e006b832f801ae0ab2006b82a9801ae0a9a006b82a2801ae0eba006b829d801ae0356006b81d2801ae00fa006b803c801ae07a6006b8109801ae0bfe006b803b801ae0422006b82fe801ae0e02006b82c3801ae0afe006b82bb801ae0ae6006b81e6801ae0736006b808f801ae008e006b845f801ae0a7a006b829a801ae0ec2006b8296801ae0eae006b83af801ae0716006b82b6801ae0e6e006b82f7801ae0bda006b8405801ae023a006b8295801ae0b82006b814f801ae0d2e006b8035814ca02b708bf00adc22dc02b7065f00adc156402b7055300adc153402b7054500adc14f402b7053500adc1d8402b7052d00adc1d7402b7053b00adc1d5c02b708a900adc227c02b7089900adc0e4402b707c500adc0f5402b7061900adc1e1402b7056900adc1d2402b7038b00adc182c02b7060900adc22f402b7056b00adc159c02b706eb00adc189c02b703b500adc18c402b7062d00adc22b402b708c300adc130c02b703ef00adc10fc02b7073900adc145c02b7052500adc15fc02b7052700adc1cdc02b7052100adc147402b7051b00adc146402b7051500adc1bec02b706e100adc014402b7088d00adc011c02b7088500adc125c02b7023b00adc1d0c02b7015b002041b86116e06e1832f81b860ab206e182a981b860a9a06e182a281b860eba06e1829d81b86071606e1844f81b860c1206e1844c81b860c3206e1837581b860c4e06e1831881b86118606e181f781b860a2e06e1829e81b860a6a06e1829681b860c1606e1821f81b860a4a06e1829381b860a4206e1828e81b860a3606e1828c81b860a2a06e1837d81b860e6a06e182b281b860ea606e182be81b860c3606e1843b81b860b0606e182c281b860b1606e1826181b860b5206e182de81b860cf206e182dc81b860b6606e182d681b860b4606e182cc81b860b2e06e182c781b860daa06e181da81b860e9206e1839c81b860afe06e1839b81b860c5a06e1845681b86117e06e183b081b860eae06e1845481b860f8a06e181eb81b8607aa06e1817981b86100e06e1817a81b86074a06e1842881b860f8606e1830a81b860e2206e183a581b86054e06e1815181b860f6206e1829981b86097206e1829581b86096206e1837e81b8602a206e1802981b8602de06e18370820e602ca0839841c81572110b08b70442c197c110b05590442c154c110b054d0442c1514110b075d0442c14ec110b038b0442c227c110b06090442c2264110b06190442c1bac110b06270442c18c4110b08c30442c0fbc110b05170442c14f4110b05350442c14b4110b060b0442c10fc110b05250442c149c110b05210442c1474110b051b0442c1464110b05150442c1bec110b07350442c1594110b07530442c15f4110b061b0442c21dc110b05830442c1614110b058b0442c130c110b05a90442c16f4110b06790442c16e4110b05b30442c16b4110b05a30442c1664110b05970442c163c110b06d50442c22fc110b08a90442c0e94110b07c50442c0f5c110b03d50442c1f0c110b007d0442c01dc110b00590442c115c110b02a50442c2214097108c383e28230e07ae08c381ea8230e05e608c384038230e05ea08c384288230e0fee08c383058230e0c3608c3836280dca0dd708990375c0e440dd707c50375c0f5c0dd703d50375c0bcc0dd708070375c0bd40dd702ed0375c21440dd707f70375c18540dd706110375c18340dd7060b0375c18240dd706190375c18140dd7061b0375c18840dd706eb0461c1b14118703730461c1c84118706b50461c18cc118706390461c1904118703510461c0d341187023d0461c08fc118703990461c0974118703930461c0914118708750461c0edc118703190461c0ef4065106eb83e281bae07aa06eb845b81bae0cbe06eb82ac81bae0aa606eb82a681bae0a8a06eb829e81bae0a6a06eb829681bae110606eb846181bae009e06eb844f81bae0fce06eb845f81bae0ec206eb83ae81bae0a7606eb845481bae074a06eb839a81bae0aca06eb83a981bae0afa06eb830d81bae10ee06eb82c181bae0b0a06eb82c581bae07ae06eb83e181bae071606eb830581bae0c1206eb82de81bae098606eb81f781bae087e06eb833c81bae0b5206eb828b81bae0a4a06eb82dc81bae0a4e06eb82d981bae0a4206eb82d681bae0a3a06eb82d181bae0a3606eb82cb81bae0b3206eb828c81bae0b1e06eb828a81bae0daa06eb846281bae0a5606eb800481bae00fa06eb837e81bae08d606eb815081bae110a04b88004c0e3c001300210004c1bac00130009034b42316113e08c5845b823160cbe08c582ac823160aa608c582a6823160a8a08c583ae823160a7608c5839a823160aca08c583a9823160afa08c5830d8231610ee08c582c1823160b0a08c582c582316098608c582d4823160b7a08c5833c823160b7208c582d9823160b5a08c582d1823160b3208c582cb823160b1e08c5836a82316118608c583f3823160a7a08c5829a823160a5a08c5844182316117e08c583ab82316115208c581d2823160f8a08c581eb8231607aa08c583e182316054a08c5814f82316097208c58442823160e7a05328461c22dc1187065f0461c1564118705530461c1534118705450461c14f4118705350461c14b4118708830461c1d841187075d0461c14ec118707570461c1fdc118708a90461c141c1187089f0461c2264118707c50461c0f5c118703d50461c1f0c118702f50461c144c1187066f0461c14441187050f0461c1434118702f30461c201c118702ed0461c0b9c118708510461c182c118706070461c1c441187074b0461c0a9c118702a30461c14cc1187052b0461c0354118705030461c230c118b08c70462c1364118b08c50464c232409b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1ab0035c22a400d703a50035c01f400d706e30035c149400d705270035c148400d7051d0035c146c00d707c50035c0f5c00d703d50035c1f0c00d702190035c224c00d705a90035c19cc00d705a50035c01e400d700770035c06d400d703d30035c22fc00d7061b0035c21dc00d705830035c1d2400d706090035c047c00d702130035c084400d7006b02e0c17fc0b8305fd02e0c14540b83070102e0c14640b83058702e0c145c0b83057f02e0c17840b8305df039b4047e0b52011f83398047e0b4a011f82cd8047e07a6011f844f8047e0f8a011f81eb8047e07aa011f81798047e100e011f817a8047e074a011f830d8047e10ee011f82c18047e10a2011f83a48047e02b2011f80ae8047e0e8e011f839b8047e0d3e011f81858047e0afe011f82c38047e0b1a011f82c88047e0b2e011f82ce8225a00d707c50035c0f5c00d703d50035c1f0c00d7015b0035c227c00d708a90035c086400d708930035c16a400d706730035c169400d708b70035c197c00d705590035c154c00d7054d0035c151400d7075d0035c14ec00d701ab0035c0e9400d7007d0035c01e400d700770035c05a400d703d30035c22fc00d708990035c0e4400d702f30035c201c00d702f50035c186c00d708770035c160c00d708510035c1cd400d705650035c1d4c00d707f70035c182400d706190035c181400d702130035c084400d705ff0035c17f400d707010035c161c00d705810035c01ac023f03b5008fc1794023f) (ReplayFast.packedGroup 1 0xd708b70035c197c00d705590035c154c00d7054d0035c151400d7053d0035c14d400d7052d0035c182c00d7089f0035c1d7400d7053b0035c056c00d7))))
def a0 : List (Nat × Nat) := [(4,0xaa811002800c005202000e804401c004), (53,0x2220f206c02c415c098042808002200e), (173,0xf205882b810a07e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b803b801ae020a006b8051801ae01fa006b804e801ae01a2006b81d3801ae0f2605428029c226400a708b70029c197c00a705590029c154c00a7054d0029c151400a7053d0029c14d400a7052d0029c00dc00a7083b0029c08dc00a703990029c186400a706090029c22b400a7062d0029c189c00a708830029c227c00a7075d0029c14ec00a7015b0029c06ac00a708bf0029c22a400a707c50029c0f5c00a703d50029c0bcc00a708070029c0e9400a708510029c1fdc00a700530035c093c00d7025d0035c0e3400d7022f0035c01dc00d707110035c01f40e790053845b8014e0cbe005382ac8014e0aa6005383af8014e0a960053844f8014e0a9a005382a28014e0eba0053829d8014e02b6005380d58014e0eb6005383b18014e11520053844c8014e0722005383e28014e07aa005381eb8014e05da005381738014e074a005382a88014e0f22005380348014e0f260053803d8014e0a86005380518014e0112009c801bc227c006f08b7001bc197c006f0559001bc154c006f054d001bc1514006f075d001bc14ec006f015b001bc06ac006f053d001bc14d4006f0761001bc14b4006f0757001bc1d8c006f07f7001bc22a4006f0507001bc2264006f07c5001bc0f5c006f03d5001bc1f0c006f02f5001bc144c006f066f001bc1444006f050f001bc1434006f02f3001bc201c006f02ed001bc0b9c006f0851001bc0e2c006f060b001bc1824006f0619001bc181c006f00370029c0e3400a707e70029c046400a7011b0029c1a7400a706fb0029c006400a707110029c1d2c00a708bb0029c1a9400a705150029c1d0c00a7025d0029c0a8c00a7030d0029c14cc00a7050b0029c14ac00a705090029c227400a704ff0029c013400a700530035c136400d704db0035c138400d7006b0037c13a400df023b0037c189c00df08830037c093c00df00d50037c154400df05030037c01a400df05050037c0a1400df05010037c13bc00df04fb0037c13dc09e1006b83e2801ae07ae006b81ea801ae05e6006b845b801ae0cbe006b82ac801ae0aa6006b82a6801ae0a8a006b829e801ae0a6a006b8296801ae0eba006b829d801ae0716006b844f801ae006e006b837d801ae0a2a006b80ad801ae0fce006b845d801ae100e006b8388801ae061a006b8026801ae00a6006b826c801ae09b6006b8270801ae0232006b808d801ae0356006b83e1801ae05ea006b8289801ae0cde006b8288801ae0a1e006b8286801ae0d3a006b8352801ae0a16006b8354801ae09fa006b827c801ae09e6006b83b0801ae0546006b8295801ae0eae006b83a5801ae0a66006b81c6801ae0fee006b800c801ae0e86006b8428801ae04ba006b83ad801ae0ebe006b8176801ae05ce006b8309801ae0c1e006b8305801ae0c0a006b82a5801ae00b2006b8136801ae09ce006b8276801ae09c6006b826e801ae09ca006b826b801ae09d6006b826f801ae09aa006b827a801ae00ae006b8269801ae0a86006b8268801ae0f26006b8267801ae0f22006b8166801ae099a006b8037813ba009b060b0026c1824009b04350026c0fa4009b05250026c145c009b05270026c1464009b05210026c14740a350037844f800de116e0037832f800de0ab2003782a9800de0a9a003782a2800de0eba0037829d800de02b6003780d5800de0a7a0037829a800de0ec200378296800de0eae003783af800de0ec600378454800de1132003783e2800de07ae003781ea800de05e600378403800de074a0037843b800de10a2003783fb800de0e92003781c5800de0c120037830c800de006e004d8388801360e96004d845d80136054e004d815180136061a004d829980136046a004d8295801361102004d81cc8013604ba004d81ca8013600d6004d807c80136009a00c5802980316110600c583ba80316086a00c582bd80316095200c581f4803160c4e00c58124803160ede00c581da80316047600c582a8803160e6e00c582a5803160d1a00c580348031603e600c58062802e200d708990035c22dc00d7065f0035c156400d705530035c227400d7089f0035c153400d705450035c1d7400d7053b0035c056c00d701ab0035c1d6c00d7075f0035c22a400d703910035c1f1400d703d50035c0f5c00d702ed0035c0b9c00d703a50035c1f0c00d706090035c186400d7006b0199c189c0667023b0199c152c066700590199c01dc066701050199c028c066700fd0199c0274066700cf0199c0e9c0667079302a1401ae113e006b845b801ae0cbe006b82ac801ae0aa6006b82a6801ae0a8a006b83ae801ae0a76006b80ad801ae0356006b829e801ae0a6a006b8296801ae0ec6006b8454801ae074a006b83e2801ae07ae006b81ea801ae0f86006b8441801ae049e006b806a801ae0aa2006b807e801ae00d2006b8082801e2006f015b001bc22fc006f08b7001bc197c006f0559001bc154c006f054d001bc1514006f053d001bc14d4006f0761001bc1d74006f053b001bc1d5c006f07c5001bc0f5c006f03d5001bc1864006f0785001bc15a4006f0051001bc00dc00d7088d0035c212400d705670035c14ac00d7056b0035c0a94115d003783e2800de07aa00378028800de07260037844f800de116e0037832f800de0ab2003782a9800de0a9a003782a2800de0eba0037829d800de02b6003780d5800de11520037844c800de0722003781d2800de07ae003783e1800de0c1200378302800de006e006b803e801ae036a006b810c801ae00ee006b8449801ae0736006b82d4801ae00d6033381db80cce0c5a033383d180cce04820333808f80cce113a03338001800ca023f089f008fc22dc023f065f008fc1564023f0553008fc1534023f0545008fc1d74023f053b008fc056c023f01ab008fc22fc023f053d008fc14d4023f0761008fc1f14023f03d7008fc0f54023f02f3008fc201c023f02ed008fc0e94023f07c3008fc184c023f060d008fc182c023f061b008fc14ac023f07b9008fc09d4023f03c1008fc0ccc023f01af008fc216c0c81) (ReplayFast.packedGroup 3 0x211002dc084c00b7005d002dc016c00d705a90035c17fc00d706730035c17dc00d705a50035c05dc00d707010035c161c00d7057f0035c1cdc00d705df0035c17a400d7066d0035c171402390053845b8014e0cbe005382ac8014e0aa6005382a68014e0a8a0053829e8014e0a6a005382968014e0c32005383048014e11320053801b8014e115a005383168014e0c4e005384418014e10760053844f8014e0eba0053829d8014e02b6005380d58014e0eae005383ad8014e0ebe005384548014e0722005383e28014e07ae005381ea8014e05e6005384038014e05da005381738014e074a005383e18014e046e0053844e8014e0a960053802c8014e00a6006b8299801ae0e96006b83f3801ae009e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89f000cc1d740033053b000cc056c003301ab000cc0f4c003308bf000cc22a400330391000cc0e940033061b000cc21dc00330583000cc1f14003303d7000cc0f54003307c3000cc1d240033038b000cc014c00330743000cc057c003300190024c012400b70041002dc01fc00b70121002dc086c00b706e3002dc01dc00b70079002dc224c00b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x559000cc154c0033054d000cc15140033053d000cc14d40033052d000cc186400330609000cc226400330037000cc22b40033062d000cc189c00330883000cc0ee40033) (ReplayFast.packedGroup 0 0x3308b7000cc197c0033))))))
def a1 : List (Nat × Nat) := [(12,0xf205882b810a029), (27,0xf205882b810a019), (38,0x5d02b4838010a060), (143,0x4e617009703e41e40b1057029810a028)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x877002fc160c00bf07f7002fc15c400bf0769002fc15dc00bf076d002fc19f400bf057f002fc084400bf0213002fc161c00bf0701002fc073c00bf06f7002fc15b400bf038d002fc208400bf023b002fc1ca40521005d8305801760ba6005d829280176073e005d800e8017600a6005d83e28017607ae005d800c80176053a005d81d28017607aa005d83e1801760c32005d83c2801760ad2005d830a801760c2e005d83a2801760ad6005d832f801760ace005d82ac801760aa6005d82a6801760a8a005d829e801760a6a005d8296801760a4e005d8290801760a3a005d828d8017600b2005d80d880176035e005d80cc801760312005d82b0801760aba005d82b181d6200b3061b002cc182c00b3001d002cc190400b307c5002cc0f5c00b303d5002cc0bcc00b30807002cc006400b30865002cc227c00b3038b002cc182400b301b5002cc06e400b3005b002cc1eac00b30059002ec145400bb0183002ec146400bb085f028b4016e0e8a005b832f8016e0ab2005b82a98016e0a9a005b82a28016e0a7a005b829a8016e0ec2005b82968016e0eae005b830c8016e0f0a005b82b48016e0ad6005b82b38016e00a6005b83e28016e07ae005b81ea8016e05e6005b84038016e0032005b84328016e1132005b83048016e1052005b84468016e1106005b84568016e0c5a0626802cc006400b307c5002cc0f5c00b303d5002cc0bcc00b30807002cc182c00b3061b002cc007400b306a7002cc219400b3029b002cc0e8c00b3089f002cc226400b303a5002cc1fdc00b3038b002cc182400b3038d002cc1eac00b30821002cc0a4400b30515002cc0e6c00b30729002cc146400b30061002cc08dc00b30517002cc000c07bd00378029800de0f8a003781eb800de00320037814c800de053a0037801b8118a00a707c50029c0f5c00a703d50029c0bcc00a708070029c006400a708650029c0a7400a7089f0029c186c00a708770029c160c00a706190029c1e1400a705690029c20b400a701290029c159c00a707d70029c15ac00a705970029c15c400a7058d0029c15dc00a7058702bf400de0f8a003781eb800de07aa00378179800de100e0037800c800de10ca0037814e800de11520037844f800de1132003781d2800de0e6a003782b2800de0ea6003782be800de0c360037843b800de0b06003782c2800de0b16003783e1800de0c32003783c2800de0ad2003783a4800de0ade003781c5800de0c12003783eb800de07d6003782cb800de0b320037828b800de0b1a003782c7800de0b0e003782bf800de0aee003782bc800de0ae2003782b9800de0e8a003782b5800de0cbe003782b3800de0ab2003782a9800de0a9a003782a2800de0a7a0037829a800de0eae00378296800de0ec200378293800de0a420037828e800de0a360037828c800de0a2a003783d5800de112a003783d4800de111a00378441800de115a003783168189a003b07c5000ec0f5c003b03d5000ec0bcc003b0807000ec0064003b0865000ec0a64003b029b000ec0a74003b08a9000ec227c003b02f5000ec0b9c003b03a5000ec186c003b0877000ec160c003b07c3000ec1d24003b0617000ec196c003b0657000ec18f4003b063f000ec1f04003b07d3000ec20d4003b04b3000ec1194003b071b000ec1acc003b057f000ec0684003b0129000ec033c003b0057000ec1a8c003b0587000ec1304003b0687000ec065c003b01c1000ec06e4003b01bb000ec01d4003b0071000ec1b6c003b07cf000ec0074006f0593001bc017c006f0671001bc060c006f059102c44006611520019844f800661132001981c8800660f8a001981eb8006607aa0019817980066100e0019817a8006605da0019817380066074a001983fb80066071600198305800660c1200198303800660c0a0019800c800de0cb20037832d800de0cae0037831e800de0c7e0037832e800de0e9e003781f6800de0872003783e9800de106a0037823b800de0e8a0037828b800de0a4a003780d5800de0cbe003782ac800de0aa6003783b1800de0a9a003783af800de0a8a0037829e800de0a6a00378296800de0ec200378293800de0a420037828e800de0a360037828c800de0a2a0037837d800de006e005382958014e0db20053838d8014e0092005381d58014e00b20053803b8014e01460053804c8014e013a005380e68014e01120053825e8014e0aa2005381688014e06ba005381cf8014e0f160053815080a0a009302b702a5400de00320037823b800de07160037844f800de0c12003781f6800de0a2e00378305800de087200378292800de0e9e003783a2800de0cbe003782ac800de0aa6003782a6800de0a8a0037829e800de0a6a00378296800de0a4e00378290800de0a3a0037828d800de0a320037828a800de0df6003783ab800de0ec6003783e2800de07aa003781eb800de05ea00378179800de100e0037841a800de03560037832e800de0c7e0037832b800de0cb600378454800de05ce003781d2800de0f86003783fb800de0c2e0037830d800de054a0037814f800de054600378259800de0d6600378299800de0e2200378351800de025200378260800de0d0e003780cb800de037a00378402800de0e1a003781cf800de05a20550800cc22a40033089f000cc2264003307c5000cc0f54003303d7000cc0bb4003303a5000cc1f0c00330613000cc183400330609000cc1864003308b7000cc197c00330559000cc154c0033054d000cc1d7c00330545000cc14f40033075d000cc14d400330757000cc14ec0033052d000cc1d84003308bf000cc056c003301ab000cc00dc0033083b000cc22b40033062d000cc189c00330883000cc00640093052b0024c0a940093029f0024c0a8c009305330024c1c44009300d50024c1f9c0093004f0024c1cf4009300470024c03fc0093007d0024c06d4009302190024c2304009300fd0024c01dc009308930024c08dc0093039b0024c16a40093054b0024c09d40093011f0024c02ac009303c10024c06bc0969) (ReplayFast.packedGroup 3 0x3730035c1ad400d70631031340186003a00618029801860f8a006181eb8018600320061814c80186053a006181d28018610ee006181ea801860f86006183c28018607160061830a801860c320061830b801860362006180d7801860306006180c4801861166006182ae801860cbe006183ac801860ab2006182a9801860a9a006182a2801860a7a006183ab801860a66006180cc801860ac2006183b9801860ace0562802fc1f1400bf03d7002fc0f5400bf07c3002fc227c00bf08a9002fc08a400bf0893002fc16a400bf0673002fc169400bf01c3002fc186c00bf060b002fc190400bf03c3002fc014c00bf0019002fc0bcc00bf0807002fc1a9c00bf0865002fc0a6c00bf03a3002fc226400bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d844c801760e8a005d832f801760ab2005d82a9801760a9a005d82a2801760a7a005d83ab801760a66005d802e801be00b6006f844e8208200d700190035c1f1400d703d70035c0f5400d702f30035c201c00d7060b0035c186c00d706a70035c0a7400d708990035c0bd400d708510035c1fdc00d706090035c186400d700370035c12e400d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5d8320801760786005d82e9801760a4a005d80358017600c2005d80da801760f8a005d81eb8017607aa005d817980176100e005d800c8017610ca005d814c80176113e) (ReplayFast.packedGroup 0 0x1760c36005d830580176003a))))))
def a2 : List (Nat × Nat) := [(12,0x2c415c085), (14,0x7982c410a029), (27,0x4460f205882140fe070), (36,0x8d81ec0be05c02c814c036), (41,0x7902c410a051), (44,0x1b18afc17107302c415408503880e005a029), (45,0x1b182200f2058821405a00e), (46,0x1b181cc0b104281b8056029), (47,0xd8e17107f03c81cc0b105502140fe06e), (48,0xb802c410a07103701a8052022), (53,0x4460f207582c410a070)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25d0035c1f6400d705150035c227400d701f10035c146400d705510035c145c00d702490035c21a400d703e10035c035401f9005f800e8017e006e005f802c8017e0c76005f80298017e0f8a005f81eb8017e07aa005f81798017e100e005f800c8017e10ca005f814c8017e053a005f84548017e113e005f839a8017e0aca005f83a98017e0afa005f830d8017e10ee005f82c18017e0b0a005f82c58017e0f86005f83a48017e0ade005f81c58017e0c12005f82cb8017e0b32005f82c68017e0b1e005f82c98017e0b0e005f82bf8017e0aee005f82bc8017e0ae2005f82b98017e0e8a005f83448017e0cbe005f828b8017e0ab2005f82a98017e0a9a005f82a28017e0a7a005f829a8017e0eae005f82968017e0a66005f82938017e0326005f82908017e0e3e005f828e8017e1162005f828d8017e0f56005f828c81452006f07c5001bc0f5c006f0019001bc0a74006f060b001bc10dc006f003702924017600b2005d831d80176003a005d83e28017607ae005d800c80176053a005d844f801760e6a005d82b2801760ea6005d82be801760c36005d843b801760b06005d82c2801760b16005d802e8017e0342005f80d38017e0fae005f82cc8164a00bb089f002ec1abc00bb0059002ec006400bb07c5002ec0f5c00bb03d5002ec0bcc00bb0807002ec182c00bb061b002ec007400bb06a7002ec219400bb0299002ec22a400bb0899002ec0e4400bb02f5002ec0e9400bb0851002ec1f0c00bb07f7002ec182400bb0619002ec181400bb08bd002ec1d1400bb065f002ec156400bb0553002ec1d8c00bb054d002ec151400bb053d002ec14d400bb0757002ec14b400bb0533002ec016c00bb00ff002ec017400bf0373002fc229400bf080f002fc0d4400bf0551002fc189c00bf023d002fc032c00bf0883002fc227400bf004f007e4017600b2005d831d80176003a005d83e28017607ae005d800c80176053a005d844f801760e6a005d82b2801760ea6005d82be801760c36005d843b801760b06005d82c2801760b16005d825c801760b7a005d826180176033a005d833c801760b52005d82c9801760b72005d82cc801760b66005d82d68168a00b3001d002cc227c00b30735002cc159400b30753002cc15f400b3061b002cc21dc00b30583002cc161400b3060b002cc190400b3006b002cc016400bb01a1002ec067c00bb0589002ec163c00bb0597002ec168c00bb005d002fc16f400bf04c3002fc19e400bf05a9002fc16e400bf05b302d6401760032005d83e28017607ae005d81ea8017605e6005d8403801760c16005d830d801760d4e005d844c8017605ea005d8428801760fee005d8304801760c32005d81b9801760d6a005d83188189a00b3061b002cc182c00b3001d002cc190400b30019002cc1f1400b303d7002cc0f5400b302f3002cc201c00b306a7002cc226400b302f5002cc214400b307f7002cc182400b30619002cc017c00b30059002ec10fc00bb0373002ec1ad400bb0631031340166003a0059802f80166117a005983a2801660cbe005982ac801660aa6005982a6801660a8a0059829e801660a6a005982968016600ba0059830d801660c16005983208016600d6005981e1801660a4a00598030801660a4e0059802c801be0a42006f828e8146a00d707c50035c0f5c00d700190035c0a7400d7060b0035c10dc00d7006b02924017e003a005f83e28017e07ae005f800c8017e053a005f83058017e00be006f821b801be006e0524802fc017400bf001d002fc014c00bf07c5002fc0f5c00bf0019002fc0a6400bf029d002fc0e9400bf03d5002fc1f0c00bf0619002fc1e1400bf0569002fc185400bf0617002fc017c00df07450037c15ac00df065f0037c159c00df05590037c154c00df054d0037c151400df053d0037c1d5c00df05330037c01bc00e301b10038c06bc00e301990038c062400e305610038c157400e3056303ac401be0f8a006f81eb801be0032006f814c801be0e8a006f832f801be0ab2006f82a9801be0a9a006f82a2801be0a7a006f83ab801be0a66006f829a801be0a5a006f830d801be0c16006f800e801be0c82006f81e1801be07aa006f8179801be100e006f8432801be0536006f8454801be113e006f844c801be074a006f843b801be0b06006f83e1801be0e6a006f82b2801be0ea6006f80da801be0452006f80dc801be038a006f802d801be1126006f834e801be1042006f82d4801be113a006f8339801be0b4a006f802c801be0a36006f828e801be0a42006f8293801be0a4a006f82e7801be0ba2006f82f9801be00ca006f8031801be0e02006f8001801be0036006f80c3801be0b0e006f8456801be1076006f821d801be0b02006f81db801be062a0872802cc007400b307c5002cc0f5c00b30019002cc0a6400b30745002cc197c00b30559002cc154c00b3054d002cc151400b3053d002cc1d5c00b30533002cc06d400b3005b002cc0e3400b307f7002cc0f5400b302f3002cc201c00b30865002cc227c00b30821002cc214400b30017002cc097400b30395002cc226400b3089d002cc0e2c00b307ab002cc145400b301bf002cc186c00b3060b002cc190400b308a9002cc182400b30519002cc016400df05170037c09fc00df05cd0037c0f9c00df00cb005f4017e07a6005f830d8017e0c16005f800e8017e0c82005f81e18017e0f8a005f81eb8017e0032005f814e8017e0536005f83c58017e1152005f844f8017e1132005f81ea8017e05ea005f81768017e10ee005f82c18017e0f86005f82b88017e0ea2005f83b48017e0aee005f83b68017e0ce6005f833e8017e0afe005f82d28017e0b0e005f82c68017e0e02005f82cb8017e0be6005f82d18017e00c2005f82d68017e0452005f833a8017e0422005f81e68017e0392005f80e78017e0b5e005f82b68017e0c5a0358802ec186c00bb060b002ec007400bb0641002ec0f0c00bb05d3002ec0e7c00bb0525002ec01ac00bb0061002ec017400bf08bd002fc0f4c00bd) (ReplayFast.packedGroup 4 0x2fc017c00d705a30035c007400d700370035c0f4c00d7005d0035c186c00d706170035c1f1400d703d70035c006400d702990035c0a7400d700590035c18ec00d706b30035c014c00d708a90035c227c00d703d50035c0bd400d702e70035c1f0c00d705f50035c16a400d705ad0035c16cc00d706770035c01ac00df05710037c1da400df05770037c1db400df067d0037c1dbc00df006f0038c08a400e301c50038c084c00e302110038c0f3c00e301ef0038c079c00e307790038c15d400e305b70038c179400e303710038c0eec00e3031d03bf401be00ba006f800e801be00a6006f83e2801be07ae006f800c801be0532006f814e801be074a006f81ea801be0f86006f80d8801be035e006f80c9801be1166006f8299801be0cbe006f83ab801be0ab2006f829e801be0aa6006f82a68151200d7001d0035c00dc00d703d30035c1f1400d703d70035c0f5400d702f30035c201c00d700190035c219400d702990035c0a7400d708a90035c227c00d708990035c0b9c00d703a50035c214400d707c30035c1fdc00d7038b0035c182400d707450035c197c00d705590035c154c00d707630035c153400d705450035c14f400d705350035c1d5c00d7052d0035c14cc00d705270035c064c00d705210035c1c7c00d7051d0035c070400d701b50035c146c00d7005b0035c0e3400d700170035c1a7400d707ab0035c208400d7))
def a3 : List (Nat × Nat) := [(27,0xf205882140fe070), (44,0x7302c410a029), (46,0x5882140de029), (47,0x4460b104281fc0d6029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378160800de058e0037803b800de0a860037841d800de020a00378067800de00a200fc800ec0f04003b03c5000ec1854003b0617000ec006c003b053d000ec1514003b054d000ec154c003b0559000ec197c003b001d001bc05fc006f0185001bc2184006f055d001bc0644006f055f001bc1dac0ac1001d800d800760a7a001d82a2800760a9a001d82a9800760ab2001d832f800760e8a001d83a8800760c36001d843b800760b06001d82b8800760aee001d82bf800760b0e001d82c6800760b2e001d82d1800760b5a001d833a800760022001d83e28007607ae001d81ea800760c26001d8307800760b5e001d81ac8007605ca001d81648007605120440800dc0044003707c5000dc0f5c003703d5000dc184c0037060f000dc14d400370757000dc1d8400370533000dc1ff4003702e5014440066100e00198305800660c3600198353800660746001981e08006600220019839f800660f8a001981ea80066010e001981c88006607ae001983e1800660fee00198304800660c2e00198302800660326001980cc800660ac2001983b58006600260019832f800660ab2001982a9800660ec6001982a6800660ebe001982a2800660eb60019829e800660a6a00198296800660ec200198295800660d9a001983fe800660736001981338006604d2001981d680066058200198163800660a9600198121800660c82001982a180066107600198073800660462001980678006600a20019814a8006601fa0019813f80066020e001982a8800660112009c8009c1854002708610009c157c0027018102ae400460c360011843b800460b0600118381800460cc2001182ad800460aaa001182a7800460a8e0011829f800460a6e001183e28004607ae001181ea800460f86001181c5800460c1600118304800460c32001181d28004605e6001181768004605ea001184038004611320011844f8004611520011800c80046053a0011814d80046053200118432800460022001382288004e0a56001382178004e089e001381f28004e0882001382268004e00a6001383b08004e0a62001382928004e0b520013828b8004e0a6a001382938004e0ce60013829e8004e0a42001382d28004e0a8a0013828e8004e0b36001382a68004e0a36001382a98004e0a32001382ac8004e0a2a0013832f8004e0f56001383a28004e0ae2001383b48004e117a001382bb8004e0eda001380d08004e0afe001382c38004e0b1a001382c88004e0b3a001384588004e112a0013838f8004e035e0013845a8004e0326001381e08004e0c4e001384308004e0c62001383168004e02fe001381ac8114a002307c50008c0f5c002300190008c0a74002308990008c0e44002303d50008c0bcc002308070008c0bd4002308510008c1fdc0023060b0008c1824002306190008c18140023061b0008c0074002306a70008c0164002300110009c006c00270013001bc12e4006f0373001bc1c84006f080f001bc0d44006f0627001bc08f4006f0639001bc0e64006f0231012e4006e0f8a001b81eb8006e0032001b814c8006e003a001b80088006e117a001b83a28006e0cbe001b82ac8006e0aa6001b82a68006e0a8a001b829e8006e0eae001b82998006e0a6a001b82968006e00b2001b81ea8006e05e6001b84038006e10ca001b84548006e113e001b844c8006e05ea001b81d28006e10a2001b83e18006e0fee001b83048006e0c32001b80e08006e036a001b802d8006e071a001b800b8006e1042001b812e8006e113a001b800d800de1106003783ba800de0c4e00378124800de0c5a00378407800de094a00378456800de019600378028803f2003707c5000dc0f5c003703d5000dc0bcc00370807000dc006400370865000dc22a4003703a5000dc1f0c003700d5000dc013c01f9001383e28004e07ae0013800c8004e05320013800e8004e00220013845e8004e0e8a0013832f8004e0ab2001382a98004e0a9a001382a28004e0a7a001383ab8004e0a660013830c8004e0f0a001382b48004e0ad6001382b38004e00ba001380298004e053a001381d28004e07aa001383e18004e0c2a0013830b8004e0362001380d78004e0332001380c48004e0ac2001382ae8004e0ac607588008c0174002300590008c18ec0023001d0008c014c002307c50008c0f5c002300190008c0a640023029d0008c0e94002303d50008c1f0c002306190008c1e14002305690008c1854002306170008c186c002300370008c0044002706e70009c10c40027057f0009c15dc002705710009c15ac002705670009c004c003701b1000dc06bc00370199000dc062400370561000dc15740037056303ac4004e0022001384558004e0cbe001382ac8004e0aa6001382a68004e0a8a0013829e8004e0a6a001382968004e0e92001382b78004e003a0013830d8004e00b20013831d8004e0dce001382bf8004e0af20013844f8004e0aee001382b98004e0cfa001382b88004e0e6a001382b28004e0ea6001382c08004e0f8a001381eb8004e00320013814c8004e0862001382e88004e0b9e0013801b8004e07aa001381798004e100e001384328004e05360013844c8004e074a001383e18004e036a001380dc8004e038a0013802d8004e10420013844e8004e00ca001380318004e00060013800d8004e030e001384568004e10760013821d8004e076e0013818a821ca0023001d0008c00dc0023005d0008c0164002303bf0008c1f14002303d70008c0f54002302f30008c201c002300190008c2194002302990008c22a40023089f0008c186c002308770008c160c002307c30008c1d240023056f0008c0e2c0023060b0008c14940023005f0008c2184002300610008c197c002301b50008c08a4002305590008c224c002305530008c16a4002305f70008c1534002306730008c05dc002305450008c16940023053d0008c1c04002307570008c161c002305330008c15fc002305770008c15e4002305710008c15cc002306890008c016c002300110009c004c0cd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x53832f8014e0fd20053838f8014e0326005380cc8014e0026005383b581582006f0391001bc0044006f07c5001bc0f5c006f0609001bc1814006f052b001bc1ff4006f02bb001bc0b1c047d001d800880076100e001d839f800760f8a001d81ea80076010e001d81e48007607ae001d83e1800760c2e001d835f800760c62001d8316800760cc6001d81ee800760252001d80d0800760e3e001d80d7800760782001d800e800de0326003780cc800de0032003782b0800de0fce003783b5800de00260037832f800de0ab2003782a9800de0a9a00378453800de0a8a003783ad800de0a7a003783ae800de0a6a0037829d800de0a5a003783b0800de0a5600378366800de0ffa003781cd800de075a) (ReplayFast.packedGroup 2 0x2cc0f2400b307c5002cc0f5c00b303d5002cc1f0c00b30615002cc185c00b307e9002cc1ddc00b301a100d74014e0792005383e28014e07ae005381ea8014e0f860053830b8014e07820053801b8014e0ec20053829a8014e0a7a005382a28014e0a9a005382a98014e0ab2))))
def a4 : List (Nat × Nat) := [(8,0x162085), (9,0xd1067304281c40d4069), (12,0x3c815e0a004b82140fe07103681a405a028), (13,0xbf00ec0740214058028), (14,0x2e0100079035c14009704281fc0e2028), (27,0x4500e806b025c10a028), (41,0x2e00d604b82140fe07103480b4050011), (44,0x19cc2e008503f81c40d0030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110037c201c00df073f0037c0e4400df08510037c1fdc00df06130037c183c00df060d0037c182c00df06090037c186400df06050037c186c00df006b0037c1b1400df073b0037c0dcc00df06310037c189c00df06b50037c0d9400df06390037c190400df06450037c0d4400df02730037c08f400df04410037c0e6400df06670037c097400df023103cc401ae0792006b800e801ae0f8a006b81ea801ae010e006b8008801ae07ae006b83e1801ae0c26006b8307801ae0c1a006b8305801ae0c36006b83df801ae08ae006b8235801ae0252006b8139801ae04f2006b8333801ae0782006b8137801ae035e006b8320801ae034a006b813d811f200c700130031c004400c708070031c1cfc00c707c50031c0f5400c700870031c0f2400c708510031c0f5c00c707c30031c1fdc00c706170031c186c00c703c50031c018c00d7006b0037c01bc00e307190038c0d0400e306510038c193c00e3064d0038c218c00e3073b0038c11f400e307bf0038c069400e3012900d8401be10a2006f83fb801be051a006f81b4801be0e76046a8035c004400d708070035c1cfc00d700130035c018c00d703c90035c214400d707c50035c0f5c00d707f70035c0be400d700530035c01ac00df079f039d401ae078a006b81e4801ae003a006b83e2801ae07aa006b8043801ae0722006b839a801ae0aca006b83a9801ae0afa006b830d801ae10ee006b82c1801ae0b0a006b82c5801ae07ae006b83e1801ae0c16006b8304801ae0c0a006b83df801ae08ae006b8235801ae0252006b815d801ae058e006b819e801ae0362006b80d6801ae047e006b8320801ae078e006b8406801ae033e006b81e0801ae0c62006b8317801ae065a006b8134811f200c703c50031c1f1400c703d50031c021c00c703c90031c004400c703d70031c1f0c00c706130031c183400c702eb0031c0bc400c700530031c0ddc00c703830031c1efc00c704570031c206400c702730031c0f040359005381e28014e00220053830b8014e0c360053838c8014e06820053832881e6a003b0011000ec2144003b07c5000ec0f5c003b03d5000ec1fdc003b0613000ec183c003b063f000ec1314003b0465000ec1adc003b02eb000ec0ddc003b071901444004e0022001384038004e0e7e001383e28004e07aa001380438004e0792001381eb8004e0f8600138009800760c46001d83a7800760fba001d83a2800760cc6001d832f8007607ba001d82ac800760e3e001d802d800760aa6001d81e2800760782001d8029800760a9a001d800d800760a8a053c8009c0044002708070009c1cfc002707c50009c0f54002700870009c0f24002703d70009c1f0c002706150009c186c0027001d0009c0bac002702f10009c017c002700130031c016400c7005b0031c197c00c703dd0031c156400c706630031c154c00c707e50031c1afc00c7054d0031c151400c7053d0031c14d400c707610031c00dc00c703370031c0e1c00c7037f0031c1ef400c707a10031c04b400c7019700d64004e0f8a001381eb8004e07aa0013800e8004e05d6001381788004e00be001381e48004e0022001384038004e0e7e001383e18004e0c2e001381e08004e00a6001383fe8004e0d7e001383b08004e0cc60013829a8004e07ba0013829e8004e0e3e001382a28004e0326001380cc8004e0a9a001382b08004e0aa6001383b58004e0ab2001380098197a00bf03c9002fc004400bf0807002fc1cfc00bf0703002fc198400bf055b002fc155400bf054f002fc151c00bf053f002fc1f1400bf03d7002fc0f5400bf07c3002fc184c00bf060f002fc183400bf0061002fc0f0400bf07fd002fc09cc00bf0761002fc110400bf0539002fc0a2400bf0693002fc0f1400bf07f1002fc1c7c00bf03dd0331400760792001d800880076100e001d839f800760e06001d8330800760ab6001d82aa800760a9e001d82a3800760a7e001d83e28007607ae001d81ea800760f86001d8309800760c1e001d8306800760c2e001d800e8017e00be006380308018e07820063801b8018e0ec20063829a8018e0a720063829e8018e0a66006382a28018e0a9a006382a98018e0ab20063832f8018e0fd20063838f8018e078a006381448018e05ca0063816f8018e04e60063822a8018e031e006380ca8018e0026006383b58158200c300110030c201c00c3073f0030c1f1400c303d50030c021c00c303c90030c186c00c308770030c160c00c303d70030c1f0c00c306190030c1e1400c305690030c185400c306130030c183c00c306170030c016400c3005b0030c197c00c303dd0030c156400c306630030c154c00c307f10030c1dc400c3054d0030c15ac00c305450030c159c00c3053d0030c1d5c00c306930030c0b9400c300610031c06bc00c706e50031c04ac00c7055d0031c158400c7056303ac40186002200618309801860c1a0061829e801860a6a006183b0801860a560061813c801860eae00618299801860eba006181e380186034600618420801860a76006181478218a00bf0619002fc182400bf001d002fc189c00bf0011002fc201c00bf073f002fc1f1400bf03d5002fc021c00bf03c9002fc0e3c00bf0391002fc214400bf03d7002fc1f0c00bf07f7002fc185400bf0617002fc181400bf061b002fc014c00bf0059002fc197c00bf0559002fc154c00bf054d002fc151400bf053d002fc1d7400bf0535002fc1d8400bf052b002fc00dc00bf005b002fc0f7400bf0663002fc1f9400bf07f1002fc0cdc00bf02fb002fc0b2400bf085d002fc0be400bf005d002fc0f1c00bf01a3002fc14ec00bf0267002fc08f400bf023f002fc08c400bf0393002fc213400bf0315002fc0c1c00bf03b301874017607ba005d8331801760fca005d800880176100e005d839f801760f8a005d81ea80176010e005d81e48017610a2005d81eb801760f86005d80d7801760366005d81d980176025a005d80cb801760f7a005d838e80176063a0328802dc0f2400b70129002dc0684035d) (ReplayFast.packedGroup 3 0x63830d8018e04e60063813c8018e07820063813780cda003b0013000ec0f24003b0011000ec201c003b073f000ec1f14003b03d7000ec0f54003b0615000ec184c003b060f000ec1834003b061b000ec018c003b001d0037c0bac00df02f10037c0a2400df006b0037c110400df03790037c09cc00df02790037c0f0400df026f019b4007600c6001d81e4800760026001d800e801be100e006f81c8801be0022006f8428801be0f8a006f81eb801be07aa006f83fb801be0c26006f8307801be0c16006f8304801be0c0a006f830d801be00de00718172801c6051200718220801c608d60071815d801c6058e00718362801c6047e0071831880dca00df00630037c0f2400df00130037c007400df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x870037c0f2400df03d70037c1f0c00df07f70037c0be400df03790037c0df400df03770037c018c00df052b0037c115400df044b0037c1d8400df01970037c04b400df05350037c06c400df01ad0037c14f400df05f90037c151400df054d0037c154c00df05590037c197c00df07e90037c067410c1006380088018e0c2a006383098018e0c1a) (ReplayFast.packedGroup 0 0x37c004400df08070037c1cfc00df07c50037c0f5400df))))
def a5 : List (Nat × Nat) := [(9,0x5c014009704281fc0e2028), (14,0x5c014009704281c4058028), (41,0xfc07803b4178085), (45,0xb802000fe071034013c060011), (46,0x5c02000f206d828010a07103701a009c02d), (47,0x2e00f205e02e014008503f81c4058028), (48,0x170079028010a07f03881a0058028), (49,0x1f00f005c02a410a028), (53,0x2e00fe07602e010a07e03880b0050011), (55,0x17007f82f01700a004281c405a028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110046c201c011b073f0046c0e44011b07350046c1594011b07530046c15f4011b08770046c160c011b05850046c162c011b08510046c1f14011b03d70046c0f54011b07c30046c1d24011b056f0046c1fdc011b06090046c1814011b03ad0046c0b24011b02c10046c0aec011b02c70046c08fc011b06310046c18b4011b062f0046c0234011f00930047c0f04011f02710047c190c011f03310047c1f5c011f059f0047c12d4011f04850047c1244011f04030047c165c011f05990047c1e1c011f00e70047c0734011f00510047c163c011f057f0047c15dc011f05790047c15cc011f06f50047c0894011f02210047c08ac011f009b0047c0754011f01d90047c04f4011f008f004fc129c013f00fd004fc1a7c013f0081004fc21d4013f0293023a4024e0fe2009383318024e07ba0093830d8024e0c16009383208024e0022009384038024e0e7e009383e28024e07aa009383098024e0c1a0093813b8024e0736009381348024e0c96009383f38024e0126009f825a8027e0922009f823a8027e01ce009f80e68027e0102009f80d58027e0132009f8051801da012700110049c201c0127073f0049c1f9c012707350049c1594012707530049c15f40127061b0049c21dc012705830049c16140127058b0049c1654012705a10049c1f14012703d70049c0f54012707c30049c1ecc012706b10049c0d2c012703b30049c024c013f0479004fc12ec013f0407004fc16bc013f0487004fc0204013f00eb004fc06ac013f05a9004fc0144013f0077004fc16ac013f0105004fc16d4013f00fd004fc19dc013f00cf004fc034c013f07b502db4024e0fce009383e28024e07ae009381ea8024e0f860093804f8024e012600c582368031608fe00c5824180316010200c5807580316035600c580e68031602a600c5803b80316043e0210804fc1f9c013f07c5004fc0f5c013f03d5004fc1f0c013f03f9004fc0ff4013f0401004fc0204013f00eb004fc06ac013f01cd004fc054c013f0077004fc087c0421009383e28024e07ae009381ea8024e0f86009380288024e0126009f804f8031608de00c5824780316010200c580758031602a600c5809e8031601fa00c580b981a62013f07c5004fc0f54013f0051004fc0f5c013f07c3004fc039c013f01cd004fc0264013f0107004fc05c4013f00fd004fc0204013f0473004fc054c013f013d00b14024e0f8a009381eb8024e07aa009383e18024e01de009380678024e01a60093805f8024e039a0093804c8024e0126009f809e8027e0f4e04ae8049c027c012701dd0049c00d40127009300eb402fe08ba00bf819f81252011b03b50046c1fc4011b06630046c0f74011b061b0046c182c011b06410046c0efc011b00110046c201c011b073f0046c1f14011b03d70046c0f54011b07c30046c1cd4011b05650046c1d4c011b07490046c12e4011b04c30046c1ce4011b04c90046c122c011b04970046c102c011b06f30046c0cc4011b07b30046c15fc011b05810046c0144011b032d0046c12c4011b07370046c0e6c011b02690046c04f4011b01510046c11f4011b08730046c0204011b00e30046c05cc011b016b0046c05c4011b00fd0046c00d4011b008d004e40076100e001d81c88007610a2001d83e28007607ae001d81ea800760fee001d8305800760c12001d8302800760c36001d81e980076003a00bf8055802fe05e200bf815d802fe058e00bf835b802fe00e200bf811f802fe101e06408055c0f4c015700110055c2144015707f70055c184c0157060d0055c182c0157061b0055c09cc015702790055c09bc0157007d0055c1adc015700710320401f60f8a007d81eb801f606f6007d81bc8018a00e3060b0038c186c00e306c50038c0f4c00e308510038c1fdc00e306090038c186400e303730038c1ad400e3063103134007607a6001d8403800760722001d80088007610a2001d83e28007607ae001d83fb800760c16001d8304800760c32001d8302800760c36001d822880076089a001d83628007606f6001d81b98007606ea001d8318800760c4e001d835a800760c72001d8320800760c8a001d81a8800760d62001d811e8007610ea001d81cc80972002700110009c201c0027073f0009c0e44002708510009c1c0c002706610009c156c002705550009c153c002705470009c14fc002705370009c1f14002703d70009c0f54002707f70009c184c002706110009c18340027060b0009c1824002706190009c18140027061b0009c004c003b001d0038c0e8400e3007b0038c01c400fb03b1003ec0b9400fb02eb003ec1adc00fb073b003ec1b1400fb03cf003ec1e7c00fb0373003ec0f3400fb0631003ec189c00fb06b5003ec0d9400fb0633003ec18e400fb0641003ec1c1c00fb0645003ec0d4400fb034d003ec14c400fb0273003ec08fc00fb0791003ec19a400fb084b003ec115400fb0453003ec0e4c00fb084d003ec0e5c00fb0197003ec0edc00fb02e3003ec1f440555007b83e2801ee07aa007b8043801ee0792007b8008801ee0e6a007b82b2801ee0ea6007b82be801ee0c36007b843b801ee0b06007b82c2801ee0b16007b81eb801ee0f86007b8309801ee0c1a007b8262801ee0f7e007b822b801ee0b7a007b8261801ee0252007b833c801ee0b52007b82dc801ee0b66007b82d6801ee0b46007b82cb801ee0b32007b82c7801ee0dae007b80d8801ee035e007b80c9801ee0782007b82c9801ee04e6007b831d801ee0592007b82c4801ee02fe04c88038c007400e300130038c201c00e303910038c214400e307c50038c0f5c00e303d50038c1f0c00e307f70038c182c00e306090038c186400e306050038c186c00e3006f0038c0eb400e302f10038c1adc00e3073b0038c1b1400e303cf0038c1e7c00e303730038c0f3400e306310038c0abc00e306270038c08fc00e303650038c0b2c00e302c70038c0b0c00e304490038c115400e304530038c111c00e304450038c022400e300db0038c065c00e3067f0038c080c0135) (ReplayFast.packedGroup 4 0x8f84308023e034e008f81c58023e0c12008f81f28023e0a2e008f82178023e0a4a008f83818023e0cc2008f82ad8023e0aaa008f82a78023e0a8e008f829f8023e0a6e008f82988023e0a4e008f82908023e0a3a008f828d8023e0a32008f828a8023e0f56008f82268023e0022008f83e28023e07ae008f81ea8023e0f86008f81cd8023e0c92008f83588023e0696008f81d98023e011e009381358024e0886009380408024e01d60093843f801da011f07c50047c0f5c011f06c70047c1034011f039b0047c113c011f05a90047c19cc011f05a50047c186c011f08770047c160c011f052b0047c1d84011f05350047c14f4011f05450047c1534011f05530047c1564011f065f0047c1d14011f05710047c15dc011f057f0047c161c011f058d0047c1674011f066b0047c1644011f076d0047c1da4011f038b0047c1fc4011f06630047c0f74011f06090047c0f94011f05170047c182c011f042f0047c1494011f07030047c1984011f055b0047c1554011f054f0047c151c011f053f0047c14dc011f05310047c149c011f05210047c1474011f051b0047c1464011f05150047c1eac011f00110047c0f54011f07c30047c1814011f04470047c09b4011f00e70047c1c4c011f08950047c0a1c011f08290220402360c36008d8305802360c82008d8008802360c26008d830680236011a008f81398023e0c9202788046c1fc4011b06630046c0f74011b061b0046c182c011b06410046c0074011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f83398023e0b4a008f830d8023e10ee008f82c18023e0a56008f83b08023e0a6a008f829e8023e0a8a008f82a68023e0aa6008f82ac8023e0cbe008f83a28023e0ae2008f82bb8023e0afe008f82c38023e0b1a008f82ce8023e0cd6008f82c88023e0eda008f83f88023e0cc6008f81ee8023e0ed2008f833e8023e0c16008f83208023e077e) (ReplayFast.packedGroup 0 0x8f82278023e0b52))))
def a6 : List (Nat × Nat) := [(9,0x2e00a004b82140e2028), (14,0x1fe0a004b82140e0028), (56,0x4001fe0f2075833c12e085), (61,0xb803f810a07e03880b4050011), (62,0x2020ff05c02a410a028), (70,0x10007903a81520a004b82140e0028), (71,0x8003c81dc0ea05e82a014e08503f81c0050011), (85,0x3fc19e0b8054825c10a028), (95,0x3c41da0b604281f006c02c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7450006c15c4001b07690006c15dc001b076d0006c19f4001b057f0006c161c001b07870006c1634001b05910006c165c001b059d0006c168c001b05ad0006c19d4001b000d0027c0b94009f004f0039c16bc00e702bf0039c0b2c00e702c50039c0cbc00e704470039c0fd400e7023f0039c1ac400e7034b0039c039c00e706f50039c014400e706210039c18c400e7062d0039c1ecc00e703b30039c089c00e705750039c0d7c00e7044b0039c059400e707950039c0dbc00e7014703fd4013e0f8a004f81ea8013e07ae004f81728013e075a004f82958013e0ec2004f829a8013e0a7a004f82a28013e0a9a004f82a98013e0ab2004f832f8013e0e8a004f82b88013e0eda004f83b48013e003a004f822b8013e0fe2004f83318013e07ba004f81c88013e0f86004f8027801ce073600738156801ce088e00738073801ce0dea007380e6801ce044200988027c14ac009f07610027c14d4009f053d0027c1514009f054d0027c154c009f05590027c197c009f07450027c15c4009f076d0027c1fc4009f06630027c0f74009f001d0027c115c009f07690027c19f4009f03bf0027c2184009f01a70027c0e2c009f00110027c201c009f073f0027c1824009f03e50027c145c009f060b0027c10bc009f05250027c1c0c009f06610027c156c009f05550027c153c009f05470027c14fc009f05370027c14c4009f05270027c1484009f051d0027c146c009f05190027c1454009f07ab0027c1504009f044d0027c0e44009f08510027c1f14009f03d70027c0f54009f07c30027c1fdc009f006d0027c01cc009f03990027c013c013f06a1004fc0974013f03a3004fc0204013f008f004fc024c013f03b3004fc21fc013f06b9004fc01e4013f0441004fc0e7c0f35009380088024e10a2009383588024e0c8e03088047c1fc4011f06630047c0f74011f06170047c181c011f010f0047c18dc0c3d004f82268013e003a004f822b8013e0022004f84038013e0e7e004f83e28013e07ae004f81ea8013e0f86004f843a8013e0462004f812d8013e0dbe004f82218013e0f1a004f80408013e1172004f82068013e009e008f807e8023e01aa008f806c8023e0882008f819f8115200e705710039c1db400e707690039c19f400e701a70039c1f1400e703d70039c0f5400e707c30039c1d0c00e7004b0039c010400e7021b0039c215c00e702130039c072c00e701ef03bc401b60022006d83e2801b607aa006d83fb801b601d6006d8076801b60886006d8149801b6046204148006c0234001b044f0006c16a4001b06730006c1694001b061b0006c21dc001b05830006c14ac001b07610006c14d4001b053d0006c1514001b054d0006c154c001b05590006c197c001b07450006c15c4001b05770006c15fc001b05870006c1634001b059d0006c19ac001b05910006c182c001b08070006c1134001b06f30006c0074001b04570006c1904001b00110006c1cfc001b07c50006c0f5c001b03d50006c1fdc001b02f90006c023c001b00930006c0cbc001b04530006c003400db00eb0036c03b400db04430036c0a4c00db0231020a400360022000d8403800360e7e000d822b800360c16000d830d80036089a000d8379800360fee000d83e28003607ae000d817c80036011e000d81d880036089e000d82d4800360ce6000d82d28003610ee000d82c1800360a56000d83b0800360a6a000d829e800360a8a000d82a6800360aa6000d82ac800360cbe000d83a2800360ae2000d82bb800360afe000d82c3800360b1a000d82ce800360cd6000d82c8800360c82000d83c3800360eda000d83f8800360cc6000d81ee800360ed2000d833e80036077e000d843080036034e000d81ea800360f86000d830b80036013e000d836f80036078a000d836380036081a000d8051800360882000d81a1800360106000d8006801b605ae006d8224801b603e2006d8036801ce04260073810e801ca014703c50051c113c014705a90051c186c014708770051c160c0147052b0051c1d84014705350051c14f4014705450051c1534014705530051c15640147065f0051c1d14014705710051c15dc0147057f0051c161c0147058d0051c165c014705a30051c16b4014705b30051c16e4014706790051c19cc014705a50051c16740147066b0051c16440147076d0051c1da4014704570051c1fc4014706630051c0f74014707c50051c0f5c014703d50051c1f0c0147033f0051c0b4c014702d90051c1154014704490051c1114014706830051c19fc0147022d04084027e0a56009f83b08027e0a6a009f829e8027e0a8a009f82a68027e0aa6009f82ac8027e0cbe009f83a28027e0ae2009f83b68027e0ed2009f833e8027e0716009f80088027e100e009f839f8027e0c12009f81f28027e0a2e009f83058027e085e009f82928027e0e06009f83308027e0ab6009f82aa8027e0a9e009f82a38027e0a7e009f829b8027e0a62009f82938027e0a42009f828e8027e0a36009f828c8027e0a2a009f83d58027e0ece009f82a08027e0f8a009f81eb8027e07aa009f83e18027e0fee009f81d98027e10ea009f81858027e0d42009f82258027e0102009f83878027e00aa009f83828027e044e06988049c14ac012707610049c14d40127053d0049c15140127054d0049c154c012705590049c197c012707450049c15c40127076d0049c1fc4012706630049c0f74012707690049c19f40127038b0049c1824012703e50049c145c0127060b0049c10bc012705250049c1c0c012706610049c156c012705550049c153c012705470049c14fc012705370049c14c4012705270049c14840127051d0049c146c012705190049c1454012707ab0049c15040127044d0049c0efc012700110049c1f14012703d70049c0f54012707c30049c1fdc012706b10049c0d2c012703b30049c21d4012702ff0049c0c2c012706c70049c1a840127032d0049c112c0127040d0049c0204012700eb0049c1c3c012706310049c0154012702270049c213c0ad9) (ReplayFast.packedGroup 3 0x4f83b38013e01a6004f80e38013e0aa6004f83828013e0ab2004f834c8013e0cbe004f80f18013e0416004f83a28013e10c2004f833d8013e03ce004f80e58013e03f2004f80a281de2001b07f10006c198c001b03dd0006c19ac001b061b0006c182c001b06410006c0074001b00110006c201c001b073f0006c0e44001b08770006c160c001b07030006c1984001b055b0006c1554001b054f0006c151c001b053f0006c14dc001b07c50006c0f5c001b03d50006c1f0c001b06090006c1814001b008d0006c14ac001b044f0006c115c001b044d0006c1d84001b05310006c16a4001b06f30006c14d4001b06730006c14f4001b05a50006c1514001b054d0006c154c001b05590006c197c001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f829f8013e0a6e004f83e18013e0c16004f830c8013e0c36004f82958013e085e004f822b8013e089a004f83b08013e0a62004f82928013e070a004f81c08013e0712004f829a8013e0a4e004f82298013e08aa004f83348013e0896004f829e8013e0a42004f83a08013e02a6004f802a8013e024e004f82a28013e0a3a004f82228013e0a9a) (ReplayFast.packedGroup 1 0x4f83e28013e07ae004f81ea8013e05e2004f81758013e0022004f84038013e0e7e004f83818013e0cc2004f82ad8013e0aaa004f82a78013e0a8e))))
def a7 : List (Nat × Nat) := [(6,0x8003c81d40a004b82140e0028), (39,0x2020fe07902a0140085038019809e028), (54,0x77033c1500a604281fc07e028), (71,0xea067832c136085), (73,0x10007883b81ce0d0067832811c085)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18000800d606160035834f800d6060e003581db800d6062e00358019800d60f1200358118808f20067038d0019c181c006706050019c099c006702370119400060762000183f4800060cbe000182ac800060aa6000182a6800060a8a0001829e800060a6a00018296800060eba0001830c800060c1200018313800060772000181ee800060cc6000181ec800060722000183e28000607ae000181ea800060f86000183c2800060c0a000183de8000600aa0001840f80006018a000180688000610760001811f80006016e0001809e8000604ce0001829d800060102000180758000601fa000180808000602e6000180f08000600660001801a8000602c6000180ea80006000200d58002803560b8e00d582f3803560c0600d582fd803560bae00d580998178a01a303930426403160c2a00c5830c80316076e03188051c0e44014707c50051c0f5c014706090051c1814014702bb0051c0b1c047d0073831d801ce002200738403801ce0e7e007381c7801ce0c360073843b801ce0b0600738428801ce0f8a007381eb801ce07aa007383e1801ce0c32007383c2801ce0ad20073830a801ce0c2600738307801ce0c1a00738305801ce0c120073830b801ce05d600738178801ce04e6007381e0801ce013e007380398028e07ba00a383f48028e0f7a00a383318028e0cbe00a3802a8028e07b200a3835f8028e0ee200a382ac8028e0c4e00a382b58028e0aa600a381dc8028e05f600a382b38028e0a9a00a3844d8028e103e00a382a28028e0eb600a382cb8028e0a7a00a382d18028e0fae00a383ab8028e0de600a381c28028e070200a381a38028e0d2600a3804c8028e0cd200a383d08028e060e00a380418028e01ae00a383a08028e071a00a382a18028e016200a380e38028e004200a382b08028e0ac600a383ac8028e0aba00a3809c8028e0dd200a380ed8074a0043038f0010c003c0043019b0010c0524004300210051c07f403e90073804f801ce002200738309801ce0c1a007383e2801ce07ae007381ea801ce05e20073813c801ce073600738139801ce078200738175801ce07860073831d801ce100e0073839f801ce0c360073843b801ce0b06007383e1801ce0e9200738305801ce0c32007380398028e0be600a382f88028e0a4a00a382d48028e011a00a3805180316070a00c581c0803160cd200c583a080316018a00d182c3803460e7200d182c6803460dba00d182cb803460b4600d182d680346013200d182d980346039200d1833b803460b6e00d1806880356090600d582bd80356016200d580e3803560ede00d580ec80356045600d580f280356042e00d580bc8035603d200d5834a81cda01a301c90068c1b7401a3008d0068c1f1401a303d70068c0f5401a307c30068c015401a301270068c034401ab0571006ac15dc01ab076f006ac035401b30165006cc21cc01b30145006cc04d40ef100d5836e80356044e00d580be80356042e00d580bc8035603d200d5834a81de201a307c50068c0f5c01a303d50068c1f0c01a307450068c209c01a3065f0068c089c01a301e30068c156401a302110068c154c01a300f10068c153401a301d90068c1d6c01a301c702a1403160f8a00c581eb8031607aa00c5817580316002200c58403803160e7e00c5839a803160aca00c583a9803160e9200c582b780316071600c58309803160c1e00c58304803160afe00c582c0803160aee00c582bc803160af600c582b8803160ae600c583448031600aa00c58093803160e8a00c58413803160a2e00c5832f8031602d200c582ac803160aa600c582a6803160a8a00c5829e803160a6a00c583ab803160a5a00c58349803160a4e00c58041803160a4200c5828e803160eca00c5828d803160a3200c5828a803160f5200c58365803160ff207fa8051c027c0147008d0051c0044014706130051c1834014707c50051c0f5c014703d50051c0bc4014702790051c09cc014702eb0051c201c0147073f0051c186c014708770051c160c014707c30051c183c014707d70051c018c014704b90051c129c014705970051c0dfc014703570051c0d54014700550051c1634014704b70051c1edc014707410051c161c014704030051c12140147057f0051c02bc014700d30051c15dc014705710051c1d14014708270051c197c014701730051c1564014705530051c1534014705450051c14f4014707570051c1a4c014700830051c03f4014700eb0051c039c014704750051c099c0921009f83e28027e07ae009f81ea8027e05e2009f81c38027e071200628039c1cd400e705650039c1d4c00e7057d0039c186c00e708770039c160c00e705850039c1f1400e703d70039c162400e7058f0039c165c00e705a30039c1f5c00e703850039c0e0400e703890039c026400e700730046c0234013f04c3004fc12c4013f015103a3402660976009982d7802660b520099833a816b2011b01530046c0564011b04a903a3401ce10c20073832f801ce0ab2007382a9801ce0a9a007383ad801ce0f8a007381eb801ce07aa00738178801ce05d60073830d801ce0c3200738334801ce0e82007382a1801ce01620073843b801ce0b0600738027801ce0a8a0073829e801ce0a6a00738296801ce002200738403801ce0e7e007383e1801ce0e6a007382b2801ce0ea600738308801ce0c1a00738039802360b52008d8339802360b5a008d82d2802360b66008d8380802360cee008d82c3802360b6e008d82c080236038e008d82bd8023600aa008d84138023603c6008d80e980236076e008d809e80236048a083a8039c1f1400e703d70039c0f5400e707c30039c180400e706030039c12a400e701d90039c015400e701e304134013e0ae2004f83a88013e0aee004f83398013e0afe004f82d28013e0e0205868006c0074001b00110006c1f14001b03d70006c0f54001b06130006c1834001b060b0006c186c001b07f10006c1904001b06630006c0efc001b03dd0006c0034009f02f10027c013c00e702730039c192404f1) (ReplayFast.packedGroup 3 0x3150187400de00c60037818580312006b0615001ac1814006b010b030e40006003a000180068000600e60001831d80006002200018403800060e7e000181c78000607220001830d8000610ee000182c18000610a2000183e28000607ae0001830c800060f0a000182b4800060fee0001830a800060c2600018306800060c1600018304800060c0a000181ee800060fd2000183df800060cc60001832f8000607b20001835f800060ee2000182ac800060c4e000182b5800060aa6000181dc8000605f6000182b3800060a9a0001844d800060a8a000182cb800060a7a000182d1800060fae0001829a800060de6000183b080006006e000183dc8000607820001804c8000601460001817c8000604f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd5830d80356078e00d58379803560d4e00d5803180356097200d583f3803560f1200d5823a80356062a00d5811b80356010200d580758035600ee00d5804680356094e00d5840c80356103600d580b781a62006f0011001bc184c006f060d001bc09cc006f0807001bc1cfc006f038f001bc1854006f0617001bc0ecc006f0037006ac0cd401ab) (ReplayFast.packedGroup 1 0x356076e00d58008803560c2600d583068035604f200d581cd803560f8a00d581eb8035607aa00d583e1803560c16))))
def a8 : List (Nat × Nat) := [(0,0x7902a414009704281c009c028), (6,0x3c81d40a004b82140e0028), (16,0xfc04001f40e80610280134078030016808002200e), (25,0x5b82a414e09904b824011e085), (26,0x1cc0d6067831c10a04f), (27,0xd906b03441700a9050026410a028), (39,0x36389940d4066), (57,0x10107f03c81d60a905002140e0028), (70,0xfe07002140be04f), (76,0x75507c03c810a078), (79,0x10107082a410a028), (81,0xd605c82a412e085), (98,0xf807003641ac085), (104,0x6c02f4132085), (106,0x3f81e40ef073036419e0b8054826412e085038013c050011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c5008dc0f5c023707f7008dc00440237039d008dc027c023702f9008dc0b6c023703b1008dc186402370609008dc189c02370227008dc043c02370807008dc1cfc02370229008dc089402370613008dc183402370273008dc0f04023703d5008dc1f0c0237005b008dc046c023b0063008ec1214023b049b008ec0c44023b00e1008ec0344023b00fd008ec02bc0805011b83e28046e07ae011b81ea8046e0f86011b81148046e0022011b84038046e0e7e011b81ce8046e0c26011b83068046e04e6011b81e08046e044e011b80878046e00b6011b81918046e0fee011b804f8046e05f2011b81d88046e05ba011b816d8046e0232011b83048046e0c16011b83558046e04a6011b830c8046e0c4e011b81da8046e0776011b81168046e0432011b81128046e0436011b81cb8046e10a2011b83c28046e0c36011b83798046e066a011b83d98046e0616011b83168046e0c56011b81898046e0692011b84018046e0d5a011b81e28046e1042011b806a8046e03ea011b80fb8046e0d22011b807e8046e00a2011b83008046e03d2011b80f58046e0fc2011b82e18046e0bc6011b8098800f202330229008cc0894023303c1008cc1cd402330565008cc1d4c0233057d008cc186c02330877008cc160c02330585008cc162c02330595008cc1684023307c5008cc0f5c023303d5008cc1f0c023305b7008cc1224023304bf008cc128c02330469008cc19dc023305a9008cc038402330083008cc16ac023300fd008cc016c023305b5008cc02c4023304b7008cc0cd40b5d010f81dd8043e0022010f84038043e0e7e010f830d8043e10ee010f82c18043e0f8a010f81eb8043e07aa010f83e18043e0c32010f83c28043e0ad2010f83048043e07ba010f83318043e07b2010f83ee8043e0d7e010f83b88043e0c4e010f82b58043e063e010f82b38043e0f7a010f840f80592020f012700b24014607760051830d8014610ee005182c1801460f8a005181eb8014607aa005183e1801460c120051830c8014600960051821380146084a00518214801460e86005181f880146083600518313801460b52005182968014600a2010781da8041e0d7e0107829a8041e0cc60107829e8041e07ba010782a28041e0a9a010782a98041e0ab20107832f8041e0e8a010782b88041e0ef2010782bb8041e0afe010782c38041e0b1a010782cb8041e0b46010782d68041e0b660107833b8041e020a010781918041e0b6e010780f48041e038e01078069807e2020b07c50082c0f5c020b03d50082c1f0c020b04210082c049c02c9004b83e28012e07aa004b83048012e0c32004b8025804160086010583f180416002e010583138041607ba0105835f8198a01f307c5007cc0f5401f300e7007cc03b401f300d5007cc0924083900d583e28035607aa00d580708035601ce048c8039c000400e7001d0039c003400e70073006ac0f0c01ab063b006ac004401ab0807006ac1cfc01ab0391006ac214401ab07c5006ac0f5c01ab07f7006ac184c01ab060d006ac182c01ab0609006ac186401ab0607006ac181401ab061b006ac189c01ab00a3006ac0ee401ab02fb006ac0be401ab0273006ac09e401ab03c1006ac0e6c01ab0035006ac035401f30241007cc08fc01f30399007cc0ac401f30267007cc036401f30335007cc1e8c01f30105007cc1bcc01f3025d007cc0c2401f3024f007cc18e401f3024b007cc0c2c01f30345007cc023401f30339007cc0e7c01f30285007cc0b7c01f302d9007cc041c01f308a3007cc03e4021f040f0087c11b4021f04710087c11ec021f04730087c11e400ab07c5002ac0f5400ab00550087c0f5c021f07c30087c2054021f014b0087c071c021f020b0342403e60fce00f983e2803e607aa00f98040803e2021701630085c078c03a5010780468041e0f8a010781eb8041e07aa010783e18041e0992010782458041e0996010782588041e0822010782058041e0162010780e38041e00aa0107840a8041e027a010780f18074a020b00110082c201c020b073f0082c18ec020b03b90082c0364020b07e70082c0ec4020b02fb0082c0f0c020b08510082c1f14020b03d70082c0f54020b07c30082c1fdc020b06190082c185c020b08750082c0c14020b025b0082c1df4020b03490082c0f14020b064f0082c1944020b069f0082c0c6c020b06650082c0234020b03bb0082c0c94020b02db0082c0404020b00810082c0414020f04c90083c122c020f04cb0083c12c4020f04a50083c02c4020f01c70083c0154020f00dd0083c03f4020f020700fa40416114600f88080c1f14020303d70080c0f54020307c30080c11e40203047b0080c11cc0203046d0080c0fe4020300550080c071c0203013d0080c059c0203020b00fa403e60c3600f9843b803e60b0600f983e2803e607ae00f981ea803e60f8600f983a4803e6035600f9803b803e6043e00f98449803e6042200f982d4803e60ce600f982d2803e601c600f982cb803e60b4600f9804c803e6039200f980e5803e60e0200f9839b803e60b0e057e8071c1cd401c705650071c1d4c01c7057d0071c186c01c708770071c160c01c705850071c1f1401c703d70071c0f5401c707c30071c1d2401c7058d0071c163c01c705870071c162401c7057f0071c1c2c0e6d00d983f3803660e6a00d982b2803660ea600d982be803660c3600d9843b803660b0600d982c2803660f8a00d981ea803660e9200d983eb80366097200d9823a803660b2e00d980408036601d600d980d58036600ee00d982c6803660b1e00d9844d8036602f600d982c3803660b1200d980bc803660afe00d980e781cda01ab0807006ac003401ab063b006ac000401ab0035006ac004401ab0613006ac183401ab00a3006ac09e401ab07f7006ac007401ab0073006ac1f1401ab03d7006ac0be401ab0619006ac182401ab0627006ac0bec01ab073f006ac0e3c01ab0391006ac214401ab0605006ac034401ab0037006ac035401b30309006cc00cc01b30789006cc08c40479) (ReplayFast.packedGroup 3 0x39f0096c0044025b08070096c1cfc025b02290096c086c025b07c50096c0f54025b07f70096c182c025b061b0096c1e04025b00690096c04ac025b06a70096c0a5c025b02950096c0e34025b02310096c1c8c025b04150096c099c0fb5012b8008804ae0f8a012b81ea804ae0c26012b8306804ae0886012b823a804ae08da012b8139804ae0162012b819a811e2023f0223008fc0894023f07c5008fc0f5c023f03d5008fc1f0c023f0835008fc127c023f0465008fc1304023f00e1008fc1f24023f01eb008fc03f4023f00b9008fc1c6c023f07c7008fc01a408ed011d83e28047607ae011d81ea804760f86011d8041804760e5a011d822d8047608be011d819a804760d0a011d80e38119a0237))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12d8330804b60ab6012d82aa804b60a9e012d82a3804b60a7e012d83e2804b607ae012d81ea804b60f86012d8309804b60c22012d8306804b601c2012d80f5804b601fa012d805c804b6025a01338220804ce08b601338299804ce0f2e0133813c804ce015e0133829c804ce04ce013381fb804ce0a5a013383f3804ce048e0133811b8204a025b) (ReplayFast.packedGroup 0 0x4b60022012d8403804b60e7e012d8111804b6044a012d810d804b60e06))))
def a9 : List (Nat × Nat) := [(37,0x23c0da067827810a05e01f007c034011), (40,0x17c0b004781f00dd06d033c16809e04e826010a07f02f00f8034011), (42,0x7e02140fe07d03c81840bc04f01d80d403a011), (57,0x7903581520a004b82140e0028), (106,0xba05b02140fe03f), (108,0x7f03c81e00e605702140e006802d013c04c011), (113,0xe580e604281fc0dc06802f016807c026), (124,0x16c09d04d82140fe03f), (128,0xfc07c03801680ae04c02140d805e02e00f005c011), (130,0x2c00e004f02140bc05c027808003c011), (131,0x16007002000c205e02e013c040011), (133,0x7c038010007903a01a00c205e02c0140070020), (135,0xb0037414009d042817809c020), (140,0x5fc1f80f207482e81680ac05482140fe07c02780f0040011), (141,0xbf83c81c20dd06d02e81700a9050027410a07f02f0140060020), (142,0x17c07e03a41740b405602a410a07f03e8170062011), (143,0xbf84001f80f306782e815808502780f004001a), (149,0x5c02d015c08503800e405c028), (150,0x2fe0f205d02e01680ac05002140fe07d02f013c07803b01800a004001a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16500bcc0e5402f3025900bcc0eec02f3016b00bcc084c02f3021500bcc06a402f301a700bcc1c0402f3058700bcc15fc02f3058100bcc1cdc02f3057b00bcc17ac02f3010700bcc05b40081016b8008805ae100e016b839f805ae0f8a016b81eb805ae07aa016b83e1805ae02ce016b8083805ae02e6016b80e2805ae02b600fc80b3c126402cf01eb0257405960f8a016581eb8059607aa016583e18059602be01658429805960b5201658339805960b4a0165800880596100e0165839f80596002e016581cc8059607a60165830d8059610ee016582c1805960e6a016582b2805960ea6016583a4805960d1e016583918059602da016580db8059602b60165810980596042a016580d480596034e01658380805960b0e016582bf805960b020165839b805960bca087280adc1f1402b703d500adc184402b7060d00adc052c02b700af00adc054c02b7024700adc004c02b7007300adc112402b701eb022a400de02be003780a4800de01ce00378312800de0c4200378008800de0f8a003781ea800de07ae00378174800de100e0037839f800de002e003781cc800de027200378170800de05b60037816a800de05d600378172800de0762003781e9800de072e0037839a800de0aca003783a9800de0afa0037830d800de10ee003782c1800de0b0a00378428800de0f86003783fb800de0c2200378307800de0c16003781de800de063e0037812c800de065600378194800de072a00378180800de10ea00378185800de0d1e00378391800de036e0037801b8056e0426015b810a8056e0356015b80d08056e10b2015b80958056e089a015b834d81902006f07c5001bc0f54006f0611001bc1834006f014b001bc02bc006f0153001bc091c006f003700adc004c0899015382048054e03d603fe80a5c1224029701eb0240405260022014983e28052607aa014981eb8052605d201498403805260e7e0149800b8052602be014981cc8052602720149816d8052605ca014981d880526072e014983e1805260c2201498307805260c1a0149810d80526044a01498113805260082014983918052601fa014981c880526072a0149812c8052607760149818f80526020e0149824180526015e0149812381002027307c5009cc0f54027300e1009c4029e0f8a00a781ea8029e0c2200a783068029e016600a7805380526015a014981fd8052608fe0149820d80526046e024680a3c0044028f080700a3c1cfc028f07c500a3c0f5c028f03d500a3c1f0c028f061100a3c1834028f039900a3c03b4028f001700a3c0104028f00fd00a3c0e44028f00b300a3c02b4028f024701fd40456071e011583e28045607ae011581ea804560f860115830c804560f0a011582b4804560c2a0115830b8045602260115834e8045602b2011580ae804560ef2011583a2804560ad60115832f804560ace011582ac804560aa6011583b1804560a9a011582a8804560a8a011583ad8045601c20115829e804560a86011583ab80456015a011582998045601fa0115807f804560d220115800f80456001e01158003804560ac2011582ae804560ac607588073c0ec401cf07c50073c0f5c01cf02d50073c0b6c01cf02e10073c04cc01cf00110073c0f5401cf02e90073c201c01cf073f0073c0b7401cf02e50073c0f4c01cf061b0073c21dc01cf05830073c1f0c01cf07030073c198401cf055b0073c182c01cf06090073c045401cf049f0073c127401cf05510073c1aac01cf05a90073c1d8c01cf05570073c19cc01cf05590073c1d7c01cf05a50073c197c01cf059b0073c1d1401cf05710073c15dc01cf057f0073c161c01cf058d0073c164401cf059d0073c1b0401cf00e700a3c04e4028f021300a3c0844028f01e900a3c073c0ef101398381804e60cc2013982ad804e60f8a013981eb804e605aa013982a8804e60aae013982a6804e60a8a0139829e804e60a6a01398296804e6093e013981ea804e605d201398403804e610a2013983fb804e60c120139830c804e601da0139806a804e61146013983a1804e610fa01398118804e604760139812e804e6049606268073c0f4c01cf07c50073c0f5c01cf03d50073c1f0c01cf07f70073c218401cf05890073c079c01cf02130073c085c01cf00e7009cc0354027308a3009cc0f340273026b002440456071e011581e9804560c360115843b804560b06011583e28045607ae011581ea804560f860115830c804560f0a011582b4804560c2a0115830b8045601c2011580f58045604260115808a804e60352013980d3804e60d5e01398430804e6009e0139832f804e60ad6013982ac804e60ace013982a9804e60a9a013982a2804e60eb60139829e804e60a86013983ab804e6015a01398299804e601fa0139807f804e60d220139800f804e6001e01398003804e60ac2013982ae804e60ac607588099c0f4c026707350099c1594026707530099c15f40267061b0099c21dc026705830099c16140267058b0099c1654026705a10099c1f14026703d70099c0f54026707c30099c1d240267056f0099c1304026705b70099c1224026704bf0099c128c026706770099c02b4026705a90099c0384026705b30099c16ac026700fd0099c16b4026705b10099c0894026705a30099c16ec026705970099c1664026706790099c16340267058f0099c161c026706c10099c15fc026705770099c15e4026705730099c20440267067d0099c07cc026701f10099c0844026707370099c164c026701cf0099c18ec0b11012d8008804b6100e012d839f804b60c26012d8306804b6025a0133822a804ce023202728096c0044025b08070096c1cfc025b022b0096c08a4025b07c50096c0f5c025b03d50096c1f0c025b06130096c1834025b060b0096c186c025b012d0099c1124026704810099c15440267045f0099c09cc026702790099c1d8c026707810099c0f040267026f0099c15640267049b0099c19040267065f0099c0cd4026703c30099c2184026704a10099c0724026700b10099c071c03b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x11b809c8046e02be011b810d8046e0082011b82e48046e0762011b81728046e05b6011b81128046e028e011b83918046e0432011b801b8046e0c32011b83048046e05aa011b81708046e0292011b83138046e076a011b81cb8046e0c1e011b83088046e0f1e011b812c8046e0ff2011b81c78046e0f0a011b82b48046e0e92011b82ba8046e0ef2011b83b68046e0ad6011b82b98046e0ace011b84168046e023601798348805e6003e01798227805e60b86017982df8223a02cb07c500b2c0f5402cb061100b2c183402cb014b00b2c02bc02cb024700a940526002201498403805260e7e0149800b8052602be014981cc8052607a60149830d8052610ee014982c1805260f8a014981eb8052607aa014983e1805260fee014983a4805260c2601498306805260c7a0149831f805260f820149824f805260982014982bf8052603d6014982c38052610620149810980526043601498112805260082014980a38052601fa014981c88052608a2014983e3805260d76014983c4809e2006f0011001bc1f14006f03d5001bc0f5c006f02e9001bc201c006f073f001bc005c006f015f001bc0e64006f0139001bc0b84006f02db001bc0b54006f02e5001bc0ec4006f03d3001bc0e5c006f061b001bc21dc006f0583001bc1f0c006f0735001bc1594006f0753001bc1d24006f0611001bc183c006f0621001bc0ee4006f0625001bc0524006f00e7001bc214c006f05a9001bc19cc006f05a5001bc00dc02cb) (ReplayFast.packedGroup 1 0x46e0022011b83e28046e07aa011b81eb8046e05d2011b84038046e0e7e011b800b8046e0732))))
def a10 : List (Nat × Nat) := [(27,0xdb05e827410a07f02780c004001f), (83,0x2e01680a004280e405201e), (115,0x2fc0bd04e82140fe05e02780c0052020), (138,0xcf05d02d015808503f817c09e03c01800a4040011), (141,0x2fe0bd04e82140fe05a02780c004001f), (150,0x17f07e03c81740b805a02b014008503f817809e03c01800a004001a), (153,0x3f01740b404281fc0f804f01e00c0052020), (156,0xbd04e82140fe03f), (163,0x28011e05c02d014008503f817809e03c01800a404001f), (164,0x1f80f305d02e01680a004281fc09e03e01e00c004001f), (165,0x3f01740b404281fc0f6034), (169,0x3f017409804281fc0f6018), (173,0x17007e03c81ac0ba05c02d014008503f81ec072028), (178,0x1f80ba05c02d014009604281fc0f6039), (179,0x3f01c00ba04281fc0f6060), (181,0x3f01e40e006b02e81700b405002140fe07b02f017009e03e01e00c0050020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe781e68039e039200e7804c8039e0622035a8052c14ac014b05a30052c1f14014b03d70052c0f54014b07c30052c0894014b02290052c0464014b00fd0052c1e04014b00b10052c1f5c014b07b9004c40126072e00498308801260c1e0049818f80126049602588019c00dc006701390019c1f14006703d50019c0f5c006702e90019c201c006702e10019c0b6c006702d50019c0b74006702eb0019c0b94006703b10019c0f4c006700110019c2144006707c30019c1fdc006706130019c1834006706090019c18640067011b0019c00cc009306270024c0ed4009300490052c039c014b08530052c16a4014b011f0052c084c014b03c70052c06ac014b01a90052c069c014b08610052c197c014b05590052c154c014b07630052c1534014b075f0052c1544014b05450052c1d6c014b053d0052c1d74014b05430052c14d4014b053b0052c14b4014b07610052c1d0c014b052b0052c21f4014b02310052c09e4014b02670052c0e44014b025d0052c0a54014b039b0052c152c014b03950052c0e7c014b00a50096c0224025b00b90096c031c0139011f808f804b603d2012d80f98128a023f061b008fc21dc023f0583008fc1d24023f0737008fc1de4023f057f008fc1d14023f0587008fc197c023f058d008fc1564023f0597008fc1d8c023f05a3008fc1544023f05ad008fc07ac023f05b3008fc19dc0b6d0049808d801260c3200498304801260762004983e28012607aa004981eb8012605ca004981748012605d60049816e8012605aa004981708012602720049801b8012600660049831380126002200498403801260e7e0049816d80126072e00498428801260f86004983fb801260c220049830780126044a004981148012601fa0049805380126025a004981ca8012604b2004983fc801260092011f812e8047e1006011f843a8047e0c5a069e8024c0044009307c50024c0f54009306130024c18340093042b0024c105c009304150024c106c009307810024c09cc009300b10024c108c009303350214400ce002200338403800ce0e7e003381c7800ce07a60033830d800ce10ee003382c1800ce10a2003383e2800ce07ae003381ea800ce0f86003383fb800ce0e920033832c800ce0c7a0033831f800ce0cba003383a7800ce0f82003383e9800ce093e00338260800ce084e003383a2800ce0afe003380f5800ce0cbe003382c3800ce0ab200338418800ce0aa600338109800ce0ebe00338112800ce023e0033807e800ce072a0033838d800ce015e00338052800ce04ba00338401800ce08a200338202800ce0926003380198012202370139008dc1f14023703d7008dc0b6c023702d5008dc0f54023702e9008dc0b94023703d3008dc186c02370877008dc160c023707c3008dc1fdc02370749008dc182c02370609008dc1884023703b9008dc1894023706ab008dc046c029300e700a4c214c029305a900a4c19cc029305a500a4c052402cb021300b2c085402cb01a900b2c068402cb01a700b2c0f3402cb086100b2c1c0402cb065f00b2c161c02cb055900b2c15fc02cb055300b2c1cdc02cb054d00b2c1d7c02cb01d100b2c151402cb054b00b2c14f402cb02b500b2c14d402cb007300b2c1d840a550149808d8052601ce01498312805260c420149801b805260272014983e28052607ae014981708052605b60149816a8052607aa014981748052605ca014981d880526072e01498308805260c1e014980a08052604960149812c8052607760149818f805aa0283042b00a0c07ac083d011b83128046e0c42011b801b8046e0272011b80088046e0f8a011b81ea8046e07ae011b81748046e100e011b839f8046e05c2011b816d8046e05aa011b816e8046e05ca011b81d88046e072e011b84288046e0f86011b83fb8046e0c22011b83078046e044a011b81138046e0452011b807e8046e014e011b80968046e072a011b812c8046e0776011b818f8046e020e011b80828046e0896011b82578046e08c2011b84018046e0f020072801bc04e4006f07c5001bc0f5c006f02e1001bc0b6c006f02d5001bc0f54006f02e9001bc0b94006f03b1001bc0f4c006f0397001bc186c006f0877001bc160c006f07c3001bc1d24006f0611001bc183c006f0609001bc1864006f0399001bc057c006f0037008dc1e3c02370259008dc0eec02370149008dc189c023703b5008dc046c0283085300a0c16a40283067300a0c16940283014100b2c059402f3021300bcc06a402f301a700bcc218402f3070100bcc197c02f3058700bcc156402f3057f00bcc1d8c02f3073700bcc00ec0aa1016582e5805960c3201658304805960762016583e28059607aa016581eb8059605ca016581748059602920165831380596076a0165800880596100e0165839f80596002e016580af805960732016581c7805960f86016583c2805960ad2016583a4805960bde016580b2805e60aea017983bc805e601fa017983b6805e60ad601798081805e601fe017982b9805e60ace01798020805e6105a01798348805e6003e017982e1805e60b7e088e80a0c0ec4028307c500a0c0f54028303d700a0c0b94028302e900a0c0524028307c300a0c057c0283085300a0c16a40283067300a0c16940283061900a0c18240283062700a0c0ed40283001100a0c201c0283073f00a0c005c0283039900a0c0f4c0283061b00a0c21dc0283058300a0c1d240283068f00a0c012c0283014100bcc059402f3021300bcc06a402f301a700bcc045c02f3070100bcc04fc02f3058700bcc15fc0e6d016583e28059607aa016581eb8059605d201658172805960296016580b2805e6015e01798316805e601a20152808dc0044023707c5008dc0f54023703d7008dc0ba402370807008dc1cfc02370017008dc057c02370399008dc04e4023702db008dc0b54023702e5008dc0ec4023707c3008dc18440237060d008dc086c02370225008dc010402370723008dc03f402370391008dc046c02f3003b00bcc120402f300af00bcc091c07fd) (ReplayFast.packedGroup 3 0x3383a4800ce0c2600338306800ce0c16003381d8800ce05ca00338174800ce05d60033816e800ce05aa0033816d800ce05c200338403800ce0e7e0033809c800ce006e0033801980296011a00a580ac8029602ba00a5808a802960e6e00a583bc802960afe00a583a2802960b0e00a5832f802960b1a00a582ac802960b2e00a582a9802960b4600a582a6802960a8a00a583ad802960a7a00a582a1802960a6a00a583ab802960a5a00a583b0802960a6600a583a1802960a5600a583fe8029604f200a5832480296009200a582ba802960eda00a582b9802960ada00a58311802960f2a00a5832080296078600a580528039e112600e782d48039e0ce600e7808f8039e0b4a00e783458039e0e02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d50056c1864015b061b0056c1fe4015b03870056c19a4015b07410056c0294015b009f0056c1114015b00b10229402960f8a00a581ea80296015a00a5805a8121a006f07c5001bc0f54006f074f001bc1c6c006f0827001bc1144006f009f0255400ce07a600338008800ce0c360033843b800ce0b06003383e2800ce07ae003381ea800ce0f86) (ReplayFast.packedGroup 0 0x56c0eb4015b07c50056c0f5c015b))))
def a11 : List (Nat × Nat) := [(25,0x2f413a08503f813c060020), (27,0xb004041e608502f013c072020), (36,0x1c20db050027c13a085), (82,0xf805a0214072029), (86,0x8083f01e40dd06d02f010a039), (143,0x9cc1f80ba04281fc0f6056), (160,0x3f017409e04281fc0f601e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7008bc19a4022f03b5008bc08a4022f0741008bc214c022f004b008bc106c022f05a9008bc0924023d00cf81ca8033e077600cf83e28033e07ae00cf81ea8033e0f8600cf83a48033e0c1200cf830c8033e02e600cf808b8033e064600cf80828033e020e00cf81248033e095600cf82bd8033e093200cf83138033e019e011983b780466076a011980f981cda022f0225008bc0f4c022f061b008bc21dc022f0583008bc1f14022f03d7008bc0f54022f07c3008bc1d24022f0117008cc18f40233063f008cc1f0402330427008cc13040233057f008cc092402330587008cc127c02330831008cc07ac0425011783e28045e07ae011781ea8045e0f86011781128045e10a6011781ca8045e0c120117830c8045e0c4e011782d48045e076a011780678045e023e011781248045e0856011783a18045e03d2011782968045e0ef20117829a8045e0e8a0117829e8045e0cbe011782a28045e0ab2011782a981532019f07c50067c0f5c019f03d50067c1f0c019f02250067c214c019f05a90067c19cc019f05a50067c1864019f06090067c189c019f03b50067c050c019f03d30067c186c019f08770067c160c019f07490067c084c019f01a90067c069c019f01170067c1c04019f013f0067c161c019f057f039b40146006e00518019801460c1e005181cb801460c220051812a80146077600518364801460f1a0051800880146100e0051839f801460f8a005181eb8014607aa005183e1801460fee0051817c8014600a200cf81c18033e06d600cf81c08033e06fe00cf83a08033e019e0119807e80466014a011980318046608a60119805881112019f07c50067c0f5c019f03d50067c1f0c019f07490067c1824019f06190067c05cc019f02250067c0414019f01070067c0924019f04ab0067c15ec019f04990067c189c019f004b0067c1dbc019f01f30067c0ed40e6d005183fb80146002200518019801460f8a005181eb8014605f20051801b80146072e00518364801460c1e005183088014604aa005181ea801460f86005183fc80146064e005180508014600a200cf807e8033e015a00cf83e98033e015e04048028c1f1400a303d70028c1fdc00a300110028c0be400a303970028c1b2400a3060f0028c184400a302550028c1fe400a303870028c0eec00a3078d0028c0f5400a307c30028c081c00a300510067c1f4c019f04270067c1304019f04bd0067c0924019f01c70067c1a14093d005183e28014607ae005181ea801460f86005181128014610a6005181038014602e600518081801460c1e005181cb801460c220051812a801460fee005180088014605f200518364801460ff200518193801460142005181c480146070e005183c680146072a00518403801460e7e00518304801460c320051830d801460c4e005182d4801460cd20051802580146076a005183a080146023e0051812480142014306110050c18340143039301224012e07a6004b839a8012e0aca004b83a98012e0afa004b830d8012e10ee004b82c18012e0b0a004b82c58012e0f8a004b81eb8012e07aa004b83e18012e0426004b810a8012e0342004b80d38012e10b2004b83eb8012e0b320592801bc00cc006f078d001bc0e54006f060f001bc0e5c006f0611001bc0954006f03bb001bc1b24006f0011001bc201c006f073f001bc0f4c006f061b001bc21dc006f0583001bc1f14006f03d7001bc0f54006f07c3001bc1cd4006f0565001bc1d4c006f0619001bc1e14006f0569001bc0e64006f00ed001bc057c006f079d001bc012c006f0103001bc05b4006f01b7001bc086c006f0853001bc00dc014300fd0050c0464014300a10067c0c8c019f01070067c12ac019f057b0067c16a4019f076f0067c1604019f06730067c15dc019f05870067c1694019f05710067c1634019f059b0067c15ac019f059d0067c1644019f05670067c20b4105d00a183fc80286014200cf83e581302014307c50050c0f5c014303d50050c0bc40143015f0050c201c014300110050c1cfc014300ed0050c0e54014303990050c012c014300a10067c01fc019f00170067c0e3c019f08510067c182c019f06090067c1864019f06070067c1814019f061b0067c189c019f012d0067c04e4019f00cf00a4c034c029300b500a4c11a40293005300a4c1b3c029306f300a4c1ecc0293030b00a4c0cec0293023300a4c18a40293008f0184404e60022013983e2804e607ae013981ea804e60c2601398307804e609120139806b804e608b601398367804e6051601398236804e6073e013980d5801e2025b07c50096c0f54025b00ed0096c0044025b03d70096c184c025b06110096c1864025b061b0096c0ea4025b02c50096c0ae4025b02c30096c19a4025b02a90096c0e9c025b02cd0096c1e6c025b011b0096c035c025b04c70096c1254025b04090096c0734025b0025004d4046e0f8a011b81ea8046e01da011b82338046e08ba011b81fb8046e039a011b80128026a02330011008cc1f14023303d7008cc1fdc023302f9008cc04640237074f008dc1f2c02370827008dc1304023703830255404660fee01198008804660f8a011981eb8046605f2011981dd80466100e0119839f8046607aa011983e18046601ce011981c18046606d6011981c08046606fe01198083804660e8201198253804660906011982568046600b60119806780466030e005e8073c1fdc01cf00110073c1f1401cf03d70073c0be401cf08070073c1cfc01cf03d50073c1f0c01cf06190073c186c01cf07f90073c0e1c01cf03890073c19a401cf00530073c1d0401cf00b50073c122401cf04850073c121c01cf00d70073c016c01cf0187002f402d6002200b583e2802d607aa00b58309802d60c1e00b58067802d601a600b58144811a2006f03bb001bc0044006f0807001bc1cfc006f07c5001bc0f5c006f03d5001bc1f0c006f07f7001bc0eb4006f02f9001bc00dc016b00ad005ac0e0c016b036b005ac0dfc016b0107005ac1d04016b0483005ac02c40959) (ReplayFast.packedGroup 3 0xb5830d802d6075200b58162802d6057200b58334802d60f2202a88028c00dc00a300330028c1e3400a3060f0028c0e5c00a306110028c095400a303d30028c004400a307c50028c0f5c00a307f70028c0be400a30051005ac02d402330383008cc0dac0233036d008cc1d04023300e7008cc092402330421008cc109c022f081d04154039e002200e783e28039e07aa00e783098039e0c1e00e783f58039e051200e7822f8039e0192045a805ac1fdc016b0011005ac1f14016b03d7005ac0be4016b0397005ac1b24016b078d005ac183c016b0611005ac0954016b03d5005ac1f0c016b0609005ac1864016b061b005ac1fe4016b0387005ac0e24016b0053005ac02d401cf07170073c189c01cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d7008cc0f54023302f1008cc201c02330011008cc1c0c02330661008cc156c02330555008cc153c0233079d008cc02d4023300e7008cc1fac02330053008cc1ecc0233062d008cc21f4023307ed008cc1d5c0233053d008cc151402330549008cc153402330543008cc155c023300c902a8402d60f8a00b581eb802d60c2600b58308802d60c32) (ReplayFast.packedGroup 1 0x2330397008cc1b2402330619008cc182402330627008cc183c02330611008cc0954023307f9008cc1f140233))))
def a12 : List (Nat × Nat) := [(27,0x50027410a07f02780c004001f), (37,0x17e07903c010a07f03d017809e03e), (40,0x1700a004e82140fe05e02780f8060020), (80,0xd805c0280132085), (90,0x3f01e40bc05d02e416a085), (103,0x2820dd06d033c13a09b04281fc0bc04f01f008003c011), (115,0x1d80bc05d02d010a03d), (139,0x2020fe079038013c085030817809e03e), (140,0xfc07902f01740b9050027410a03d), (141,0x4d81f00b6056026010a07f01c00c805801f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf83128033e077200cf83888033e104200cf81e98033e011a00cf83e28033e07ae00cf81ea8033e0f8600cf80288033e01fa00cf807c8033e080200cf80678040e015e010381e58040e0e820482807cc1c4401f30821007cc0f4c01f3008d007cc1f1401f303d7007cc0f5401f307c3007cc049c01f30107007cc05b401f30169007cc089c01f30041007cc007c01f3002d007cc211c01f30153007cc17ac10d500cf83e28033e07ae00cf81ea8033e0f8600cf83a48033e0af600cf82578033e093200cf82008033e0ede00cf83428033e0e6e00cf80ff8033e004e00408028c208400a307c50028c0f5c00a303d50028c1f0c00a307490028c040c00a301730028c010400a301070028c15ec00a304010028c1dbc00a30027039b400de0066003781e9800de072e00378008800de0c360037843b800de0b06003783e2800de07ae003781ea800de0f860037830c800de0f0a003782b4800de0e9200378308800de0c1e00378403800de04aa003783c6800de0d92003781ca800de006e005180288033e022600cf834e8033e0e5e00cf80468033e02b200cf80ae8033e064600cf839b8033e0ef200cf82ba8033e0afe00cf83a28033e0ad600cf83b68033e0b0e00cf832f8033e0ace00cf82b98033e0b1a00cf82ac8033e0ada00cf82cb8033e0aa600cf83b18033e0c4600cf82a68033e0ebe00cf82a28033e0eb600cf829e8033e0eba00cf829a8033e0eae00cf82968033e0e8600cf81248033e0aa200cf8067803e601f2011181d68044602320111805a8044601fa011182a180446021201118112804461126011182d480446023e0111805d80446017201118044804460e62011182a5804460a760111811d821f201f305a3007cc004401f30807007cc1cfc01f307c5007cc0f5c01f303d5007cc1f0c01f307f7007cc185401f30619007cc185c01f3061b007cc0be401f30327007cc0e1c01f30389007cc02b401f300a1007cc026401f30669007cc014c01f307d7007cc20ec01f30741007cc039c01f300fd007cc03fc01f301c1007cc212401f30755007cc027c08a90051801b801460066005183c680146072a0051830780146072e005183088014604aa005181dd80146002200518403801460e7e005181c7801460d92005183e28014607ae005181ea8014600a200f98077803e601e200f9807c80446019e011181248044610de011184108044608360111809680446057e0111815d80446057a0111821480446082a011181f880446000601118088804e6064601398082804e60842013980b4804e6024e001e8088c1864022306090088c109c022306270088c0ed4022307430088c14b4022305350088c14f4022305450088c1534022305530088c15640223065f0088c1d14022307790088c20840223038f0088c1f14022303d70088c0f54022307c30088c10ac022301e90088c071c022301f90088c07f4022302090088c007c02230111009f404b6084e012d8212804b60b52012d8339804b60b4a012d82cd804b60c36012d843b804b60b06012d83a1804b60a5a012d829a804b60a7a012d82a2804b60a9a012d82a9804b60ab2012d832f804b60e8a012d82b8804b60aee012d82bf804b60b0e012d82c8804b60b1a012d82ce804b60d82012d8381804b60cc2012d82ad804b60aaa012d82a7804b60a8e012d829f804b60a6e012d8298804b60776012d8008804b6100e012d839f804b60f8a012d81eb804b607aa012d83e1804b60fee012d817c804b6025a013981c1804e6070201398082804e6103201398211804e6038a013980d8804e600b6013981e0804e6116607fc8096c109c025b04250096c16a4025b06730096c1694025b059b0096c186c025b08770096c160c025b07430096c14b4025b05350096c14f4025b05450096c1534025b05530096c1564025b065f0096c1d14025b05710096c15dc025b057f0096c161c025b05910096c1634025b059d0096c1b04025b05970096c169c025b06190096c1824025b06270096c0ed4025b07790096c0eec025b03d30096c1f14025b03d70096c0f54025b07c30096c1fe4025b042b0096c0e1c025b03890096c07a4025b04290096c108c025b01c70096c07e4025b06810096c0834025b081704304033e0f1a00cf807c8033e0f8a00cf81ea8033e01c200cf81cb8033e0d9200cf83048033e0c3200cf83ce8033e093e00cf84518033e0c4e00cf811d821f200a300370028c00cc00a303970028c1b2400a3078d0028c183c00a306110028c095400a300110028c201c00a3073f0028c1f1400a303d70028c0f5400a307c30028c033c00a300510096c0eb4025b00fd0096c0464025b012d009cc1f4c02730427009cc032402730249024f404b60646012d81dd804b607a6012d8096804e6049201398410804e6020a01398210804e6044e0139809382092025b03bb0096c1f14025b03d70096c0f54025b07c30096c04b4027300e7009cc1fac027303c5009cc04e4028700c900a1c12640287045f00a1c041c028707d500a1c07140287071f024d404e60f8a013981eb804e607aa013983e1804e609060139822d804e6020e013983ea804e6038a0139838f81212025b03ad0096c0eec025b00110096c1f14025b03d70096c0f54025b06130096c1844025b060f0096c0ea4025b02c50096c0ae4025b02c30096c1e44025b02a90096c0f2c025b036f0096c04b402730499009cc032c027302890230404b60022012d83e2804b607ae012d81ea804b60f86012d8309804b60c1e012d8083804b603c6012d8096804e6019601398144804e608ce013981fb804e608ba0139809e804e6039a01d68096c1f14025b03d70096c0f54025b07c30096c1284025b048d0096c0ffc025b01cd0096c04f403ad0119808c804b60f9604c0808cc1e3402330011008cc1f14023303d7008cc0f5402330613008cc18440233060f008cc18640233061b008cc0464025b02490096c10ac025b00d30096c035c025b041b0096c105c025b02c50096c0a2c025b06690096c0b340551) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8250067c0894019f02190067c089c019f00fd0067c007c019f0031034c402de072e00b78308802de0c1e00b783fc802de0f1e02568059c1f14016703d70059c00dc0167025f0059c098c016707110059c2084016703d30059c09940167008d0059c0984016703d50059c0bbc016700330059c0e5c016707c30059c18440167060f0059c1894016700cf0059c0eec016702570059c0e54016707230059c1a3c016700470059c05b40167021b0059c040c016704010059c059c016700b3005bc02dc0223004b0088c1eb40959010383888040e1042010383e28040e07ae010381ea8040e0f86010380938040e0d320103800f8040e0062010384238040e02a6010382f2821aa01f30499007cc059c0175) (ReplayFast.packedGroup 2 0x33e0f8a00cf81ea8033e095e00cf806681262016700330059c1f14016703d70059c00dc0167025f0059c0994016700b70059c1894016702630059c1c44016708210059c0f4c0167008d0059c0984016703d50059c1f0c016700b30067c0fc4019f04210067c049c019f))))
def a13 : List (Nat × Nat) := [(27,0x28013a08503f813c060020), (40,0x141070027813008502f01700b404f01f008003e011), (89,0x1f80ba04e82140fe04f01f00f0060020), (91,0x7e03801b40bc05d027813a085), (103,0x1f80e005d02140c003d), (124,0x4e81f80e005d02140fe06001f00f006401a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f001fc17740299002d83e2800b607ae002d801b800b604c6002d8388800b604be002d8130800b604ca002d801e800b6024e002d8013800b61042002d81e9800b6011a002d81ea800b60f86002d8304800b60c32002d81dd800b60642002d8083800b602da002d80b9800b602d2002d8020800b601fa002d800f800b6005a003f8202800fe108e003f81da8189a007b0711001ec2084007b03d3001ec0234007b061b001ec21dc007b0583001ec1f14007b03d7001ec0f54007b07c3001ec1cd4007b0565001ec1d4c007b0619001ec1e14007b0569001ec1d24007b056f001ec12ac007b04a9001ec15ec007b0401001ec16a4007b076f001ec1604007b0673001ec15dc007b0579001ec161c007b05a5001ec15c4007b0573001ec1634007b059b001ec15ac007b059d001ec1644007b0567001ec20b4007b082f001ec2254007b021b001ec0894007b001f001ec0104007b002d007e4009e0f8a002781eb8009e006e0027812f8009e04c6002783888009e1042002781e98009e04ca002780468009e04c2002781ea8009e05de002780198009e0022002783818009e0cc2002782ad8009e0aaa002782a78009e0a8e0027829f8009e0a6e002783098009e0c1e0027830c8009e0c36002780288009e004e003d8213800f60e86003d81f8800f60842003d8215800f60a5a003d8298800f6024e003d8412800f601a6003d806b800f60a72003d810c800f60836003d820b800f60d26003d8424800f60e82003d8144800f60e32003d83dc819a2004f00510013c02cc004f07c50013c0f5c004f00370013c097c004f02630013c1c44004f08210013c0f4c004f02650013c0234004f03d50013c0bbc004f00330013c0e5c004f08770013c1f0c004f06190013c1e14004f05690013c0e2c004f06150013c1844004f060f0013c185c004f0027001ec095c007b0395001ec0934007b0723001ec011c007b016d001ec00f4007f0127001fc041c007f001f001fc1a44007f0699001fc176c007f05d9001fc1584007f055d001fc1d64007f0563001fc159c007f056b001fc15c4007f076d001fc15d4007f0145001fc2114007f043d001fc06a4007f01a703b9400f60022003d83e2800f607aa003d8309800f60c1e003d8257800f601a6003d806b800f60906003d8230800f60f26003d816680a2a004f00510013c02cc004f03af0013c1f14004f03d70013c00dc004f025f0013c098c004f07110013c2084004f03d30013c0994004f008d0013c0984004f00330013c0e5c004f03d50013c1f0c004f07f70013c1e14004f038b0013c0eec004f02510013c1fe4004f08330013c0ee4004f00cf0013c049c004f01070013c05b4004f01690013c089c004f00410013c010c004f001f0013c1a44004f08530013c1724004f05bf0013c170c004f003d0013c00fc004f01310013c19b4004f05e30013c009c07e500cf81e98033e011a00cf830d8033e10ee00cf82c18033e0f8a00cf81eb8033e07aa00cf83e18033e0e6a00cf82b28033e0ea600cf83a48033e0ade00cf82548033e0af600cf82578033e080200cf82d48033e0ede00cf82c08033e01a600cf83398033e0aee00cf82bc8033e0e6e00cf82c38033e090600cf82d28033e0ae600cf80138033e0b1a00cf84338033e0b3600cf80208033e0b3a00cf82478033e0b2200cf810d81bd200a307c50028c0f5c00a300370028c097c00a302630028c1c4400a308210028c0f4c00a302650028c023400a302610028c0f5400a307c30028c0144019f04270067c0fc4019f04210067c049c019f08250067c0894019f02190067c089c019f00fd0067c007c019f0031034c401460166005183e28014607ae0051801b8014604be00518131801460e22005184108014607a60051813280146011a00518130801460066005181cb8014607aa005183e1801460c2200518307801460c120051830c8014600a200cf812b8033e072a00cf81268033e0e4600cf83478033e008e00cf80b68033e015200cf80938033e003e00cf834c8033e006200cf82028033e0c4e00cf81da8211a00a303af0028c1f1400a303d70028c097c00a302630028c1c4400a308210028c099400a302610028c0e5c00a303d50028c1f0c00a3038b0028c0eec00a302510028c1fe400a303b90028c0144019f00fd0067c02a4019f01270067c041c019f016d0067c05a4019f00410067c010c019f001f0067c1a44019f05c90067c16fc019f002d0067c170c019f03f30067c00f4019f003f0336402a60f8a00a981ea802a6080200a98057802a6015200cf82418033e10ce048e8059c1f14016703d70059c00dc0167025f0059c0f54016700b30067c033c0207042b0081c0334083d00cf83e28033e07ae00cf801b8033e04c600cf83888033e04ca00cf80598033e019e010380938040e00660103812f8040e016e010383128040e0772010384108040e07a6010380468040e04c2010381ea8040e05de010381cb8040e10ee010383e18040e0f0a010381c58040e0c2a010383088040e0c1e0103830b8040e005e010381dd8040e04ae010381ca8040e0e46010380238040e02da0103800f8040e0d220103834c8040e0bb6010382ec8040e0ac2010382ea8040e0aba010383b58040e029e010382af8040e029a0103832f8040e019a010382ac8040e0ec605508017c1c44005f01270017c2084005f03d30017c0234005f07c50017c0f5c005f03d50017c1f0c005f01070017c05b4005f01690017c089c005f00410017c010c005f001f0017c1a44005f08530017c170c005f05a90017c040c005f002500174040e024e010383e28040e07ae010381ea8040e0f86010384238040e02a6010382f5821aa005f08210017c0f4c005f008d0017c1f14005f03d70017c0f54005f07c30017c041c005f016d0017c0104005f05bf0017c1724005f02270017c214c005f01690017c049c005f00110017c1e14005f038b0017c222c005f08490017c00bc020705e30081c047c020707830081c04bc020701ab0081c20f40cd9) (ReplayFast.packedGroup 4 0x18c2084006303d30018c0234006300110018c186c006308770018c160c006307c50018c0f5c006303d50018c1f0c006307350018c1594006307530018c1864006307850018c15a4006307490018c15bc006306130018c1834006304ab0018c12a40063057b0018c1004006305a90018c1dbc006305810018c19cc006305770018c15e4006305870018c1694006305710018c15cc0063058d0018c166c0063056b0018c1674006305910018c159c006306c10018c20b40063082f0018c22540063087f0018c086c006308490018c01040063044b0018c0094006302790018c123c0063039b0018c099c006300770239400b60f8a002d81eb800b6006e002d812f800b604c6002d8388800b61042002d81e9800b604ca002d8046800b604c2002d81ea800b60f86002d8016800c6084e003181f8800c6084200318093800c6104a00318112800c6043200318113800c601fa0031800f800c6006206988016c009c005b03d10016c1f14005b03d70016c00dc005b025f0016c098c005b07110016c2084005b03d30016c0994005b008d0016c0984005b00330016c0e5c005b08770016c0f54005b07c30016c1e14005b038b0016c1844005b060f0016c00f4005b01270016c00b4007f0257001fc1f34007f0395001fc1c8c007f068f001fc011c007f016d001fc007c007f0691001fc041c007f0699001fc176c007f05d9001fc00c4007f05d5001fc211c007f))
def a14 : List (Nat × Nat) := [(19,0x7e027410a07f02780f8060020), (22,0x4e82140fe04f01f00f0060020), (23,0x1f80f207002e817009e04c024010a07f03081700b404f01f00c004001f), (24,0xe005c027813008503f818009e03e018008003e011), (84,0x3801760a104c02140c0039)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c50023c0f5c008f03d50023c1f0c008f02d50023c1e34008f03950023c1c8c008f01210023c086c008f08530023c16a4008f06730023c1694008f059b0023c00fc008f05450023c1534008f05530023c1564008f065f0023c1d14008f05710023c1da4008f05770023c1db4008f057f0023c161c008f058d0023c1644008f059d0023c215c008f06c10023c1be40425003f83e2800fe07ae003f829e800fe0eba003f83ab800fe0a76003f8367814ca006f07c5001bc0f5c006f0389001bc027c08990033830c800ce0c120033818f800ce0c4e003381dd800ce0f8a003381eb800ce04ca00338403800ce07aa00338041800ce010200338042800ce01f600338008800ce0f8600338309800ce0c1a00338305800ce0c36003383ce800ce05ca00338175800ce05ba0033816d800ce08d200338396800ce08820033822c800ce061600338379800ce0d62003383d9800ce04f20033819a800ce07820033808e800ce076e00338133800ce08ce00338107800ce10f6045c8016c0044005b061b0016c21dc005b05830016c1f14005b03d70016c1864005b07850016c15a4005b06150016c182c005b06170016c0ecc005b082d0016c048c005b01250016c159c005b05610016c1574005b056b0016c1dac005b05710016c1d3c005b07510016c157c005b05770016c19cc005b065f0016c15fc005b05590016c161c005b05530016c1634005b054d0016c165c005b05450016c169c005b07d70016c14f4005b03890016c14d4005b07570016c1d84005b05330016c1bc40a55002781e98009e0e06002783308009e0ab6002782aa8009e0a9e002782a38009e0a7e0027829b8009e0a5e002783e28009e07ae002781ea8009e0f860027830a8009e0c16002783048009e006e002781778009e04be002781318009e04c2002781328009e0e22002780468009e104200278013800b601d6002d8076800b6084e002d83a1800b60a3e002d8209800b607c6002d81f8800b60842002d8296800b60a4a002d828b800b6024e002d829a800b60a52002d829e800b60a46002d82a2800b60a3a002d82a6800b60a36002d82a9800b60a32002d82ac800b60a2a002d832f800b6005a003380b4800ce020a0033834c800ce02760033809b800ce106e055c8016c1c44005b00110016c1f14005b03d50016c0e2c005b08490016c221c107d002783e28009e07ae0027801b8009e04be002781318009e0e22002784108009e07a6002781328009e011a002781308009e07aa002783e18009e0c2a00278013800b6084e002d83a1800b607e2002d8210800b60a5a002d8093800b6104a002d829a800b60432002d8113800b60a7a002d800f800b6020a002d834c800b60a8a002d8002800b6026e002d82a6800b60aba002d82a9800b6106e002d832f81562004f07c50013c0f5c004f00370013c0984004f003f0013c1014004f003f0013c1f14004f03d70013c00dc004f02630013c1c44004f03d50013c0bbc004f025f0013c0984004f02650013c00c4004f01270013c009c005b03d30016c0234005b00330016c0e5c005b06110016c183c005b06090016c1864005b002d0023c211c008f03b50023c189c008f024d0023c0c8404ad003f83e2800fe07ae003f801b800fe04c6003f8388800fe07aa003f8177800fe04be003f8130800fe04ca003f8018800fe024e003f8013800fe07a2003f8410800fe07a6003f8046800fe0066003f81cb800fe0c36003f843b800fe0b06003f83e1800fe0c32003f83c2800fe0ad2003f81c5800fe0c2a003f8308800fe0c1e003f830b800fe007e0047812b8011e072a004783918011e008e005180b680146003e0051834880146020e00518002801460bb6005182ae801460ac2005182ea801460eb2005182b180146029e005182b380146029a005182b580146108a005180d480146034e004e801fc1f14007f03d7001fc0f54007f07c3001fc00dc007f025f001fc098c007f0711001fc2084007f03d3001fc0994007f008d001fc0bbc007f0261001fc00c4007f0127001fc222c007f0027001fc0044007f0877001fc0e2c007f03bb001fc0c84007f0107001fc05b4007f0169001fc089c007f0041001fc010c007f001f001fc1a44007f0849001fc214c007f05c9001fc16fc007f0025001fc170c007f003d001fc17bc007f0213001fc06ac007f01a9001fc069c007f083d001fc17dc007f01770336400b60f8a002d81eb800b6006e002d8131800b60e22002d81ea800b605de002d812f800b604c2002d8132800b60062002d8093800b6005a003f807a800fe004e003f81e9800fe011a003f8019800fe0022003f8381800fe0cc2003f82ad800fe0aaa003f82a7800fe0a8e003f829f800fe0f86003f801f801461076005184238014607fe0051829680146019200518065801460a72005181fd801460a66005183f6801460e82005183d2801460faa005181d1801460796005182038014608060051841f80146026a005180c38042a007f07c5001fc0f5c007f0037001fc098c007f0711001fc0f54007f02ef001fc097c007f0261001fc0994007f0031001fc049c007f0027001fc0f44007f0821001fc0f4c007f008d001fc00cc007f0397001fc21dc007f07c3001fc1e14007f038b001fc1844007f060f001fc222c007f003f0028c095c00a303950028c1e3c00a307230028c0ee400a300470028c05b400a3001f0028c1a4400a301070028c001400a305db0028c053400a3014f02ea400fe0f8a003f81eb800fe006e003f8131800fe0e22003f81ea800fe05de003f812f800fe04c2003f8132800fe0062003f8093800fe004e003f8410800fe07a6003f8046800fe10ee003f83e1800fe0716003f81dd800fe0642003f8083800fe02da003f80b4800fe044e003f8020800fe0086003f800f800fe0d22003f8429800fe0b92003f82df800fe0b86003f801e800fe0bde003f801d800fe0426003f8219800fe0352003f80d3800fe0cda003f80bb817da007b0749001ec15d4007b088f001ec1db40ae5) (ReplayFast.packedGroup 3 0x44b003bc11cc00ef0461003bc0b7400ef0289003bc0cec00ef06cf003bc190400ef079d003bc0cc400ef02ef0139401460c32005183c2801460ad20051841680146024e005182b3801460af6005182b5801460ede005182bb815c2006707c50019c0f54006700830019c0204006703990019c0f5c006702650019c00cc00a304770028c119400a302dd0028c1b3c0f39003383e2800ce07aa00338043800ce010a0033801b800ce0106003381eb800ce04ca00338403800ce005a003381de800ce0102003381cc800ce01e600338428800ce008e003383ce800ce05ba00338396800ce061600338170800ce006603288023c0e64008f08210023c057c008f03d30023c186c008f08770023c160c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb383a2802ce0b0e00b3832f802ce0b1a00b382ac802ce0b2e00b382a9802ce0fae00b382a6802ce0de600b382a2802ce0a7a00b38420802ce0a6a00b383ab802ce10ea00b383b0802ce0d2600b38358802ce0a5600b381988190200ef0011003bc1f1400ef03d7003bc0f5400ef0613003bc183c00ef060d003bc182c00ef061b003bc129c00ef) (ReplayFast.packedGroup 1 0xb38008802ce0c3600b3843b802ce0b0600b383a4802ce071600b38309802ce0c1e00b38305802ce077200b38368802ce0e6e00b383bc802ce0afe))))
def a15 : List (Nat × Nat) := [(19,0x13a08503f813c060020), (22,0xe106782140e005102780b0050011), (25,0x70827410a07f02780c403e011), (27,0x10107082140e0028), (30,0x6d02140e405a02b0048014006), (31,0xc180bc05d821405c02c), (35,0xf205d828013a08503f814009e03e01700b003e011), (40,0xe0042814409e011), (59,0x1e40e004f027410a07003000b8058028), (89,0x4001e40db05e02e010a07002b00b8058028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60f002bc0df400af0389002bc11ac00af005301444009e0f8a002781eb8009e106a002781be81312000708070001c005c000703990001c0044000708510001c1f14000703d70001c0f54000706190001c1e14000705690001c1fdc0007060b0001c18240007061b0001c189c000700270001c03bc000700f10001c03a4000700e50001c0274000702f10001c026c000704c30001c1ce4000704cb0001c11f4000704970001c15fc000706a70001c0afc000702bb0001c0af4000702b90001c15dc000708230001c1324000704570001c102c0007048b0001c15c4000708750001c000c00af00570032c071c00cb056b0032c1a7c00cb05670032c18b400cb062b0032c20b400cb08490032c019c00cb00970032c0194012b00950056c0e6c015b03a70159402760776009d8008802760f8a009d81eb8027607aa009d83e1802760fee009d817c8027606fa009d819380276070e009d81c4802760996009d824b802760142009d8264802760972009d80cb8027610de009d8205802760252009d824580276038e009d80fa8027603fa009d8106802761092007a8013c1864004f06090013c189c004f08070013c0044004f07c50013c0f5c004f03d50013c1f0c004f07f70013c009c013b02f9004ec0eb4013b009b004ec1fcc013b04cb004ec035c0d1d009b84288026e0fee009b83058026e0c36009b836281b0a004f07c50013c0f5c004f03d50013c1f0c004f037d0013c02b4004f07f30013c132c004f00d70347400960066002581cb800960f8a002581eb8009607aa00258308800960c1e002580138009601e60025807b8009601f60025804380096010a00258040800960106002580128026e0166009b801c8026e04be009b804e8026e04aa009b83648026e013600c783fc8031e096600c783ea81192013b07c5004ec0f5c013b0039004ec097c013b0807004ec0044013b0851004ec0f54013b07f7004ec184c013b060d004ec0b94013b02dd004ec0b54013b02db004ec0b84013b045f004ec11a4013b0441004ec1164013b045b004ec07ac013b0279004ec21f4013b0231004ec0e6c013b0267004ec0e44013b025d004ec1174013b0395004ec0224013b009d0063c031c0f2d009b83e28026e07ae009b80138026e07aa009b80198026e010a009b80408026e0106009b80128026e0072009b812f8026e07a6009b80598026e011a009b80438026e072e009b80088026e0f86009b83fb8026e0c26009b83088026e0c1e009b812a8026e0f1a009b83648026e0776009b83fc8026e0492009b80648026e020e009b80b88026e0196009b817c8026e013600cf81448033e0faa00cf819e8033e08ea00cf8006821f2013707c5004dc0f5401370083004dc020401370085004dc0f5c013700fb004dc03cc0137045f004dc1cb401370441004dc1164013702c1004dc0b24013702bb004dc21f40137045b004dc1ed40137045d004dc0e4401370089004dc0734013500cb83e28032e07aa00cb80418032e002200cb81eb8032e0c2600cb83078032e070200cb81b68032e0512072c8064c1f14019303d70064c1e9c094d00398019800e6071e00398008800e60f8a003981eb800e607aa00398213800e60e860039801c8032605de083e8059c1f14016703d50059c00cc016700830059c0204016700850059c021c016700110059c0f5c016707f70059c0994016700370059c00e4016700470059c188c016704770059c1144016704650059c21f4016702dd0059c028c05f1004783e28011e07ae004781328011e0092004784038011e07aa004780198011e0106004780428011e010e004780088011e0c26004783078011e0c16004783048011e0c32004783038011e0c4e00478023802ce05ba00b38144802ce051600b383c6802ce073e00b38328802ce001a00b3843e802ce049202808023c1f14008f03d50023c020c008f00810023c1cb4008f04590023c0c2c008f02310438400e60f8a003981eb800e608320039820b800e605ba0039836781e72006700110019c1f14006703d70019c1c44006702630019c1cfc100d002581cc80096004e002583e28009607ae002581ea80096010e002580408009601060025801980096004a00398312800e608ee00398259800e608ca0039816e800e60faa00398367802da004b00270012c00cc004b00510012c1f14004b03d50012c020c004b00810012c0214004b00870012c0e64004b08210012c0e3c004b015f0012c0f5c004b00f30012c0044004b061b0012c21dc004b05830012c1f0c004b00770012c0094007302d5001cc011c0073003f001cc0bbc00730261001cc15140073083f001cc20ec0073054d001cc222c00730553001cc15640073065f001cc1d1400730571001cc1d4400730769001cc1de400730577001cc1db400730673001cc15fc007305a5001cc161c0073059b001cc163400730591001cc1674007306c1001cc211400730107001cc089c0073017503844009607a6002580af80096073200258013800960066002583e28009607aa002581eb8009601e60025804380096010a002580408009601060025803b80096022e0025807d800960022002583e1800960c2600258306800960046002581728009605ba0025816d8009605c20025822f8009608d2002583968009608820025822c8009608b6002580f58009604f2002581398009604ce002581e080096066a0025822e8009608ce002580e680096038e0025834580096045601d88011c0e64004700770011c0144004708210011c0e3c004703970011c0044004707c50011c0f5c004703d50011c1f0c0047038b0011c18440047060f0011c182c004706090011c1e74004702ef0011c09840047083f0011c20ec0047088b0011c02cc004700b70011c1e3c004702570011c0eec004701070011c05b4004700410011c010c004705c90011c008c004b0025001cc145c0073083d001cc149400730527001cc14840073051d001cc146c00730519001cc145400730697001cc00e40193049b0064c1f5408bd) (ReplayFast.packedGroup 3 0x3970032c214400cb03d50032c1f0c00cb07f70032c184400cb060f0032c0c7c00cb02590032c0ca400cb03950032c18e400cb030b0032c1cec00cb04b90032c1c9400cb019702654000e004a000383e28000e07ae000381328000e100e000380138000e00660003800b8000e0732000381c78000e072e000380088000e0c26000383088000e0c1e000383058000e0c120003830c8000e0c0e000383028000e0c360003812a8000e0f1a000383648000e0f3a000381918000e072a000383138000e00060065802b80196013600658235801960512006581458019604fa00658029801960c82006580478019606160065837980196012600658367808ca00af0011002bc1f1400af03d7002bc184c00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6782bf8019e00d20067839b8019e0076006780f68019e008600678060802e200cb07c50032c0f5c00cb02650032c201c00cb03bd0032c0e6400cb00330032c0e3c00cb) (ReplayFast.packedGroup 0 0x6781cc8019e1112006783a48019e09860067839c8019e0fe6006782658019e094a))))
def a16 : List (Nat × Nat) := [(1,0x7082f013a08502780c004001f), (17,0x10007903801780ba04e82140e005e02780f805c02c014008003e011), (18,0x9d04281fc09e020), (19,0x1e60e106782140fc04f), (25,0x27410a010), (28,0x27813a08501700b005001e), (35,0x1e40e104f827410a031), (43,0x4041f80e105e02140fc02c), (50,0x2000fc070836c1740b8056027410a07e02780f005a01f), (51,0xfe07e02e810a07e02b013c07802f016808003e00e), (77,0x4001fe0f206b833c176085), (100,0x1fa0e004281c00c002c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2610005c0f54001702f70005c0bbc001700030005c0094001700330005c2144001707f70005c182c001706090005c18640017061b0005c024c001706270005c0ed40017000b004ac0254012f06c3004bc026c012f073b004bc194c012f073303204025600a20095800b802560f8a009581eb8025607aa009583e1802560e6a009582b2802560ea60095830c802560f0a009582b4802560e92009581c5802560c2a00958305802560c120095830b80256087e009582618025607de0095839c802560fe60095825880256081600958292802560a2e009582bf802560b02009582bb802560e6e009582b8802560e8a009582b5802560cbe009582b3802560ab2009582a9802560a9a009582a2802560a7a0095829a802560a5a00958293802560a420095828e802560a360095828c802560a2a009584438025602d200958083802560d3200958369802560276009582b0802560aba009582b181d62001706190005c1824001700030005c1f14001703d50005c0f5c001700290005c0bbc001702f70005c0984001700930005c189c001703b50005c0e64001700250005c00cc001703970005c2144001707f70005c18440017060f0005c182c0017061b0005c02dc0017078f0005c095c001703bb0005c002c012b073b004ac1e7c012b0361004ac1ccc0c81000b80288002e002e000b80228002e00160095801d81292012700330049c0144012700170049c0e64012700250049c0044012708510049c1f14012703d70049c0f54012707c30049c1cd4012705650049c1d4c012707f70049c1d240127038b0049c184c0127060d0049c182c0127061b0049c0ee4012706d10049c01940127073b0049c130c012707390049c1fcc012704b10049c102c012700450049c15fc012705810049c0ebc0127024d0049c1cdc012702cf0049c222c012701370049c03a4012708730049c11f4012701690049c1a9c012708490049c208c012704570049c0a3c04f1006581cb801960c2200658307801960c72006583198095a008b03990022c1f14008b03d70022c0f54008b07c30022c1d24008b04c30022c1ce4008b07f30022c2284008b04b10022c102c008b057f0022c222c0e6d00298001800a6073200298012800a60066002981cb800a610a2002983e2800a607ae002983fb800a60c2200298307800a60c1600298304800a60c320029830b800a60c3600298403800a604aa002983c6800a60d92002983ce800a60776002981ca800a60ff200298015800a60c4e0029801480116008a00658362801960d7a06c28022c0144008b00110022c1f14008b03d70022c0f54008b07c30022c184c008b060f0022c1fcc008b046b0022c12c4008b07af0022c0a24008b06cf0022c041c008b04b90022c0f14008b047d0022c0714008b01a500d8400ae0f8a002b81eb800ae106a002b81bb81312005303bb0014c2144005307c50014c0f5c005307f70014c182c005306090014c1864005306170014c186c005306270014c0ed40053000b0014c1b14005306bd03614002e00a2000b800b8002e0732000b81c78002e0f8a000b81eb8002e07aa000b83e18002e0c32000b83c28002e0ad2000b81c58002e0c2a000b830b8002e087e000b82618002e07de000b839c8002e0fe6000b82588002e0afe000b80838002e0aee000b80b68002e02d2000b82b88002e0086000b80228002e003e000b83768002e0d22000b82b58002e01ca000b81c88002e0b7e000b82b08002e0016002982b3800a60ac600298336800a60eb200298015800a60aba00298002800a2000700330001c005c000700250001c2144000707c50001c0f5c000703d50001c1f0c000707f70001c182c000706090001c18640007061b0001c0994000708070001c009c000700030032c0ec400cb02eb0032c0b7400cb02d50032c0b6c00cb00650049c117c012705330049c11ac012700df0049c1d5c0127073b0049c1b140127053d0049c0dcc012705450049c1534012705530049c15640127065f0049c1d14012705710049c1fbc0127076d0049c019c012706270049c15d4012703530049c00ec012707df03474019e0f8a006781eb8019e04ca006781cb8019e0c22006783078019e063e0067831c8096200cb07c50032c0f5c00cb00030032c0b8400cb02db0032c0b5400cb02dd0032c0f5400cb02eb0032c0b9400cb03b10032c009400cb02650032c201c00cb00270032c00cc00cb00170032c0e6400cb03970032c214400cb07f70032c184400cb060f0032c182c00cb06090032c186400cb061b0032c019400cf06270033c1e3c00cf02590033c019c01270093004ac1cac012b08a1004ac0d4c012b06c501b94024e0776009384038024e004e0093830c8024e0c12009383138024e076a009383e28024e07ae009381ea8024e05d6009381728024e0762009380088024e10a2009383e18024e0fee009383058024e0c3600938049802560e760095836280256079e009581b38025606e600958038802560caa0095831580256069e009583938025610860095843a80256052a009582368025608f6009581fc8025608f20095805780256038e0095807e80256040e01f88049c0ec4012707c50049c0f5c012703d50049c1f0c012707490049c130c012707390049c1fcc012704a50049c122c0127057f0049c1cdc0127003b0049c1a3c012700af0049c02c40127040b0049c13240127031500684019e0776006784038019e004e0067830c8019e0c12006783138019e076a0067800b8019e0732006784288019e0f8a006781eb8019e07aa006783e18019e0fee006783058019e0c36006784448019e00ce0093839d8024e0d8a009381e78024e06ce009381b98024e00e2009383158024e069e0093837f8024e0e4e009384218024e07660093804980256014a0095807e8025601fe0095810380256109200958204802560806009580cb807da012703a30049c1f14012703d70049c0f54012707c30049c018c012704550049c11240127044d0049c01a4012701970049c06941009) (ReplayFast.packedGroup 3 0x3b82bf800ee0512003b8145800ee0b72003b82bb800ee0e6e003b81e2800ee0ca2003b81cf800ee0b66003b82b8800ee0b5a003b83a2800ee0b46003b832f800ee0b2e003b82cc800ee0ab2003b82c7800ee0b26003b82a9800ee021a003b82a6800ee0a8a003b829e800ee0a6a003b8296800ee0076004383678010e007e004380748010e0daa0043803c8010e00fe004380c68010e1026004382f78062a00770025001dc12c4007707f3001dc00cc00770017001dc0e6400770397001dc1f14007703d7001dc0f54007707c3001dc18440077060f001dc1e3c007704a5001dc228400770257001dc00ec008703bb0021c010c012f016d008340256106a07148005c1f14001703d70005c00a40017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb830c8002e0c12000b80018002e05de000b81308002e0126000b83138002e076a000b8005800ee0066003b800b800ee0732003b8008800ee0e6a003b82b2800ee0ea6003b82be800ee0c36003b843b800ee0b06003b82c2800ee0b16003b83a4800ee0c26003b8307800ee0b7a003b8261800ee0e72003b83f9800ee08d6003b833c800ee0b52) (ReplayFast.packedGroup 0 0x2e004a000b83e28002e07aa000b81eb8002e0052000b817b8002e012a))))
def a17 : List (Nat × Nat) := [(1,0x38413a08502780c004001f), (5,0x7f02f013a08502780c004001f), (20,0x5e028013a08502780c004001f), (21,0x1fa0f306782140fc04f), (34,0x7f038017409804281f80b4050027808003e00e), (50,0xfb06d82f013a085), (51,0xfb070836c13a085), (73,0x8003c81c00db05e02e013a098042813c04001f), (74,0x10007982140fc04f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69e8005c000c001700250005c2144001707c50005c0f5c001703d50005c1fdc0017060b0005c1824001706190005c186c0017000b000bc005c005302f70014c097c005300950014c10b40053073b0014c01940053003b0014c189c005300b70014c026c005303630014c1ccc0c81001780058005e004a001781cb8005e10a2001783e28005e07ae001783fb8005e0c22001783078005e0c320017830b8005e100e0017812a8005e0d92001783fc8005e00560017800b800a60d7a0029801d81cea002f0025000bc201c002f060f000bc0e5c002f0611000bc0954002f000b000bc1b24002f07f9000bc00ac002f03bb000bc00cc002f0051000bc000c002f0011000bc1cd4002f0565000bc1d4c002f057d000bc186c002f0877000bc160c002f0585000bc162c002f07c5000bc0f5c002f03d5000bc1f0c002f038b000bc182c002f0609000bc10fc002f05bd000bc130c002f03ef000bc1ce4002f008d000bc12c4002f042d000bc1494002f0679000bc16a4002f0517000bc15fc002f0107000bc16e4002f0577000bc05a4002f01c5000bc16cc002f0571000bc16b4002f0745000bc168c002f065f000bc165c002f0599000bc1564002f058f000bc154c002f054d000bc1514002f053d000bc14d4002f052d000bc1d84002f0527000bc1484002f051d000bc146c002f0519000bc1454002f07ab000bc005c005302f10014c0e040053037f0014c12e4005304c90014c1b5c005301af0014c0f040053018703fe4005e09860017839c8005e0afe001782bb8005e0ae2001783a28005e0cbe001782ac8005e0aa6001782a68005e0a8a0017829e8005e0a6a001782968005e0eae001783c68005e0492001783078005e072e001783088005e04aa001783648005e0ff2001784038005e0066001781c78005e0022001784288005e0f8a001781eb8005e0fee0017830a8005e0c26001783058005e0c2e0017830d8005e05f20017800b800a60a6600298349800a60fda002983d7800a6101200298047800a6046200298353800a6061e03088005c000c001700250005c0e5c001707c50005c0f5c001706090005c1864001702650005c201c0017078d0005c1b24001700270005c189c0017000b0014c09240053042d0014c0df40135000b83078002e072e000b83088002e0f8a000b81eb8002e04ca000b812a8002e0646000b81dd8002e004a000b84038002e004e000b83648002e10a2000b83fb8002e0c16000b830d8002e0f3a000b8005800a606fa0029839d800a60d8a002981e7800a606ce002981b9800a600e200298393800a610ea07fe8005c0094001707c50005c0f5c001702650005c201c001700270005c1864001706090005c0e5c001706c90005c189c001703b50005c183c001706110005c0954001703230005c0eec001700330005c1cd4001705650005c1d4c0017057d0005c186c001708770005c160c001705850005c162c001703d50005c1f0c001707850005c15a4001707490005c0e2c0017060b0005c10fc001705bd0005c130c001703ef0005c1ce4001704a50005c132c001705250005c19e4001705a90005c145c0017057f0005c0334001705b90005c15dc001707370005c16cc001705710005c07b4001705ad0005c1d140017056b0005c168c0017065f0005c159c001705970005c1664001705590005c20b40017058f0005c154c0017054d0005c15140017053d0005c14d40017052d0005c149c001705210005c14740017051b0005c1464001705150005c1eac0017000b0014c0e24005300570014c12e4005301970014c1b5c005301b10014c083403ed000b82618002e0e72000b82bf8002e0aee000b82b88002e0e8a000b832f8002e0ab2000b82a98002e0a9a000b82a28002e0a7a000b829a8002e0a5a000b83ab8002e094a000b83078002e072e000b83088002e0f8a000b81eb8002e04ca000b812a8002e0646000b82658002e0c32000b83048002e0d92000b83138002e076a000b83a48002e0e6e000b80f68002e0f3a000b81dd8002e0f1a000b84038002e0066000b80088002e10a2000b83fb8002e0c26000b83058002e0c36000b817c8002e016a000b82458002e00160029800b800a60a6600298349800a60fda00298144800a6101200298047800a6046200298353800a600a60029818580c22002f0609000bc0fbc002f0517000bc182c002f043f000bc1494002f04c3000bc1ce4002f057f000bc15dc002f0571000bc1d14002f065f000bc1564002f0553000bc1534002f0545000bc14f4002f0535000bc14b4002f0527000bc1484002f051d000bc146c002f0519000bc1454002f038f000bc1f14002f03d7000bc0e2c002f0887000bc1eec002f040b000bc0b1c08ad000b81d68002e0f8a000b81ea8002e0996000b80668002e07ae000b83e18002e01fe000b80fe8002e01fa000b80fc8002e01b6000b80e38002e092e000b815f81322000703970001c1f14000703d70001c0f54000706110001c183c000703990001c000c0017000b000bc0ba4002f02d5000bc0b84002f00170014c1e3c005307f9012c4005e0f8a001781eb8005e05aa001781ea8005e05d6001781748005e004a001780198005e072e001784288005e0fee001783088005e0c1e001781dc8005e002e0029839d800a60c720029831980962002f07c5000bc0f54002f03d7000bc0ba4002f02e5000bc0144002f00170014c0e64005307c30014c1cd4005305650014c1d4c005306110014c1834005304c30014c1ce4005307f30014c0114005308a10014c1604005303930014c0344005302470014c0edc005303910014c21cc0053016d00204002e0006000b81cc8002e004a000b84288002e0f8a000b81eb8002e07aa000b83fb8002e0c16000b83048002e0c32000b830d8002e0052000b81778002e05ee000b81308002e012a000b80498002e0c4e000b80058010e0e760043801d8010e016e0043804d8010e06c60043839981902007707f7001dc182c0077061b001dc1e7c00770361001dc1ccc0c81) (ReplayFast.packedGroup 4 0x51d0021c146c008705190021c1454008707350021c1594008707530021c15f40087061b0021c21dc008705830021c1614008707c50021c0f5c008703d50021c002c008702eb0021c0254008705a90021c16f4008706790021c16e4008705b30021c16b4008705a30021c165c0087058f0021c162c008705990021c0b54008704a50021c0b740087046b0021c000c0087042d0021c0104008704b10021c0234008702e90021c201c008700330021c0e5c008708510021c1f0c008707f70021c0e2c008706110021c183c008702590021c0974008703bb0021c08c4008701070021c11f40087016f0021c0374008706d50386401060f8a004181ea8010607ae0041817480106100e004181708010605b60041816a8010605ba00418175801060762004181cb8010610a2004183e1801060fee00418308801060c1e00418305801060c120041830c801060c360041801480106085a0041820b80106083e00418215801060e760041836280106079e004180338010606e600418313801060f1e0041837f8010606a60041812c801060846004183ed80106083a004181dd80106032e0041806d8010603ee00418103803f2005303bd0014c1f14005303d50014c0f5c005302e90014c201c005302eb0014c2144005307f70014c1824005306190014c0124005306270014c005c005302530014c0cac005303290014c18b40053087503ff4005e100e001784288005e0fee0017812e8005e10060017843a8005e0c5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c30021c1ce40087057f0021c15dc008705710021c1d140087065f0021c1564008705530021c1534008705450021c14f4008705350021c14b4008705270021c14840087) (ReplayFast.packedGroup 0 0x21c1824008700250021c0fbc008705170021c182c0087043f0021c14940087))))
def a18 : List (Nat × Nat) := [(1,0x13a08502780c004001f), (5,0x17809d042813c060020), (11,0x8003841ae0a004f826810a01e), (20,0x3c81c20bd04f827410a01e), (29,0x2000ff07e83ec1e4085), (32,0xf207082f413a08503f00c004001e), (33,0x3f813a09a042813c060020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6630003c1f74000f06190003c1824000f08070003c1afc000f06270003c1b24000f02d50003c1544000f07f70003c1fc4000f08510003c0f54000f02eb0003c1ad4000f07bf0003c0b84000f07a10003c07ac000f05530003c1534000f05450003c14f4000f07570003c0b74000f05330003c0ec4000f07850003c15a4000f061b0003c21dc000f05830003c1dc4000f056b0003c159c000f07c30003c185c000f03bb0003c043c000f020b0003c2154000f01f70003c1d64000f019b0003c158c0ac100058001800160fd20005832f800160ab2000583b1800160f8a000581eb80016072e000581ee800160cc6000583ee800160c320005830480016100e0005835f800160c4e000583648001605aa000582a8800160fee000583f88001610a2000581ea8001605d60005835a800160f7e00058170800160f42000580f58001601c2000582a9800160a9a000583ad8001605b6000582a1800160a8a0005829e800160eae0005816e800160a66000581ec800160fca000581dc800161136000582cb8001607620005817d80016008a000581e18001607b6000583e1800160c2200058307800160c2e0005830d80016077a0005818f8001604b20005819480016072a000581858001605fa000583eb80016032e000581a0800160672000581cf80016017200058084800160186000581028001601fa0005803a80016012201fa8001c00cc000707c50001c0f5c000703d50001c1824000706190001c0094000700030002c03cc000b00870002c0214000b00810002c020c000b00050003c0ba4000f02ef0003c0bdc000f025f0003c0984000f02650003c0254000f00390003c024c000f00770003c189c000f01550003c008c000f003f0003c1514000f054d0003c154c000f05590003c197c000f07450003c1fd4000f05710003c1d34000f009b0003c15dc000f073902bf400160066000583e28001607aa000580418001601020005804280016010e000581cb8001610a2000581eb800160fee00058308800160c1e00058305800160c120005830c800160c360005840380016000a0007800e8001e000e000b81758002e05ba000b816a8002e05c2000b804a8002e0e76000b83968002e08b2000b83628002e008a000b843e8002e06e6000b83c78002e0dfe000b83fc80962000f00050003c201c000f03970003c2144000f07c50003c0f5c000f07f70003c1844000f060f0003c182c000f06090003c1864000f06170003c186c000f02550003c1b24000f06bd0003c0254000f073b0003c1b14000f06270003c00ec000f06c30003c1fe4000f004703ce400160066000583e28001607aa000580418001601020005804380016072e000581eb800160c220005830780016098a000582358001609720005823e8001605ba000583ea800160d9e0005812a800160d92000583ce80016008e07f88001c0094000700330001c0e5c000708510001c1f14000703d70001c0f54000707c30001c1fdc000706110001c183c0007060b0001c1824000706190001c186c000700030002c002c000b03b10002c0b94000b02e90002c0bac000b02dd0002c0b54000b02db0002c0b84000b08070002c0254000b00410002c010c000b073b0002c1b14000b03cf0002c0dcc000b03cd0002c1bbc000b00450002c189c000b07f90002c0d9c000b03b50002c203c000b06310002c18ac000b034f0002c0d4c000b02590002c1954000b064f0002c0344000b03950002c1e3c000b07ff0002c21f4000b038d0002c1e24000b00790002c0014000f045f0003c0fdc000f04610003c11a4000f045b0003c119c000f045d0003c04f4000f00db0003c19ec000f01df03cb4001600a2000583e28001607ae000581ea800160f860005830a8001600ce0005800380016001e0005804b800160ab20005832f800160e8a000580028007e106e001f83bc8007e02d2001f82ae8007e02a2001f80a28007e0d32001f809d81022001f07c50007c0f5c001f03d50007c1f0c001f00fd0007c03fc001f01090007c0014001f065f0007c1564001f05530007c1d8c001f054d0007c1d7c001f05510007c1d6c001f054b0007c02ec001f008902a14001e00a2000783e28001e07ae000781ea8001e0f860007803f8001e01fa0007804b8001e0ab20007832f8001e0e8a000783bc8001e000a000780a88001e02d201068002c0e3c000b00110002c1854000b06130002c1834000b06170002c007c000b06910002c003c000b05610002c1dac000b055f0002c1574000b00050003c001c013b027901fa4025e0aa6009783b18025e0ebe009782a88025e01b6054a803fc014400ff038f003fc1f1400ff03d7003fc0f5400ff07c3003fc186400ff0785003fc15a400ff0615003fc185c00ff00ff003fc05cc00ff001f003fc1a4400ff0107003fc058400ff000f003fc054400ff077b003fc176400ff0561003fc15ac00ff055d003fc159c00ff056303ac401e6002200798309801e60c1a00798053801e60fbe0079813c801e60a7a00798295801e60a6a07608033c1f1400cf03d70033c0f5400cf07c30033c11cc00cf04990033c120c00cf08790033c037400cf00690033c200400cf00af007e40116072e00458308801160c1e0045831c801160c6602588021c00cc008700250021c000c0087000b0021c1f14008703d70021c0f54008702eb0021c0254008700410021c0144008702e10021c0b74008702e90021c0b94008707c30021c1d240087056f0021c0e2c008706110021c18340087060b0021c1824008706190021c10fc008704c30021c0fbc008707390021c0234008704b10021c132c0087042d0021c11ac008705250021c145c0087057f0021c15dc008705790021c15c4008707450021c197c008705590021c154c0087054d0021c15140087053d0021c14d40087052d0021c149c008705210021c14740087051b0021c1464008705150021c1eac008700430022c092c008b06270022c15d4008b01450022c041c008b01690022c221c008b040b0022c08e4048d) (ReplayFast.packedGroup 3 0x1eb0003c0384000f05530003c1534000f075b0003c0b6c000f05430003c0b94000f03b10003c1514000f053d0003c14d4000f052d0003c1d74000f03db0003c0044000f07c30003c1844000f060f0003c1834000f07430003c055c000f00070005c0964001703950005c002c001f038d0007c0054001f08910007c14ec001f02fd0007c0a54001f039f0007c02e4001f00c10007c0424001f086d0007c03f4001f03910007c02bc001f0247041d4002e0e86000b81d88002e0f8a000b81eb8002e07aa000b83e18002e0d1e000b84098002e015e000b80b68002e1076000b80b18002e076e00d08003c000c000f07e90003c197c000f05590003c1d8c000f07c50003c0f5c000f03970003c0f74000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61b0002c21dc000b05830002c201c000b07710002c15ac000b05670002c0014000f07bd0003c207c000f07e90003c197c000f05590003c1d8c000f07c50003c0f5c000f03970003c1824000f06bf0003c189c000f06c90003c0b54000f05510003c1fdc000f07f10003c2144000f03d50003c0bac000f06b50003c1efc000f02e10003c1e84000f) (ReplayFast.packedGroup 1 0x2c00cc000b00030002c0f74000b06630002c0f64000b06190002c1e14000b05690002c1f74000b))))
def a19 : List (Nat × Nat) := [(1,0x4e821409e020), (2,0x14009e04e8214060020), (34,0xfb06d828013a085), (75,0x64805d02d808203f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x53d0002c1d5c000b075d0002c1d6c000b07630002c0f74000b06630002c1fc4000b03c30002c1f74000b03db0002c0e5c000b08510002c1f14000b03d70002c0f54000b07c30002c1fdc000b06110002c183c000b060b0002c1824000b06190002c181c000b08070002c1afc000b06270002c1b24000b00450002c0bec000b03b10002c0bac000b02dd0002c0b54000b02db0002c0b84000b06b50002c14cc000b05510002c150c000b07a10002c1efc000b00e10002c07ac000b00050003c0e64000f024b0003c0964000f025d0003c0eec000f03030003c08c4000f053b0003c01a4000f02850003c0ce4000f03c50003c07dc000f02070003c0814000f02010003c03f4000f00bd0003c022c00e9) (ReplayFast.packedGroup 0 0xb07e90002c197c000b05590002c154c000b054d0002c1514000b))
def a20 : List (Nat × Nat) := [(2,0x14009d0428138060020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s21 := by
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
  exact h21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1125 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1125 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1125 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1125 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1125 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1125 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1125 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1125 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1125 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1125 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1125 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1125 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1125 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1125 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1125 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1125 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1125 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1125 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1125 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1125 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1125 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1125 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1125 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1125 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1125 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1125 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1125 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1125 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1125 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1125 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1125 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1125 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1125 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1125 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1125 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1125 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1125 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1125 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1125 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1125 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1125 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1125 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1125 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1125 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1125 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1125 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1125 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1125 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1125 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1125 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1125 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1125 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1125 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1125 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1125 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1125 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1125 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1125 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1125 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1125 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1125 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1125 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1125 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1125 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1125 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1125 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1125 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1125 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1125 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1125 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1125 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1125 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1125 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1125 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1125 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1125 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1125 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1125 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 45, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1125 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5037) : outRef i%2≠0 → outRef i/2<1125 ∧ newAt (outRef i/2)=i := by
  by_cases he0_39 : i<2496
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
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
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
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
      · by_cases he49_54 : i<3456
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
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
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
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
        · by_cases he64_66 : i<4224
          · by_cases he64_65 : i<4160
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
          · by_cases he66_67 : i<4288
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := routePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
          · by_cases he71_72 : i<4608
            · have h := routePg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_76 : i<4864
          · by_cases he74_75 : i<4800
            · have h := routePg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · have h := routePg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
          · by_cases he76_77 : i<4928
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5037 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5037 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5037 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5037 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5037 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5037 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5037 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5037 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5037 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5037 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5037 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5037 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5037 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5037 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5037 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5037 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5037 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 37, newAt (1088+i.val)<5037 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1125) : newAt i<5037 → wantedMask (newAt i)=get4 s21 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
