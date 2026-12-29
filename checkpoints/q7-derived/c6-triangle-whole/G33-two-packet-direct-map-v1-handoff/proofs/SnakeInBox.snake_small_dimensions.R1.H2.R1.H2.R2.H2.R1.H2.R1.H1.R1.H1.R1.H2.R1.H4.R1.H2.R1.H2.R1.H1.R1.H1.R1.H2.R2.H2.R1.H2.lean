import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x680f42058015f1d0c15c1d08f4100d072e0da0fc03e18f663d58248093424a3e14f65081420a0820f4006c452d07841e014ac52a077cf843d541780658f3f05581543cf8032110cf643d5016d07f81713cf426e09b426c05201d33cf022106fcf3b0024193064819104ec13a04e4137 else (if page < 2 then 0x4098fff3facfe63edcfa03e6cf773d7cf454028fc73e34f6b3d646a12638a081a448c71a3897c277c8c61738f6a278052114d05151ee851224a851324a497d401c4483d110063f54fc33e24f693d6025209602543f50fc23e20f6808442150850f4307ac7cc07a87cb07a47ca3d9cf57 else 0x3d203860e143800e090703e40f6d097825f09802630988a4309f4a832a0427a28f0a3b2b9cae42904a4028fca7e28e903d40d501b402cff83f6cfc83e3cf6c086504f3d1c1f807dca8207d8a7f29dc1f129d8a75411501a3fdcfda3eb4f8e05fd04e3d18a46059c166059416328cca32)) else (if page < 4 then 0x3d306961a4caeb2bb86952bc0aea2bb508241a90533d2ca9317545d817505d7174c5d641e5071411d03e407900e3f78fcb3e48f6e148d0814148f4a29645172998a6441e10624119036407500d3f74fca3ebcf91115d07f41a505c41450294004fed3fa0fb93e88f9e3de4f613d25050 else (if page < 5 then 0x41cd04941010214044fe13f38f953dc07c342810854158f4e1ef0a6b1efca6a1ef8a69426907b41910204040fe03f34f943d6c73c42610954239084420106c417d05540a90043fbcfe93ef0fa33e7cf823decf633d350904225072418d048403cfcc3e4cf6f3d686a41a986a5420d054 else 0x27b50a5422105a3d4c9a32690b66279cb692fd908b41d50663e5d0a44164f522500b4e2d350a3421d0583d44c452c7892f42a50a6424908a41d10654048fcf3e58f713d708dc236d0a23d408cc2be4afc2bf4af82bed0a1425d08641b50573d3ca95212c84a2138849213484c426d091))) else (if page < 9 then (if page < 7 then 0x19e868819fc67d1494db433c4cf014285073618d8d329cd853610ca30998d313278ce633941bc2840a112850a122854a17284ca162860a1942cd0b042ad0a8427d0944231077419d0444054fe53f48f993dc8f5d2de4a0128009ff42bd0aa429d09341d90143f44f9827c09ef27b89ec else (if page < 8 then 0x3aa4b163a98ec23b44d242c08b0f2c00b082c2cb0d2a58a923408d0033fceb53ac8a512940a572938a54294ca5232d0e903764a232890a2528a8dce38f4dd038f8e6a39509d92760da33680e1739489212488e1438f0e1322d08c022e88b722d8d343894cf91eb473e382ce023484679 else 0x1d407371c7869c176453c11c400110cc38a0a081f906a416a31d0c7139c0e723c18c5f3098c25308cc223004e403908e443b68e463b74bf92fe8ecc3b28f2b2fb8be63868e1e3ac0eae3c7cbb42ec8b7b3748dd33758b6c2dbcb6d2db8ec73b18f023b14b5f2d50da53aacda8369cef1)) else (if page < 11 then (if page < 10 then 0x22508830f8087910bc42b1c74702104c6ed1b946be0ef83bb0f043b90f003b50efc115042810904800f503cc0fa047811a28390b642d0ecd2b8ceb129cce8e28c4e8231dcc683134c4630a4c082ffcbf72fb4be42f5cbbb2e0cb782da8b5d2d44b3f2c74aa729b0a0b27a08d3213c7d6 else 0x18b0627188c6131840617183460c18245f517e05f119c866d19905e419545e919385e3190c5e0177c5de17744f914044f714004dd12e44af12ac49913fc487122842a30bc41e3030431106842d30f0bc410484112e60b901040b88105443010b0b2f0ff09c026e83fb26c499f0f943e4) else (if page < 12 then 0x1c54c5430e4c36306870b3034bd41c6cbd11c60baa1c047002e64b921bfcb891c10c792cf071a31bcb391c5c6fd1c34bb71bac9a01bb89651b8891924948ab229c8841b446d71b3c6bc19a06621960674195066f19a8666194864d193064a1924648194064619cc66e1994640191064f else 0x2e5cb962e54b8c2eb0b872ea0b862e84b852e6cb8431a8b3730e8c372f54b3d2f48b3a2eacb262e68b932e28b2926d89d3270c9a9269c9a626949c226789b326849ac252491423d48a522b488a222488121fc87e221887d22b08a822148601e807a81e787851e0c7811e9c7a31d6cc69)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x4608741438d18143890e146010e045fd17e1cad0db43690d945f50d845f10dc45ec6ac434117a433d179434517814a50ca45dd0c945d90cb45d445e431d0c645d10c845cc44042f90bf45c826a42f517108790ba060cc4e30d0c2e3054c0a31acbcf2f2cc3b30e0c323070bc32f08ba3 else (if page < 15 then 0x2819112467d1114679110467510f467110e466d19a27c910a442510846651074661106465d105465898b46550fe46510fd464d0fc46490fb464519023ad0f943e118f43dd0f646390f546350fa46308e143b918b43b518a43b118943ad188461c7c946190e646150e546110e4460d0e7 else 0x4711137470d13647091c147011bf2d5d1be46f51bc46ed1ba46e513046e112f46dd12e46d912d46d512c46d11b32c69125449112346c912246c512146c11af29c511d46b911c46b511b46b111a46ad11946a8a3046a51a8469d1a646951a44461117468d116468911546851144681113)) else (if page < 18 then (if page < 17 then 0x45ad1e7319916647991654794c4a45911e4478d1634788c4445651e145611e0455d1df45591de301515447751dc476d1da4764bfd453d1d845391d747591d54750be9474d1d247451d0473d144473914347351424731141472d1ca2dfd13f472513e472113d471d1c644f11c52dc5138 else 0x2775102480920125dd0ff48011ff24a10f247f91fd23050ef47f11fb20fd0e847e91f91ec90de47e10dd47dc6b543591f643551f547d068b434d1f343491f247c45cb43351f043311ef47b850d43150c447b50c347b039243050c047ad1ea0d7d0bc42ed1e906ed0b947a013542e0c87) else (if page < 19 then 0x31d91684891223318116148891604884c2a4571220456d21f4878c28454521d454121c486cbef453114b48692192f6d14a45252182ef1146485d2162ee913948552142d81133484d2122d1913244c52112c7d129483d20e2b89126483520c2a5d11e482d20a2971206481510b4811203 else 0x2f887062f20bbf2ef453814e85392d8ca8411c0a4a2cccb232c84391108c40e2da040d2d3cb4a1030b322c88aa229f4a7b06e41a8069ca6728e4a3704d003a03f00ee2cac0e12a8c0e029a0a5d0e8839407bc1e60790162056413f04f0098017c03d079c1de056814200fcc8445b5225))) else (if page < 23 then (if page < 21 then 0x3b9cd5d35b0ef335a8ee83b98d1d3b20ec13ad8a7229c0eac3a4ce923a44c8d28b8eea3b24ec43ab4ea83a88df237c0d673584d6033d0cf23368cd632c8caa32a0ca13274d6233d4ceb32acca23264c3330b0c2b1f487d51f507d32a2074f2934a4b2f78bc92f006b41c3c7082fd4707 else (if page < 22 then 0x3c68afa3100f1b2bb10b52bbcf19211c9243bb4f1c24b516f45b9169458915d454917045b1167456915545151400034f290e3cf003b90dab42dd209481ce293ca8e0e3a7ce0f3a78e003c60f163c50ded37d8df53c84df43c54f1336ecdbc3c0ceb93c04d963a70d973a6cef03bb0ee9 else 0x35bc71f31b41c21a18c2030f86870498a5f1a0838730902392f846831a1020b31e0d692bf8d702338cb307f41bd0044aff34e825b0108e4e22f028019dcd8137a4e76377cbb522bcde12ebce4d09fcd592c40dd503bc05b22ec6a719f02810040a4905c0e4b07fcc271980e62354cc83)) else (if page < 25 then (if page < 24 then 0x3c4837a05403612d0c03743cd10345210f0451d16a44ed13a44010e92f6110c44ad12a449d13544d0eee437d12845790ce43090d4435d10d43a910443d11012d04ee5447d12043c514d454d210457cc4100a82402d08af408e037f2f640293078d5237acaf3287067835c4c3d2108b12 else 0x37e4ece1850ddc2ec021a087c03b3a84c89062818d0db8005004820422443650e406111a245da17b42372208670217c67608e83e2357823d2bdc25a08fc20e2c0c1fb0e20d5109583642bd43740df4dac09749fb093cd3928082160d9cd7e34881c307041fc286cddb377402c00c06e0) else (if page < 26 then 0x258c36c0d9836a0db4031006cd550098014006801307006b32a506a0007802f0dc41da006421700f824507c001d016844a002c20c00309ea07701c406b060b00801dd1a0060a283c60e0834647000c21800201ad06d81b213681fa00943700624195062c01f09541d022c4d2b3928ecf else 0x122600381aa)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xf9001e012012e1b3cd00362401d00c40524654041465421405e405b05b03e509cc21301251950ac401c40c9195000403f0aa068e0ab82b805e02a600d401b00c86d000682a32cc021205dc2741b18736006497f0ab42b0002cb3600602af0870017002003d0f6825d0f9c05a0fa0176 else (if page < 2 then 0x1bc06e01b406c01ac06a01a4068019c01400cc44100f821905f0c1c2ea50164655195357477736d81bb465421801708654654b020038c7e0964d831a311952cc41e000809c04654cfe465421705ecb8707e91952e200130a902160a9d195013001f1b142cb01f91950880057085417a else 0x8d1952bf11952c2827f465421a4654b2f4655195011803646546c71a411954654b210a28dbc1bf841e36b0d0f334027e09f427c09ec27a09e427809dc4ec083c07100880402e10c584654bdf09711954655195073c1ce07341cc072c1ca0724070008402d465519546551954655195)) else (if page < 4 then 0x9919545c11951b08c461d1cc97313c4184654074009519545b916d2c98aff4654b0d173c81e17385cc172c5ca17345c8171c210099c41701cc0242bf8b0c2bf4b0b13c45c913d44ef13b84ed13c04eb13a84e907084161054414017c4131048411104040f103840d103040b0054072 else (if page < 5 then 0x9c88c022ec8ba22e48bc22dc8b608440281e2041a01d8027465519532b03e61bc919520888210a10825207c820207481c08748b81e1c7861e144081e107831e080631e047801dfc77e1df477c1dec77a1de477800585c513c8280074117445ccc5345c821b05f4c4845c4c471064075 else 0x2f30a2e1e3441d01e91881a5078e003c46e0a144f40a081d20be478c01e402c36b5195370078b107007800acd5f0b7c01022f882317444f30a041d14654cae46541d305f9195465478a00a919532e51954654cad308c789465441b465407700a519532e1195332119532dd19522f45d0))) else (if page < 9 then (if page < 7 then 0x4654b8546551952e191870b111954630af1465519546551952904a84290918546551951a3420c4618a33254c9c225511831005195465518411091951b20d3024fcd2f1a446c4465484546548a02119195012c17f375d19533f0d8f35b48bf20905d20a0cd0e3440d110044c593168b8c else (if page < 8 then 0x465515b16fc5d91db51954655195456919546544d046551954655195130c4cf45644d113f1158465519546551954654047075d195465519536991951d2d19546551953724d0b3430c5b3284c8234d4c7f32011954654c1a2d60c1b46551950b3d18b32c5195463d1952f384094654734 else 0x46548b346551954655195279519522c9195465519546551952791195458c8b146548c646549e34655195465516246551952789195458480b458119520291954654801202482c4655195457d1954654800465480820ad195457882a457519516f91951dbd15c16f45d8465476e4655195)) else (if page < 11 then (if page < 10 then 0x46551952d50b5b2e9916c2d4cb5a2e9516b2d48b592e9116a2d44ba345a4b252c90b232c88a9e27c49f746551952a7516846549f027d8a9c459c9ef27d51954654a9b465519545989ee4655195465519527d11952a6916546551954654a9946548b4231d195465519545911954655195 else 0x46546921a4c78f4601195315d19516b052046545ab19f068f45fc52116b5195465519533e867b45f802f0be03d637c4dd03599195465517d3578d6545f0dab4654d444654d5a465517b350cd5945e917945e0caf4655177332ccca45d8cc945d4cc73148cfb4654c51314116f2d54ba7) else (if page < 12 then 0x465519546551952798cba20b4770359c4fd36c4dcb19f4d8d46551954654dee4654de13630d6c4650d9135acd90464d1953448d4b34c4d4a4648d344654c8532191954654ca02e34b8e2f34a832bc0a852bbc9c14654a32270ca31227c93e4655195228493d4608d321d311811e41195 else 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195 else (if page < 15 then 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195 else 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195)) else (if page < 18 then (if page < 17 then 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195 else 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195) else (if page < 19 then 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195 else 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195))) else (if page < 23 then (if page < 21 then 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195 else (if page < 22 then 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195 else 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195)) else (if page < 25 then (if page < 24 then 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195 else 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195) else (if page < 26 then 0x46551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195465519546551954655195 else 0x46551954655195)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x7202901280264e103ce02f013801f7017809c00f9c05e029013de029013801f701780a404f25081c9014806401a00a004a0220026a02d01480960808403a0118f84763e1118f842e3e1078f02780bc02000f806802c00e8f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e84463a10b8e027007802000e806802800c8e02700b803c010007403400c8e02700b803c010007402800c8d840e3409a02d00e803c01b009002ad80ec03a01bb601d00d802fb00e806c0176c03e01d00df601f00e806fe01d00d802e321118c841e3009802c00e004001900b0023201700a80262e103ae01f00b801eb806402e0078a840e2809402a00d00300150090013500e806402b11085c4420f1004800c00400110070030011100480140060020008803801910048014006002000880300110f081d1027804401f3c05e011007cf00f804401f3c02200f003cf008803c0170d081da01d00880361408a02500a803400e006002e1210384022009002800c002400c00492029008802648064022009a4032011004c9008802400f48044012007c804401200783021808c02600b0038010007,0xd1f0cf20cdc0cae0c810c530c260bf90be30b7f0b520b240b0e0af80ae20acc0a680a0409a0098a0974091008ac0848083207ce07a007720745071706ea06be06a80692062e060205ec05be0590057a051604e904d304bd045903f50391037b034d031f02f102c30295027f025201ee01d801740146011800eb00bd009000640000) else (if page < 2 then (0x28a133a284ae8a127a284968a11ba2845e8a115a284368a109a2840e8212da0847682111a0842e82107a0020008203e01e00e0060020c104081040738208102080fff810407e01ffe04101f80be080fc05e01ffe04101f80dff810407e03b8203f01d80be080f405a01d9d842ff81ec07e03b9d02e80f403e01e00ec05401af603b015806fc8104072019f204101c80a6080e4052019f204101c80d6080e406a0198203901b80d7f81dc07e0379a84b7901a809402b33081cbc25b2f08fcbc23b2f088cbc2172f083cb815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b423f2d08ecb42232d085cb015803c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240064ac207ac05a02b005eb01d80b4057d80b405600bd602f01680aef01680ac017d80bc05a02b94842e52107,0xa460a300a1a0a0409ee09d809c209ac09960980096a0954093e0928091208fc08980869083a080c07de07b007820754072606f806e206b40650062205f405c60598056a053c050e04e004ca049d04870471045b0445042f04190403039f033b02d702c102ab0295027f021b01b70153013d010f00e100b400860059002c00160000) else (0x544207c40a204f008e1028813c0234409e049008d102781340234f0a6d3c2234f085d380dc05e028013c09404600753819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e04600767817c09e047cf027812c01f9e06f027812f3c0be04f025cf025811c01fbc09e04b023df027812c08f9e06f028813f3c0be051027e7814409e047de051027811ef814409e047cf028813c0974409e04b023d342774d09bd3425f4d096d342534d08fd3423b4d088d342174c06601b00b805002681280194b0a2d2c207ac0b604b005e5813c09600bcb035813c097ac09e04b005eb02d813c0979604f026812e7813409600bd604f026812ed813c09a04ba485069212fa484a69211fa4846692111a403200d0058028012408c008a385168e103cf063813c08f8e04f023801f3813c08e007ae04f023801e7812408e007ce04f024811eb813c092047,0xadf0ac90a9b0a6d0a3f0a1109fb09e509cf096b090708a3083f07db07ac077d074e071f06f106c3069506660637060805da05ac057d054f05390523050d04f704e104cb04b5049f04890425040f03f903cb039c036d033f031102e202b4028602580242022c0216020001ea01d40170015a0144011500e600b8008a005c002e0000))) else (if page < 4 then (0xaf840ff817c09e01fbe057027807ff817c0ae04ffe05f02d813f0817c09e01ffe06102f813f0817c0ae04fc205f02d813eba153ae852eba145ae840eb80dc03e01800ba05a02a0133e817409a01dfa06102e80770817409a01dfa05d02d8076e816c09a01dc205d02d8076b614fad8536b6141ad84eeb612fad84b6b611fad8476b6111ad842eb40da03d01780b805b025006ab2153ac8516b2103ac03600f006002c81580a8048c20590248067c81840b2049c205902b8126ae14fab8526ae141ab84deae12fab84b6ae11fab8476ae119ab8446ac0d603b01780b0057023005aa6151a9852ea6147a98516a6133a984aea6127a98496a611ba9845ea6115a98436a6109a9840ea2145,0x850083a080c07de07b007820754072606f806ca06b4069e06880672060e05e005b205840556052804fa04e404ce04b804a2048c04760460044a0434041e03ba03a4038e0378031402e602b8028a0274025e02480232021c020601f001da01c401ae014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 5 then (0x2d614db58506d613bb584bed612db5847ed611db58446d610bb503a80f406e03601ac09402ab4858ed2153b48516d2103e206902480a7c81c40d2049f206903380a7c81a40ce049e206903380a7881a40ce049b38586ce14fb38526ce12fb384b6ce11fb38476ce111b3841ecc0e603b01b80d0067023009ac615fb18576c6159b1854ec6151b1852ec6147b18516c6133b184aec6127b18496c611bb1845ec6115b1843ec610db18426c6103b0856ec2157b08536c2149b08506c212db08476c2111b0842ec2107b003800c205e02e01600a0020b0038010006102f01600a0020b0038010006102e01600a0020af854ebe145,0x7960780076a0754073e0728071206fc06e606d0066c06560640062a061405e605b8058a055c052e050004ea04d404be04a80492047c04660450043a03d603c003aa0394037e03680352033c0326031002fa02e402ce02b802a2028c02760260024a0234021e020801f201dc01c601b0019a0184016e015800f40090002c00160000) else (0x17c07e02000fa07403601700797b0b1dec2a77b0a2dec2077a07d01f00f607203501680757a07d01f80f60720350168075f40f606b02dff03e81ec077fc0fa07b02dff03e81ec0d7790abde429b790a4de4223770b1ddc28b77081dd81ec07803b81c80cc05601b7f03b819c0afe40ee06702bdd42c7750a9dd428b75081c081f40f2075ba03d00f807803a81c80c8054fa07903a80d6e216bb8859ee215bb8855ee214db88526e212db88476e2111b8842ee2107b803c010007103701b00a0030b803c010007103701a00a0030b7858ede103fe06f02780bff81bc0ce04ffe06f035813ff81c40de04fe206f033813f881bc0d604fb6858eda15db6854eda14bb68516da103b603b00f807003681a80c804cfa06d02680b7881b409a02dfa07103680b7681ac09a02dfa06d03580b7881b40d602db58586d615b,0x9d1096d09570941092b091508b1084d081f07f107c30795077f07690753073d0727071106fb06970669063b0625060f05f905e305b405500522050c04f604e004ca04b4049e04880472045c0446043003cc03680352033c030e02e002b2028402560228021201fc01e601d001ba01a40140011200e400b60088005a002c00160000)))) else (if page < 9 then (if page < 7 then (0x6f028013e09a04b023803dbc0be050027c13409600f6f02f814009f04d023803dbc0be050027c12c08e00f6d027813809b0490228035b60bb04f826f6c13e09b045dd827c13608bd805c028013209604a0063601700a004c8250110018b905b826412fae0b704f825f5c13e097043eb827c132097b704f826412f3e09904b821f3815c090047822810c00ecf057827c11f9e09f047821f3c13e08f045d7827c11e08bca055026811c08c045802a040e2061020c081e40c20418103c81c40830207d0308106040fa071020c081f40f20418103f81840830207f0388106040fe079020c081fc0fa041bf85f6fe171bf85aefe167bf8586fe15bbf855efe14dbf8526fe13bbf84b6fe11fbf8476fe111bf842efe107bf03f810007f03d01d80dc05ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03ebe85c6fa16bbe859efa15bbe8536fa12dbe8476fa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803c,0xc6f0c190bc30b6d0b170ac10a920a630a3409de09880959092a08fb08cc089d086e081807e907ba078b075c070606d706a80679064a061b05ec05bd058e055f0530051a050404ee04d804c204ac04960480046a0454043e0428041203fc03e603d0036c030802a40240022a021401fe01e801d201bc01a60190012c00c800640000) else (if page < 8 then (0xe106c835c193e00d106703301900900287883841a20c9f1070834419be20e1068833fb81bc0d0067832818c08eef067823c09fde0df067813f3c18e08f027ef833c18e04fdf067832c09fbe0d1067813fb01b80d0066832811804ceb06d832c097d60db065822f6c19e0cb045f5833419608beb06d8334197b60cf066832f9c18e087023eb831c10e047e706b831c08f920c7043811f9c1920c7023eb832418e047cf064831c08f9e0c9063821f9c19e0c9063c001820be05e02e01600a0c105c82c4083820bd05881070417e0b1020e082fc17a041c105f82bc13f820bf05b82bf0417e0bb04fe082fc1760affd06082f4177820bd05d82d7e817c0bc05d82c813403afa05f02f01760aa04d00ebe41820b904ce082e4152099c105c82dc153820b905b82d7d01780b50590290128034f405e02e016a0a404a00d3c41820b1054f883041620afc105882bc1537c0b005782a814c08e0177702f81600af055029805ddc0be05802bc15408e0177702f81600af053023805ddc0be05782a814c08e0177782bc15608feb05d82bc157760af055822fa01700b00548290110028e605b02a014e0a2043009b9c16e0af053db82bc1520a7de05f028013e09a04b023af814009f04d025811c01e,0xe580e290dd30da40d750d460cf00cc10c920c630c340c050bd60b800b510b220af30ac40a950a660a370a0809d909aa097b094c091d08ee08bf08680839080a07db07ac077d074e071f06f006c10692063c05e605b705880559052a04d4047e044f042003f1039b034502ef02990243021401e501b60160010a00db00ac00560000) else (0xa7013d280968c0473e01f9d00ecd806e5c02f2a01593009c880463c01f1600b89004c3801e000fd07d03d01d80bc03e4001fa0f4076037017807cfd07d836c177fa0fb07582eff41f60eb06dc001f20f607a03a01b00788003c41dc0ec07403400e10007883b81d80e805801c2000f107703b01a00b00384001e20ee0740340160070fe07783a81cc0ce05701bbbc1ce0cf057f883bc19e0aff1077839c15fe20ef073833fc41de0eb057f883bc1d60cffc07683a81c80cc05601b3f01e00ed072033015806cfd07883b419be20ed0758337f41e20ed075fd03b81d80eb06502a80d5f00e907303901900a80347883a41920a9f907883a4153f20f10748327c41d20e7064fc83c41d20e78003841bc0dc06802800c10007083701b00d00500183f81be0da06b033813c05edf06d833c13fc20df067827f841be0db04ff003741b40d406602700b9f80e006e83681a809c02e7e03741b40d406602700b9f80e006e835019809c02e7e83841ba0cdfd06e836c19bfa0e106e836f841ba0db066fd03781b80db06502680b5f00d906b035019009802c708364192099f90708364193f20d906b8267841b20d704cfc83841b20d7,0xd900d7b0d660d510d3c0d270d120cfd0ce80cd30cbe0ca90c940c7f0c6a0c130bbc0b8d0b5e0b2f0ad80a810a2a09d3097c092608f708c80899086a083b080c07b607600731070206d3067d062705f805c9059a056b053c04e5048e0438040903da03ab035502ff02a90253022401f501c60197014100eb00bc008d005e002f0000))) else (if page < 11 then (if page < 10 then (0x3c015c09303800bb8015c09303000bb8015c060017004eb81260550177f028c0fc013fc05181f0027ca093011f0024c0c0023e005181800277409301d008ed8126036011d4024c050023fe04f01f803c013f004f01c003c013e504f0078027c009e0300078027aa09e00f004eb813c02e00f004e8c13c01e009ff03f00fc07c002ff01f80e6005fc03e01cc00bfc0e503f0017f81c007e0300017800e6060002f283800c0005fe06a81f800bf80d503e00173c1960c1027812c083ce0e307078c1c0e7833b9e04ee5832b9604ae3831b8e046e08303f40fbf607bf703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e68137240937e03fbb01dd780beb405b5602b,0x8ca088e0852081607e707b8078907670738070906da06ab067c0640060405d50599056a052e04ff04c304940465043603fa03cb039c036d033e02f502d202bc02a60290027a0264024e02380222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xe005d02780c003a00f7f02d813c07e01b007b8016c09e03000d803dfc0ae04f01f805c01eae04f01cc05c01ee5057027805c01eae04f019405c01ee005702780c002e00f5702780aa02e00f7f02a013c07e014007b9415009e014007b8015009e03000a003dfc0a304f01f803df80a304f01f003d4609e039807bc013c070011807a8c13c06500f72827804601ee005182780c001ee004f018004601ea304f015403d7409e01d008c03d6c09e01b008c03d6809e01a008c03d5c09e017008c03dfc0fc04c01f80f8018fe07282600fc018f807282600f0018fe06a82600fc018e006a82600c0018e005b02600c003600c7f02b813007e01700638015c09803000b8031c00a804c0180050018fe05182600fc018fe04f02600fc01e00c72827813001e00c7f03f00fc07c009fc024c0f0073fc07801f00e0013f004981cc0e1fc0e503f004ff80fc065009fe03940f8013e504981cfc0126070032ff03800fc060009fe03800f8060009f0024c0e6060f0070024c0e0060f007001c00c0013e004981940c1ca0e0030004ff81aa07e009fe03540f8013f004981c00abf80ba03e00e80277409303980ebc017409303800ebc017407001d004ee812606501d5d024c0aa03afe05701f805c013fc05701f005c013,0xe980e4f0e060dbd0d740d380cfc0cc00c770c3b0bf20bb60b6d0b310af50ac60a8a0a5b0a2c09f009b409850949090d08d10895084c081007d40798075c071306ca0681063805fc05b30577053b050c04d004a104720443041403f203c30387034b031c02e002a402750246021701e801b9017d014e011200d600a70078003c0000)) else (if page < 12 then (0x7f03f00fc07c011ff03e014607e03c7f028c0fc073fc05181f00e7fc0f005181f80e1fc0f003f01c0047e00a303981c3f814607e032ff03940fc023fc05181f00cbf80e503e008ff81c00a303f0183f81c007e030008ff01c007c030008f801460730307803801460700307803800e0060011f0028c0ca060e50700180047fc0d505181fbf814607e02aff03540fc023fc06a828c0f9f80a303e0157f01aa07c011fe01f00aa023f006a81c0047c00d505181838017406001d008ee814605501d6a82e8074023fc05b028c0f8036e005b018006c023fe05a028c0fc034d505a028c069fc0ae05181f805df80ae05181f005dc00ae051818005dc00ae03000b8047aa0ae017008ee815c03a017008f80150060014008ff81f009e03f01e003df809e03e01cc03de009e03981c003dfc0e504f01f803dfc09e03f019403df80e504f01f003df00e504f01e003dca09e039807bc013c070032807bf81c009e03f018003df80e004f01f00c001ef807002780f006000f7002780e606000f78038013c070030007b941c009e030007b8013c065030007bf81aa09e03f007bf01aa09e03e007b5413c07300f7802780e005500f7282780aa01ee006a82780c001e,0xdef0db30d770d480d190cdd0ca10c720c430c140be50bb60b7a0b3e0b020ad30a970a5b0a2c09fd09ce099f09700941091208e308b408850856081a07eb07bc07800744070806d9069d0661062505e905ba057e054204f904bd04810445040903cd03910362032602dd0294024b020f01c6018a014e011200d600a7006b003c0000) else (0x1fc0e003f01cc0c1f80e003e01cc0c1f00e003c01cc0c1e00e003981c00c1fc0e507001f80c1fc0e003f01940c1f80e507001f00c1f80e003e01940c1f00e507001e00c1f00e003c01940c1ca0e00398183c01c00700328183f81f80d503f01f3f81f807e03e0157f81aa07e039fe03540f8073fe06a81f80cbfc0e503f0157f01aa07c032fe03940f8055fe07003540fc060fe07001f80c0055e006a81cc0c1e00e006a81c00c1c00d50328183941c006002af802e80e607001d7f039417407e01d7282e80e603afe07002e80fc06001d7002e80e606001d78038017407003000eb8017406503000eb5417407301d7802e80e005501d6a82e80ca03ae505d0154075c00d505d0180075c00d505b018006dfc0fc05a01f80f8034fe05d02d00fc03a01a7f03f015c07e03e00bbf81ca0ae03f00bbf815c07e03280bbf015c07c03280bbf81c00ae03f018005dc00ae039818005de00e005701c00c002ee507002b80c002ee005701940c002efe06a82b80fc02efc06a82b80f802ee006a82b80c002ee005d02b80c003a0177f03f015007e03e00a3f81ca0a803f00a3e01ca0a803c00a3f81c00a803f0180051c00a80398180051c00a80328180051fc0d505401f8051f80d505401f0051c00ae054018005c028fe07e028c0fc07c,0xed90e9d0e610e250de90dad0d710d350cf90cbd0c810c520c160bda0b9e0b6f0b400b110ae20ab30a840a480a0c09dd09a109720943090708cb089c0853081707ce07920763072706f806c9068d0651060805bf0576053a04fe04c20479043d03f403b8037c0340030402c8027f023601fa01be0175013900fd00c10085003c0000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x69433789814c026cf8652225cf86579e0c9c44b9d0c9444b9d0c9f38191889738192e6c323890148024ca862a221ca0626221c98622221c98627920c3c443920c4722110e4430f880140020c505fe21bc485ff880bec437880bf70e10de1c2fb86813401abf85d2217bf85d77e0b9c42f7e0ba6fa10bdf42e785812c016ba85aa215ba05a6215ba05ab730856e6169c2809400a5a82bf107da420fb4857f07023801d5f0836be155c1808c006554209820110008fe07e03e00fc07c03c7f03f00fc07c039ff03e00fc078039ff03f01e007e03e01c3f01e007c03981c3f81f80e503f01f3f81f807e03e0197f81f007e03c0197f81ca07e039fe03940f8073f807281e00e7fc0f007281f80e1fc0f003f01c00cbf80f003e01c00cbfc0fc07001f80f8060,0x923090c08e808c408ad08890865084e082a081307fc07d807b40790076c07550731071a070306ec06c806a4068d06690652063b0624060005dc05c505a1058a0573055c0538051404f004d904c204ab04870463044c0435041103fa03e303bf03a80384033b02ff02c3027a023e020201c6018a015b012c00fd00c1008500490000) else (if page < 15 then (0x11f02f807ddd0e9447bdd0e9fb81d188f7b81d2f6c3a111ef6c3a3ed073e23ded0743d90e7447bd90e7fb01cec780bc01e74c39111cf4838f11cf4438d11cf4438fe80716239e8071bcf0e24473cf0e2f9c1c388e79c1c4c700b801c72037de386f2233e386f7c60ddc467c60de78a1ba88cf8a1bbf10373119f10375e186e71902c8065be0d9c463bd0d94463bd0d9f781b188c7761b088c7761b1ee835f118ee8361dc8463b90d7e3005800c3661a888af661a9ec834f115ec8351d8869a22bd8869fb00d2c457b00d375e1a5c540aa0156a433fd40676227d4067ba70ce444fa70cef4c19b889f4c19ce94227,0x76d07490725070e06ea06d306af06980674065d06390622060b05e705c3059f057b056405400529050504ee04ca04b3048f04780454043d0419040203de03c703a3038c03750351032d030902f202ce02aa0293026f02580241022a020601e201cb01a70190016c01550131011a010300df00c800a4008d00690052002e00170000) else (0x112886f12086625989043588c43112cc46219c44218c42217c40216cb00d802c436211c34210c3220fc3020ec2e20dc2c20cc22206894611103e10102c4a308081b07881225183c40b838407128c1c204c1a20289460d101e0c1016500680142070fe44970307ee24b8143f5125c0a1fbc081f9892e040fd6030fc44970187e70107e3250328095fc0f8c48ffc0f97f61f0891ff61f1fe83df123fe83e1fc87ba247fc87bff80f6c48ff80f7646063011be41e8fc43cff8079bef0f2fdc1e4fb43c7f4077623ff3877223ff38777e60edc47fe60ee7ca1da88ffca1dbf903b311ff903b5f1876223f,0x7410729070406ec06c706af0697067f06670643062b061305fb05e305cb05b3058e057605510539051404fc04d704bf049a0482046a0446042103fc03d703bf039a0382035d0345032d030902e502ce02aa0293026f02580234021d01f901e201be01a7019001790162014b0134011000ec00d500b1009a0076005f003b00240000))) else (if page < 18 then (if page < 17 then (0x13f89d227b9fc4eb9e81f407a9d44d513bcea26bce826989de7413567607b01da6b13044eb35898735098334897a2759a44bf9d01e80749844ad137cc2257cc025589be6012b65f12a44df2f89572f094e26f9784a99b81dc06e95c499136cae24dcac24ccaa24bca824aca6249cd80ec03649a24289a64d121e4c120c4d326090b2589072509032488ff3403a00d12188e72108e32088df2008db1f88d71c88ba25f8e445f8e045b12fc7022ec6e22c897e37116e36115c4bf1b08b31a88af2f03780bd17889225d8bc44b8b844712ec5c224c5a22289762d111e2c11162b11044bb1588872e03700b912886a259,0x771074c0734071006eb06d306ae06960672064d0635061d05f805e005bc0597057f055a0542051d050504e004c804a4047f0467044f0437041f040703e303be03a60381036903510339032102fd02e502cd02b5029d0285026002480223020b01e601ce01a90191017901550130011800f300db00b6009e00860061004900250000) else (0x11d02e80758d8c42237c6c623c686218d816c036c4460d11ae22307e20306c680b401a60e2fc88bf0717ef0617e62e05700bafd179445b7e8bcf7e0bcb1602b0059798ba2229bcc5d3bc85d18a0150028ba45bd111dd22dfdd02dd888ee816f622051008adf16a443f6f8b576f0b4e21fb785a9b745a787813c01eb5459510edaa2cbda82c98876d41656d3164e1c04e0072cb1604433658b07650afe219b28581b2457f860130018b0456d109d802b5884ec015b6bf15a44275f8ad70902480255b0aae211ad4555108d6a2abd682aac200900085562a0882eaa14fc417550a83050228015500a56207a7c52b81810c006a54205a00200080,0x7c507a1077c0764074c0728070306eb06d306af068a0672065a0636061105f905e105bd0598058005680544051f050704e204ca04a6048104690444042c041403f003cb03b3038e0376035e033a031502fd02d802c002a80284025f023a022201fd01e501c1019c0177015f0147012300fe00d900c1009d00780060003c00240000)) else (if page < 19 then (0x9f01f807cefc76913cf7e3b5f7c3b4cf00f803c76a3aa89cfb51d5fb41d4c4e7da0eab3903c80e5d58e82271eac743ea873f138f543a0f5239fce00f003874239689afa11cbfa01cac4d7d00e5bcf8e573503a80d5cb8e32267e58717133f2c38cf2a38bccc0e603371838189978b1c044cbc58e073203900c9c08dda261e046efe006ed9801c0060ddc6d912deee36deec36ccb40da02d6da362895f6d1b1f6c1b165606b015b631ac44abb10d5e255d886b19501a8054d6069b127eb034eeae34dc9c0ce02769c34389374e1a274d1a1e4c06601334419cc493a20ceba18ce7240320091978c97970c93928c6a23bc94637c90635,0x7ac07880763074b0733070f06ea06d206ad06950671064c0634060f05f705df05bb0596057e055905410529050504e004bb04a3048b04670442041d040503e103bc03a4038c03680343032b031302ef02ca02b2029a02760251022c021401f001cb01b3019b01770152013a012200fe00d900c100a90085006d0055003000180000) else (0x1cc0cf94047cc0cbac0cb9c0cb6c09601bbe05b00ddd02d806fd81740b7740b604bee05700bf702b811fa8156e8156c8156a407202d01580a8012e6013b6013e605bae013e6057b6057aa013e6055b6055da05d026ed026812ee81340974a06501a80b404c025802b4812401364092009d2059024e9024811ec812408f4606301980ac048023801a8806402a0130090004ca005aa005ca0559a005ca04d92005ca0499a049d804ee0139602b005cb00d802eb00d802e3809c00f1c02e0079c012007b802400f28016a0059002c600b9802e3003d801ec00b3f03f80fde48efa27df2477f,0x71d070906f506e106cd06b90698067706560635061405f305d205be05aa0596054c05380524051004fc04e804d404c004ac049804770456043503de03bd039c037b035a033902e2029802840270025c024802340220020c01f801e601d401b30192017201510130011000f100de00cc00bb00a80096008300720061003d00180000)))) else (if page < 23 then (if page < 21 then (0xd906af903681ac0d40496d824f6c1afaa093db06aeb8357b419a08ded06e8337741a20cddd066832fa81b40ce066032c095d40da067032c11404ae906c8327a41920c7d9064831f441920c7e606b03381900c70437303581900c7043011b941abca0cdd5066f28327541939a0c9b3051d5828ecc1273609397049e5826c1175609b045cd82341171e08d045e3829c10f8e097043d3825c10f8e08f043cb823c10f46093a3045c9822e8c10f260878b043fb039f7039f5039eb02580afd81ac057bc0d602bda06b015ed035812fb819c04fdc0ce047d2067023f7034819fa819768196c407203501980c8022e6023d6023e606bce023,0x7ac0797075b07460731071c070706f206d006ae068c066a062105d805b6059405720550050704be04a90494047f046a04550440042b0416040103ec03d703b503930371034f032d030b02e902c702a50290027b02660251023c0227021301ff01eb01ca01a90188016701460125010400e300c200ae009a0050003c002800140000) else (if page < 22 then (0x6c4072f1c0ce04f9684ac073e320f2075039b8e057027f28381cb02d813f4e19cc1cb7007802000fa071037014008202dd880d405a028c0692d09581abd00e2e0ea0735e01f008003e81e40ec05802080d7c989ffbf89f7b589e7ab89cfa189c79789ae7f8a067589ee6b89de5789be4d89b62f897e25897604022009002800c004e5e0f20755882a407f03d81980c805602a0088025fc0fc07d83c81d40dafc07c03d41e40e406a7d02f81760b2055026b9c1c6ce865fce465ded07582afbc1da0ebe7063829fbc1ce0c7e9073829fa41ce0c7e5052fa8397b41cbd20e5f207503981c80a2eb051f3828fac1cfca0a3eb072f383976c19609bdd06d826fec1ba0dbdd06d832f7c1ba0dbd7063825f7c1ae0c7d906b825f641ae0c7df06c835fd41abba0d5,0x927090f08ec08c808960873085d083a081507a407650741070f069e0686066e0656063e0626060e05f605de05c605ae0596057e0566051c04f70479043003e7039e0388037003580336031402f202d002ae028c02770262024d023801fc01e701d201bd01a80193017e015c013a011800f600d400b20090006e004c002a00150000) else (0xddc6af049f0307903a81c8023fc067024c0f91c02d813408203c00e804401800bcf05f028012601e8003c41dc0e806682c00e1b14126073cb049807b62035000bc702781267812601e93049005102780467008003b81d80d005801c3f012008003e81e809e04d01e00c005a02000e804401dfc0de067ce04f024c03d9e0c1057828013e09300f47013805c02080ec04001f00e8033f812607ef1077839019e0939a84cc071037813f771b141273509980de04f017f3833c17c0b0057821f300d805c0278134094041016808002200e0065602280d804a01e00c005a02a00d003801800be381c80c805a02a01300240070024d426603f81bc09fbe0cf047cb815c06e035810407c02f016803bc00b0007883b81d00d00584001e20eb06802f81600af04700bb7813c01f7c0a004f824c11c01ef605f02e016e0b204b7903bc1c80cf057828a000fd07d03d01d80bc8003841aa0d00504001c20de06a82800c11703b817c0bb053023811602e8003841bc0d80680282000e106f036c1a00cd0500182000f107603a01a00b0be04f007f903a81cc0da06b028812533071c1ae04fdf06b827f901a80cc05a02b00178010006102f01700a0030010004400bce0c705f02c015e08e01758010006102f01600a0020e1067830413e09a04b023803dc0027803eaa002800c004ce057023c4012004f018008002200c0047883b81ca0d00584400a0030010004401c00cf007281c3c01ca0a0038007a000f907283841ae0b8f2070837c1a809f04975507f03c81ca07e,0x1190116b112c10fd108c10500ff90fd40fb20f8d0f6a0f480f0a0eb20e010de00db10d5b0cea0cc80c8c0c4e0c290beb0ba20b0b0a740a0309c509a30932092108d70866084507fc07b3076a072006e30699063405ea0586053c051b04c504940472042a03ad03570300029d027a0248022701c301870130010e00d20088003f0000))) else (if page < 25 then (if page < 24 then (0xe06271079039c1c97003f81f40e204f02080b402310028010406002d00e804400f1c02e010405a01d00a00476381680adac41a806a03301900a804c02400880097ec45f88c46fc004c379c45bbbc4c3df04f3bb04b7b6c4b783c46b74c453a680cb8dc477ab849fa7449fa2449bb604afb1c4afa681ab6fc447a6849bd484e36484335a042369843b6e843f9204777904538d046f83045f88046ba680abc584ae0e406a675124e86124df8116f2a133f3e135eec357ec71396c7039f4238c955045c12e05701b808203e01800b401c004880140082030016807402200eddc6c502d015b7817c09f1e04f01fc09e04100f806802200eb803c010007f03881b009e041008f4238c81a80cd55025c0ae03700f806002f01680a401c0049c02000fd07c83c81e20ee07203401600a203879037c1a80cf04f824bc81e20ef072033c1452d09580c205f027e082c4126041be050024c11c01ed8e093d5e093039cd426612609202e00f006782000e206e02800c005b33092038e04f,0xbc40b850b210abd0a660a4109c109a9099109790961094909310919090108e908d108b908a108890871085908410829081107f907e107c907b1079907810769075107390721070906f106d906a7068f0677065f0647062f061705ff05e7054004dc04aa0489041803a7037502e8024f020601bd017f0150011400fc00d700310000) else (0x5602a014bc80e106a034419fdc0de05f02c015e0a2050027c11c02e00f4001c80e106f03701a80cf0504001c80e106f03701a80cf0500182b01380900468228019980ac04e024011a00c810009c80d406603228812408a0434782040e004f01800bc054028813c07c022010007402401100700263c10204f017807c022010007c03a0120070026000fe07e03c819e0c105d02800fe04f02080c005a01d008ff01fc0dc0610278104076030016807402200a00480180091d07f01fc0dc061027810407c030016807402200900247007802000e804c0190007e03c81dc0df068033c1820ac050027c0f80700174700f807203001680ac04c02080b403a01a008fc03901800ba05a02b0130025f80de067830417c0a004f82680f802e00f6f033c1820af050027c13401ec940ba04f00e804401ef2070033c1820be04f024811c06001700a003d1007f033c10007f03d01780a804f026010407c03401800b403a01a008803b8019e09f049023c0c002ead20fc07902780f801e8003c81c00cf06082fc1780a004f81c00c004101c80bbc81c20dd06c835019e0c105f028013e092047007a200ba03f81f00e005c027810407603001780b403a0110077e030416207c03800b8027f20f207203841ba0d906a024a000fe07903801a80cf06082f014009f04001fc0f407003001780b4054027813008203b01800b403a01100775638083c01c00a003f81c00de064027cb80fe04f01f00ec06002f016803bf81f40e204f02080c005a01d008803a5803c01800b404600c8003c81c20df067828012404f8002080f8078030014808003201100700333a814409e0118003c81c80e106e835019e0c805002641252e03f813c07c03001780a801d1c04e017007802d0100074034011d8a0da06b01fc0be04fb0038010006102f017009e020008dc010007f03881a009e030008f5836c17c0bc05d82a81353509982fc12e04001fc0dc05e01f00c005e00ebf02000fe07302780fa3c09e02f00f807602000f807401da20cf047df810007f039817807d2c03280f006002d00658010007d030817809e02000e80477817c0a004f826812dbc0be050027c12c08ecc04801b00b805002680c005602000880300170a045012807602d00d003801800bcc035817009e04d025010405a0200088038019dac1fc0f80408106000e106e035c18e0a08003c41c20d806b833c14155009e0110078012aa04400a004f02080c005a01d00880126807401e00e006a023,0x1c2b1c091bcd1b431adf1a6e1a2519dc19c519961967188e17f61737167915c7157d14cb143313d1134712e412981201110e10b8106c0fba0f160e570e010d9e0c430bc30b520ad60a8c0a28099e096c08e1087d080c07c0074f06eb069505fc05b20541051f04d5048b041a03d1038802f1028001e901aa0160010900ca004a0000)) else (if page < 26 then (0xfc06a827c12e09204501f006dfc0fc079033c1820bb05001fc0c204f02080f806002d00e8047f80fe07c030813c08203a01800b403e01d008fe033c0fe07d030813c08203a01800b403a0118003f81f80f2067830414007f030013c08203001680740231107f02000fe07a03901c40dc06402f01580a804f026010406c03001680880220048e046c1fc0cf06081fc0f406e03201780b404f02080f806002f016808803a0110050012000f907903901c20de06e833c1400928f01fc0e406f03201780b405402780f804402000f807402400e0024b01fc07f03d01b80bc05a02a013c09a03e01e00e806002e016808003e01200880300140049604701fc0cf06081fc0f405e02d013c08203e01800bc05a01f00e80440140049604441fc07f03d01b80bc05a02a010407c03c01800bc05a02000f804801c00c00500137012807c03001780b403400e006002ec407f03901bc0c804f0115700f806002e81680a804cfe04001fc0f406e02f010407c03c01c00c00411c03f81f00c806002f016809e04101800b403e01d008802c0092c08e01fc0f807b030017809e04101d00c005a01d00880123807b02d810405a01d008ee02f013c09a04602080c005a01d008802e8810203201780ae054027812007c030016808804001f00900440140049601ec0d603c01800b40192c08e01f408203a01800b805a01e00e8044014005bf04b81fc08003f81e80dc06402d01580a804f02080c005e02d011004801d6a03e81e80dc06b02500b40172c092047022808002e010407c03901800b403a011007002c0091c08d01f408203a016807803a011002dd00f007503901900a802500acb00fe07703501680a803c01800b402400c0050018009f808003e81e80a004d02500f005a01d0064b023807d03d81a80b404101d00c005c02d00f007402200a0030012f80fc04001f40f405501e4700fa05b02080b403a011005cb02000f2070033c1820be05d82800e006001e00d806002e016807803600c005d3819e0c103f81dc0dc06a03201780b4054028013c092041011004801c00a8003c81d80e0067830413c07003000b803d2c03f81dc0d405a02a013009003c01800b402400c0025300fa04f02680b403a011005f903581a80cf05f02ec14009f047007a000f207303801a00cf06082f813c092038018005c01e8003f81f80fa07903b01c20d006783041760a004f81c00c004f020c001d80e5068033c14009e03800b803d4c03e814009a04a016807401900079038419e0c105f028013e09204701c00c001e9601a80a804c024010407803a01c80c005c02d00600280120060025300fa05c028013409402d0066402a013009004101c805401200600247023407d02080e805a01e00e805002200a9501a807402e01580880151a02d00e803c01b009002b801aa0b8050025011006000c58c10006402a010407c03c01c80c004a022010005402401100700323c10204f01780ae03e011008003e01d00d804801c0048e015408202d00e80463c0e004f01800bc054028813c07c02000e80580240110070027b81c80b405401c805c024009be04782380fc03f81f40bc05c026012008203e01d00e405a01d00880380132c03f81dc0e406a02d015009804801e00c005a01200600125c06e01f00c005e0260074b80fe04f01f00c005e02d007002fc81dc0e406082f815e0a9051024811c02ecf057828812408f8003c41dc0e8072035019e0b0f107203501a20cf,0x271826b525ea255324bc23fd22f021d62158207f1f581e581d3e1cc21c6b1c141b7d1ab119f2199b1912182c17d51730163d15d9150d148f142b137912ef121611bf115b105b0f680edd0e2b0dc70d4a0c980bbf0b410add0a38095f08fb087f07f4079d074606e3060a0558050e044203e002ed022e01d7016600dc00a0003c0000) else (0x8e04402000fc079038019e0c105f02ec14009f04d824811c08804001fc0f806102f01680a8050027813008203601800b805a02000f007402a012008802801200600254c0a804c02400480140060027e03c819e0c105f02ec1580a004f827013409004701f009e036017007801800a,0x374016300ff0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1667 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4646 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank) i else 0x100100011004000100008002480000018804410190000002441190020041600160260650
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4647 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4647 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4647 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4647 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4647 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4647 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4647 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4647 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4647 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4647 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4647 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4647 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4647 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4647 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4647 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4647 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4647 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4647 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4647 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4647 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4647 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4647 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4647 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<4647 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<4647 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<4647 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 3, refAt (1664+i.val)<4647 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6RefBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.c6FreshBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1667) : refAt i<4647 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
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
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4647, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1667) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4647, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1667
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ef817580bbe05de05a1850481686194e05a1810f8168613a60aca8286c30840a1b010b0286c123c0a1b01770286c00840a1b014f0286c05440a1b0c330286c0c740a1b0abd0286c0bac0a1b02ef0286c24240a1b0a090286c23fc0a1b021f0286c08d40a1b09050286c26e40a1b08f90286c27940a1b09d30286c279c0a1b05050286c18dc0a1b063b0286c17140a1b08f10286c2b2c0a1b02ff0286c2eec0a1b04690286c32240a1b04a70286c239c0a1b0c6d0286c0e7c0a1b03d90286c114c0a1b0445055240326068200c980678032600d600c9800a80326090600c9863080326192a00c980648143606ba050d85938143603ee050d80ac814361742050d804d814360276050d8192814361832050d861c814361956050d86108143613c2050d811e81436032e050d8504814361372050d814381436132a009281aec325406bb001501aec01ac06bb00cf01aec318406bb034101aec120c06bb035d0286c039c0a1b009b0286c04ec0a1b03090286c0c940a1b00e10286c30640a1b0c390286c30840a1b04c90286c14340b43099302d0c26540b430bf902d0c024c0b4301dd02d0c0a1c163d050d800a81436019e050d861c814361832050d864a8143600d6050d8630814360682050d8241814361372050d80f181436051e050d865a81436194a050d85fc814360126050d8181814361596050d80ae814361932050d80c182b1a09930c210264c08d4099301970264c339409930ac7018e40d760682035d806780d7600d6035d800a80d7608da035d858780d761742035d84c880d76167a035d800c80d7602ba035d819680d760656035d80a180d761842035d818e80d761956035d817680d761a0609e08196c3064065b0c390196c2b2c065b021f0196c03b4065b01830196c26e4065b0ac706624032600be00c9864a80326002a00c9803580326019e00c9863080326068200c9823680326091e00c980bb80326004200c980a78032602a200c9861980326157a00c98484803260192032d801480cb60136032d819280cb61842032d818e80cb60636032d817580cb605da032d858f8323201930c950064c00540193006b0064c033c01930c610064c0d04019309910064c0324065b032d01aec027c06bb00eb01aec0cac06bb030d01aec038406bb0c2101aec0c7406bb02ed01aec0bbc06bb09e101aec323c06bb019701aec126406bb09b901aec141c06bb063901aec18fc06bb0b03021440cb61322032d864a80cb6002a032d803580cb6019e032d863080cb60682032d823b80cb61832032d861c80cb61372032d811a80cb601da032d80cb80cb601e6032d807c80cb61596032d856380cb6197e032d867080cb613c2032d865180cb6199a032d802b80cb60932032d802480cb60a1a032d832180cb60c7a032d8581810a2019300c90196c0cac065b031d0196c0bbc04b70555062a40326183200c9861c80326137200c9862a8032601da00c9817780326159600c9818e80326011600c9802480326065a00c8802fc325400bf0015002fc01ac00bf00cf002fc318400bf0341002fc11e400bf01fd002fc007400bf025b002fc2e8400bf0067002fc026c00bf0325002fc017c06bb0c1901aec30e406bb0c2101aec011c06bb09e101aec08f406bb0ce501aec282406bb02eb018e4096e003a025b80fe8096e08f2025b864a8096e002a025b80358096e019e025b86308096e0682025b82368096e02ee025b80a88096e04b6035d801480d7600ce035d804d80d76064a035d802f80d761842035d818e80d760636035d802180d76008e035d817580d76163e0cc6812dc07f404b70479012dc033c04b7025b01aec027c06bb00eb01aec0cac06bb005d01aec017c06bb00e101aec308406bb031b01aec011c1921025b84c88096e08f2025b860c8096e1872025b84dc8096e046a025b80768096e032e025b86348096e158e025b819480c72040f00cf0103c01ac040f00150103c120c040f04770103c11b4040f0c670103c121c040f0cf70103c1274040f03470103c05ec040f01f30103c33e4040f0cfb0103c33f4040f04890103c0364040f00d50103c1324040f005b0103c0274040f02110103c0ae4040f0b0f0103c3064040f0c390103c30a4040f0207012dc264404b709e5012dc077c04b701d9012dc159404b7035d012d4132616ee04c982438132619f204c980f98132602f604c981a381326093a04c980678132600d604c9800a81326090604c9823b8132608da04c9864a813261a0a04c9804d81326041e04c9815b81326183204c9861c81326185204c981038132603be04c980ec813260aca04c981ae813260b4204c9812d8132609920b9081aec11a406bb037101aec0d641a01025b85bb8096e0906025b81ae8096e0b42025b81f48096e07e2025b85c88096e18be025b852c8096e0cc2025b82e98096e0c32025b82558096e184e025b86438096e1732025b84e08096e0c0a025b81428096e1372025b812d816de046a0a0882d0c2ddc0b43035d02d0c31640b43037502d0c0de40b430cff02d0c168414f9035d81ad80d7606ba05b782db831b20b43036902d0c0d9c0b4305c106364159612fe056585718159612f6056582d0815960b12056582b28341e0b520d0784608341e12860d0784918341e119a0d0784b68341e17860d0784688341e12ea0d07846c8341e12ca0d0784708341e12b20d0784748341e129e0d0784788341e12920d07847c8341e127e0d0784808341e126e0d0784838341e125e0d07855d8341e12520d0784868341e123e0d07848a8341e12320d07848b8341e123a0d0784898341e12220d0784938341e149e0d0785cf8341e036a090a8682c32541a0b00150682c01ac1a0b00cf0682c31841a0b0b770682c121c1a0b0cf90682c07cc1a0b017b0682c0d1c1a0b049d0682c120c1a0b04770682c11b41a0b0b0f0682c2e841a0b0bfb0682c26441a0b04670682c11ac1a0b0c050682c00641a0b08950682c31341a0b0d010682c11d41a0b0c2d0682c015c1a0b01df0682c07641a09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc95003fc01ac00ff0c61003fc120c00ff0477003fc05dc00ff014f003fc054400ff09b9003fc08d400ff00ed003fc065c00ff00ef003fc03e400ff0acb003fc2b1c00ff0ce1003fc328c00ff0057003fc267c00ff0097003fc11f400ff007f005ec01bc017b00bd000740326068200c9810380326098200c9855f80326097200c9825b80326021600c985b68032615fa00c9857b80326019e00c9803580326002a00c9823680326019202ef807480bbe00b602ef805680bbe064e02ef804e80bbe027a02ef815c80bbe061602ef807080bbe161e02ef861080bbe183202ef861c80bbe17fa02ef84c880bbe0a1a02ef85d080bbe167a02ef859380bbe003202ef800f80bbe02ba02ef818e80bbe1956) (ReplayFast.packedGroup 2 0x5df049f0177c130405df0abf0177c12dc05df04b90177c2d8405df059b0177c157c05df05730177c31b405df03b70177c0e7c05df0a350177c0f6405df0b3f0552402f606ba00bd859382e8200ff0015003fc033c00ff0c39003fc306400ff0467003fc264400ff))))
def a0 : List (Nat × Nat) := [(47,0x11c07f01fc0fa06602b013c09004702080f806002d00f8074022006), (63,0x4b02380fe04001fc0cc056028813c09004702080f806002d00e8044012006), (94,0x4702200fe07e01fc0fa06602b014009e048023810407c0300168074022006), (100,0x10007f03f01e40c105d02800fe07d030013c08203e01800b403a011), (259,0x2000fe07e03c819e0c105001fc09e04101800b403a011), (301,0x64a05d027807401e), (375,0x8003c81a00ce06082ec13c08a038019405c01e), (406,0x9603f010007f03e81980ac054028012809003c01800b403a012006002800c004), (430,0x4701fc0fc03f81f40cc05e02b014009e048023810407c0300168074022006), (612,0x2fc14507f02000fe06603201780ac05402780f8044012), (690,0x7e03c813c07c03201840b405902a013004401e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50d01c2c13ec070b04ef01c2c145c070b051b01c2c0e7c070b0aa501c2c1124070b0aaf022840cfe09ca033f826d80cfe09c6033f826e80cfe073e033f855280cfe0892033f85578114205df0acb0177c2b1c05df0ccf0177c0c7c05df0a23050440b26004202c9803f80b2601b602c9806980b2601b202c9803580b26002a02c9823680b26059202ef84c380bbe132202ef866980bbe013600288164c00540593006b0164c033c05930c610164c30cc05930abd0164c2424059301770164c05f40593048f0164c01fc059300db0164c034c059300d90164c0d04059302070164c130405930abf0164c12e4059304b70164c042c05930b6d0164c2bdc059302c90177c27ec05df0a0b0177c283405df0bdf0177c306405df091d0177c0c3405df02ff0177c126405df01dd0177c278405df05730177c340c05df0b330177c10a405df0c090177c11a405df09230177c24ac05df09270177c24c405df0be50177c24cc05df041f0177c0bbc04b502c9800a80b2600d602c9806780b2618c202c9861980b26157a02c9848480b26040e02c9826080b26157e02c9825b80b26029602c980a880b26029e02c980bb80b2602fa02c9824780b2600fe02c9806d80b2601aa02c9806980b2601b202c9824480b26068202c9825c80b26021602c985b680b2615fa02c9857b80b2608da02c984dc80b26046a02c9807680b26032e02c9807980b2601ee02c9816f80b26067e02c984c780b26140e02c9861c80b26194202c984f080b26013602c980e680b26065602c9818680b2608e202c9824b80b2603ba02c9817680b26038602c9858780b26063e02c9818280b2608ea02c9825780b2605b602c9816480e1600620385800480e16074e038581d980e160702038581c280e6e148a039b852480e6e09d6039b827480e6e07520b3881c2c11ec070b0c6d01c2c0f1c070b05b301c2c177c070b05bf01c2c16b4070b039f01c2c0e34070b035701c2c0e14073503c7859980f1e160603c7853e80f1e151a0c1481c0c28e407030a3501c040ece0b8603b382e380ece09da03b382d780ece0aae03b3858180ece06ae037a81d3c096c074f056101d3c154c074f054f01d3c1544074f039f01d3c0ecc074f03a701e340cfe002a033f803580cfe019e033f863080cfe0682033f826080cfe157e033f824180cfe08ee033f823680cfe1596033f856380cfe08d2033f865f80cfe18ea033f84f080cfe1442033f851180cfe063e033f819f8160e060a058381838160e0932058382538160e0192058380748160e14ee058385c58160e0a3e058385b88160e0a5e058382938160e1652058382138160e07ce05838532831ba01d304b70074c12e401d3050d0074c188c01d3066b0074c178c01d306790074c0e7c01d30c6d0074c114c01d303d90074c1114154900c9826080326157e00c9825b80326097200c985b0803260aee00c982b1803260b3a00c982d380326073e00c986368032608a600c981ec80326088a0aa4803fc0d0400ff0207003fc130400ff0abf003fc12e400ff04b7003fc042c00ff0b6d003fc2bf400ff00cf003fc01ac00ff0015003fc11b400ff00c9003fc121c00ff007f0074c03a40b07005b02c1c0c9c0b07009d02c1c04f40b0700e102c1c2c3c0b070c2102c1c30640b070c3902c1c26440b07058302c2c2e840b0b0b3d02c2c2c9c0b0b001902c2c007c0b0b015d02c2c0c740b0b0cab02c2c0bac0b0b0a0902c2c329c0b0b021f02c2c274c1595058381a08160e00fe058381938160e1842058384b68160e15be058384b48160e00d6058382368160e002a0583802d8160e161e058384c88160e0572058385fe8160e019e0583804e8160e18720583860c8160e0616058380568160e00d2058380648160e040e058382608160e157e0583825c8160e096e058380858160e16da0583857e8160e091e058380bb8160e0042058380a78160e02a20583818e8160e0962058381758160e1412058385cb8160e043e0583811a8160e1372058384f28160e0922058384e98160e13ce058385658160e05fe058382348160e1912058382538160e017a058382648160e0772058382b78160e0aae058385238160e1492058385c58160e09f20583859d8160e0a22058385608160e0722045282b7c2edc0adf091d02b7c2ea40adf093b02b7c19340adf094102b7c25241285055782868155e1606055785968155e150e055785308155e14fa0557854a8155e081e0557860a8155e18de0557851c8155e153a0c6c8264c130409930abf0264c12dc099304b90264c2d840993056f0264c160c099305850264c155c0993039f0264c31b4099304530264c0f64099304450552402f608f20c68803fc032400ff0487003fc0d0400ff0207003fc130400ff0abf003fc12e400ff04b7003fc042c00ff0b6d003fc2bf400ff0af7003fc033c00ff006b003fc005400ff0c61003fc325400ff005f003fc01fc017b009b005ec04ec017b0325005ec3064017b0c39005ec3084017b00bd0264c0d74099301f70264c0564099309e10264c32ac0993018d0264c065c09930ccb04dc402f6184200bd80bb802f6029e00bd80a8802f6063a00bd8264802f605d600bd8176802f6163e09b8803fc081c00ff04c1003fc2afc00ff04b7003fc2bdc00ff0afd003fc2db400ff04b9003fc042c00ff005f003fc325400ff0015003fc01ac00ff00cf003fc318400ff00c9003fc121c00ff0341003fc11b400ff0b0f003fc264400ff00bd003fc123c00ff017d003fc05dc00ff0021003fc053c00ff0151003fc01fc0b43009f02d0c03ac0b4300b102d0c0cac0b43030d02d0c03840b430c2102d0c0c740b430c8f02d0c0bb40b43049902d0c27840b43019702d0c340c0b4309b902d0c11a40b430c8902d0c2f7c0b43091d02d0c0bbc0b43057302d0c2ccc0b43042902d0c30240b43092302d0c107c0b43092b02d0c249c0b43093302d0c2f941261057385ef815ce123a0573849d815ce0c9e057385f5815ce1246057385cf8249a0a1b0b330286c2c0c0851) (ReplayFast.packedGroup 3 0x2ef850480bbe0ade02ef810f80bbe159602ef823480bbe099202ef82ab80bbe148e02ef852480bbe171602ef828280bbe09f202ef859d80bbe0a2202ef856080bbe072204528164c081c059304c10164c2afc059304b70164c052c059301510164c053c059301770164c05f40593048f0164c01fc059300db0164c0364059303410164c12e40593010b0164c2db405930afd0164c2bdc059300cf0164c01ac059300150164c11b4059302c90177c016c05df03270177c027405df02730177c0c2c05df0b0f0177c306405df0c390177c264405df09b90177c08d405df00ed0177c065c05df02ef01c2c277c070b0a0901c2c1294070b028701c2c0bac070b030301c2c1264070b033f01c2c11bc070b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c9810380b26098202c9855f80b26097202c9825b80b26021602c9857e80b26019e02c9800a80b26091e02c980be80b26059202ef84f280bbe092202ef84da80bbe13a202ef84e980bbe136602ef84f380bbe192a02ef84b680bbe013a02ef818580bbe15be02ef861c80bbe198202ef817f80bbe12d202ef825880bbe05d602ef825380bbe172e) (ReplayFast.packedGroup 0 0x2c9803f80b2601b602c9806980b2601b202c9824480b260682))))
def a1 : List (Nat × Nat) := [(63,0x8003f81f80f206082800fe07d030013c08203e01800b403a011), (94,0x47820405e01f008804001f00e804801c009), (100,0x8003c81d80d0067030413c08a03981c005c01e), (116,0x71c2000f207603701a00c1050027c12408a03981c00c002e), (356,0x8003f81f80f206082800fe07d030014409e04101800b403a011), (415,0x4001e40ea068031c18209e03800b803c013), (448,0x31c17c0a004f826810e01e), (646,0x10007903841b80d0050027c124060), (683,0x8003c81c20d4068031c17c0a004f8248114060), (697,0x1c006503001680ac054)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf0175c318405d7097f0175c2b8c05d7097b0175c2dec05d704c10175c2afc05d704b90175c25b405d70a090175c278405d709750175c129405d7008f0175c125c05d7004b0175c259405d70a670175c2d3405d70c2d0175c256405d704a70175c126405d7094f0175c0f9c05d709130175c2f3405d7091d0175c2ea405d702eb0177c143405df093b0177c19cc05df09410177c2524128502eb82c480bae0b2e02eb8604829f2059304690164c263c059300150164c11e4059300430164c337c05930b9b0164c276c059300650164c28240593008f000940326040e00c9826080326157e00c9825c80326096e00c980858032615fa00c9806780326002a00c981a080326059200c9806480bae136a02eb84e880bae13a602eb84d980bae192a02eb802d80bae013a02eb818580bae174202eb861c80bae198202eb800c80bae05d602ef856580bbe043e0a088064c0b240193007f0064c036c019300d30064c0364019304890064c0d04019302070064c130401930abf0064c12e4019304b70064c042c01930b6d0064c2bf401930af70064c033c0193006b0064c00540193046d0064c032405df005b0177c027405df013d0177c0ae405df030b0177c2c3c05df0ba10177c306405df0c390177c2ff405df09910177c11ac05df00190177c057405df0b890177c0cb405df0cab0177c277405df09df0177c26e405df0bf70177c08d405df0a090177c129405df02870177c0bac05df03030177c126405df00e90177c0bb405df0c090177c143405df092b0177c297c05df090b0177c2ec405df02ef0183c247c060f09190183c244c060f0a550183c0fe4060f0b030183c29f4060f05090183c0dd406f502ef849280bbe125202ef849880bbe124602ef85f280bbe14ea09328176c13ec05db04ef0176c145c05db051b0176c0e7c05db0b1b0552403a6067e00e98270803a609ca00e98271803a609be00e9852f803a607f20c6e8064c01fc019300db0064c034c019300d90064c01ac019300150064c11b4019300c90074c261c01d309910074c2d0c01d30cd30074c026c005100c9800a8032600d600c980678032618c200c9816480326068200c9810380326098200c9855f80326097200c9825b80326021600c985b68032615ee00c98064803a613f600e984d7803a6141600e98506803a6183200e9804d803a6061a00e985d0803a6060e00e9800c803a605da00e9868182782019300150064c01ac019300cf0064c3184019302c90064c01fc019300db0064c034c019300d90064c1224019302070064c130401930abf0064c12e4019304b70064c042c01930b6d0064c2bdc019300c90074c03a405df098f0177c281c05df0c390177c026c05df01cd0177c0aec05df01430177c2e8405df0bfd0177c11ac05df0b270177c057405df0b890177c32ac05df0d030177c278405df04970177c077405df02ed0177c070c05df04750177c0e0405df037b0177c2a2c05df0a7d0177c294405df05b10177c172c05df0a5d0177c0e7c163500e98103803a600fe00e98244803a601b200e98069803a601b600e98164803a6019200e9800a803a600d600e98067803a618c200e981a0803a6098200e9855f803a6097200e9825b803a6021600e985b6803a615fa00e9857b803a6070a00e981c7803a6137200e98177803a601da00e980cb803a6093600e98593803a603ee00e98565803a6187600e985d0803a613c200e98234803a6061200e98510803a6060e00e98182803a6094e00e9824c803a601d20391852380e46148a0c1481c7c033c071f006b01c7c0054071f046d01c7c2d94071f015d066240bbe040e02ef826080bbe157e02ef857b80bbe15fa02ef800a80bbe00d602ef806780bbe18c202ef81c280bbe00fe02ef824480bbe01b202ef806980bbe01b602ef816480bbe019202ef81a080bbe097202ef825b80bbe021602ef85b680bbe137202ef807680bbe032e02ef856580bbe08d202ef800c80bbe197e02ef861d80bbe174202ef84f080bbe061202ef819280bbe144202ef851180bbe060e02ef818280bbe063e02ef825380bbe093202ef825480bbe01d202ef853b80bbe171602ef828f80bbe0a5e02ef829380bbe08a602ef81fd80bbe07f20c6e8074c12e401d300e90177c297c05df090b0177c2ec405df09150177c247405df02ef01c7c0e3c0723093b01c8c194c07230beb01c8c248c07230b9f049340e3e14be038f848580e3e1762038f850180e3e1812038f849580e3e071e0391848f80e4612320391848980e4614aa039181fc80e4614fa039182f980e4606ea039181c0831b2071f092501c7c2fd4071f093101c7c29d4071f0be5049940bbe0c8602ef832580bbe0c8e02ef831e80bbe07f20c6e8064c00540193006b0064c033c01930c610064c0d04019304c10064c2afc019304b90064c12dc0193010b0064c2db401930afd0064c2bdc0193046d0064c2d840193038f0064c0e14019302ef0064c2c9c01930b9d0064c056401930c3b0064c2e8401930b650064c026c019302710064c0c24019309b90064c0cb401930ccf0064c08d4019304690064c282401930a210064c164c019305630064c161c0193059d0064c169c019303070064c31b4019304a70064c0f4c019300c901c8c0fe418dd038f806780e3e002a038f823d80e3e1872038f82aa80e3e0aba038f82a780e3e0136038f815d80e3e1742038f85fe80e3e08d6038f82b080e3e073e038f858d80e3e154a038f822280e3e071e03968177c005405df006b0177c033c05df0c610177c0d0405df010b0177c11b405df02ef01c8c26e40723038501c8c2d940723015d066240e16144a0385817580e1605da0385850480e16047a09e08177c005405df006b0177c033c05df0c610177c0d0405df02350177c03b405df01970177c2b2c05df0ac70177c11a405df00190177c32fc05df0c3b0177c2e8405df09e10177c0c9405df0a230177c15dc05df05630177c169c05df031f0177c0e7c05df0c6d0177c12a405df0a3b0177c28d40729) (ReplayFast.packedGroup 3 0x4c10164c2afc059304b90164c12dc0593010b0164c2db405930af70164c26e4059300ed0164c065c059302c90175c2b2c05d70a070175c179405d705cf0175c278405d704970175c29f405d70a8b0175c2a1c165902c9826080b26157e02c985b680b2602ee02c984dc80b2603d202c980cb80b26046a02c9825b80b26029602c980a780b26004202c9824780b2616f602c9857e80b2615ee02c9825c80b26019e02c9803580b2608ee02c9823480b26059202eb817580bbe13b602ef833e80bbe0b5202ef82fc80bbe0cc202ef867180bbe160602ef863680bbe185a02ef851c80bbe146a02ef823a80dfa05d700150175c120c05d704770175c11b405d704690175c31d405d7098f0175c01ac05d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6830177c19c405df05ed0177c0bac05df04690177c340c05df09e10177c125c05df0a7d0177c2a2c05df0a87059640bae096e02eb825c80bae18ea02eb863680bae07ae02eb81e980bae07b202eb853e80bae18de02eb855280bae07ba02eb820780bae087603e68164c05dc0593048f0164c00540593006b0164c033c05930c610164c2dec0593) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xabf0164c12e4059304b70164c042c05930b6d0164c2bdc059304830164c11dc0593046d0164c123c0593017d0164c05dc059302c90177c127c05df09fb0177c196c05df) (ReplayFast.packedGroup 0 0x59300150164c01ac059300cf0164c318405930b7b0164c13040593))))))
def a2 : List (Nat × Nat) := [(100,0x4001fc0fc079030414007f03e818009e04101800b403a011), (116,0x4001e40ea063830413c07003000b803c013), (356,0x23810007e03c819c0a003f81f00c0054028813c0820300168074022004), (373,0x71c1e40f107203841a80d00560288138092048022809800c), (374,0x3c81d40e0063830417c08e038018005c013), (450,0x7f03e81ec0cc06402b0150044012)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ef0193c27ec064f09af0193c3064064f009b0193c084c064f0ba10193c30a4064f00190193c0764064f0d0304f040bbe002a02ef803580bbe019e02ef863080bbe098202ef855f80bbe096e02ef857b80bbe15fa02ef85b680bbe097202ef808580bbe019202ef80f980bbe02f602ef81a380bbe093a02ef817780c9e060e0327851280c9e140e0327851180c9e15960327807680c9e1372032780ef80c9e18520327810780c9e066e032785d080c9e167a031e8183c1274060f00cf0183c01ac060f00150183c0b24060f0c390183c084c060f0c290183c077c060f01d90183c340c13c102c980bd80b26093a02c9800a80b26159602c9810f80b2601da02c9850480b26137202c9809180b26051202c9824680b2603be02c9809b80b2604320c288064c07cc0193017b0064c0d1c0193049d0064c033c0193006b0064c0054019301e10064c305c01930b1d0064c083c019302110064c084c01930ba10064c318401930c950064c00640193015d0196402b6040e00ad8260802b6157e00ad825c802b6096e00ad8085802b615fa00ad857b802b6019200ad85bd802b612fe00ad8571802b612f600ad805680b26139e02c984da80b2613a202c984e980b26136602c985db80b260cb202c982e680b260ba202c9863880b2612da02c9844e80b26123a02c984a180b26119a02c9844180b2612ea02c985d480b2612ca02c9849e80b2612b202c984a380b26129e02c984a880b26129202c985c080b26129602c9849f80b2607b202c985cf80b26110a02c9849280b26111202c9848f80b26111a02c9848b80b26112a02c9848880b26114202c9855d80b26115602c9848380b26116e02c9848080b26118602c9847c80b2611a202c9847880b2611b202c9847482382015b02070056c0324015b0b7b0056c1304015b0abf0056c12e4015b04b70056c042c015b0b6d0056c2bf4015b0af70056c033c015b006b0056c0054015b046d0056c0b24015b005b0056c02b4060f03270183c0164060f009d0183c04f4060f0b0f0183c3064060f0c390183c2644060f039b0183c2e84060f0c030183c11ac060f0b3d0183c2c9c060f001d0183c0064060f001f0183c0574060f08950183c3134060f03a70183c0c1c07530a2501d4c288c0753031901d4c0374063d03a7829080e9e0a2603a7827a80e9e0a0203a7858180e9e077a03a7860980e9e06f603a7851c80e9e151a03a7863680e9e06e60a7c8183c2b2c060f030701d3c087c074f00ed01d3c2784074f0a0901d3c26e4074f028901d3c1234074f01db009b40e6e0972039b825b80e6e0216039b85b680e6e15fa039b857b80e6e002a039b824180e6e08ee039b823680e6e091e039b80be80e6e02ee039b801080e6e02a2039b80a580e6e1372039b811a80e6e01da039b80cb80e6e073603a784ef80e9e0cfa03a7834580e9e0bf203a7833080e9e0d2a03a7856580e9e08d202ea81cdc2824073704a501cdc0e4407370acb01cdc14c40737052901cdc144c073704f501cdc2a94073703d101cdc2abc07370ab301cdc31bc07370b7501cdc31140737039f01cdc03641689039184c680e4608d20391804780e4613c2039180258004a059304c10164c2afc05930af70164c033c0593006b0164c0054059304770164c3184059302c901c8c264c072309b101c8c135407230bf901c8c015c072309f1062d40b26002a02c9803580b26019e02c9863080b2616f602c9826080b26157e02c9825c80b26096e02c9808580b2616da02c9857b80b260592039181ba80e4613f60391860c80e460cb60391833880e460136039185d080e4618060391823580e46003a0391800c80e46003e0391844a80e46189a0391818380e460c4e0391858180e4613c2039181de80e46092e0391860980e46151a0a7c81bac0b2406eb001501bac01ac06eb00cf01bac318406eb0b7b01bac130406eb0abf01bac12e406eb04b701bac042c06eb0b6d01bac0bbc06eb037501c8c281c0723067d01c8c1a2c0723066101c8c2b2c072300ed01c8c26e40723048d01c8c31bc07230a6101c8c297c072303cf01c8c109c07230b2d01c8c2a3c14f90375826080dd6157e0375825c80dd6096e037585b680dd60216037585bd80dd6002a0375803580dd6019e0375863080dd6060e0375858980dd6112a0375857e80dd615ee0375824180dd608ee0375823680dd613c20375824b80dd619b6037581ba80e4615960391810f80e4601da0391867280e461412039184dc80e46094a0391809180e4605120391824680e4603b60391853480e4618e60391861680e46181a0391809b80e4608ea0391802380e4608d60391813f80e46189a0391813680e460902039181aa80e460722039b853e80e6e151a039b854580dfa072304b701c8c12e407230a7301c8c174c07230b2501c8c0f6418d9038f853e80e3e08320c0881bac12dc06eb04b901bac179406eb05cf01bac17ac06eb0a7d01bac0f3c06eb0a8b01bac2a1c06eb0c0901bac31bc06eb0a6d059640c1e03060307868180c1e15960307824680c1e0bca030782e780c1e0bd60307863780c1e14c20307852f80c1e079e0307859680c1e084e03078547829f205df097f0177c2b8c05df097b0177c25cc05df09690177c2dec05df04c10177c2afc05df0b6d0177c2bf405df0af70177c12dc05df04b90177c11a405df01310177c276c05df0a030177c1a2c05df05f90177c198405df0b970177c250c05df0c6d0177c248c05df09490177c0f4c05df093f0177c242c05df0b9f0177c2ec405df09270177c247412290131800c804c6174201318138804c602e60131804d804c6131e0131800a804c600d601318067804c618c201318260804c6157e013185b6804c615fa0131857b804c6026202ef84dc80bbe024a02ef85bc80bbe13c202ef811e80bbe19ca02ef850480bbe094a02ef866a80bbe051202ef8047809b20263098f0098c130402630abf0098c2bf402630af70098c08d4026301970098c339402630a090098c2784026301310177c07dc02d1) (ReplayFast.packedGroup 3 0x2ef857e80bbe16da02ef825c80bbe021602ef806480bbe16f602ef80f980bbe02f602ef81a380bbe093a02ef806780bbe00d602ef800a80bbe08da02ef817780c9e00b60327804e80c9e04220327858780c9e17420327860c80c9e18720327861480c9e08d60327859e80c9e00320327800f80c9e03be0327863180c9e18ca032784dc80c9e09120327811a80c9e01da0327856580c9e13be0327829480c9e09ea0327828080c9e0a1e0327850480c9e094a0327855280c9e07b20327855980c9e156a0327863680c9e071a03928177c07cc05df017b0177c0d1c05df049d0177c130405df0abf0177c12e405df04b70177c042c05df0b6d0177c2bdc05df00cf0177c01ac05df00150177c318405df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc9824e80326068e00c980bd8032603e600c9806480c9e064e032d817780cb613ca032d864a80cb604220c288193c1274064f00cf0193c01ac064f00150193c120c064f046d0193c2644064f09950193c2d0c064f04d50193c2c74064f00290193c0764064f009b0193c2c7c064f00930193c2864012d02ef826080bbe157e02ef825b80bbe15ee) (ReplayFast.packedGroup 1 0x2b600d600ad8103802b6098200ad855f802b6097200ad825b802b615ee00ad857e802b616da00ad8085802b6015a))))
def a3 : List (Nat × Nat) := [(86,0x10007f03f01e40c105001fc09e04101800b403a011), (152,0x47019c07f03901900a8050027810406002d00e8044016004), (356,0x10007203301900c205e02a013c09002d011008003a012008802800c004), (375,0x1fc0fc07903380fe06102a013c0820300168074022004), (387,0x2000e406603201840bc05602a013c09004101800b403a012008802800c004), (442,0x23810007e03c819c0a003f81f00c806002a013c0820300168074022004), (455,0x8003f01e40e106d03501980c7050027012405c), (456,0xa904280e406b02b015009402d00e803801800b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f101d3c23a4074f08e101d3c2364074f03a701d4c2ba40753044301d4c115c0753045301d4c128c075303a1021a40e9e153e03a7855080e9e12aa03a7856280e9e140a03a7865780e9e119a03a7846080e9e11a20bc28064c123c019300ad0064c2d6c019300cf0064c005401930af70064c2afc019304c10064c0324074f049f01d3c282c074f0a0d01d3c3064074f067501d3c197c074f030d01d3c30dc074f0b2d01d3c10a4074f0c4301d3c1264074f068f01d3c0d2405fd00c9805680326130a00c9857280326130200c984bd8032613ae00c984b68032612ea00c984b28032612b200c984a780326068e00c9848e80326175200c9806480e9e0cee03a7849d80e9e128603a784a482502019301790064c05dc019309b90064c0be4019300ed0064c08d401930af70064c2afc019304c10064c054c019300ad0064c261401930ae50064c26040193097b0064c275c0193096d0064c25d4019309650064c124c019300150064c01ac019300cf0064c3184019303470064c247401930ba90064c24f4019300210064c05f40193048f0064c2d6c019304830064c11dc01930c370064c2ccc01930b2d0064c10a4019309230064c29f4019304990064c103c01930c2d0064c244c019300c901d3c081c074f033701d3c1284074f0a0101d3c2b2c074f046501d3c0e6c074f03a701d4c294c07530a9b01d4c242c07530ae901d4c2ec40753094501d4c24640753093f01d4c247c0753093701d4c24bc125103a7820780e9e152a03a7854880e9e130a03a7857280e9e130203a784bd80e9e12ea03a784b280e9e12b203a784a780e9e16b603a7806780e9e00d603a7800a80e9e090603a784a180e9e188603a7863780e9e064e03a784a480e9e128e03a7820480e9e14ca03a7825380e9e087e03a7822080e9e127e03a784a680e9e088603a7855180e9e157203a7849b80e9e12ae03a781fa80e9e168203a7863680e9e125e03a784b180e9e190a03a781e080e9e078603a781d080e9e06b203a7849480e9e12e203a7861280e9e123e03a784be80e9e123203a784bb80e9e121a03a781a480e9e157603a7848380e9e178203a7847f80e9e008a03a7829c80e9e0af203a782b680e9e01a20c3481cdc298414b5033784c280cde15ca033784c080cde12f6033784b680cde12ea033784b280cde12b20337850480cde08f6033782fa80cde0bde033785c780cde12860337863780cde128e0337853280cde12a20337822b80cde12960337825380cde153e04408103c2594040f04830103c1294040f02870103c07cc040f0a530103c2a64040f090b0103c2ba4040f0bb10103c2514040f09190103c24fc040f091f0103c24dc040f092f04944032615ee00c9855f80326098200c980a68032602ae00c984eb80326004200c980bb8032602fa00c9824780326015a00c9800a80326131e00c980648081e040e0337819b80e6e09420a0881a3c2454068f0bcd01a3c2ec416d10337800a80cde015a0337824780cde02fa033780bb80cde00420337857b80cde157e0337826080cde02ae033780a680cde040e0337823480cde13ae033784ea80cde0926033785ad80cde019e0337803580cde09060337823b80cde186e0337859980cde165a0337821480cde14fa0337824c80cde15260337854880cde081e0337861680cde12260337802480cde0086033784cf80cde179a0337817980cde123a033785d480cde127a0337819680cde15520337825380cde087e0337862180cde08820337804a80cde08860337855180cde061a033781fa80cde18da0337818080cde0606033781ad80cde059a05aa8196c2d6c065b04930196c2ccc065b0a7d0196c2bdc065b0abf0196c1304065b0c370196c10a4065b040f0196c2a4c065b0b2d0196c2614065b0ae50196c2604065b097b0196c275c065b096d0196c25d4065b03270196c1694065b0caf032440c9e12ca032784a180c9e18de032784a380c9e14ca032784a680c9e15d2032784ab80c9e1546032784b380c9e12c2032785c78115a040f04690103c2bdc040f0abf0103c1304040f04930103c2d6c040f00cf0103c120c040f04a50103c0a1c040f008f0103c0254040f0b4d0103c09dc040f00490103c010c040f0ccf0103c12c4040f02070193c17a4064f06570193c1914064f05990193c31b4064f03b90193c0d6c19650207857b8081e157e020782608081e130a020785728081e1302020784bd8081e13ae020784b68081e12ea020782498081e16b60207861b8081e1666020785968081e08520207853e8081e081e020784898081e179a0207848e8081e17520207849e8081e03e6020785548081e0b4a020786578192203e7096500f9c250c03e70c6f00f9c110403e7094700f9c299403e7094d00f9c2ba403e7095700f9c2a8403e7096700f9c258403e70b8f022b4032608d200c984c780326015a00c984c28032615ca00c984c08032612f600c984eb8032612da00c984ba8032612ca00c984ac80326129e00c9857b80326157e00c9826080326029a00c980a98032602ae00c9824980326004200c980bc8032602fa00c982478032616b600c9800a8032607da00c981f780326019201f38504807ce094201f380f98081e0bd20207833b8081e1276020786368081e1286020781e58081e1292020784858081e1282020785d88081e17520207848e8245203e70b5b00f9c033c03e7006b00f9c11dc03e70b3300f9c2cb403e7042900f9c29f403e70a6100f9c126403e70a9500f9c2cac03e70a5b00f9c30b403e70c6f00f9c28e403e7004300f9c2c5c0b4900c9857b80326157e00c982608032607de00c981f68032608d200c9806780326090600c9814380326011e00c9804a80326169a00c9813b8032608ea00c9802480326008600c9866780326096200c98064807ce0b3201f38322807ce0772037a8064c2bdc01930abf0064c1304019303ed0064c124c01930b5b0064c2ccc01930b2d0064c29f401930a610064c2cac01930c6f0064c2aa4019305a50064c32bc0c91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c101d9c2afc076704b901d9c2a1c07670a8b059640ea6130a03a9857280ea6130203a984bd80ea612e603a984b480ea613b603a984ff80ea6140603a9834680ea6173e03a985cb80ea6128603a984a4824fa074f0c3701d3c10a4074f049901d3c2cb4074f0b3301d3c248c074f047701d3c25b4074f09e101d3c25d4074f049701d3c0134074f004701d3c2594074f041901d3c29f4074f095901d3c295c074f0a4f01d3c29bc074f040101d3c253c074f094301d3c242c074f094901d3c251c074f093f01d3c2534074f093701d3c255c074f095b01d3c24bc074f096701d3c24a4074f096101d3c247c074f091701d3c2444074f0abb01d3c241c074f090101d3c2f04074f08f901d3c23fc074f) (ReplayFast.packedGroup 2 0x1d9c00540767006b01d9c033c07670c6101d9c0d1c0767091d01d9c2ea40767093d01d9c05e40767017d01d9c123c0767098501d9c2b940767098101d9c25ec07670b5b01d9c11dc07670b3301d9c248c0767092701d9c0ea4076709e101d9c125c076701dd01d9c29f407670c2d01d9c0e9c0767))))
def a4 : List (Nat × Nat) := [(100,0x4702000fe07e03c81820a003e81800ae054028813c0820300168074022004), (249,0x3aa1c042000fc07903a81c80d906a034019e0cc05601c00d8064), (259,0xea870112a89342000fc07903641a80d006783300fa070035819009002d), (403,0xea870108003c81d80e607203641a80d006783300e0064), (406,0x38084001fc0fc07903b01cc0e1068030414007e03801900c0057027810407401e), (411,0xe0216208003f81f80f206c83501a00cf06602b00fc07203801a80cc064), (419,0x34d014409e011), (461,0x1cc0d906b031c10c046), (467,0x76a38085482000fe07e03c81c20d0067830414009203901c00c806002b015009e0480208074036012), (468,0xd8a0fe03f01cc0c8056), (473,0x15208e04001fc0fc07903841820a003f01f40c806002b01500a204f02080b403a011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f82288097e12c6025f82358097e0782025f81e18097e078a025f84b88097e1742025f86128097e12fa025f81718097e12ee025f81a48097e05ae025f85b28097e15ce025f80638097e0746062e8103c0a3c040f0c6f0103c2994040f0a610103c122c040f0af70103c2afc040f04c10103c120c040f0207012fc097c07bb093d01eec23c407bb0ba901eec23e407bb091d01eec240407bb091501eec241c07bb090d055d40ece051e03b384ec80ece13aa03b3806780ece00d603b3800a80ece090603b3809180ece195603b3860680ece028603b3800e80ece003603b3800c80ece012a03b3856580ece011a03b380288013a066f00cf019bc0054066f047b019bc17d4066f0c39019bc2e3c066f009b019bc0fd4066f046b05d04097e051e025f800a8097e0906025f823b8097e08da025f86398097e13b2025f84eb8097e019e025f80358097e1412025f810f8097e04be0337804a80cde0136033780a180cde17f60337865a82b2a04bf09d7012fc282404bf0235012fc087c04bf0af7012fc2afc04bf04c1012fc276404bf0483012fc11b404bf0481012fc304404bf0acb012fc119404bf001b012fc2d3c04bf015f012fc097c066f0bad019bc252c066f0a9f019bc2a84066f0955019bc1104066f0c6d019bc2eac066f0355019bc259c066f03f3019bc115c12c1025f84ec8097e1596025f82328097e11d2025f84708097e11b2025f85dd8097e12ca025f857b8097e157e025f82608097e12ae025f84ad8097e12ce025f84aa8097e12c2025f85518097e0886025f84668097e18da025f81fa8097e11a2025f81ac8097e190a025f85e18097e1182025f84738097e01ae0cd68103c250c040f09650103c2564040f09470103c07cc040f09510103c2a7c1295015384918054e130a015385728054e1302015384bd8054e13ae015384b68054e12ea015384b28054e12b2015384a78054e1286015384a48054e127e0153849b8054e125e015384948054e123e015386378054e14ca015385308054e09160153857b8054e157e015382608054e16b6015382418054e1372015384898054e046a015385e68054e12320153848e8054e121a015385d48054e15760153849e8054e120e015384a38054e040e015384808054e129a015384a88054e066e0153847c8054e12ae015384ad8054e0942015385888054e11e2015384b18054e12ce015384aa8054e064e015384748054e1776015384b88054e12c2015385518054e156e015384708054e12fa015381fa8054e08a2015385df8054e12ee015382358054e190a015381d08054e11ae0153816b8054e1742015384738054e00ee0153812f8054e0492015385a980912019300ad0064c261401930ae50064c26040193097b0064c033c0193006b0064c00540193046d0064c05f4019301770064c05e4019300210064c0d1c0193091d0064c2ea4019300c900a9c016c02a701c900a9c016402a7009d00a9c069402a7030b00a9c2c3c02a70c1900a9c054c0767067701d9c19fc0767093b01d9c250c0767096d01d9c25040767097501d9c25240767096501d9c2564129d015380678054e1832015384dc8054e05f2015380cb8054e01da0153811a8054e1872015385d48054e127a015382478054e130a015385728054e1302015384bd8054e16b6015385998054e1246015384938054e02a603b381d480ece12da03b384ba80ece12ca03b384ac80ece129e03b381d980f76098203dd855f80f76097203dd825b80f7615fa03dd808580f76029603dd850480f76072203dd856580f7613ba03dd829680f76173e03dd84a180f761292093e81d9c0ea40767048f01d9c2ccc0767098501d9c2b940767098101d9c25ec07670b5b01d9c11dc0767015501d9c053407670c3701d9c10a40767049901d9c0bc407670a5701d9c14b40767041901d9c125c13c102f1861b80bc6085202f1824c80bc6165a02f184b680bc612ea02f184b280bc612b202f184a780bc6166602f1823b80bc6128602f1862180bc6128e02f184a480bc6129a02f1849f80bc612ae02f184ad80bc6126e02f185cf80bc612ce02f1849880bc613ba02f1824b80bc612c202f1849580bc6074e02f1820c80bc607fe02f180e180bc614de02f1817880ece141203b384aa80ece094203b3822180ece08ae03b385b380ece094603b381d0810d202a7048f00a9c2ccc02a70c3900a9c306402a7097b00a9c124c02a709d700a9c2bdc02a70a7d00a9c25b402a70abf00a9c25d402a704c100a9c259402a7015500a9c054c07670c3701d9c2cb40767042901d9c2cac0767091301d9c081c07670a0901d9c1284076703b301eec294c07bb0a9b01eec242c07bb0ae901eec2ec407bb094501eec246407bb093f01eec247c07bb093701eec24bc125103b3825080ece092603b3853e80ece152603b3824c80ece092a03b384bd80ece13ae03b384b680ece12ea03b384ec80ece13aa03b3861c80ece183203b3824180ece128603b3862180ece064e03b384a380ece094e03b384a680ece012a03b384ab80ece12c603b384b880ece12fa03b384bb80ece069203b3816b80ece060603b380cf80ece05e603b384cb80ece01160aca8064c05e4019301770064c05f40193048f0064c02b401930b5b0064c033c0193006b0064c0054019304830064c11dc0193046d0064c3184019300c901d9c0ecc07bb049f01eec27ec07bb068501eec306407bb067501eec17c407bb065f01eec0c3407bb03c701eec30dc07bb04c101eec2afc07bb04b901eec12dc07bb02eb01eec2a2c07bb010b01eec11a407bb0a7d01eec340c07bb049704f040f1e0cbe03c7833a80f1e141a03c7850580f1e093e03c785ad80f1e165a03c7821480f1e188603c7824c80f1e0d1e03c781a480bfa0767034701d9c247407670ba901d9c05e40767017701d9c261407670ae501d9c26040767097b01d9c26e40767019701d9c0ecc078f067701e3c19fc078f093b01e3c250c078f096d01e3c2504078f097501e3c2524078f096501e3c2564129d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4950001c2d6c000709d90001c2274000700cf0001c01ac000700950001c024c000704810001c30440007047d0001c07cc0007093d0001c2ea40007091d0001c24540007090d0001c2aec000709070001c2404000708f90001c23c4000708e90001c2eec000708e10001c2364000700350001c2334000708d10001c230c000708b70001c22ac000708a10001c225400070c050001c300c00070b4f0001c019c000700410001c057c000700030060c01c4018900358238800d6154600358526800d60bee0035829d800d6088200358594800d6005e003581e1800d6074a05bc8001c11f40007006b0001c22ac00070bc90001c2284000708a90001c22540007002f0001c2c4c0007006f0001c000c006b00350060c0304007900c584ec8031616b600c5803580316159600c5812f803160a7600c582fe80316000600c5801a80316018a003c812fc276404bf0acb012fc119404bf08cd012fc31b404bf08d1012fc0d5404bf0359012fc2f0c04bf0c85012fc230404bf08e7012fc035c192d01f38241807ce051e01f3800a807ce019e01f38049807ce08fa01f3804a807ce090201f38250807ce18de01f38532807ce14c201f38561807ce128601f3824a807ce16b601f38249807ce14fa01f3857b807ce157e01f38260807ce130a01f38572807ce130201f384bd807ce13ae01f384b6807ce12ea01f38035807ce08da01f384a3807ce03e6025f81938097e129a025f821f8097e156e025f84ab8097e07ea) (ReplayFast.packedGroup 1 0x1c2bdc00070abf0001c130400070c6f0001c2984000703370001c0a3c00070a650001c2b0c000704710001c0054000704830001c11dc0007046d0001c31cc0007))))
def a5 : List (Nat × Nat) := [(1,0x25810007f03f01f00f207203781b20d406803301940c104d02600fc07d038019c0c805c02b814009e04d02080c005a01d00d8054022004), (100,0x10007f03f01e40c105001f40c0054028813c0820300168074022004), (169,0x8003f81f80f807903901bc0d906a03401980ca06081f80fa070032015c0a805002781300820300168074022004), (259,0x1d502000fc07903901bc0d906a03401980ca04d02480fa07003501980c805c02b81500a004f026810406002d0110074022004), (303,0x5d011704782040cf06502a814409a04902300bc057020808804001d00d8038014004), (376,0x1da8e026c50b105682a410007f03f01e40e4070834019e0c105002480fa07203801900c005e02b015009e04a024010404401d), (411,0xfe07903901bc0d0067832818c07e0380140082030016808c03a011), (473,0xcc04d01f40d605c02b814009e04d02080c005a02200e806c022004), (483,0x2f810007f03f01e40de06802800fc07d032818008203c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1824c80346188600d184a180346000600d180678034600d600d1800a8034608ee00d182368034618c200d186168034608ea00d1806880976040e025d849e80976128e025d80a980976161e025d85d0809760016025d823580976003a025d858b814e202a7098500a9c2b9402a7098100a9c0c2402a70153012ec25b404bb0a25012ec288404bb0699012ec0d2406090207823a8081e1752020785f38081e123a020784998081e122a020780268081e008e020784868081e1576020784838081e1202020785e08081e11f20207847f8081e11e2020784748081e11c20207846c8081e03e6020782b38081e1182020784668081e11a20bc280f9c0ee406f9015384bd8054e12ea015384b28054e12b2015384a68054e12a2015384ab8054e12b6015384b18054e12ce015384b88054e12c2015384be8054e12ee015381a48054e02a601f38143807ce12aa01f3854f807ce088601f384a5807ce08ae01f385b3807ce04ba01f381d0810d202a7030900a9c026c02a7048300a9c025402a7030300a9c120402a704b100a9c335402a7095500a9c110c086d00d1859980346124600d184c28034615ca00d184c08034612f600d185ad80346121600d184dc80346176200d180cb80346122a00d1848e80346175200d1849380346127a00d181d480e9a018304290060c126401830b330060c02b401830b5b0060c2cb401830c430060c248c018300030060c0324018309850060c2b94018309810060c25ec018300150060c11dc018304190060c31bc01830a790060c125c01830a930060c2a440183048b0060c29840183092b0060c0cdc01830bd50060c2ed4018309350060c25340183093d0060c255c018309630060c030401a3005b0068c072401a3013d0068c2fec01a30ba10068c2c9c01a300190068c058c01a30cab0068c244c01a309b90068c2f3401a302350068c03b401a301970068c247401a30acb0068c249c01a309df017840306000600c1806480306015a00c184c28030615ca00c184c08030612f600c185ad80306019e00c1803580306002a00c1823b8030618c200c1861680306018200d181478034601a20153800d8054e0032015380b18054e1596015386558054e0306015381878054e018a03a68068c0a3c01a300cf0068c01ac01a300150068c120c01a30ba10068c2d3c01a3009b0068c0c2401a301230068c025401a300c50068c25b401a309e10068c25c401a302fb0068c25f401a309770068c0d2401a303030068c031c05e500c5851280316144203008060c2ccc018309230060c261401830ae50060c26040183097b0060c2d6c018309130060c26e401830bcd0060c065c0183091d0060c0e9c018303a904934000e0192000380568000e130a000385728000e1302000384bd8000e16b6000380678000e00d60003800a8000e08da000382498000e13ae000384ec8000e15ee000384b68000e113a0003855f8000e12ea000382608000e12ca0003861b8000e1662000384918000e14fa0003801a8000e1656000380018030600b600c1804e80306027a00c185878030617f600c185d080306187200c1823380306003200c1800f8030602c600c1856580306195600c1807680306137200c1824580306001600c180068030618de00c182a5803060c2200c1855380306155a00c1831580306073a00c181d580e2a006b03f7001ac31f4006b0687001ac2a64006b0a9b001ac2a74006b05ef001ac0d2c006b0ae9001ac2334006b0945001ac24fc006b0937001ac24bc006b0929001ac247c006b0af1001ac2aec006b0907001ac2404006b08f9001ac23c4006b08e9001ac2384006b08d9001ac2344006b08c3001ac22dc006b08ab001ac2284006b0895001ac300c006b02b7001ac2bbc006b02a1001ac0a7c006b094b001ac2554006b095b05d64000e015a000385ad8000e09260003857b8000e157e000382608000e186e000385988000e14fa000384918000e130a000385728000e1302000384bd8000e13ae000384b68000e12ea000384b28000e13b20003844e8000e13aa000380648000e019e000380358000e002a000382418000e08ee000385968000e0852000385958000e0932000385498000e17f2000386168000e00060035854c800d615360035854e800d60bde00358574800d6119a003584a2800d6127e0035849b800d6125e00358494800d6123e00358578800d6157600358483800d612020035847c800d611e200358474800d611c20035846c800d611a200358461800d6116e00358455800d611420035844a800d6180a00358601800d6013600358055800d6056e00358184800d6006a00c1825580306069600c181458030615de00c1804a80306060600c1815080306053e00c1806380306141200c1817e80bca006b0aff001ac24b4006b0935001ac24f4006b0aa9001ac2a9c006b0a99001ac1a1c006b0b29001ac115c006b039f001ac0e84006b04a9001ac18ac006b0611001ac2e54006b00d7001ac03440659000385ad8000e09260003853e8000e152a000385488000e0932000384c28000e15ca000384c08000e12f6000384eb8000e12da000384ba8000e12ca0003857b8000e157e000382608000e13b2000380358000e002a000384a18000e1886000386378000e0916000382048000e000600358255800d6069600358145800d6006a00c180608031615de00c5859e8031602c20b4e8060c0054018302b70060c0afc01830ba10060c058c1949003581a5800d60956003584ac800d6019e0035800a800d6137200358489800d601da003585e6800d6123a003585d4800d6127a003584a3800d6129a003584a8800d612b6003585ab800d615de0035815b800d60576003585fd800d617420035861c800d600320aca8001c31bc00070a610001c2bdc00070abf0001c1304000709850001c2b94000709810001c25ec000709d70001c25b4000709750001c2d6c000700150001c054c000703370001c0ecc000702070001c000c006b009b001ac050c006b0ba1001ac058c1949) (ReplayFast.packedGroup 3 0x4c10068c2afc01a304b90068c298401a30a870068c31bc01a3040f053e40306085200c1859680306166600c1806480306015a00c185ad8030600d600c1800a8030608da00c1806080346149e00d1824680346081e00d1853580346186200d1853e80346150e00d1819b8034601a2025d802d80976161e025d85fd809761742025d823580976003a025d800c80976003e025d81fa8097604ba02d7800580b5e137202d7807680b5e159602d7828180b5e09ee0b36812ec2d6c04bb0539012ec150404bb03bd062440346015a00d1806480346085200d180608034614d600d185968034616b600d1859980346081e00d1853e80346150e00d1819b80346151200d1852780346186200d1853780346091a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69825c801a616da00698545801a614fa0069824b801a6151e00698213801a614c200698637801a6121600698246801a61762006984dc801a6122a006980cb801a6123a00698493801a60752006984f0801a6134e006984d2801a618c200698273801a600d200d1800e8018201830b330060c02b401830b5b0060c2cb4018304290060c030401a3) (ReplayFast.packedGroup 0 0x698599801a61246006985ad801a609360069861b801a6160600698260801a6157e))))
def a6 : List (Nat × Nat) := [(1,0x4001fc0fc07903841820a003e81900c005702a013c0820300168074022004), (26,0xe8025510983f81c20d4068833c0fc07d028013c0820300168074022004), (52,0x8003f81e40e4070837c1a00a003f01900c005602a013c07802000e8044018004), (96,0x2000fe07e03c81c80e106f03401820a003e81c00c806002a013c0820300168074022004), (98,0x5f01f807d03981b00b803c), (169,0x38b84442000fe07e03e01e40ec072034019e0ca06403040fc07d038017009204101e00c005a00c), (249,0x6f03041760a004f826812c01e), (259,0x1bb01fc0de06d030414009603f008803a01b)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf001ac01ac006b0477001ac00d401830a4f0060c030402a7090b00a9c24ac02a70a7900a9c24cc02a701dd00a9c32fc02a70c2d00a9c2c4c02a7047500a9c27d402a709f300a9c011c02a7010500a9c05bc02a7059900a9c315c02a70b530312400d6002a00358489800d603c600358652800d6024200358499800d614f20035801a824aa00ef0657003bc11dc00ef0499003bc106c00ef0077020b404a617020129855f804a6098201298255804a60696012985ab82e0a0183093b0060c19d4018306770060c250c018309850060c2b94018309810060c25ec0183067f0060c25b4018309750060c2594018309590060c253c018309490060c250401830ba90060c2474018309150060c2ec401830a4f0060c242c018301010060c2fbc018309470060c254401830b810060c2afc018304c10060c2d6c018306570060c124c01830a7d0060c0f6c0183048d0060c148c0183089d0060c17a4018305e70060c23340183090d0060c2aec018309070060c2404018308f90060c23c4018308e90060c2384018308d90060c2344018308c30060c22dc018308ab0060c2284018308950060c2eec0183094d0060c255c018309670060c256c018300cf0060c0054018304830060c11dc0183046d0060c258401830b8f0060c0304025300950094c129c025302870094c0f9c025309550094c31d402530a3d0094c2a7c02530a270094c296c07e900c184b080306020200c181ed8030618e200c1844180306110e00c1844780306180a00c182f48030616b600c1803580306002a00c1823b8030608da00c1824080306014a00c1858980306111600c1823280306000e00c18060804a60b3201298030804a603f60129801b804a6008a01298000804a600ba01298322804a608fe01298244804a601ae01298597804a6190a06248060c0f6c018304790060c0d64018303730060c0dec018303550060c0f0401830a7105b3401860b32006180fd80186006e00608052c1234014b04830052c11a4014b008f0052c31d4014b09550052c10ec07cd0077849d801de0cea0077833b801de1286007784c2801de15ca007784c0801de12f60077833f801de12da007784ba801de12ca007784ac801de129e007784a4801de1282007785d4801de123a0077848a801de176200778527801de1216007785f7801de128e007784a8801de17020077855f801de0982007781ed801de0156007784a6801de12ae007784b3801de12b6007782f4801de019e0077800a801de093200778549801de14de0077812e801de02a6007784b0801de171e0077822b801de16ce00778215801de0862007781cf801de154a007784a5801de0c1a00778312801de094a0077821b801de16a60077803b80296090200a4801ac2754006b00cf001ac01ac006b0015001ac120c006b0477001ac11b4006b0c73001ac244c006b01e3001ac0a3c006b0ca5001ac32d4006b0bf9001ac30b4006b0417001ac0254006b0093001ac057c006b04c7001ac11d4006b0481001ac1034006b025f001ac12c4006b02cf001ac0c04006b0303001ac0b341991000380648000e015a000385ad8000e019e000380358000e002a0003823b8000e00060035824f800d613f6003584d5800d6135e00358295800d618320035832f800d601360035804e800d6061a003585fd800d6174200358235800d6003a0035800c800d6003e003582d1800d61a0600358314800d61606003581de800d6078e003581bd800d618fa0035823a800d6098200358616800d6157e003580ee800d615ee09e08001c0324000700ad0001c2d6c000704770001c000c006b00c1001ac04a4006b0a57001ac2964006b0a99001ac2a6c006b0aff001ac14b4006b0b01001ac248c006b089d001ac2594006b00350150c2ba4054304c10150c251405430abf0150c24fc054304b90150c2e7c054304970150c0774071d012984c2804a615ca012984c0804a612f6012985ad804a600d60129800a804a6090601298236804a612860129814f804a614e60129853a804a614aa01298528804a617a20129828a804a60cc6012982ea804a61662012982ec804a612560129848e804a612da012981f4804a617aa012985d4804a612ea01298260804a607fa0129849e804a612ca0129855f804a60956012984a3804a612b20129825c804a6096e0129857e804a616da012984a6804a6129e012984a8804a60216012984ad804a61292012984a5804a6127e0129854f804a607b201298557804a615660129849c804a612aa01298636804a6126601298143804a6025202a1823480a8603ba02a1822080a86159602a1822a80a8601da02a181cf80a86137202a1830d80a86003e0c0c814fc250c053f0b5b014fc248c053f0c7d014fc1304053f0abf014fc12e4053f0b6d014fc297c053f090b014fc31bc053f0bb1014fc29b4053f0915014fc3024053f091d014fc29f4053f0927014fc125c01a100c1800180306015a00c1823b80306166600c1806080a7e14ae029f854c80a7e1536029f857f80a7e1602029f84b280a7e15d2029f84a280a7e127e029f849b80a7e173e029f849880a7e092e029f80ee80a7e1256029f820c80a7e0852029f85428109a018300030060c0324018300ad0060c033c0183006b0060c0054018304830060c11dc018300690060c10a4018300c1014fc1264053f04ab014fc0d2c053f028b014fc0974053f0bfb014fc2e84053f0b3d014fc0074053f0019014fc007c053f0aef014fc0ae4053f0317014fc0aec053f0c2d014fc0c0c053f0095014fc3354053f0cdb014fc031c1985025d8145809760696025d825580976019e025d803580976002a025d82418097608ee025d802d809760136025d815b809760612025d8616809761872025d804a8097615de025d8062809760606025d815080976053e025d82588097619b6025d8063809761412025d817e80bca01a309850068c2b9401a309810068c25ec01a303a90068c2e7c01a3096d0068c24fc01a309750068c252401a309650068c2564129d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5e9001ac179c006b08cd001ac24ec006b0675001ac19dc006b0943001ac2614006b0ae5001ac2604006b097b001ac19fc006b096d001ac25d4006b0965001ac2564006b094f001ac2524006b0941001ac2ea4006b091d001ac2454006b090d001ac2aec006b0907001ac2404006b08f9001ac23c4006b08e9001ac2384006b08d9001ac2344006b08c3001ac22dc006b08ab001ac2284006b0895001ac3014006b0c03001ac01dc006b0bef001ac251c006b094d001ac256c006b0951001ac2f34006b0bb1001ac0adc006b0129001ac0c24006b0173001ac04ec006b009b001ac016c006b002b001ac019c006b0bbb001ac2e04006b0abf001ac1304006b0935001ac2f54006b0be7001ac195c006b) (ReplayFast.packedGroup 2 0x14b048d0052c120c014b04690052c029402a70c7500a9c025402a704a701f340306019e00c1803580306002a00c182418030608ee00c182368030618e600c184898030603c600c1814780306196a00c1861680306012a00c184458030608ea00c1824080d52006b00ad001ac0324006b0003001ac2d6c006b0523001ac2274006b))))
def a7 : List (Nat × Nat) := [(1,0x10007f03f01e40e106082800fa06002a013c0820300168074022004), (26,0x2000fe07e03c81bc0d006082800fa06002a013c0820300168074022004), (48,0x8f03f81c009e03f01800ae04f010006801c007), (59,0x8884001fc0fc07903801ba0d006081f80fa060028013c082030016807402200e), (82,0x4d412c07883701a00cd065027012003c01800b401800b), (96,0x93041414c09604701980ca04701f409e04101800b403a011), (104,0x36289941fc0f203f01900b4056), (148,0x13509984982480b801f40e2050027810406002d), (302,0x2220fc03f01f40e206402e014009e04101800b403a011), (335,0x10007f03c81c80e106a034414007e03201580a804f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d0068c007c01a30c170068c162c01a3061b0068c084401a30c570068c11d41859006180f080186069a00618638801861106006180bd80186093a006184c28018615ca006184c08018612f6006185ad80186019e0061803580186002a0061823b8018612460061803080346005600d1802d80346013600d1809d80346041e00d186308034617f200d1861680346183200d1861c80346185200d1810280346113a00d182388034608ea00d185938034603ea00d180f78034603e200d180b28034602be00d1824a80346195600d180608034615fe00d1849380346128600d1848e80346122a00d185e680346121a00d185d880346122600d1855d80346149e00d1848380346121600d1848080346138600d180db80346037200d1847c80346177a00d184788034611d200d185dd8034611c200d1846c80346019200d184a68034612ae00d184b18034601a200d7803c8035e11a200d784668035e154200d785518035e0bf600d785748035e12da00d784ba8259201a309850068c2b9401a309810068c25dc01a306990068c25f401a3097104b640326176a00c984a380326171a00c9849e82f9a00f308c3003cc2f0c00f308b7003cc230400f308ab003cc2f2400f30c57003cc228400f308a9003cc239c00f30895003cc0eb400f3088d003cc0dbc00f30889003cc11cc00f30361003cc0d8c00f30885003cc23dc00f3007900004030601a200c185cf80306128600c1849f80306153200c1854d80306160200c184a28030612ca0ae88030c078400c3034d0030c05ec00c309850030c2b9400c309810030c25ec00c30b5b0030c033c00c3006b0030c005400c304770030c2e8400c30c030030c2c9c00c3001d0030c007c00c308950030c305c00c302110030c084c00c30c610030c30b400c30c190030c30e400c3089d0030c11d400c308a10030c22ac00c308b70030c00d400c309430030c01dc00c308cd0030c0184018308f30060c23ec018309030060c242401830abd0060c243c018309170060c247c018309290060c24bc01830ba70060c24dc018309750060c24fc018309650060c25240183095904a7401de0ace0077862b816e200c308eb0030c238c00c308db0030c230c00c308d10030c235400c308d90030c231c00c308e10030c230400c308ed0030c315c11cd003582d2800d618ae062a8001c02b400070b5b0001c01ac000700150001c11b400070003001ac2644006b0993001ac26dc006b0b43001ac132c006b04d1001ac1364006b04d3001ac00a4006b0b6f001ac250c006b005b001ac2fe4006b0499001ac0774006b00d1001ac2bdc006b0abf001ac1304006b0c37063b4000e015a000384c28000e15ca000385ad8000e019e000380358000e09060003823b8000e000600358348800d60d020035834d800d612fe00358349800d60cce00358300800d60bfe0035829a800d612da003584c1800d6128600358466800d6113a003584bc800d612e2003584b1800d612ae003585d5800d6129a003585d6800d6128e0035849e800d617520035848e800d6122a003585e6800d6068e00358486800d617620035855d800d6170200358483800d6157e00358480800d609820035847c800d6186e0035863e800d611e200358596800d6085200358474800d6092a00358621800d6093200358470800d60d3a00358561800d611b200358468800d611860035845b800d6115600358450800d6112a00358601800d600b60035815b800d617f200358616800d600c20035801a801de18de00778618801de165600778205801de15120206801ac11c4006b0693001ac199c006b0c7d001ac1a6c006b096d001ac2614006b0ae5001ac25fc006b0983001ac25e4006b0971001ac2f2c006b0601001ac1024006b0a65001ac1534006b002f001ac00d40c61006185c080186157e00618260801860956006181a78018616ae0b82801ac2584006b0b8f001ac1144006b03c3001ac0f14006b03a1001ac31fc0745000380568000e130a000385728000e1302000384bd8000e16b6000380648000e0006003582f4800d60cee0035832b800d60cea003582f3800d60a460035833f800d61276003584a1800d6119a0035844e800d612da003585f7800d6128e003584ba800d6129a003584b2800d612ae003584ad800d612b2003584b3800d6129e003584a8800d61292003584a0800d617520035848e800d6122a003585e6800d6121a003585d8800d61576003585c0800d6120e0035855f800d6120200358260800d611f200358478800d611d200358470800d611b200358468800d611860035845b800d6115600358450800d6112a00358601800d6056e00358094800d612c200358640800d6015a00358001800d60cee0035849d800d617de0035833a800d61286003584a3800d6130a00358572800d61302003584bd800d60cfe003584b6800d612ea003584b2800d612b2003584a8800d6129e003584a4800d61282003585d4800d6123a0035848a800d61762003585c0800d6157e00358260800d60bd2003584a6800d612ae003584b3800d60192003584ad800d6179a003585ad800d60a460035844e800d60bce00358466800d6121a0035855d800d6120e00358480800d611f200358478800d611d200358470800d611b200358468800d611860035845b800d6115600358450800d6112a00358601800d6056e00358094800d612c2003585c7800d602760035804d800d600b600358015800d600ce00358638800d6110600358443800d6111e00358602800d617760035849a800d617aa003585f3800d60cae00358067800d600d60035800a800d608ee00358236800d600ee0035801a801860936006181f580186168e006185c8801860b320061806080186149e0061848580186014a00618589801861116006180038018600c200d784958035e14f200d784998035e03ba00d78023830b200c304650030c166400c301010030c018401af0037006bc011401af0001006bc017401af0645006bc11fc01af0489006bc035c165d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd1856580346195600d180198034601da00d184dc80346001600d1800680346006200d1805d80346172200d1853f803460a8e00d18303803460756036c805dc2d6c017705a5005dc159c01770579005dc15b401770c87005dc1224017703bb005dc0384017700bb02be4018603c2006181a68018602f60061824e80186130a00618572801861302006184bd8018600d6006180308034614b200d185398034614ea00d18331803460cbe00d184a18034612da00d184ba8034612ca00d184ac80346129e00d184a480346127e00d180688035e174200d781078035e185200d780f78035e03e200d784998035e125600d7849c82f5201a301e10068c0d3401a300cf0068c01ac01a304770068c2c9c01a3) (ReplayFast.packedGroup 2 0x18603c2006181a68018602f6006185ad80186019e0061803580186002a006182368018600c200d1824d8034607e200d185a380346182e00d1810a80346041e00d1810880346042600d1810c80346161e00d185fd80346174200d186308034617f200d1860c80346187200d1823380346003a00d1800c80346003e00d180b18034608e2))))
def a8 : List (Nat × Nat) := [(1,0x2000fe07e03c81820a0030015009e04101800b403a011), (26,0x1fc0e506f033c1820a004d01f805c01e), (48,0x7f03c819e0c105001f80fa06102a013c0820300168074022004), (59,0x1fc0de06783041460a004d01f805c01e), (60,0x16e8a56236117084c20c0f906f036019e0c1050026812804600f006001c008), (93,0x14007f03c81dc0c104f023810007e02080f006a03001700a004001e), (96,0x1b141fc0f203f01900b4056), (100,0x1c584ca0e406a01840be04f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b0001c0054000700030003c12d4000f04c30003c2bd4000f0b150003c12e4000f04b70003c2bdc000f0afd0003c2db4000f04bd0003c12ec000f0af30003c042c000f014b0003c049c000f012d0003c04bc000f0ba10003c016c000f009b0003c3184000f0c950003c3064000f0c390003c001c014b009d0052c135c163d009d85658027601da09b88003c0054000f00cf0003c000c000f04b50003c2c54000f04c30003c12dc000f0af50003c12ec000f014b0003c2e84000f009b0003c3064000f005b0003c3254000f04bd0003c04bc000f012d0003c049c000f01590003c056c000f04b90003c042c000f010d0003c2bcc000f0b6d0003c2bf4000f0af70003c001c013b0079004ec0bbc06e90079826a82c7a000f00150003c033c000f0ba10003c026c000f0c390003c3064000f005b0003c3254000f006b0003c3184000f03250003c02ac000f03410003c0d74000f03850003c0c7c000f0cd10003c034c000f00db0003c334c196d000380678000e00d60003800a8000e015a000385ad8000e130a000385728000e1302000384bd8000e0006000784f28001e0922000784e88001e1366000784f18001e13ce000785db8001e192a000783328001e0cba000782eb8001e12da0007848e8001e013a000781088001e0616000784a18001e12ea000785d48001e12ca0007849e8001e12b2000784a38001e129a000784a88001e12ae000784ad8001e12c6000784b38001e12e2000784be8001e0052000784aa8001e153e000784a58001e15fa0007855f8001e098200078003801e60caa007980bd801e6069a02048014c0a1c00530cd501804001e186e0007863e8001e18f2000785968001e19e2000784bb8001e06920007817f8001e094e000781458001e050e000784b08001e12aa000785c78001e08a60007854f8001e08ae000781d08001e094600078532810d2000700ad0001c01ac000700150001c11b4000700030003c001c005309910014c264c00530b430014c136400530029003cc078400f3005b05fc4001e0006000780bd8001e093a000780568001e130a000785728001e16b6000780678001e00d60007800a8001e08ee000780308001e0d220007834d8001e12fe000783498001e0cce000783008001e0bfe0007829a8001e12da000784c18001e1286000784668001e113a000784bc8001e12e2000784b18001e12ae000784a68001e175a000785da8001e128e000780648001e127a000785d48001e17ce0007848e8001e122a000785e68001e121a000785d88001e1576000785c08001e120e0007855f8001e1202000782608001e11f2000784788001e11d2000784708001e11b2000784688001e1186000785e18001e116e000784558001e11420007844a8001e180a000786018001e00b6000780558001e0276000781078001e000e00798614801e6185a00798104801e600f200a5806e8029606a200a581a98029607e200a585c8802960d3a00a5806880296118200a5848580296008e00a580da80296126600a5853c824aa000f017b0003c2d6c000f05350003c2274000f05ff0003c1804000f08cd0003c1a44000f06930003c250c000f069b0003c25b4000f09850003c2b94000f097f0003c260c000f09790003c25c4000f09630003c255c000f094d0003c251c000f093d0003c2ea4000f091d0003c2454000f090d0003c2aec000f09070003c2404000f08f90003c23c4000f08e90003c2384000f08d90003c2344000f08c30003c22dc000f08ab0003c2284000f08950003c300c000f020f0003c0454000f009b0003c2eb4000f0bb10003c2e04000f0abf0003c1304000f0bcd0003c2f9c000f06670003c0324000f0bb50003c2eac000f00cf0003c01ac000f00150003c120c000f04770003c11b4000f04990003c077c000f01d90003c244c000f09330003c293c000f0a790003c0f6c000f090b0003c24ac000f01010003c06d4000f0b190003c0d4c000f06970003c3204000f0b8f0003c0294000f0b130003c001c01af0113006bc128c01af0457006bc114401af04a7006bc10ec01af039f006bc025401af0955006bc02240c59007980bd801e6015a007985ad801e60a6a0079844e801e60bfe00798300801e6119a00798348801e60d26007984a1801e60d36007984b6801e6130a00798572801e612fe007984c1801e612f2007984b8801e612c6007984ab801e6129a007984a3801e6127a007985d4801e6123a0079848a801e6121a0079855d801e6120e00798480801e611f200798478801e611d200798470801e611b200798468801e611860079845b801e6115600798450801e6112a00798601801e6041e0079809d801e601560079802d801e6005600798033801e6180a007985dd801e6177a007985d6801e61762007985c0801e6157e00798260801e6179a00798333801e6019200798638801e611060079824e801e6019e00798035801e6002a0079823b801e61852007985fc801e6185a00798104801e601ba007981a8801e606a600798238801e608ea0079824a801e60d3a0079834b801e6171e00798068801e61216007984e1801e60372007984de801e60a9a0079803c8035e075a00d781b78035e08f200d782398017201a306670068c1a4c01a306970068c320401a30a4f0068c10bc01a309130068c115c01a304510068c129c01a3039f0068c0e8401a301370068c18b401a306130068c05841729006180bd80186093a006180678018600d60061800a80186069a006180f08018600c200d1826080346157e00d1825c80346096e00d1857b8034616da00d180858034601a200d785d08035e00b600d7804d8035e027600d781078035e061200d786308035e183200d786148035e03de00d780ac8035e195600d784dc8035e032e00d784f08035e144a00d7851080c1201a3034d0068c05ec01a300cf0068c01ac01a300150068c2c9c01a300190068c057401a30c170068c084401a302130068c086401a30c610068c306401a30c390068c32ac01a30acb0068c03b41371) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5b80108016e02aa005b80ab8016e00d6005b82368016e002a005b85878016e02f2005b80bb8016e1372005b80768016e014a005b80678016e1872005b823b8016e185a005b823a8016e01ee005b86308016e119a005b85c78016e00b600ad84c4802b608ca00ad8027802b618da00ad8243802b6188e00ad81f0802b6015a00c9848980326123200c9848680326157600c9848380326120200c9847c8032611e200c9847480326177600c984708032611ce00c9846c8032618ae00c9846880326178608c08056c05f4015b09610056c0554015b00210056c05dc015b048f0056c000c015b04130056c10f4015b040d0056c2d9c015b0cb90056c12c4015b03c3062040296002a00a5806780296187200a580358029618c200a5823b8029601b600a585ae80296017a00a5866e802960652031c802dc05f400b70961002dc005400b700cf002dc30e400b70477002dc01ac00b70c2d002dc2fe400b70157002dc055400b70179002dc05dc00b7048f002dc318400b70003002dc12cc00b70483002dc328c00b7009d002dc337c00b7099f002dc012400b70095002dc337400b704a7002dc338400b70b67002dc122400b700d9002dc035400b7039f002dc32f40c29000784eb8001e12da0007856f8001e09260007863c8001e165a0007820a8001e0822000786378001e14fa000785328001e1716000785bf8001e127e000784a48001e129e000784ac8001e12d6000784b08001e16b20b408001c033c0007) (ReplayFast.packedGroup 1 0x5b80be8016e12c2005b84918016e1276005b85f58016e126e005b84978016e1252005b848f8016e068e005b848e8016e16fe005b80018016e0966))))
def a9 : List (Nat × Nat) := [(1,0x4001fc0fc079028009e04101800b403a011), (3,0x35789942000fd07903901c20de06a034019e0c105001c00ae041), (20,0x5f02580fc03e81d00d605c01e00c005a00c), (45,0x9c025811c08804001fc0f207203801bc0db06a033c1820a205002000fe06403001700b4054028813c0820300168074022004), (48,0x7f03f01e40c105001f80fa06102a013c0820300168074022004), (60,0x3f00f806a03301680ac005), (78,0x6402a0130090022009002800c004), (82,0x12c08e04081fc08003f81f00dc06002f017009e04101800b403e01d0088038012004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5860d8278200b70477002dc01ac00b700cf002dc30b400b70179002dc05dc00b709b9002dc065c00b700ed002dc11b400b70015002dc2c3c00b70157002dc055400b7048f002dc04bc00b70923002dc008400b7017d002dc318400b70003002dc12cc00b70c39002dc016c014b03f10052c0564014b00db0052c2d74014b00470052c02f4014b0cdd0052c0ca4014b03190052c288c014b0cb70052c2784014b04a50052c0294024f0aa70093c2aa4024f0457058440296159200a5800180296096600a580aa8029608ee00a5800a8029600d600a5806780296187200a580ac8029616ba00a5866e8029602ae00a5806d80296004200a5863080296017a00a5819480296063200a585118029612da00a5861680296008600a5856580296000a00a580528049e07e2012782478049e02ee012780bc8049e025e012781a38049e123a012785d48049e02fa012784a18049e02be0127861b8049e1276012785f58049e12820127849b8049e1292012784978049e129e0127857c8049e12a6012784948049e12b2012785ff8049e123e012784b28049e12c2012784ba8049e024e0c0a80afc28c402bf0b8700afc2e2c02bf0b7f00afc2a9402bf092900afc24fc02bf0bff00afc247c02bf096100afc2d9c02bf043d006440566091e015980bb8056602f20159809780566068e0159848e8056602a60159849d8056617d60159849b8056616fe0159849780566172201598494805660ab60159846080566123e015984668056617860159848b8056611a20159846c8056611c2015984748056611e20159847c80566120201598483805661576015984868056612220159848c82da202a70c3700a9c108416d5012f852a804be14a2012f8599804be1226012f8485804be1276012f85d8804be17d6012f848c804be126e012f848f804be124a012f8496804be1262012f849c82baa00b7006b002dc11b400b70015002dc2c3c00b7017d002dc123c00b70003002dc12cc00b70477002dc016c025f03430097c04bc02a70a5700a9c2a9c02a70aa900a9c2aac02a70b0900a9c2ca402a703c300a9c0f1402a70b8b00a9c0e8402a7046300a9c118402a70a9300a9c29f402a7041d00a9c301c02a70b0500a9c100c02a7060f00a9c00240a91012f806e804be1246012f800a804be019e012f861c804be08ee012f8035804be185a012f80bc804be02ee012f84dc804be032e012f8076804be02ae012f80aa804be0042012f8630804be0006012f8259804be025e0153806b8054e16ba015380238054e017a0153866e8054e13c2015381948054e144603188097c250c025f00dd0097c0054025f00cf0097c30e4025f04770097c01ac025f0c2d0097c0a54025f00ed0097c0d1c025f091d0097c2ea4025f01770097c05f4025f048f0097c3184025f00030097c12cc025f04830097c2754025f09d70097c001c025f096d0097c24ec025f0adf0097c2fac025f09410097c25a4025f09370097c2dfc025f09490097c2574025f092f0097c253c025f09530097c24a4025f09590097c257c025f091f0097c2594025f096b0097c25d4025f09610097c302c025f01270097c04b4025f00950097c129c025f02910097c04a4025f04a50097c111c15f1012d823a804b601ee012d8076804b6133e012d8565804b6009e012d8232804b6000a012d8046804b601a2012d855182552025304a70094c0a44025304570094c12940253042b057c4049e13aa0127800a8049e019e0127861c8049e02ae012780aa8049e0042012780bb8049e02fa012782478049e00d6012786308049e09660127823b8049e19be012785ae8049e017a012785658049e19ba012781948049e000a0127818c8049e05b2012784a58049e088e012782158049e01920127821e8115a00b70015002dc033c00b70c39002dc11dc00b7006b002dc30b400b70475002dc05e400b70177002dc26e400b700ed002dc11b400b70b0f002dc055c00b70155002dc008400b7017d002dc123c00b70c61002dc000c00b704b3002dc029400b7005b0093c035c024f0aa70093c2aa4024f0aab0093c2c1c024f04570093c2ca4024f03f30093c0f04024f03c30093c2e2c024f03a10093c0dec024f04610093c15ac024f058f0093c1044024f00090093c2cb4024f0a7d0093c100c0a6d00d781a38035e123a00d784918035e124e00d7823a8035e02f200d780bb8035e137200d780cb8035e01da00d785d48035e02fa00d782478035e128600d780568035e127600d785f58035e128200d7849b8035e16fe00d785cf8035e129200d784978035e13b600d780258035e129e00d784948035e12da00d785658035e12b200d7848f8035e15be00d782328035e000a00d784b58035e01a200d785508035e15460af88068c258401a30c6d0068c2e3c01a300c90068c10f401a30b670068c0f0401a303a10068c15a401a3035901bd4032618de00c9848980326123200c9848680326157600c9848380326120200c9847c8032611e200c984748032611c200c985df8032611ae00c9821980326074204508056c11d4015b0c790056c2cb4015b04150056c1044015b0c6f0056c0ffc015b0a650056c29f4015b0a450056c2e2c015b0b850056c2dac015b01f30056c2784015b0b170056c0134015b03f30056c11440a15005b80018016e0966005b80108016e02aa005b80ab8016e00d6005b82368016e002a005b85878016e02f2005b80bb8016e1372005b80768016e014a005b823b8016e019e005b86168016e08ea005b80be8016e091e005b82498016e00b600ad8553802b6155200ad8555802b6160e00ad822b802b6165200ad81f9802b6078200ad81e1802b6171600ad81bd802b608c200ad853e802b60822058e802dc275c00b7096d002dc2b7c00b709d5002dc124c00b70347002dc247400b70ba9002dc05f400b7048f002dc000c00b70943002dc001c00b7093b002dc2fac00b70941002dc2dfc00b70949002dc29f400b7094f002dc256400b7096b002dc016c015b0aa10056c2a8c15f1) (ReplayFast.packedGroup 4 0x14b09430052c11d4014b01790052c05dc014b09b90052c03dc014b01970052c0554014b03470052c2474014b048f0052c04bc014b09230052c249c014b092d0052c2ea4014b017d0052c029401a3093b0068c2fac01a309410068c24dc01a30b7f0068c24e401a309490068c24c401a3094f0068c2bec01a309590068c25b401a30adf0068c25ac01a309610068c049c01a300d10069c122401a700d90069c034c02cb016100b2c275402cb0559006b4034602f200d180bb8034600d600d180708034601a2016584c58328a01a704750069c122401a700d90069c034c02cb0c9d00b2c11a402cb016100b2c156c02cb015f063640586189e037a80afc32c402bf057100afc0e7c16a100d184a180346068e00d1848e80346175200d1849d80346128200d184a480346091e00d180bb8034602f200d1809780346124600d1849380346125a00d185f580346127200d1849b80346126200d1857d8034612da00d1856f8034612d200d184ae8034612a600d184a78034612be00d184ac8034612d600d1849780346125200d1848f8034616fe00d184dc8034601da00d180ab8034602aa00d180108034602fa00d180358034618d600d1807080346184600d1862b80346194600d182da8034608ca00d1800280342024f01570093c0554024f00210093c01ac024f04790093c036c024f00470093c324c024f031b0093c27ac13c100a5800380296015a00a5806d80296008e))
def a10 : List (Nat × Nat) := [(45,0x25811c08804001fc0f2067830414007f03201800b8054028813c0820300168074022004), (82,0x2fc14009704782000fe07e83c81c80de067830414008003f81900c0054028813c08203c01800740360150090044012004), (86,0xd5e15208003f41e40e407083781a80d0067830414007002b015009e04100f0074036012), (100,0x34e04001e20ee07203501a00cc06081c0098028), (107,0x8003f41e40e406f035019e0c105001900c005602a014409e041011007803a01b0090044012004), (148,0x7190b604001f20f207883b81a007c03801b40c804c), (150,0xd3827013505142000fd07903901c00de06a034019e0c105002480e006002d013008202d015808803c01b0090044012004), (151,0x4001aa0d00500180098048), (169,0x8003c81c20df067828009e01e), (172,0x12a84001e40df06782800c0051027808803c011), (175,0x4001e40f1070034019e0c105f0278124087038018005c01e), (176,0x3801bc0cf05f028013e09a049018005c01e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7d002dc2e2c00b70525002dc2d641681000580358001608da0005800a80016161e000580aa80016091e000580bb8001602f2000580978001612460005801080016019e00058630800160006000582598001608ee000584dc8001603d20005802d800160932000586718001613e2000584ed80016092e000584f78001600ae000584b680016000a00af804f802be01d600af8058802be065600af805b802be007600af8004802be02b200af80a9802be0ab200af827882e4200130adf0004c25a4001301790004c05dc001309b90004c03b4001301570004c05540013048f0004c04bc001309230004c0d1c0013091d0004c2ea4001300210004c05f4001300030004c01ac001304290004c24ec00130beb0004c2504001309370004c2dfc0013092f0004c29f4001309290004c247c001300a50004c250c001309490004c253c001300d30004c0344001309590004c25940013096b0004c25d4001309610004c2e3c001301270004c31ac0013012d0004c0c7400130c4f0004c302c00130b930004c0f040013039f0004c0e8400130c130004c180c001303650004c00240a7d000580bc8001602ee000584dc80016052a000580768001600d60005823680016002a0005858780016029a000580ab8001602aa0005824780016025e0005849180016068e0005848e800161752000580108001602fa0005800180016019e0005823b8001618720005805a8001607e2000580ac8001608f20005806d80016017a0005803280016015e0005819480016063a0005818c800160686000582578001601ae0005861b8001614fa0005849d80016150a000584a080016000a017b8553805ee1556017b822c819ba01af0adf006bc28c401af0b87006bc2e2c01af0b7f006bc24a401af093f006bc247c01af00a5006bc250c01af0949006bc253c01af0959006bc259401af096b006bc25d401af0961006bc2e4c181500b5800a802d6019e00b5861c802d615be00b58238802d602f200b580bb802d6137200b5814a802d601f200b58079802d601da00b58035802d608da00b58587802d608ce00b580a6802d602ae00b580aa802d6091e00b58097802d6124600b581a3802d6123a00b585d4802d6004200b580be802d6000600b58259802d6090600b58214802d6127600b585f5802d6128200b5849b802d616fe00b58497802d614fa00b58494802d6123e00b58052802d6128600b584a4802d6129e00b58068802d612b200b584b2802d612d600b584ba802d612c200b58570802d6171e00b5806b802d6024e00b5805a805ee1816017b8094805ee1726017b8049805ee078a017b81d0805ee08fa017b80b2805ee00de017b8017805ee0a7a017b820280db202cb047100b2c002402cb006d0018404b61912012d8645804b613320aca8093c1224024f00d90093c0354024f00bf0093c0584024f0c4f0093c304c024f0a8d0093c0d9c024f03f50093c290c18d900bf82bd802fe196200bf82b8802fe070e00bf8642802fe073e0394805ac055c016b0155005ac0084016b0177005ac05f4016b048f005ac033c016b006b005ac0054016b0483005ac3384016b0c51005ac02fc016b00b50093c25dc024f012900494035e002a00d780678035e187200d780358035e08ee00d7823c8035e01b600d7805e8035e00ca00d780578035e065200d7800280c72014b0a530052c295c014b090b0052c244c014b091905d84001618720005856f8001612d2000584a1800161292000584a78001612b2000584af8001612ca000584b58001612ea000584b08001618160005806880016171e000585c980016014a000581cf800160742000581bb8001608d20005856580016000a00d784cc8035e014206028068c2a8401a30aa3057c4029612c200a5861c80296096600a5824180296171e00a585c980296025200a581e080296078600a581cf80296074200a5804a80296014a00d1856580346000a00d184cc80346014206028052c1204014b04690052c339c014b0c0f0052c023c014b06150052c2554014b045d01d74016e00d6005b82368016e002a005b85878016e02aa005b82478016e02ee005b80bc8016e025e005b84918016e0042005b80678016e18c2005b80018016e0966005b823b8016e17f2005b86168016e00b600a5804f8029601d600a5805880296065600a5805b80296014a00d1801d8034602a600d180ac8034609e200d185c88156200770471001dc26e4007702d1001dc03cc007700ed001dc11e4007700db001dc02f40077005d001dc262c00770a07001dc00ec01a30ca30068c00c401a300e10068c300401a303430068c12b4059500a580bc8029602ee00a584dc80296032e00a5807680296091e00a5809780296124600a580be80296000600a582598029608ee00a580528034614a600d1852b80346154e00d1855480346155600d1858480346121600d184898034608ae00d1859480346176200d181f980346078200d181e180346171600d181d080346123200d182318034608c200d1848f80346152600d1849480346083a00d1853e80346174a00d1859680346092600d185448034613c200d1860980346008e00d18025803460aba00d182b580346000a0aca8052c11d4014b01790052c05dc014b09b90052c03b4014b01570052c0554014b03470052c2474014b048f0052c04bc014b09230052c249c014b092d0052c2ea4014b00210052c05f4014b00030052c033c014b006b0052c250c014b00a50068c037401a300d1006bc24ec01af0beb006bc250401af0937006bc2dfc01af0939006bc252401af092f006bc24c401af094f006bc24a401af0afb006bc256401af091f006bc25b401af0965006bc2b7c01af0975006bc25a401af096b006bc302c01af095f006bc258401af00d3006bc02f401af00d70093c31ac024f09d50093c315c024f012d0093c028c024f01610093c16d4024f03c10093c2e3c172500d385008034e140a0b968068c065c01a300ed0068c001c01a300ad0068c011c01a300bd0068c281c13c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5b81958016e0162005b804f8016e13ee005b84fd8016e13fa005b824f8016e00d6005b82368016e161e005b80ab8016e02aa005b81a38016e123a005b82478016e02ee005b80bc8016e025e005b84918016e124e005b84968016e0042005b80be8016e18c2005b80018016e0966005b802d801ce1276007382ee801ce0cd2007385f5801ce171e0073849b801ce127200738497801ce12520073848f801ce015e0073805a801ce016e0073806c801ce191600738096801ce03ce0073816e801ce19c6007384ea801ce13de0073818e801ce0632007381a1801ce095e0073816d801ce0cda00738039802f60c1200bd8064802f6074200bd821882dd2016f058d005bc1774016f0519005bc313c016f061d005bc0e7c016f03bd063d402d6004200b580bb802d600d600b5823c802d601b600b585cd802d618d200b584f8802d603ce0ce28057c1774015f05190057c0054015f00cf0057c3064015f032b0057c02c4015f009f0057c01ac015f0c610057c11dc015f0c2d0057c11d4015f00af005ac1634016b0c57005ac1874016b00d9005ac30f4016b063f005ac0ee4016b037b005ac0d64016b035b0636402be13f200af84fd802be13fa00af8259802be08ee00af823c802be01b600af85ae802be008e00af802e802be18d200af831f802be0ae600af8499802be05ee00af84f5802be08be00af817a80c6200b7049f002dc31e400b70b2d002dc104400b70415002dc31bc00b703ff002dc299400b7) (ReplayFast.packedGroup 0 0x5b800a8016e019e005b80028016e1832))))
def a11 : List (Nat × Nat) := [(2,0x8e04402000fe079033c1820a003f81900c0054028813c0820300168074022004), (4,0x2730bf04b823c10007f03c81bc0dc06d033c1820a003f81e80c806002a014409e04101800b403c01d0090044012004), (29,0x14009a04780fe07c03201780a804c0240104078030010007c03a0150090038012004), (45,0x8e04402000fe079037819e0c105001fc0c0054028813c0820300168074022004), (82,0x34e0394098048), (90,0x8f01fc0f806002f01740a8051027810404401f00e8048022009), (95,0x10007903c41dc0e0068033c1820be051027812407003000d805c01e), (104,0x1c641e40a3), (105,0x1d08e32023), (147,0x4001e40f107703801bc0d7068033c1820a205002480fe070030010407e01e), (178,0x22805401680a404a0150090044012004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9688037c26e400df02950037c07a400df00f90037c03cc00df00ef0037c065c00df02350037c005400df006b0037c033c00df0c610037c120c00df04770037c11b400df0c390037c027400df00310037c30b400df00570037c002400df0ce30037c00b400df09db0037c2c3c00df0a090037c003c00df008f004b400be1372002f80cb800be0982002f855f800be0972002f8097800be1752002f800a800be00d6002f8067800be18c2002f8259800be005e006f8036801be140e006f84b6801be13c2006f856f801be092e006f84b4801be01a6006f8037802b6165a00ad8214802b6150e00ad8530802b6082a00ad853e802b609e60c6e8037c24ec00df05db0037c250400df094904a1401b60132006d8195801b61372006d80f4801b6032e006d811a801b6002a006d8035801b6019e006d8630801b6013a006d8563801b60012006d8025801b613c2006d8511801b60632006d806e80c7a005f09b90017c0a54005f01e90017c065c005f02350017c1304005f0abf0017c12dc005f04b90017c04bc005f09230017c0054005f006b0017c033c005f0c610017c120c005f04770017c11b4005f0c390017c0274005f04690017c31d4005f00310017c30b4005f04990017c338c005f04290017c276c005f04970017c24ec005f0a090017c2fac005f04a50017c023c005f09370017c2dfc005f0a670017c0254005f092f0017c29f4005f04a70017c24a4005f03cf0017c0f9c005f091f0017c029418dd000f823e8003e08ce000f80b28003e00de000f80178003a006304830018c267c0063004b0018c0254006309e10018c129c00630a0301484002608d2000980678002600d60009800a8002608ee000986168002600260009867180026011e000984ed82822000b048f0002c05dc000b01790002c04bc000b09230002c0084000b00030002c12cc000b00cf0002c0054000b01550002c055c000b00050004c019c0013009b0004c0c9400130c190004c30e4001309b90004c03b4001301970004c016c001301590004c000c001304b30004c0084001301550004c055c001300050004c019c0013009b0004c0c94001301790004c05dc001300150004c033c00130c190004c26e4001300ed0004c065c0013005b0004c07a4001302350004c30e4001300ab0004c039c001303470004c24740013048f0004c04bc001309230004c249c0013092d0004c30cc00130abd0004c2424001309030004c23ec001308f30004c2ea40013017d0004c01ac00130c610004c11dc001300ad0004c24ec00130beb0004c2504001309370004c2dfc001309390004c24bc001309310004c24a400130afb0004c247c0013096d0004c0294001309430004c25240013004f0004c11d400130c2d0004c00c4001304990004c338c001304970004c27bc0011004f80688013e12da004f856f8013e129e004f84ac8013e12d6004f84b08013e171e004f8027801b60912006d806c801b601aa006d80b0802fa009f096d0027c253c009f09590027c2594009f09750027c2b7c009f096b0027c0344009f08cd0027c25a4009f089d0027c00f4009f004f0036c30bc00db00870036c022400db0c8b0036c2b2c00db007b05044013e12c2004f85c78013e02c2004f81df8013e0782004f86258013e1726004f860580382008304750020c30bc008300870020c30f4009d003d8068800f612c2003d85c7800f611d6003d8471800f611b6003d846a800f61182003d85e1800f6118e003d8468800f6116e003d846c800f61156003d8470800f61142003d8476800f6112a003d85d1800f6090a003d81cf800f61972003d85c9800f6087a003d82ca800f61816003d8064800f6018600e08018c05dc006301790018c123c0063012f0018c248c006300030018c0014006300ab0018c0054006300cf0018c026c00630c190018c30e4006304b30018c0084006301550018c055c006300670018c0c94006309b90018c03b4006301970018c016c006300ad0018c24ec00630beb0018c24dc0063092f0018c24a40063091f0018c0294006303470018c247400630ba90018c2504006309430018c2524006300d10018c05f4006309270018c24b4006309390018c24c400630afb0018c25b400630adf0018c253c006309590018c25ac006309610018c2e3c006309650018c25d400630b7f0018c0a54006301e90018c06fc006300f30018c08d4006300410018c05340063006b0018c3184006304830018c11dc00630c2d0018c015c00630ce30018c11c4006309d50018c27bc0063092b0018c049c0063031d0018c037c006303430018c302c006301290018c2e4c006300950018c024c006303c10018c0e7c006303a10018c02bc006300b10018c313c006306030018c304c0063006d0018c11cc00630a890018c0d9400630031001ec06ec007900b18673802c6011200b18645802c6159600b1803d82822015f05710057c01d40ad100ad80bc802b602ee00ad84dc802b6032e00ad8076802b602ae00ad8247802b6025e00ad81a3802b6123a00ad8010802b602fa00ad800a802b600d600ad8067802b618c200ad823b802b6085200ad824c802b6185a00ad823a802b600e600ad8553802b6155200ad8584802b608ae00ad8594802b607e600ad81e0802b6074200ad81bd802b60ad600ad8656802b601b200758617801d6010e00758645801d600ea0aca8039c250c00e7000700564016e002a005b80678016e1872005b80358016e18c2005b823c8016e01b6005b860f8016e1736005b864b8016e19ba005b80238016e0632005b851182782000b01570002c0554000b048f0002c05dc000b01790002c04bc000b09230002c0084000b00150002c01ac000b00cf0002c3184000b00030002c12cc000b046d0002c2c3c000b0005002dc27f400b709fb002dc27e400b70c19002dc027c00b7032b002dc016c00e701590039c11e400e700db0039c017400e70c1f0039c2e6c00e70c690039c011c00e701830039c0bdc00e709e10039c27ac00e703190039c12c405e9) (ReplayFast.packedGroup 3 0xc2d0036c317400db04990036c02d400db04970036c10a400db058d0036c146400db05dd0036c19a400db0a7d0036c0f5400db03cf0036c0f5c00db0a8d0036c2a9400db0c6f0036c31b400db04390036c0f7c00db03e70036c28fc00db0a3d01bf400be000a002f8260800be157e002f825b800be0296002f80a8800be029e002f825c800be0216002f857e800be15ee002f81a3800be123a002f8247800be02ee002f80bc800be025e002f8491800be124e002f8010800be02fa002f8001800be0966002f8017801b61516006d8495801b617a6006d8498801b61252006d849b801b6123e006d849f801b6014a006d84a1801b61292006d8037801b600da00ad8503802b601a600ad84b6802b615be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d0057c11d4015f00ad0057c1464015f05730057c125c015f00470057c0134015f0a7d0057c1634015f063f0057c2a3403e500ad8596802b6085200ad8530802b6082a0c6e8036c27ec00db09fd0036c127c00db014f0036c123c00db01770036c05e400db012f0036c05f400db00150036c01ac00db00cf0036c318400db04b30036c11dc00db) (ReplayFast.packedGroup 0 0x36c127c00db048f0036c05dc00db01790036c04bc00db))))
def a12 : List (Nat × Nat) := [(2,0x23810007f03c819e0c105001fc0c0054028813c0820300168074022004), (4,0x5882b811c08501f00cc064030015009804a02080b404401d00d004401c00b), (7,0x92045021006402a012005a025011007402a012008802400c004), (23,0x23810007f03c81820a003f81900c0054028813c0820300168074022004), (24,0x16c0a904b00f807003201580a804c01e00c005a01d00d804801800b), (30,0xed674238c9a70c1c270111884c28012e08003f81fa0f207203801a80d0067830413c070037018009804101f00f006002d010007801c004), (32,0x12e08d01fc0b404f01f00c005e02d00f006c02400e), (39,0x1c64d3860e0b1050025c10208003f81fa0f207203801bc0d4068033c1820a004d02480fe07203801b80c8060027813008203c01800b404402000f004801c004), (45,0x2fc152096047823810207f01fc0f806e03001780a804f02080c005a01f00e804401c004), (54,0x23c11c08003f41e40de063830414007f03281800ac054028813c08e0410168074022009), (55,0x12c08e01f00e006603201800ac054027813009404802080c005a01d008803800c004), (57,0xd5e15208003f41e40e407083781a80d00678304140070032015009e04100f0074036012), (58,0x25c10203f81b809e03e01800bc05a029011004801c004), (86,0x2000fd07203841bc0d4068031c140060)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf849d802fe141200bf85cb802fe043e00bf84a4802fe159600bf84a0802fe08d200bf8009802fe181e00bf85d4802fe010e00bf848e802fe122a00bf8486802fe157600bf8483802fe120200bf85e0802fe11f200bf847f802fe11e200bf85dd802fe11ce00bf81db802fe017a00bf82c8802fe0bc200bf8627802fe18da00bf81b38304a017b043d005ec112c017b039f0229402c6016e00b1849d802c617d600b1849b802c6125e00b18491802c6125200b1848f802c6122e00b18487802c6157a00b18484802c6120600b1847d802c611e600b18638802c6110600b181c8802c6162600b1805882252016f0b8b005bc1474016f0b59005bc10f408a500b1849d802c6113a00b1853e802c6114200b18455802c6116e00b18461802c6016200b784a0802de175200b7848e802de122a00b78486802de157600b78483802de120200b7847c802de11e200b78474802de11c200b7846c802de119e00b78468802de118a00b78466802de117200b78515802de145e00b78456802de110a00b78445802de114a00b78444802de112e08908058c1294016309490058c034401630af90058c233401630bff0058c2344016309610058c23640163043d0058c2e3c016308e10058c114c016301270058c23b40163039f0058c2d1411cd0073824c801ce16da0073855f801ce09820073861c801ce13aa00738671801ce0482007380f5801ce00b600728057c2894015f0a230057c178c015f06790057c00bc015f0b8f0057c10f4015f02a90057c114c015f039f0311401ce13ae00738080801ce19ca016e802dc120c00b704c7002dc016c00e709c70039c285c00e70a1f004a4016e0906005b82348016e1346005b863a8016e012a005b825380f9a007b047905cd4001e002a000780678001e1872000780358001e18c2000780018001e08ee000780978001e1372000784918001e032e0007804f8001e123a000784938001e00da0007801e8001e185a0007802d8001e03ee000780fc8001e17ee000785cf8001e1252000785f58001e123e0007849d8001e014a0006802dc11dc00b7006b002dc033c00b70015002dc318400b70c39002dc01b400b7003d002dc30b400b70475002dc001400b70ba1002dc0c9400b70173002dc02ac00b700e7002dc019c00b7012f002dc248c00b7009f002dc247400b70927002dc24b400b70ba9002dc26e400b70197002dc03b400b70235002dc000c00b704b3002dc01cc00b7093b002dc2fac00b70941002dc24dc00b70b7f002dc24e400b7092f002dc24c400b70929002dc2bec00b7091f002dc339400b70917002dc029400b7005b0057c243c015f09430057c2af4015f09490057c2424015f09030057c23ec015f08f30057c013c015f04c10057c04c4015f01690057c2afc015f0acb0057c27d4169500738002801ce174200738192801ce015600738033801ce002a00738067801ce187200738035801ce18c200738001801ce096600738003801ce15320073854d801ce154e00738554801ce16120073822b801ce165200738254801ce0782007385c5801ce073e007381d0801ce00b600738227801ce07e600738654801ce0aea007382b5801ce01b200748003c10a4000f04110003c1054000f0b2d0003c250c000f00ad0003c31bc000f04b90003c0ffc000f0abf0003c29f4000f04c10003c2e14000f00730003c001c015f004704f0401b60036006d800c80272007b012f001ec248c007b0499001ec10a4007b093b001ec2fac007b0937001ec24bc007b0929001ec247c007b00a5001ec000c007b04b3001ec26e4007b01e9001ec338c007b0497001ec027c007b091d001ec2dfc007b0a7d001ec276c007b096d001ec2b7c007b0969001ec2574007b0943001ec2ea4007b0941001ec2524007b0953001ec2c8c007b0abf001ec1304007b00d1001ec253c007b0959001ec25ac007b0961001ec2e3c007b0965001ec25d4007b0015001ec033c007b0c39001ec2334007b006b001ec3184007b089d001ec245c007b090f001ec2af4007b0909001ec240c007b08fb001ec23cc007b0235001ec3394007b09ed001ec07dc007b09d5001ec27bc007b0111001ec065c007b00ed001ec0014007b0ba1001ec019c007b00e7001ec02ac007b0173001ec0c94007b016f001ec016c007b002f001ec0434007b0127001ec284c007b003d0036c26ec00db04650036c31b400db035900364027e122a009f85e68027e1762009f84898027e149e090a8036c245c00db090f0036c2af400db09090036c240c00db08fb0036c23cc00db0ce50036c034400db004f0036c31b400db0b8f0036c290c07e9002f818c800be01ba031e8002c0054000b006b0002c033c000b0c610002c000c000b04830002c11b4000b048f0002c05f4000b01770002c05e4000b00210002c0d1c000b091d0002c04bc000b09230002c249c000b00050017c1304005f0abf0017c12e4005f04b70017c2bdc005f010b0017c053c005f002f0036c127c00db0c190036c027c00db009b0036c2c3c00db006d0057c2a2c015f092b0057c24c4015f09370057c2f94015f0beb0057c24ec015f00af0058c11d4016300b1005bc125c016f0047005bc0134016f0a7d005bc1094016f0507005bc28a4016f0a2d005bc28c4016f0a49005bc2e2c016f0525005bc0ed4016f03b9005bc0ec4016f0b3b005bc1174016f035f005bc2a94016f0449005bc2abc168100b184fd802c6093e00b1823b802c613c200b18499802c61a0600b1853d802c6083e00b18234802c6008600b182cd802c60abe02ea8057c0d1c015f091d0057c123c015f01770057c05e4015f012f0057c248c015f09270057c24ac015f09310057c24dc015f0beb0057c24ec015f09fb0057c27f4015f049f0057c05f4015f00150057c01ac015f00cf0057c3184015f04b30057c120c015f04770057c11b4015f0c2d0057c3174015f04990057c02d4015f04970057c109c015f0a7d0057c2984015f0a2d0057c1494015f0b710057c31bc015f0c750057c10f407cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x982368002618de000980578002612da0009856f8002612d2000980398002618b60009824b8002613da0009805b8002614fa00098004802fe095200bf8154802fe054e00bf8152802fe187e00bf805f8030e087a00c3805e8030e08ca00c3865c8030e08a600c382da8030e189e00c381e08030e18da00c381bd8030e147e00c3852180f9a001304b30004c11dc0013006b0004c033c00130c2d0004c005400130c610004c316c001304970004c2db400130abf0004c1304001304990004c10a40013048b0004c31bc001300b70004c29f4001309ed0004c25b400130adf0004c25a4001309430004c05bc001301030004c0414001300bf0004c02c40013023d0004c060c001301ed0004c00241595) (ReplayFast.packedGroup 2 0x261286000980028002617420009803380026007a0009823b8002600d60009806780026185a0009824c8002608520009849d8002617de000981928002602e60009805580026005a000980038002616da0009855f8002609820009824580026002a0009861c8002618c200098001800260966))))
def a13 : List (Nat × Nat) := [(2,0x11c08003f81e40c105001fc0c0054028813c0820300168074022004), (3,0x4b023810007f03c81bc0d006082800fe07003201800a804f02601200820300168074022004), (4,0x4b023810007f03c81c80de06a03401820a003f81c00c806002f015009e04c02080c005a01d00d004401c004), (23,0x17e07f03040fe07a03b01b80bc041), (30,0x8f01fc09e04100f806802200e), (45,0x29412c06e034019e0cd060827012005a027813009604101e00c005a00c), (54,0xc80540278130090022009004401e004), (57,0x14e096034019a0c104e02400fe07c03201800bc05d02b81500a004f026012408203c01800b401c00c), (79,0x1a68098048), (87,0x2fc10007f03f41e40e4070034019e0cd06081fc0e6070030017809e041), (88,0x132854825c10a08003f41e40e407003781b40d4068033c19a0c105001fc0e407003701ac0c005602a012808202d011007803a012007003000c004), (91,0x8003f41c80e0068033c19a0c104981c00c0041), (94,0x10007e83c41a00cf066830415e070)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fd047b40d8617e208f681afc2ef411ed035d847a823ba06a70be3047740d46177208ee81a7c23b411cd034d85f98239a06970bbb047340d2611ca08de81a0c2fb411bd033785d78237a065b08dd046b40ca617c208d68193c2efc11ad015780ab82fa2063f015704bc40c6612e20962818bc25c41795014d84ae80532061b0adb00a6c254c0299030b84a7805320297014b05f740c260296093c8096c2f4c025903058497804b20253012905ed40c0e0252091c8180c2ecc157902ff848782af205eb0abb048340bce11a20bc28178c2344118500c384588030e114e00c28177c228c018502e3845082f1a02a308a1044a4030e113600c28086c225c0187010d0061403ae111a00c28073c03ac02a100c380738030a02a3088700614035e01ae0150816dc035c10f902d7843a821a2059b0875043340b2e10ae0846815cc20cc105102a784198209a05430831041240a3e106208228145c20bc1041028784178207a04bf082d040e40856105a081a8109c20ac1031021183f681f82041f07ed03ef408260fd607dc8103c1fac0fb5020583f481f6203f707e903eb407d60fce07d480f8c1f9c0fa501ef83f281f4203c707e503e7407860fc607cc80efc1e7c0f2501dd83ce81e4203b3079d03c7406ee0f36078c80dcc1e6c0f1501b783cc81e22036b079903c3405ee0f2e078480bbc1e5c0f05015983ca81e0201a306a500684055e1306097e80aac2b8c12fd0151843f821ea029f0ad7043d405361292094280a5c251c1285012d84948248a0253092704914049e0d4e06a28086c2244111500eb84478222a01cf088904424013e0982004e8070c12fc009d00df825d82bd201bb04bd057a4035e15b208808069c2b94130900d1835081a7a018708830638402c6089a00b181cc802c6156200b181cb802c6183a0b408027c1314098500318001800c6000e00318245800c618de0031803a800c61276003185f7800c6001200318002800c6174200318192800c602e6003185b6800c6157e00318260800c6002a00318067800c6187200318035800c618c200318259800c609060031823b800c608da00318057800c612da0031856f800c6018600318027800c6055200318152800c619ca0031861f800c604620031811e800c6053a0031821e800c613c200318018802c6052200b18026802c6193e00948027c11b4009f04770027c0054009f00cf0027c000c009f006b0027c3184009f00050027c001c009f0ba10027c05cc009f03250027c0024009f00c30027c2db4009f0abf0027c1304009f048b0027c31bc009f00750027c02bc009f09430027c02ac009f002d0027c30e4009f004f0058c125c01630cdb0058c011c016309f50058c012c0163002f0058c05bc01630a130058c041401630acb0058c087c016301830058c02c41411004f82368013e08ee004f800a8013e019e004f80018013e00d6004f86308013e000a004f80038013e1742004f80b98013e064a004f80048013e0186004f85b68013e157e004f82608013e0916004f86378013e00ea004f80578013e1246004f849d8013e17d6004f849b8013e125e004f84948013e123e004f848b8013e121e004f855e8013e1212004f84818013e11f6004f84798013e016e004f84a18013e08ea004f80558013e01ce004f861c8013e0966004f84f08013e047a004f80c18013e01a2004f80278034e129200d384a08034e126a00d385f38034e17aa00d384998034e14f2092a8068c2e8401a303250068c05cc01a300670068c005401a300cf0068c30e401a3006b0068c318401a304790068c036c01a30c1f0068c010c01a3005d0068c337401a30acb0068c266c017d00c385b68030e157e00c382608030e091600c386378030e00ea00c380578030e12da00c3856f8030e127600c385f78030e016e00c3823a8030e090600c382498030e13aa00c380808030e14fa00c381ed8030e082600c382068030e096200c3822d8030e017e00c382548030e055200c3861f8030e087a00c3805e8030e08ae00c381f38030e0b6a00c3863a8030e147a00c385528030e155e03f4805fc2db4017f0abf005fc1304017f0c39005fc120c017f016f005fc00bc017f09a1005fc32ec017f0a17005fc287c01290075820a810a2001300030004c12cc001300cf0004c01ac001304770004c30b4001304990004c002400eb0aa7003ac2aa400eb0aab003ac2c2400eb0b29003ac0f0c08c10009823b8002600d60009806780026185a0009824c800260852000980028002617420009805580026000e000985b680026157e000982608002609160009800a8002618720009863080026000600098259800260012007585ce801d603ee007580fc801d619c60075862d801d603ce00758329801d60bc60075833c801d618de007585c7801d6087a0075805e801d608a600758311801d607420075806c801d600ea060a8004c250c001304770004c01ac001300cf0004c30b4001304990004c10a40013093b0004c2fac001309370004c001400130ba10004c05cc0013002d0004c001c001300150004c30e400130c610004c000c001304b30004c0024017f0a73005fc2954017f0a77005fc2f44017f0653005fc1724017f0651005fc244c017f089d005fc2474017f096d005fc2334017f0ba9005fc2b7c017f0941005fc25a4017f0949005fc2574017f094f005fc254c017f095f005fc2d24017f00bf0061c316c0187092b0061c27b4018709310061c05bc018709250061c040c018701050061c247c01870b970061c24640187090d0061c2aec018709070061c2404018708f90061c23c4018708e90061c2384018708d90061c2344018708c30061c22dc018708ab0061c2284018708950061c2c4c018704690061c023c002500bf85b6802fe157e00bf8260802fe096600bf8241802fe13aa00bf8080802fe19c600bf80b7802fe03d600bf814d802fe098e00bf805f8030e138e00c3850b8030e143e0094805fc12cc017f0483005fc04ac017f09a3005fc2554017f0095005fc10e40521) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6ce81fbc1b840d9903ef836d81b3207d306c7035d40f7e0d9206b881eec1b0c0d7103db836181ada07b306bf035a40f5e0d8a06b281eac1afc0d6500d1835780342078f06ab00684049e0d5e012680abc1aac024d00d380698055a063f00d3018f40b5e01a609808165c0b5c059503bf816b8215202af015704bb40eee12fa097681d9c2b8412ed014b80a5824ea07630941049d40ebe17d6093a81d6c24e4126503ab85f3824ca074f0be50499404b6025a092a81d2c24c4125503a385ea824aa02530129048d40e761242091a81ccc2f6412350391848c8244a07170bd7048940e1e179a091281bec24441215030181808242a06ef0bb1048540dd6120a08fe81b7c2f7411fd036d85e0823fa06c7) (ReplayFast.packedGroup 2 0x10c60e1a06f28215c1c1c0de50425838481bc20843070303784107e0e1206ee820dc1c0c0ddd0419838281bb2082f06ff03764104e0dd206d68207c1b9c0da9040d837181b52081706e50369410260dbe06d28202c1b940da103fd836f81b4207f706e1036740fe60db6))))
def a14 : List (Nat × Nat) := [(4,0x9604702000fe07903781a00c105001fc0e0064030015009e04c02080c005a01d00d004401c004), (24,0x25811c08003f81e40e406f03501a00c105001fc0e006403001780a804f026010406002d00e804401c004), (39,0x38c0ce), (58,0x8003f41c20de0680334140060), (88,0x100078839c19e0be05802bc15402e), (95,0xbf05382580fe06081fc0f406e03201780b4054028013c09204602080f006002d00d804801c00c), (97,0x2cb084c42208a043002800c004), (104,0x16a083c110008), (105,0x1fc0fc07c01f80f8078), (107,0x4e908003e810007a), (110,0x3800ca), (111,0x38004a), (112,0x38c04e), (115,0x2aa0228014004), (117,0x2aa021800c004), (134,0xad408a043002800c004), (147,0x16a083c11800c), (148,0x6c406a03380a804e), (150,0x6b106b03500ac054), (165,0x71607203800c8060), (166,0x742381899c1c8064), (167,0x13ac1f407a), (168,0x15f8aaa213), (170,0x1dfc1f807c), (171,0xb4811800c), (172,0xf6876223f), (187,0x7b83b5), (189,0xf7076623f), (218,0x7bc3b7), (219,0xf7876a23f), (220,0x7c03b9), (221,0xf8076e23f), (236,0x7c43bb), (238,0xf8877223f), (239,0xf9077623f), (240,0x858405), (241,0x85c407), (247,0x10b880a251), (248,0x860409), (250,0x10c080e251), (253,0x86440b), (258,0x10c8812251), (259,0x86840d), (260,0x10d0816251), (263,0x86c40f), (264,0x10d881a251), (265,0x8fc457), (266,0x900459), (303,0x12008ae25f), (323,0x90445b), (325,0x12088b225f), (327,0x90845d), (336,0x12108b625f), (339,0x90c45f), (348,0x12188ba25f), (357,0x4e824989dc4ea26f), (358,0x13a097e277), (363,0x1dfc1fc07e), (365,0x13ac200080), (369,0x15f8426211), (375,0x160042208a043002800c004), (376,0x1740b4e223), (377,0x174044621f), (378,0xce4649), (383,0xd1065f), (384,0x197c190048), (385,0x3621a6c1a8054), (386,0x36d1ac41a8054), (388,0x38b1bb41c8064), (389,0x3961c0c1c8064), (390,0x703135899c1c8064), (395,0x1da04e6271), (396,0x1da0e7e273), (399,0x76907f03f00fc07c), (403,0x1790150028), (404,0x174c150028), (406,0x2f31744150028), (411,0x17e015802c), (416,0x179c15802c), (420,0x2fd179415802c), (421,0x183015c02e), (422,0x17ec15c02e), (423,0x30717e415c02e), (424,0x1880168034), (425,0x183c168034), (430,0x3111834168034), (431,0x18d016c036), (432,0x188c16c036), (433,0x31b188416c036), (438,0x192017403a), (439,0x18dc17403a), (442,0x32518d417403a), (443,0x1a18190048), (446,0x34419cc190048), (451,0x1a6819804c), (453,0x1a2419804c), (456,0x34e1a1c19804c), (460,0x1a7419c04e), (462,0x3581a6c19c04e), (465,0x1b601ac056), (466,0x36d1b141ac056), (467,0x1b6c1b405a), (469,0x1bb01b405a), (470,0x3771b641b405a), (471,0x1bbc1c0060), (472,0x3811bb41c0060), (473,0x1dac1f0078), (477,0x3bf1da41f0078), (479,0x27412a44ee275), (483,0xb48110008), (490,0x5f42d3), (491,0xbf05a6217), (492,0x5f4215), (493,0x5f82d5), (494,0xbf05a6215), (495,0x17f0b4c42e215), (500,0xbf85aa215), (503,0x6442fb), (507,0xc905f6221), (508,0x64421b), (509,0xc9044221b), (510,0x6482fd), (514,0xc985fa221), (516,0xc905f621b), (517,0x1930bec44221b), (518,0x64c2ff), (519,0xca05fe221), (521,0x1950bfc44221b), (523,0x694323), (524,0xd30646227), (525,0x698325), (527,0xd3864a227), (528,0xd30646225), (530,0x1a70c8c44e225), (533,0x69c327), (536,0xd4064e227)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7248231c118c0e490455822a81c92088f04470392417de0e5207248248c12440e21047d823e81c4208df046f03884117608ba07108247c123c0e210459822c81c42057302b9040b40a8605420816812fc097c102d052182908205a0a330519040b414560a2a08168145c0a2c102d051182888205a0a37051b040b40ae6057208028150c0a841005025f812f8200a054f02a70401414860a4208028147c0a3c1005028781438200a0beb0acd0401410d6086a06fc8212c10940df90431821881bf2083f041f037e41066083206fc82f9c1c040df90435821a81baa084b0425037541106088206ea821dc10ec0dd50433821981baa084304210375414a60a5208448298c14c410890535829a820d20a57052b041a4104e082606d88205c102c0db103fb81fd81b62081f040f036c41016080a06d881fbc0fdc0db105f1836e81b620827041303654102e081606ca8204c10240d9503fb81fd81b2a07f303f903654035e01ae086481dfc0efc10c9053f829f8219201af00d7042940b36059a0852829fc14fc10a5054782a38214a0a7b053d0429417be15a6085281efc0f7c0d7903d781eb81af20bdb06c1035e40f7e07be06b081f4c0fa40d6103dd81ee81ac207b303d903584035e01ae08708166c0b3410e103bf81df821c20a730539043840b6e05b6087080a7c053c10e105eb856a821c201a300d103544049e024e06a88165c1ab40d5100d7806b80b2a059b00d7016640efe01ae03be829cc035c0a7105e9806b821ca0adb056d045a415860ac208b482b3c159c1169055582aa822d20bcf0bc5045a415b60ada08a882b7c15bc1151056982b4822a20ac3056104544157e0abe08a88061c030c1139010d8086822720a9f054f044e40b8e05c6089c80a8c0544113900c380618224a05df02ef04494153e0a9e089282a6c1534112502e381718224a0b9f05cf04b6417560baa096c818bc0c5c12d905cd82e6825b20633031904b6417460ba2096c82e7c173c12c105d782eb825820bab05d504b040c5e062e096082f2c2b7412c1030d8186825520b8705c304aa40c2e0616095482c4c162412a905c182e0825520b8b0bab04aa40536029a094a8186c0c34129505c382e28252a0b7b05c304a5416260b7a094a81d3c0e9c1295057d82be823320af7057b046640bce05e608cc82bcc15e4119902f18178823320b0705830466415f60afa08c082c3c16241181057b82c3823020777057b046040bce05e608c0816bc0b5c0775015580aa80eea0bbb02d704bd4176602aa097a82ebc25cc12d505d5856f825aa0ba7097304b44174615be096882e7c25d412cd05cd84ba825920b97096f04b240c2e12be030a82e3c2564061505c584af825420b87095904a84170612b6094c82dfc255c129905bd84ad82eb2074f095705d640e96074e03a482dcc24dc0749030581d380c12075b0937018240e8e075a03a282dbc24d4074505b181d6824b207170935049640df60716037c82d7c245c06f902ff81c580bfa07230917017f40dde0722037682d6c245406ed05ab81c88243206df0915048640d8e06de036282d4c240c06c505a781b7823ea06eb0903047d40d7e06ea035e82d2c240406bd05a381ba823e206a70901047c40d3e06a6034e82d0c23cc069d059d81a9823aa06bb08f3047540d2e06ba034a82cdc23c40695059981ae823a2068308f1047440cb60682032c82cbc238c0659059581a08236a069308e3046d40c9e0692032682c7c2384064d058d81a4823620b1708e1046c4162611a608ca82c3c2f3c119505858469823220b070bcf0464415f611aa08c682bdc233c118d0579846a823120aef08cf04624030e117a00c282b7c22f41165056d845f822ba0ad308b904574159e117e08ac82b1c22e411590561845d82f220abf08b705e441556117608aa82a9c22dc1155010d8452804320aa3089f00864153e114a089882a6c227c113102db816d821e2029f014f043c4152e05b6087682a4c053c10ed054784368218a0a83086d0430414fe10de085e829ec21ac10bd053b843582172059b02cd042d414e6059a0858829ac213c108505318568821020a5b084f0420414ae109a083e8294c2144107905278426820f20a4b084b041d4148e109208388165c0b2c106d02a78153820520a430acf040a41476054e0812828dc2b3c102502b9815c82042051f028f0408414660572080e828bc0a3c101d02a1815082032050f02870406414560542080a8289c0a1c1015028b814582022042b021504044097e04be08068288c097c10090213810982012042307ff01084083e0ffe020e8104c20040411050f83fd80822040f07fb0103408160ffa02048284c1fdc040901fb83fb807ea03eb07f900fa4141e0fea01f480f8c1fe403e1050583fa807c203df07f300f74078e0fe601e280f0c1fc403c1050383e481ed20a0307c903d9413ee0f8e07b0827cc1f0c0f6104f783e381eba09eb07c303d7413ce0f8a07ac8278c1efc0f5904ef83e281eaa09db07bf03d5413ae0f8207a88274c1eec0f5104e783e081e9a09cb07bb03d34138e0f7a07a48270c1ef40f4504df83dc81e8a03b301d903be4077e03be077a80eec07740ef101b980dc81de209bb01dd03bb406ee0376077480dac06d40ee904db80dd81dca036f01b703b8405de02ee0770826cc06dc0edd017b80bd81db209af017b03b54056602b20768826ac1d940e9d04d383b181d3209a3075f03a64132e0ec6074a8264c1d7c0e9504c583b081d220987075b03a4413060ec20746825fc1d6c0e8d04bd83ae81d120977075703a2412d60eba07428257c1d5c0e8504ad83ac81d020947075303a04127e0eb2073e824ec1d4c0e7d049583aa81cf20923073903914123e0e6a07228243c1cd40e41047d839b81c7a08e70737038e411be0e66071a8231c1ccc0e31045f839781c6208bb0731038b411660e560716822ac1cc40e29044d839581c52088f072d03894110e0e4e07128220c1c3c0df5043f838781be20877070b037b410d60e1a06f48219c1c1c0de9) (ReplayFast.packedGroup 3 0x4f1827881e8209d304e903d04077603ba077e80ddc06ec0efd01b780db81dfa02f7017b03bf4077e03be077e826ec13740efd04db826d81dfa09b304d903bf4135e09ae077e80acc05640efd01dd80ee81d9a037701bb03b3406de036e076680bdc05ec0ecd01d980ec81d9a037301b903b3406d6036a076680bbc05dc0ecd04d3826981d42098b04c503a8412f6097a07508256c12b40ea104d5826a81d42099704cb03a84130609820750825ac12d40ea1049f824f81d42092b049503a84134e09a6073a8262c13140e7504bd825e81cea095b04ad039d4134609a2073a8261c130c0e7504bb825d81cea094704a3039d4124609220724823ec11f40e49046f823781c9208bb045d0392411ce08e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x50103db413de09ee07b68277c13bc0f6d04e7827381eda09c304e103db4140e0a0607a0827dc13ec0f4104f3827981e8209d704eb03d04138e09c607a0827cc13e40f41) (ReplayFast.packedGroup 0 0x503828181eda09f704fb03db413ce09e607b68275c13ac0f6d04e3827181eda0a03))))
def a15 : List (Nat × Nat) := [(97,0xb54092048022810c012008002800c004), (104,0x2d4047022001c008), (107,0x11fc2000fa07b03d01dc08003d01d80e806e), (134,0x2c00248114086009002800c004), (147,0x2d4047023001c00c), (166,0xe8470307303900cc064), (167,0x4d507d03d80f4076), (168,0x2bf1554124012), (170,0x76907e03e00f8078), (172,0x1ed0e7417c03e), (187,0x1ee0e7c17803c), (189,0x7b839d05f02f007c03c), (218,0x1ef0e8417803c), (219,0x7bc39f05f02f007c03c), (220,0x1f00e8c17803c), (221,0x7c03a105f02f007c03c), (236,0x1f10e9417803c), (238,0x7c43a305f02f007c03c), (239,0x1f20e9c17c03e), (240,0x880405), (241,0x884407), (247,0x110880a251), (248,0x1118812259), (250,0x223101c4b2251), (253,0x88c40b), (258,0x22410244b2251), (259,0x89040d), (260,0x225102c4b2251), (263,0x89440f), (264,0x112881a251), (265,0x8fc443), (266,0x900445), (303,0x90044106f03700bc05c), (323,0x24111141b805c), (325,0x24111141bc05e), (327,0x242111c1b805c), (336,0x90844506f03700bc05c), (339,0x24311241b805c), (348,0x90c44706f03700bc05c), (357,0xb4811c00e), (358,0x4a908003e81ec0ee04001e80ec06e), (363,0x76907f03e00fc078), (365,0x4d508003d8100076), (369,0x57e0490240024010), (375,0x2c00240114086008002800c004), (376,0x2e8169c144022), (377,0x5d0051027804401e), (383,0x197c19804c), (386,0x6b106d03500b4054), (389,0xe8470307503900d4064), (390,0x1c0c1d40e607201a80cc064), (395,0x76807903c00e4070), (396,0x3b41cfc1e4072), (403,0x5fa05602a0058028), (406,0x5d105602a0058028), (416,0xc405f9), (420,0xbf45d3), (421,0x62205a02b806802e), (423,0x5f905a02b806802e), (425,0xc90621), (430,0xc445fb), (431,0x64a05d02d8074036), (433,0x62105d02d8074036), (439,0xd34673), (442,0xc94623), (443,0x69c0660320098048), (446,0x6730660320098048), (453,0xdd86c5), (456,0xd3865f), (465,0x6ee06d03580b4056), (466,0x6c506d03580b4056), (467,0x1cf81cc066), (470,0x3771ac41a8054), (477,0x2e8169c13c01e), (479,0x4a908003e81ec0f404001e80ec074), (491,0x17e0b4c12c016), (492,0xbe8128014), (494,0x17e0b4c128014), (495,0x5fc2d304b025002c014), (500,0x17f0b54128014), (507,0x1920bec140020), (508,0xc8813401a), (509,0x324050026804001a), (514,0x1930bf4140020), (516,0x1920bec13401a), (517,0x64c2fb050026804001a), (519,0x1940bfc140020), (521,0x6542ff050026804001a), (524,0x1a60c8c14c026), (527,0x1a70c9414c026), (528,0x1a60c8c148024), (530,0x69c323053029004c024), (536,0x1a80c9c14c026), (537,0x1a70c94148024), (538,0x6a0325053029004c024), (541,0x1a80c9c148024), (543,0x6a432b), (544,0x1a90ca4148024), (545,0x6e434b), (547,0x1ba0d2c160030), (550,0x6e834d), (554,0x1bb0d34160030), (556,0x1ba0d2c15402a), (558,0x6ec34b05802a806002a), (559,0x6ec34f), (561,0x1bc0d3c160030), (567,0x6f034d05802a806002a), (569,0x1bd0d44160030), (574,0x6f434f05802a806002a), (579,0x6f4353), (583,0x1bd0d4415402a), (584,0x6f835105802a806002a), (586,0x1ce0dcc170038), (590,0x738375), (591,0x1cf0dd4170038), (593,0x1ce0dcc164032), (598,0x73c37305c02c8070032), (599,0x73c377), (602,0x1d00ddc170038), (605,0x1cf0dd4164032), (606,0x74037505c02c8070032), (607,0x740379), (608,0x1d10de4170038), (609,0x1d00ddc164032), (610,0x74437705c02c8070032), (612,0x74437b), (613,0x1d20dec170038), (616,0x1d10de4164032), (617,0x74837905c02c8070032), (618,0x1d30df4170038), (619,0x1ee0e7c17c03e), (620,0x1ef0e8417c03e), (621,0x1f00e8c17c03e), (622,0x1f10e9417c03e), (623,0x8083dd), (624,0x2030f7419404a), (625,0x80c3db0650318094046), (626,0x80c3df), (627,0x2040f7c19404a), (628,0x2030f7418c046), (629,0x8103dd0650318094046), (630,0x8103e1), (631,0x2050f8419404a), (632,0x2040f7c18c046), (633,0x8143df0650318094046), (634,0x8143e3), (635,0x2060f8c19404a), (636,0x2050f8418c046), (637,0x8183e10650318094046), (640,0x2070f9419404a), (641,0x81c3e30650318094046), (642,0x888409), (643,0x111080e251), (644,0x1118812251), (647,0x1120816251), (648,0x240110c1bc05e), (649,0x904447), (650,0x242111c1bc05e), (651,0x908449), (652,0x24311241bc05e), (653,0x112c1bc05e), (654,0x90c44b), (656,0x44906f03700bc05c), (657,0x950481), (658,0x954483), (659,0x958485), (660,0x25712141d806c), (661,0x256120c1d0068), (662,0x95c487), (664,0x121c1d806c), (666,0x25712141d0068), (668,0x12ac2000fa07b02000f4076), (669,0x9a84ad), (670,0x26a12ac1dc06e), (671,0x9ac4ab07a03b80e806e), (672,0x9ac4af), (675,0x26b12b41dc06e), (676,0x135c1f407a), (677,0x135c200080), (678,0x2bf1554120010), (679,0xb005550490240024010), (680,0xafc08a043002800c004), (681,0xb4c57f), (682,0x2d415fc13801c), (687,0x1698130018), (688,0x5a804e0260038018), (689,0xb50581), (691,0x2d5160413801c), (692,0x2d415fc130018), (694,0xb5457f04e0260038018), (695,0x2d51604130018), (699,0xba05a9), (700,0x2e916a4144022), (701,0x5a9051027804401e), (702,0xba45a7051027804401e), (705,0x16ac144022), (706,0xba45ab), (707,0x2e916a413c01e), (708,0x74007503980d4066), (709,0xbf05d1), (710,0x2fd174415802c), (711,0x17e0150028), (714,0x174c15802c), (715,0x2fd1744150028), (716,0x31117e4168034), (717,0x188015c02e), (718,0x17ec168034), (720,0x31117e415c02e), (721,0x325188417403a), (722,0x192016c036), (723,0x188c17403a), (724,0x325188416c036), (725,0x34e19cc19804c), (726,0x1a68190048), (727,0x34e19cc190048), (728,0x3771b141b405a), (731,0x1bb01ac056), (732,0x3771b141ac056), (734,0x3a01c5c1cc066), (735,0xe7c717), (736,0x3a01c5c1d406a), (737,0xe8471707503980d4066), (738,0x1cf81d406a), (739,0x3a01c0c1c8064), (741,0xed0741), (742,0x3b51d041e4072), (743,0xed473f07903c00e4070), (744,0x1d0c1e4072), (745,0xed4743), (746,0x74107903c00e4070), (747,0x3b51d041e0070), (748,0x1dac1f807c), (750,0x1dac1fc07e), (754,0x1d0c1e0070), (755,0x169813801c), (756,0x4d508003e810007a), (757,0x135c1ec076), (758,0xbe812c016), (759,0x12bc1dc06e), (760,0xc88140020), (761,0xd2814c026), (762,0x112c1b805c), (763,0xdc8160030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5500afc273402bf009500afc120402bf049900afc10a402bf01db00afc001402bf0b0b00afc019c02bf003d00afc11b402bf048d00afc31cc02bf0c3900afc318402bf000300afc0ccc02bf04a900afc286c02bf02a900afc2d8c02bf033b00afc022c02bf023d00afc19e402bf059300afc188c02bf03bd01984022e0676008b82408022e0926008b84eb8022e0ba2008b819c8022e14fa008b80458057e043e015f82328057e18da015f81f08057e06aa015f80af8164206ab03e101aac0d6406ab037301aa4057e0672015f82b88057e1972015f81cf8057e190a015f821c8057e08a2015f81fa8057e155e05c28045c0cec011704690045c022c02bd033b827e80cee16be0b6a80afc275c02bf05d100afc0ce402bf049300afc31b402bf015f019dc164406770641019dc0ee40677035b065940ce61542033985518170a02bf09d700afc174402bf049300afc0ce402bf043900afc170c02bf042d00afc114402bf03c100afc0e7c02bf015f019dc18540677035b065940ce608a60339865c80ce60782033981cf80ce606b60339865981852066b03c9019ac0f2c066b05c3019ac2a8c18d90333800a80cce00d60333806780cce08ee0333802a80cce09320333821480cce075e0333824180cce192a0333800380cce139a0333804a80cce03b6033384e480cce000a0333858580cce00ce0333801e80cce064a033380b980cce00060333825980cce02de033381e680cce0646033385cf80cce0606033381b780cce05ea0333819980cd6144a03358511800ba066703530199c000c066704b30199c0c8c066704810199c0054066700cf0199c30e40667006b0199c318406670c950199c06640667032f0199c060c066704650199c04240667023d0199c0234066700890199c0db40667059b0199c0edc06670b770199c0cc4066705e10199c164406670c6d0199c0dc418ad0331822580cc6073e0331805880cc6072e03318627832c2065f09890197c022c065f09bb0197c3374065f0a13001740c8e002a0323806780c8e18720323803580c8e18c2032384eb80c8e1622032384f480c8e020e0323801780c8e143a0323866e80c8e0116021e817ec16ec15d9023d811e82822046b023505044087e043e0a08817dc0bf4141102e181708282205ab02d5050440ab6055a0a08814ec0a741411026b8135828220487024305044090604820a08811fc08fc1411023b811d82822047302390504408de046e0a088119c08cc14110231811882822045f022f0504408b6045a0a088115c08ac14110229811482822044f0227050440896044a0a088111c088c14110221811082822032f019704f04060e030609e0817cc0bec13c102d38169827820533029904f0409a604d209e08101c080c13c101ed80f682782038301c104f040676033a09e080cdc066c13c1019980cc82782032b019504f04064e032609e080c8c064413c1018f80c782782031b018d04f04062e031609e080c4c062413c1018780c382782030b018504f0408f6047a09e08076c03b4137102f7817c826e205bf02df04dc40b4605a209b8814ac0a54137102678133826e20403020104dc407a603d209b880dfc06fc1371018180c0826e2026b013504dc40446022209b8807fc03fc137100fd807e826e201f700fb04dc403e601f209b8807bc03dc137100f5807a826e201e700f304dc403c601e209b88077c03bc1371019780cb826e2046b023504dc40b7605ee0aca8167c0b74159502ab816782b2a052702ab0565409b605260aca8132c0994159501ff80ff82b2a03cf01e70565406f6037a0aca80c1c060c1595017f80bf82b2a0267013305654043e021e0aca8076c03b4159500b3805982b2a012300910565401f600fa0aca8038c01c415950051802882b2a007300390565400ce00660aca8011c008c15950017800b82b2a0023001105654087e043e0aca810ec087404d9027f813f809b204df026f0136409de04ee026c8163c0b1c04d90315818a809b2050702830136409ce04e6026c813dc09ec04d9027d819d809b204f302790136409c604e2026c813ac09f404d90245813a809b202270113012240006000202448127c093c048902c58162809120627031301224095e04ae0244812ac09540489024b81258091204a3033901224093604a202448124c0924048901d5812680912038701d500e140716038a01c28188c0cd4038502c381888070a050302c300e140876050201c280ebc0874038501d380eb8070a03a301d100e140736039a01c280e4c0724038501cf80e78070a038f01c700e14072e03a601c280d8c072c0385019f80d88067a05d302e900cf40b060582019e810dc086c033d01a980d48067a036701b300cf406b6035a019e80d2c0694033d01a380d18067a035f033300cf406ae0356019e80d0c0684033d01a780d78067a027301a700cf404de0272013680a1c050c026d027f813f804da057f02bf009b40c3e061e0136810cc0864026d02e78173804da02eb0175009b4051e028e0136809ec04f4026d014980a4804da02830141009b4094e0662013680eac0754026d014580a2804da0277013b009b404fe027e01368089c094c022502bd815e8044a042f0217008940b9605ca011280d8c06c40225011b808d8044a022f0117008940ad6065e0112808ec047402250115808a8044a023f011f008940466023201128009c0ad40025026f81378004a041b020d0009405c602e20012809cc04e4002500cd80668004a0133009900094016600b200128041c020c0025024781918004a038b01c50009402a6015200128016c00b4002500e580728004a00cb0065000940006048e00008159c0acc0001020b810580002010300810000400fe007e00008190c0c84000100a78053800020057002b00004038e01c600008031c018c00010209810481fba040b020503f7407d603ea07ee80f8c07c40fdd0209810481f2a040b020503e5407d603ea07ca8108c08440f95050f828781f2a0a13050903e54141e0a0e07ca80f7c07bc0f95) (ReplayFast.packedGroup 3 0x35b803d80d6e0cf2035b82f180d6e1842035b85c780d6e05e2035b81a180d6e0aa6035b833d80d6e02a2035b821780d6e172a035b822880d6e0742058e803dc01ec0479033382ad80bca00f70485003dc036400f70087003dc028400f7007b00c14057e0906015f800a8057e019e015f864a8057e000e015f80358057e08ee015f802a8057e139a015f804a8057e0932015f82148057e03b6015f84e48057e000a015f85858057e02e6015f861c8057e18c2015f80af80cce009e033380b480cce09720333857e80cce15ee0333825480cce14360333815480cce14c60333811e80cce0cf20333831180cce073e045080afc120c02bf001500afc033c02bf0c9500afc001c02bf006b00afc11dc02bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48101adc0d6c06e7033b01b9c166c06e70c4f01b9c0ef406e7037901b9c0cc406e705e101b9c19e406e70b3701b9c08f406e705d501b9c0e4c06e70c8701b9c128406e705c701b9c11fc06e70a3701b9c0ec406e7038901b9c0da40b6d035b81a980d6e0682035b82c580d6e0666035b824280d6e01b2035b861e80d6e06da035b81dc80d6e16ee) (ReplayFast.packedGroup 0 0x6b7035301adc0d0406b7058b01adc0ccc06b7))))
def a16 : List (Nat × Nat) := [(0,0x7302180ec06e034019c08c02600b0038010007), (8,0x212022009002800c004), (9,0xb8822809402a00d003801800b), (11,0x21a022009002800c004), (17,0x21e022009002800c004), (21,0x88821808c02600b0038010007), (22,0x88822809402a00d003801800b), (25,0x22a022009002800c004), (28,0x22e022009002800c004), (31,0x8c821808c02600b0038010007), (40,0x236022009002800c004), (44,0x8e822809402a00d003801800b), (49,0x8f821808c02600b0038010007), (50,0x8f822809402a00d003801800b), (56,0x24a022009002800c004), (61,0x25c07f03901b80d406402d01580a804101800bc05a02b011004801c004), (62,0x24e022009002800c004), (64,0x94821808c02600b0038010007), (65,0x94822809402a00d003801800b), (69,0x38b84001fa0f207703801bc0d4068033c1920c105002300e006a03301900c005702080b805a02b0110078024004), (72,0x256022009002800c004), (76,0x96822809402a00d003801800b), (83,0x97821808c02600b0038010007), (84,0x97822809402a00d003801800b), (89,0x266022009002800c004), (102,0x9d822809402a00d003801800b), (113,0xa0821808c02600b0038010007), (114,0xa0822809402a00d003801800b), (118,0x6402a0130090022009002800c004), (119,0x21206402a0130090004), (120,0x21a06402a0130090004), (121,0x22a06402a0130090004), (122,0x22e06402a0130090004), (123,0x23606402a0130090004), (124,0x24a06402a0130090004), (125,0x24e06402a0130090004), (126,0x25606402a0130090004), (127,0x26606402a0130090004), (135,0x28e022009002800c004), (136,0x28e06402a0130090004), (137,0x7303200ec06e034019c0b0050024811804c008), (138,0x8883200d0058028012408c008), (139,0x8c83200d0058028012408c008), (140,0x8f83200d0058028012408c008), (141,0x9483200d0058028012408c008), (142,0x9783200d0058028012408c008), (143,0xa083200d0058028012408c008), (153,0x296022009002800c004), (154,0x29606402a0130090004), (155,0x6602280d805c028013409402a00d003801800b), (156,0x8f83580ec05e02c015c08c016), (157,0x8883300d805c028013409400c), (158,0x8e83300d805c028013409400c), (159,0x8f83300d805c028013409400c), (160,0x9483300d805c028013409400c), (161,0x9683300d805c028013409400c), (162,0x9783300d805c028013409400c), (163,0x9b83300d805c028013409400c), (164,0x9d83300d805c028013409400c), (175,0x1c5c25811c08003f81e40de06a03401920c105001fc0e0064030017809e04802080c005a01d00d004401c004), (184,0xa7822809402a00d003801800b), (186,0xa783300d805c028013409400c), (191,0x2a2022009002800c004), (192,0x2a206402a0130090004), (193,0x7202d01580a8022009002800c004), (194,0x21207202d01580a8012), (195,0x21a07202d01580a8012), (196,0x22a07202d01580a8012), (197,0x22e07202d01580a8012), (198,0x23607202d01580a8012), (199,0x24a07202d01580a8012), (200,0x24e07202d01580a8012), (201,0x25607202d01580a8012), (202,0x26607202d01580a8012), (203,0x7203201680ac0540260120024004), (204,0x28e07202d01580a8012), (205,0x29607202d01580a8012), (206,0x2a207202d01580a8012), (207,0x6b03200ec06802f01600ae050024811802c008), (208,0x8883580ec05e02c015c08c016), (209,0x8c83580ec05e02c015c08c016), (210,0x8e83580ec05e02c015c08c016), (211,0xa083580ec05e02c015c08c016), (212,0x9683580ec05e02c015c08c016), (213,0x9783580ec05e02c015c08c016), (214,0x9b83580ec05e02c015c08c016), (215,0xbf83580ec05e02c015c08c016), (216,0x8f83680f405e02e016c09401a), (217,0xa783580ec05e02c015c08c016), (222,0x2b2022009002800c004), (223,0x2b206402a0130090004), (224,0x2b207202d01580a8012), (225,0x6d03300f406c02f01700b6050026812803400c), (226,0x6d02280f405e02e016c09402a00d003801800b), (227,0x8883680f405e02e016c09401a), (228,0x8e83680f405e02e016c09401a), (229,0xa083680f405e02e016c09401a), (230,0x9683680f405e02e016c09401a), (231,0x9783680f405e02e016c09401a), (232,0x9d83680f405e02e016c09401a), (233,0xa783680f405e02e016c09401a), (234,0x8f83980ec06e034019c08c026), (235,0xb083680f405e02e016c09401a), (243,0x2ba022009002800c004), (244,0x2ba06402a0130090004), (246,0x2ba07202d01580a8012), (247,0x22110141a0050), (248,0x22310241b0058), (250,0x88c40706c03400b0050), (255,0x2be022009002800c004), (256,0x2be06402a0130090004), (257,0x2be07202d01580a8012), (258,0x89040906c03400b0050), (260,0x89440b06c03400b0050), (261,0xb0821808c02600b0038010007), (262,0xb0822809402a00d003801800b), (264,0x22510341a0050), (267,0xb083200d0058028012408c008), (268,0xb083300d805c028013409400c), (269,0xb083580ec05e02c015c08c016), (270,0x7503680f406e03601ac0bc05c02d812805401a), (271,0x7203501980c8022009002800c004), (272,0x21207203501980c8022), (273,0x21a07203501980c8022), (274,0x21e07203501980c8022), (275,0x22a07203501980c8022), (276,0x22e07203501980c8022), (277,0x23607203501980c8022), (278,0x24a07203501980c8022), (279,0x24e07203501980c8022), (280,0x25607203501980c8022), (281,0x26607203501980c8022), (282,0x7203501980c80540260120044004), (283,0x28e07203501980c8022), (284,0x29607203501980c8022), (285,0x2a207203501980c8022), (286,0x7203501980c805a02b0150044012), (287,0x2b207203501980c8022), (288,0x2ba07203501980c8022), (289,0x2be07203501980c8022), (290,0x8f83a80f406e03601ac09402a), (291,0xbf822809402a00d003801800b), (292,0x8883980ec06e034019c08c026), (293,0x8e83980ec06e034019c08c026), (294,0x9783980ec06e034019c08c026), (295,0x9683980ec06e034019c08c026), (296,0xbf83980ec06e034019c08c026), (297,0xbf83300d805c028013409400c), (298,0xa783980ec06e034019c08c026), (299,0xb083980ec06e034019c08c026), (306,0x2d2022009002800c004), (307,0x2d206402a0130090004), (308,0x2d207202d01580a8012), (309,0x2d207203501980c8022), (310,0x2da022009002800c004), (311,0x7502280f406e03601ac09402a00d003801800b), (312,0x8883a80f406e03601ac09402a), (313,0x8e83a80f406e03601ac09402a), (314,0xa083a80f406e03601ac09402a), (315,0x9683a80f406e03601ac09402a), (316,0x9783a80f406e03601ac09402a), (317,0x9d83a80f406e03601ac09402a), (318,0xbf83a80f406e03601ac09402a), (319,0x7503300f406e03601ac0b8050026812805400c), (320,0xb883680f405e02e016c09401a), (321,0xb083a80f406e03601ac09402a), (329,0x2de022009002800c004), (330,0x2da06402a0130090004), (332,0x2da07202d01580a8012), (334,0x2da07203501980c8022), (341,0x2ea022009002800c004), (342,0x2de07203501980c8022), (345,0xb8821808c02600b0038010007), (346,0xbf83200d0058028012408c008), (350,0xb883200d0058028012408c008), (351,0xb883300d805c028013409400c), (352,0xb883580ec05e02c015c08c016), (353,0xbe83680f405e02e016c09401a), (354,0xb883980ec06e034019c08c026), (355,0xb883a80f406e03601ac09402a), (359,0x2ee022009002800c004), (360,0x2ea06402a0130090004), (361,0x2ea07202d01580a8012), (362,0x2ea07203501980c8022), (366,0x2f6022009002800c004), (367,0x2ee06402a0130090004), (368,0x2ee07203501980c8022), (370,0xbc83200d0058028012408c008), (371,0xbc83300d805c028013409400c), (372,0xbc83580ec05e02c015c08c016), (379,0x2f606402a0130090004), (380,0x2f607202d01580a8012), (381,0x2f607203501980c8022), (382,0x36202d0146034), (391,0xbe83300d805c028013409400c), (392,0xbf83680f405e02e016c09401a), (393,0xbe83980ec06e034019c08c026), (394,0xbe83a80f406e03601ac09402a), (400,0xbf821808c02600b0038010007), (401,0x17e09604701fc0c103f81f00dc06403001780ae04f023810406002d0158074022004), (407,0xbf051825811c07f031818207f03e01b80c005e02b013c09004702080c005a02b00e8044016004), (408,0x4001e40f1070034019e0c105f02bc154092038018005c01e), (409,0xba00e004f018004401e), (410,0x74238b833c1920c704902280d4066), (412,0x74238b828c0d4066), (413,0x70033c1820a0049818005c01e), (426,0x36c19e0aa04f823011600a), (429,0x32405f825c10007903901c00de068033c1920c105001fc0e006e03501900c005a02b015009e04101800b405602200f004801c004), (643,0x222101c1a0050), (644,0x22310241a0050), (647,0x224102c1a0050)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750042c0054010b006b0042c3254010b00050042c2c2c010b01730042c02ac010b048d0042c033c010b0c390042c3184010b00030042c120c010b0c6f0042c021402d7009500b5c272c02d7028900b5c0e4c02d7035b00b5c07f402d701f700b5c0dcc02d703af00b5c2e7c02d7030300b5c0dbc02d702f500b5c0d4c02d7034100b5c166c02d7058b00b5c0ccc02d70c5700b5c0ef402d7004f00b5c05ac06af0c1501abc0dec06af04b901abc2bf406af03d301abc291406af035701e6c08f4079b05e3063640d6e002a035b803580d6e192a035b800280d6e1616035b805580d6e010a035b81c980d6e0906035b806780d6e012a035b814480d6e1396035b825380d6e091a035b863780d6e05b2035b823a80d6e064a035b80b980d6e0006035b825980d6e02de035b80b480d6e02ce035b81b980d6e0092035b81ad80f36009a03cd819d80f36197203cd862b80f3602c203cd81dc818520727048501c9c03640145035b81d780d6e08ea035b800a80d6e00d6035b864a80d6e000a035b858580d6e0156035b800180d6e0966035b81c480d6e173e035b865c80d6e0606035b862b80d6e06de035b82cd80d6e05ea03528024c0054009300cf0024c30e40093006b0024c318400930c950024c012c0093004901adc337406b7002f01adc288c06b70a13011e4059e008603928042c1234010b0c6f0042c0b64010b04750042c0054010b006b0042c3254010b00050042c2c2c010b03250042c02ac010b00cf0042c30e4010b0c610042c000c010b04810042c267c010b01670042c07f4010b01f70042c0dcc010b035b0042c0ebc010b004f0042c2e7c010b04b90042c12dc010b03030042c042c010b03cf0042c0f4c010b03d10042c0dbc010b01830042c0144010b03a30042c0bd4010b0a030042c19e4010b05e30042c147c010b0c9d0042c0d4c010b0aa50042c31b4010b008501e6c166c079b043901e6c1114079b045b01e6c0f8c086d016784cf8059e05b20167800a8059e00d60167864a8059e000a016785858059e064a016780b98059e019e0167861c8059e18c2016781e68059e009e016780b380f8602d203e1825c80f8615fa03e184fa80f86143e03e1808580f86047a03e1866380f86144a002e81e6c000c079b001501e6c01ac079b0c9501e6c0014079b0b0b01e6c02ac079b047501e6c1234079b0c6f01e6c12cc079b099f01e6c0e4c079b037301e6c0b64079b032501e6c05cc079b00cf01e6c30e4079b0c6101e6c0f24079b035b01e6c276c079b01db01e6c336c079b012101e6c0134079b002f01e6c3034079b016f01e6c327c079b0a13011840d6e075e035b85cf80d6e06b603cd818180f3606de02f481e4c00540793006b01e4c2c2c0793099f01e4c0e4c0793032501e4c05cc079300ab01e4c033c07930c3901e4c3184079300d901e4c022407930c3d01e4c322c0793038901e4c3374079309db01e4c04840793002f01e4c05bc07930a1501e4c2674043d0373859680dce015a037381ff80dce0972037381b98013a0727001501c9c01ac072700cf01c9c318407270c9501c9c036c0727004701c9c011407270cdd01c9c33a419d902d9823a80b66002a02d9803580b66192a02d9800280b66161602d9819280b66015602d9803380b66091a02d9800180b66096602d9806780b66090602d984ea80b6603f202d9857b80b66009e02d981b880b66020e02d9804a80b66133e02d981c480b6605b20393859980e4e0c2e0393862b8160205b3046d016cc005405b30483016cc11dc05b30c73016cc0b6418dd010780fc8041e13ae0107800a8041e00d6010785858041e064a010780b98041e019e0107861c8041e18c2010784e58041e0512010780b78041e1622010784f48041e020e0393801780e4e043e039380248337205b30003016cc005405b3006b016cc325405b30005016cc2c2c05b300ab016cc11d405b30493016cc2bdc05b3004f016cc12cc05b30067016cc0c9405b30371016cc0dcc05b301f9016cc275405b300cf016cc30e405b30c61016cc267c05b30323016cc287c05b30389016cc022c05b302d901c9c00bc072700c7066e4022e0296008b84eb8022e0ba2008b804580e4e06720393859b80e4e171e062081c4c0054071300cf01c4c30e40713006b01c4c3184071300d901c4c30f40713004101c4c337419e50373859680dce08520373853280dce08220373853e80dce148a037385c580dce16d6037385bb80dce18ae037380f980dce06fe0373824480dce07e60373864180dce09fe0373861e8142a06e301f901b8c01ac06e3047901b8c036c06e3004501b8c017406e30cdd01b8c27ac005d015f864a8057e000e015f80028057e0006015f82598057e019e015f800a8057e0906015f80358057e08ee015f802a8057e0932015f84e68057e1392015f80ed8057e0852015f804a8057e075e015f80af80dc614e60371853a80dc60ca6037181d580dc60746037182e880dc607620371819180dc61436037185b180dc606160371854f80532064701f90191c00540647006b0191c2c2c064703250191c05cc0647032300b74057e002a015f80358057e019e015f823b8057e00aa015f824c8057e0852015f80a58057e075e015f82418057e192a015f80038057e139a015f804a8057e03b6015f84e48057e000a015f85858057e00ce015f801e8057e064a015f80b98057e0156015f82468057e1872015f86308057e18de015f80af80dc6173a037180fc80dc6173e0371818180dc606de0371817a80dc606a6037181a080dc60b16037181ad80dc6009e037180b580dc609720371857e80dc607a6037181e880dc60216037181e780dc601d6037181d180dc60b6e0371853d80dc60762037180a880dc6029a037182a980dc60ba2037182f180bc206b7035301adc0d0406b7058b01adc0ccc06b7048101adc0d6c06e30a0301b8c023406e3008901b8c023c06e3036d01b8c0cec06e3059b01b8c060c06e303b701b8c315c06e3046501b8c0cc406e3037101b9c178418d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d982178114202d70b9d00b5c11d402d70b2d00b5c10a402d7037300b5c0ffc02d7040700b5c104402d700db00b5c011c02d70a7d00b5c33bc02d70c2100b5c0d0c0a65008b85b18022e054a008b81548022e0952008b80678022e1872008b82418022e15ee008b80278022e02d6008b81b98022e011602d9819d80b66012a02d9825380b66197202d9862b80b6602c202d9831080b660782045280b5c275c02d709d500b5c2e7402d700db067740216091a008580018021609660085800a8021600d60085816c80216010a016b8539805ae1502016b853a805ae1506016b8599805ae075e016b81d1805ae03b6016b8090805ae009a016b85a7805ae0c6a016b8253805ae076a04608042c0b64010b) (ReplayFast.packedGroup 2 0x35b819d80d6e1972035b862b80d6e02c2035b81dc8185206af067901abc164c06af062301abc0e7c06af0c5701abc114406af004f01abc298c097102d9815480b66173a02d9825480b6601b602d9802380b6619de02d9861080b660cf202d9831180b66068602d981cf80b660cf6))))
def a17 : List (Nat × Nat) := [(36,0x5f825811c07f03040fe07c03701a80c806002f015809e04702080c005a01d00d8044016004), (66,0x12c08e04001fc0f207203781a00c105001fc0e006e032018009e04d02080c005a01d00d804401c004), (69,0x9704b023c10007e83c81c80de06a03401920c1050026811807f03801bc0c806002b815009e04101800b404001d0090038018004), (131,0x25811c07f03040fe07c03701b40c806002b814009e04d02080c005a01d00d804401c004), (175,0x9604702000fe07903901bc0d006082800fe070032018009e04802080c005a01d00d004401c004), (179,0x9604702220fe03f81f00dc06002f013c09a04101800b403e01d00d804401c004), (181,0x5f825c11e08003f41e40e407083781a80d0064830414007f03801bc0c806002a013c082030016808804001d00d804801c004), (364,0x5f823c10007003401920c103f81c00de064030015009e041011008003e01d00d804801c004), (401,0x12c08e03f818207f03e01b80c806002b814009e04a02080c005a02b00e804401c004), (427,0x2000ee07003781a00c90608280134073038018005c01e), (429,0x2000f207603801bc0cf060828013407003000e805c01e), (440,0x17e09604782380fe06081fc0f806e030015c09e04101800b403e01d00d804401c004), (441,0x25c10007e83c81c80e106f03501a00c9060828013407f038018009e04101800b403c00e), (452,0x12e09604701fc0cf06081fc0f806e03201800bc05a027810406002f016807803a01b0088038014004), (457,0x9701fc0dc04101800bc05400e), (484,0x9604701fc0cf06081fc0f806e03201800bc050027813408203001780b405601d00d804401c004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x218192800860156002185b680086009e0021824580086019e0021861c8008618c20021800180086165a002182148008616660021803a8008608220021863780086154e00218554800861556002185848008616520021822b800860782002181e180086073e002185c5800860742002182548008607e60021859a8008614fa00218258800860926002182008008608060021854480086012e0021860980086008e002182cf800860aea002182b5800860a6e002181a18008601b20c348003c0054000f00cf0003c30e4000f006b0003c3184000f0c950003c000c000f04b30003c120c000f04770003c11b4000f00070010c2d0c00430b270010c2cf40043006d0010c0074004300190010c006c004300110010c00cc004300510010c01c4004300210049c12ac012703450049c0a3401270b990049c024c0707009501c1c0adc0707033d01c1c2c3c070700cb01c1c003c0707005701c1c014c070709f101c1c32740707008d066340086192a0021800a8008600d6002180678008618c2002180038008616860021861c8008600da0021824680086003e0021800e80086180a002182358008600060021801080e0e08ea0383801280e0e02a2038382a980e0e06b60383859680e0e08520383859980e0e08220383818d80e0e14fa0383855380e0e15520383858480e0e15120383859480e0e06fe038381cf815d206b703af01adc0d5c06b7037501adc242406b7039101adc0c0406b7091f01adc29440759035781ae80d5e01aa035781a480d5e02be035781de80dea06370b2d018dc10a406370b33018dc104406370c6f018dc0ffc14f9002585228009606fe0b6a8010c11b4004300150010c120c004304770010c32540043006b0010c033c00430c610010c001c00430b430010c30e40043006d0010c123400430c730010c00640043001b0010c01c4004300330010c00440043001f0010c007400430c050010c2cf400430b270010c0084004b046b0012c0154004b00570012c1264004b09cd0012c076c004b04290012c024c004b00950012c003c004b04810012c009406370325018dc05b406370183018dc2bdc0637004f018dc0cec063702a5018dc05ac06370aa7018dc2aa406370b09018dc187c0637044b022b40a960c2e02a5832880a960b0202a581de80cc202d703af00b5c0eb402d70c6f00b5c247c02d7016b0152c0e44054b090901ba405b6144a016d8511800ba02d7035d00b5c0d2402d7049300b5c2bdc02d7004f00b5c0cec02d7015100b5c29f402d7055300b5c035402d7015f00b5c315c02d703bd00b5c0d5402d70a9700b5c0cc402d705e100b5c2cdc02d70c6d00b5c0f2c07e9015f82ad815f201ab05b5006ac168401ab058b01784001e002a000780678001e18720007864a8001e0006000782598001e00d60007823b8001e000e00d5825580356068a00d580be80356054600d585858035602e600d5815b80356173200d5861380356050a00d5814680356013e00d5809780356060600d581c58035601aa015f84c38057e1326015f802b8057e00a6015f824c8057e13e2015f82148057e19c6015f81d78057e099e015f81d88057e099a015f80f58057e0482015f85cf8057e0b62015f82e88057e1422015f80fc8057e0616015f80b78057e07ca09c6806ac325401ab0007006ac0d1401ab04ab006ac005401ab006b006ac05f401ab0b0b006ac0adc01ab0b99006ac0a3401ab012f006ac027c01ab0303006ac0a1401ab0325006ac019c01ab02a3006ac033c01ab0c39006ac318401ab0003006ac12cc01ab0477006ac07a401ab0085006ac338c01ab0cb7006ac015401ab00cb006ac07e401ab0197006ac2e7c01ab09ff006ac0ebc01ab0bf5006ac01d401ab00d500afc247c02bf0a5301bb4032e005e00cb818d8032e01960cdc806ac000c01ab04b3006ac2cb401ab0429006ac01d401ab00ad006ac104401ab0c6f006ac12e401ab03ff006ac013c01ab0a7d006ac0e9401ab0c2b006ac0dc401ab031b006ac122416ed008581a28021609560085815b8021617320085814680216064a0085815180216192a008584ea8021613b6008580fb8021619b60085867a8021601aa031c8003c0054000f00cf0003c30e4000f006b0003c3184000f0c950003c000c000f04b30003c11dc000f008b0003c0014000f00070042c021402bf0b0b00afc123402bf0a5900afc2a6402bf0a9b00afc2a7402bf0aa700afc2aa402bf0aab00afc2c2402bf00ab00afc0c9402bf045700afc2ca402bf04a900afc0f1402bf03c100afc0f0c02bf039f00afc2e2c02bf046100afc2cd402bf044f00afc126402bf04b100afc2a4c02bf03f300afc015402bf041d00afc2c9402bf047500afc2cb402bf049300afc2c1402bf0a8900afc0e0c02bf009700afc07dc02bf004700afc32b402bf00d900afc0f2401450097852c8025e060a0097848f8025e15e20097817a8025e06a6009782cd8025e01b2009780518025e01120097803d8025e19a2009781a181a22011704830045c11dc011709930045c2654011709b10045c015c011700530045c025c011700930045c27c4011704a70045c286401170ce30045c0a6c05210085800a80216019e0085861c80216192a008580018021609060085800280216000e008580af80216010a008b82548022e0552008b81528022e16c6008b8045805ae14ea016b8599805ae0c2e016b8328805ae0ca6016b81cf805ae0ba2016b8118805ae08a6016b8253805ae0872016b804a805ae0616016b84cf805ae193e016b81d8805ae009a03aa8045c2d8c011702a50045c0aa401170b9d0045c12a4011704750045c11b4011700150045c120c011704770045c123401170c730045c01ac01170b0b0045c0c94011701730045c02ac011700670045c033c01170c390045c318401170c950045c31bc0117008b00b5c05ac02db02d900b6c0d5c02db023d00b6c076c02db012100b6c2de402db004d00b6c2d3c02db021f00b6c129c02db035b00b6c013c02db016d01dac042c0971) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b8023801ee19de007b81b880e8a006300210018c0ebc00630c950018c001c006309ad0018c26a4006300090018c11d4006301790018c00540063006b0018c2c2c006300ab0018c2db40063004f0018c122c006300cf0018c30e400630c610018c000c00630c6f0018c00c400f700b7003dc2e7400f701fd003dc07e400f701f7003dc2e7c00f70303003dc0dbc00f702f5003dc0d4c00f70341003dc162c00f70333003dc315c00f7059b003dc036400f700a3003dc021c00f70089003dc30f400f70041003dc01ec012706430049c0144012705e30049c0ee4012704650049c0dec01270359063640086192a0021800380086135a002184d4800860012002180bc80086002a00218035800861616) (ReplayFast.packedGroup 2 0x3dc0ebc00f70475003dc29cc00f70a75003dc29dc00f705c9003dc194c00f7007b0043c1604010f0c570043c185c010f00d90043c30f4010f06350043c0ee4010f01f30043c0dec010f0a330043c0d6418d9007b800a801ee019e007b861c801ee00d6007b8630801ee192a007b80fe801ee01b6))))
def a18 : List (Nat × Nat) := [(3,0x4b023810007f03c81bc0d006082800fe064030013c09004101800b403a011), (16,0x12c08e04001fc0f207083781a00c105001fc0e0064030013c082030016807402200e), (18,0x1bc0a004d024c11c01e), (24,0x25811c08003f81e40e406f03501a00c105001fc0e0064030013c082030016807402200e), (61,0x17e09704b023c11c07f03801bc0d5067830414007f03e01900c004f02080c005a01d00d804401c004), (66,0x4702220fe03f81c40c805b027810406002d0110074022004), (69,0x25811c03e01c00c806002a00f006002d0100074018005), (101,0x5f825811c07f030410007f03e01d80dc06002f013c0820300168074022004), (106,0x1888b4e0e0057018005c022), (175,0x1748b4e0e004f018004401e), (181,0x2aa84001e40e407003781a80d006603041540a004702300e006002b815009e02e011007802400a), (182,0xbf03f818207f03981b80bc041), (338,0x10007903801aa0d00678304154092038018005c01e), (397,0x4001fa0f207203841bc0d00660280124060), (427,0x311169c1c00de060828013408e03000b804401e), (429,0x5a707003781820a004d02380c005402400b804401e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7d000ec2a3c084d001985c5800660a5e0019829980066085e04508006c027c001b009d0006c0c0c001b00370006c266c001b01970006c12dc001b0b730006c30dc009d0007800a8001e00d6000780678001e18c20007864a8001e0006000782368001e000e000d804d800360656000d815d80036161e000d84c880036000a000d860180036004e000d85fd80036164e000d859e80036003a000d800f8003602da000d82e8800360012000d8006800660956001981a280066184e0019815880066138a0019814680066013e001980978006600da00198181800661402001982ed800660716001981d88006616fa0019854f80532001b006b0006c0054001b001d0006c007c001b00090006c11ac001b00210006c00340033047b000cc16cc00330559000cc177c003303bd000cc0e7c00330b3f000cc31ec0033044905524003600d6000d800a80036003a000d800f800360012000d800c8003608d6000d80678003618c2000d864a8003603ce000d80068028e091600a384d48028e16da00a380518013a001b001f0006c0084001b00190006c0074001b046b0006c0054001b0c610006c120c001b04770006c11b4001b006d0006c1234001b001b0006c31cc001b000d002740086154e00218554800860c3e0021858480086073e0b28800dc1234003704b7000dc2bf400370af7000dc05740037021f000dc060c00370289000dc076c0285000d824680036075e000d86308003608ee000d819d8003603ee000d80a880036075a000d8637800360aa6000d848f8003606b6000d81c88003608ea000d84848003600aa000d81ba8003603b6000d806a800360306000d82498003602d6000d853e800361496000d852080036152e000d859b8003618da000d81e580fd20013046b0004c033c001304770004c2cb4001304290004c2ccc001300750004c1044001304990004c0154001304750004c00940013031b0004c29f400130a530004c2a2400130a870004c0dfc001304b90004c15740013004f0004c07e4001301630004c00840013028d00a14001e002a000780358001e019e000786308001e192a000780018001e09660007861c8001e000e000984d6800260916000984d48002616da00098027800260012000d823580036164e000d859e80036180a000d800e800360032000d800d80036003e000d80f3800360146000d80fc80036075e000d819d8003602a2000d82a9800360016000d823a8003606ae000d81ba800361212000d81c88003605fe000d848f8003614aa03ac8005c2db40017004f0005c0cec001703450005c12ac001701790005c26a4001709ad0005c3254001700cf0005c00540017006b0005c11dc0017046d0005c0154001700570005c1264001701e50005c11c4001704970005c336c001700850005c2c3c001704670005c27140017000b0006c0034017302af005cc0cf40173002f005cc0c7401730489005cc02e403fb0c5300fec0de403fb01fd012cc29f404b30c9b012cc151404b3036b0319407f606d201fd81b28150a03f30c6100fcc11dc03f30b2d00fcc10a403f30b3300fcc01d403f3041100fcc126403f302ff00fcc31bc03f3005500fcc242403f30a9d00fcc11d403f3037500fcc009403f3035d00fcc054403f30a7d00fcc0d2403f3055300fcc2a2403f3037f02be4028e18c200a380108028e067600a380a88028e0aa600a38051807e6154e01f98554807e6161201f9830f807e6089604568051c0ebc014704b30051c11dc014701f70051c0eb4014700a300fcc247c03f3049700fcc0e4403f30ce300fcc242403f3005500fcc0dd403f3047501ab407de0ca201f782e4807de0b0201f7830b807de171e01f781cf807de077a0c7a8051c0cec014703af0051c0eb401470c6f0051c29f40147091f0051c0e44014709090051c0dd40147035d0051c0d5c014700d50051c0d24014700bd0051c057c014705e10051c0ef401470b370051c0de4014703670051c2a3401470c6d0051c290c07e90021823b800860852002185998008600ea0021824c8008618de0021802a80086154e00218554800861612002186568008608ea00218594800860782037a8004c001c00130b6d0004c013c001301790004c26a4001309ad0004c0054001300cf0004c30e400130c950004c000c001304b30004c01ac001304770004c2c2c001300670004c02ac001302b70004c0c94001300090010c12ac004303450010c0a8c004300850010c309c004302b10010c26fc004302610010c0964004302630010c0a14004300210051c025c014700550051c00c4014704990051c07940147066b01204025e02f20097800a8025e00d6009785858025e064a009780b98025e0156009785b68025e009e009784d48025e019e0097861c8025e18c20097864a8025e08ea009780438025e01260097811e8025e144a009782c98025e19a20097862b8188a012709d70049c07e4012702390049c05bc012704c70049c2684138d008780bc8021e002a008780358021e1616008781928021e02e6008784d68021e019e008786308021e192a008780fe8021e008a0087866e802fa006300150018c01ac006300cf0018c318400630c950018c11dc006300550018c00f4006304990018c0794006302410018c2894006309d70018c178c006305930018c147c00630c210018c182c00630cd10018c122400630c4f0018c188c00630b3706434008613520021824580086165a002182148008616660021803a800860822002181c38008618de002181818008615320021854d800860b620021849f80086128a002182e1800860ba6002182e8800860766002184eb80086080203a48004c001c001301790004c00540013006b0004c2c2c001303250004c02ac001300670004c2db40013004f0004c26a4001309ad0004c3254001300030004c12cc001304770004c0024004300210018c01ec006300310043c295c010f0aa70043c2aa4010f0aab0043c2c24010f0b290043c0f0c010f0b350043c1184010f04990043c2a4c0839) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f82458007e16da001f80278007e07e2001f85a38007e07d6001f861b8007e19d6001f85168007e1716001f863a8007e003e00378637800de161a0b08800fc120c003f0415000fc0f9c003f04a7000fc10f4003f0095000fc13fc003f050b000fc1204003f03b701cb40076002a001d80358007608da001d864a80076019e001d8001800760966001d804580076000a001d80138007600ce001d801e80076008e001d806d80076064a001d8599800761872001d8003800760936001d863080076091a001d80b3800760952001d8677800761842001d81a180076003a001f86378007e154e001f85548007e08ae0b08800ec2ccc003b0019000ec30dc003b004f000ec12e4003b0a8b000ec2984003b) (ReplayFast.packedGroup 2 0x1d800a8007600d6001d823680076192a001d8067800760006001d8259800760116001d800280076004e001d8033800761666001d861c80076000e001d824d8007618c2001d82418007608ee001d823c8007601b6001d801e8007600ba001d860f800760086001d80238007619ba001d800e8007e001a))))
def a19 : List (Nat × Nat) := [(3,0x11c08003f81e40de068030414007f032018009e04101800b403a011), (4,0xaaa12d08e04001fa0f207083781a00c105001800a004f02080b805a02000f007401e00c), (5,0x5702380fe07903801bc0c105002380fe07c03881b80c806002f013c09204101800b805a02200f0074034011), (6,0x2000f2070837c1a80a003201680a804f026012004401f00b8048014004), (12,0x2000ee068032418209303c01cc0e0041), (13,0x1c709681c80c8054028013c09a02d011007402400f006002800c004), (14,0x12c08e04001fc0f207083401820a003f81c00c8060027810406002d00f807402200e), (16,0x8003941c00d006081c00c002e), (24,0x2fc12e08f04701fc0f2072038019e0c104001fc0f806e03501980c806002d013c09804101800b405002200e806802200e), (67,0x12c08e03f818207f03e01b80c806002d013c09204602080c005a01f00e806c02200e), (73,0x29c0cf06081fc0dc06a03301900b4057028013c098046020808803600e), (75,0x25811c07f03801bc0c105002000fe07c03701a80cc064030016809e049023010406002d00e806c02200e), (251,0xf207203801bc0d5067830414008e038018005c01e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1730025c30e400970c610025c120c009709cd0025c2724009701db0025c02540097016f0025c1204009703230025c06640097032f0025c060c009701090025c08f40097008d0025c02240097033b0025c0a9400970b910025c16440097057f0025c15c4009703b701984011e091a004781928011e00ce004780358011e002a004780678011e192a004780458011e1872004786308011e01b60047801e8011e02ce004780238012e0952004b816c8012e19de004b80398012e0ca60c6e8021c00540087006b0021c11b400870c950021c033c008700030021c12cc008700070021c014c0087008b0021c0014008700270021c0c94008700670021c007400870c390021c126c008704830021c007c008703f10021c010c009700450025c122c009700730025c012c015f02a90057c0cec015f008f0057c1944015f06170057c0a94015f039f0057c1204015f04530057c129c0129008f86378023e1722008f82c88023e017a05708039c2a9c00e70aa90039c115c1611004b800a8012e00d6004b82368012e004e004b81928012e0936004b80b68012e0916004b82598012e00a6004b80338012e003e004b80218012e02e6004b81d78012e019e004b864a8012e0116004b861c8012e18c2004b80398012e011e004b84ea8012e13ea004b8025802be02de00af8082802be162600af8057802e614e600b9852a802e614ee00b982e4802e60b7200b980a8802e6124a00b982a9802e6123e00b98178802e60b5600b982c5802e605ea00b981a980d02015f03af0057c0eb4015f0c6f0057c247c015f00b70057c0e44015f01510057c2e44015f09090057c154c015f055b0057c0dd4015f057d0057c0d740691008f800a8023e00d6008f82368023e004e008f81928023e0936008f80b68023e00a6008f800f8023e07d6008f80b98023e0156008f80678023e192a008f80458023e1872008f86308023e011e00af8051802be020a00af80808060a014700150051c01ac0147046d0051c009c014703250051c05cc014700cf0051c32540147008b0051c3184014704830051c05bc014700bf0051c335401470cdd0051c271c014700c70051c0a5c014700950051c129c0521008f81d78023e0936008f82418023e133e008f84d08023e012a008f81c98023e02de008f82538023e0202008f865c8023e1642008f821180e8a00e705d10039c0fac00e700150039c01ac00e7046d0039c009c00e701730039c02ac00e703af0039c033c00e704b30039c325400e7008b0039c30e400e7049b0039c318400e704770039c015400e700730047c29cc011f0a550047c29dc011f05c90047c026c011f09d50047c27b4011f05b90047c16dc011f016f0047c2494011f03b10047c040c011f01050047c247c011f014d0047c16ac011f0a9f0047c0bd4011f030b0047c0d4c011f03410047c162c011f02f10047c154c011f01510047c2c4c011f04690047c023c0059009b800a8026e00d6009b80678026e08ee009b802a8026e08da009b80138026e02e6009b864a8026e0906009b862e8026e19c6009b80808026e03d6009b814d8026e02de009b80438026e138e009b850b8026e143e00948043c120c010f09a30043c04ac010f00950043c129c052100738245801ce18720073824d801ce096600738637801ce016e007380398021e17220087862d8021e0b22008784f68021e017a008780b78021e0ae2008780818021e020a0087806c8021e1912008785a28087a008b03af0022c027c008b012f0022c0eb4008b03030022c247c008b0b550022c2e44008b03330022c162c008b03410022c0d4c008b02f50022c16ac008b0a4f02d74010e00d60043800a8010e019e004382598010e192a004380458010e1872004386308010e01b60043801e8010e008e004380228010e00860087866e8021e19d6008780108021e00ae0087816c8021e19de008783298021e015e0c6e802bc00f400af0043002bc011c00af0015002bc033c00af0c39002bc01ac00af0c61002bc325400af016d002bc0dc400af0197002bc060c00af010500434014e002a005380678014e18720053824d8014e00d6005386308014e192a0053823b8014e08da005382558014e068a005380be8014e0546005380138014e02e60053815b8014e064a005386138014e0562005380b68014e050a005381468014e0126005384c38014e13260053802b8014e00a6009b84f88026e19c6009b862d8026e03d6009b81208026e15ee009b85088026e009e009b80b78026e07d609c68049c0d14012702a30049c05f4012704ab0049c00540127006b0049c11b4012700270049c0adc012702b10049c0a34012702850049c0c940127016d0049c309c012701730049c033c01270c390049c318401270c950049c11dc012700cb0049c021401270c8d0049c283c0127023d0049c2db4012709bf0049c09040127004f0049c338c01270093002a40076000e001d824d80076192a001d8001800760966001d806780076002a001d80358007608da001d804580076000a001d801380076064a001d800e8026e02a6009b80278026e0972009b825b8026e15fa009b857b8026e003e009b82468026e00ba009b854c8026e1536009b85538026e1552009b85848026e08ae009b85948026e0952009b81cf8113a00bb0007002ec2a2c00bb05b7002ec042c00bb006b002ec005400bb00cf002ec000c00bb04b3002ec325400bb008b002ec2ccc00bb049b002ec11dc00bb0309002ec31bc00bb0a61002ec298c00bb03d1002ec109c00bb05bd002ec126400bb0a8f002ec015400bb0a7d002ec28c400bb0b8b002ec2a9400bb04a5002ec00dc00bb04a9002ec114400bb052f02ea400de002a00378067800de187200378035800de18c2003780b6800de0092021e800fc013c003f04b9000fc12dc003f010b000fc2db4003f0af7000fc2bf4003f0015000fc01ac003f046d000fc009c003f0325000fc033c003f0c95000fc022c003f0c39000fc3184003f009d000fc01bc003f0131000fc056c02d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b82598012e000e004b80298012e0116004b80028012e004e004b81928012e0936004b80b68012e0ba2004b800e8012e0086004b80238012e091a004b80b98012e0156004b861c8012e18c2004b823b8012e07e2004b80398012e0296004b80258013600aa004d8024801360112004d866d801360242004d802680256005e009580b780256181a0095850980256043e0095819c8025608ca009584ce80256011a0095819d8025600ce00958636802560c2e0095815280256071a06348046c1214011b00d900504022600060089825980226000e0089824d8022600d60089800a80226019e0089864a8022600a60089804580226000a00898021802260096008980248022608ee0089802a8022607e20089800e8022608da0089801380226008e00898246802260156008981d7802260906008981c4802260676008980338022614e60089853a80226054a008981d1802260902008980838025200cf00730033c31bc00cf0b910033c156c00cf05910033c15c400cf0cb90033c0e7c00cf04390033c114400cf042d055240126002a0049803580126019e0049823b8012600aa004982468012608da0049801380126064a004980928012619b20049860680126169e0049808380122009700070025c0fb4009700150025c01ac0097046d0025c3254009700cf0025c000c009704b30025c014c0097008b0025c0014009700270025c0c940097049b0025c05b40097001d0025c010c009700470025c26a40097) (ReplayFast.packedGroup 0 0x4b800a8012e00d6004b82368012e192a004b80678012e0006))))
def a20 : List (Nat × Nat) := [(14,0x9604702000fe07903841a00c105001fc0e0064030013c082030016807402200e), (15,0x9604701fc0ce06081fc0f807003201800bc0500278130082030016807402200e), (27,0xbf04b02380fe06081fc0f806e03501980c806002f015809e04702080c005a01d00d804400c004), (33,0x4b023810007f03c81a00c105001fc0c80600278130082030016807402200e), (34,0x10007903801be0d006782800c0054026012004401e), (35,0x4b023811108003f81c00d006081fc0f807003201800bc04f026810406002d00f807402200e), (36,0x25811c07f03040fe07c03701900c005e02e014009e04d02080c005a01d0088038016004), (37,0x9604702000fe079034019e0c105001fc0dc064030013c082030016807402200e), (41,0x12c08e03f81be0c103f81f00e2064030013c082030016807402200e), (43,0x2fc12c08f04701fc0c103f81f00dc064030017809e04c02080c005a01f00e804401c004), (46,0x2fc12c08e04001fc0f207203841a00cc063830414007f03801980c806002b013c08e04101800b403a011), (51,0x8003f41e40ee070037c1a80d00678330182092038018005c01e), (57,0x10007703941a0070), (67,0x16c09601f00e0064027813009603c01800b401800b), (70,0x9701fc0dc04101800bc04c00e), (71,0x8003f41e40e4070037c1a80d00678320182092038018005c01e), (73,0x25811c07f03040fe07c03881900c005e027810406002d00e804401c004), (77,0x25811c06501f00e407003701900c005e02d014009e04c024810406002d00e806802200e), (81,0x25811c07f032818207f03e01c00dc06403001780b4050027813009204602080c005a01d00d804401c00a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2781cf8009e167e002781ca8009e08a20027855882a92002b0043000ac0054004f006b0013c11b4004f0c950013c033c004f00030013c12cc004f00070013c014c004f008b0013c0014004f00270025c0c94009701730025c30e40097049b0025c31840097016d0025c012c009b004f0026c05a4009b0afd0026c2bdc009b01210026c048c0479) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa750025c08f400970c6f0025c19e4009706230025c298c0097039f05a04009e00e6002785a38009e0676002780338009e0ca2002782e48009e0b020027830b8009e077a) (ReplayFast.packedGroup 0 0x25c125c0097))))
def a21 : List (Nat × Nat) := [(10,0x4b023810007f03c81a00c105001fc0dc064030013c082030016807402200e), (19,0x4001fa0f207703801be0d006783301820a0038018005c01e), (37,0x4001dc0e4070036c1a00cc06383040e006a03301900c005602a00b8044012)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s22 := by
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
  exact h22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1668 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1668 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1668 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1668 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1668 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1668 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1668 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1668 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1668 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1668 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1668 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1668 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1668 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1668 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1668 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1668 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1668 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1668 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1668 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1668 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1668 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1668 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1668 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1668 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1668 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1668 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1668 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1668 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1668 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1668 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1668 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1668 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1668 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1668 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1668 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1668 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1668 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1668 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1668 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1668 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1668 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1668 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1668 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1668 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1668 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1668 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1668 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1668 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1668 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1668 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1668 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1668 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1668 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1668 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1668 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1668 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1668 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1668 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1668 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1668 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1668 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1668 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1668 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1668 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1668 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1668 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1668 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1668 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1668 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1668 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 21, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1668 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4501) : outRef i%2≠0 → outRef i/2<1668 ∧ newAt (outRef i/2)=i := by
  by_cases he0_35 : i<2240
  · by_cases he0_17 : i<1088
    · by_cases he0_8 : i<512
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
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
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
        · by_cases he12_14 : i<896
          · by_cases he12_13 : i<832
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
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
    · by_cases he17_26 : i<1664
      · by_cases he17_21 : i<1344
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
      · by_cases he26_30 : i<1920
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
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
  · by_cases he35_53 : i<3392
    · by_cases he35_44 : i<2816
      · by_cases he35_39 : i<2496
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
      · by_cases he44_48 : i<3072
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
    · by_cases he53_62 : i<3968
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
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
      · by_cases he62_66 : i<4224
        · by_cases he62_64 : i<4096
          · by_cases he62_63 : i<4032
            · have h := routePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
          · by_cases he64_65 : i<4160
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
        · by_cases he66_68 : i<4352
          · by_cases he66_67 : i<4288
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
          · by_cases he68_69 : i<4416
            · have h := routePg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4501 → wantedMask (newAt (0+i.val))=get4 s22 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4501 → wantedMask (newAt (64+i.val))=get4 s22 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4501 → wantedMask (newAt (128+i.val))=get4 s22 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4501 → wantedMask (newAt (192+i.val))=get4 s22 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4501 → wantedMask (newAt (256+i.val))=get4 s22 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4501 → wantedMask (newAt (320+i.val))=get4 s22 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4501 → wantedMask (newAt (384+i.val))=get4 s22 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4501 → wantedMask (newAt (448+i.val))=get4 s22 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4501 → wantedMask (newAt (512+i.val))=get4 s22 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4501 → wantedMask (newAt (576+i.val))=get4 s22 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4501 → wantedMask (newAt (640+i.val))=get4 s22 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4501 → wantedMask (newAt (704+i.val))=get4 s22 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4501 → wantedMask (newAt (768+i.val))=get4 s22 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4501 → wantedMask (newAt (832+i.val))=get4 s22 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4501 → wantedMask (newAt (896+i.val))=get4 s22 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4501 → wantedMask (newAt (960+i.val))=get4 s22 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4501 → wantedMask (newAt (1024+i.val))=get4 s22 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4501 → wantedMask (newAt (1088+i.val))=get4 s22 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4501 → wantedMask (newAt (1152+i.val))=get4 s22 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4501 → wantedMask (newAt (1216+i.val))=get4 s22 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4501 → wantedMask (newAt (1280+i.val))=get4 s22 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4501 → wantedMask (newAt (1344+i.val))=get4 s22 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4501 → wantedMask (newAt (1408+i.val))=get4 s22 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<4501 → wantedMask (newAt (1472+i.val))=get4 s22 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<4501 → wantedMask (newAt (1536+i.val))=get4 s22 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<4501 → wantedMask (newAt (1600+i.val))=get4 s22 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 4, newAt (1664+i.val)<4501 → wantedMask (newAt (1664+i.val))=get4 s22 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1668) : newAt i<4501 → wantedMask (newAt i)=get4 s22 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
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
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
