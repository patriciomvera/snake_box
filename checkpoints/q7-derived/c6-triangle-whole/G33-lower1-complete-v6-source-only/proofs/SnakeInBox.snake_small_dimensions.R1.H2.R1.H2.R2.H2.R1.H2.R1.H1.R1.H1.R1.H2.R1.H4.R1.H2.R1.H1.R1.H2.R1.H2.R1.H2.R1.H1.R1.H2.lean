import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x58c77f05947a104641471e7c1441e790bf00707890d6052a0d246070d385271b4c35414a06024505105086421f0871104077043207841bd151c1b9440c431057c17c05fc17b117c45e04e8019006c44005541d6056815905e0174094813309181b007d81f507d01a5069017705d8121 else 0x28f06d62594aaf1b5c96728e460c2360608278060a2358aae182c8d7466918b4565147442c53a20f053f14f452f20cc52c277852d20c4a3814b883227747a8462478210dc4440d8882f0d7435e258c3604621156442022a1e5023008b5107079878107a81e9211c845070c8444551106) else (if page < 3 then 0x44c11121bdc6f51b806e62f446e82f5c6e91b7cbda1b946e7184c611314c54014d853430e0455431c3740dac36e0db43670da4b78467910f08dc25b2c8425c2d7cb1b0974bcd2f28b1f2d70b622d750c42c9116d446d1bf46c119b463115a452110c1bb4a4e1bfca4f2b106d825a06d5 else 0x471d1a7459911831b0ad72b50ad348e52374718c5d2b04abe3164ab833f1236473d1b3465517e4590a4b2920a472918cf230f8a3f290cc40339d22248011ce47111a4465117d458d1152618983260498025bc96e25dcbe523788e223848e02e10cf720d883a20e0ce147650cb4731160)) else (if page < 6 then (if page < 5 then 0x261cebf3e20ebb3e8cebd3e18fb23af8f873e88961256c9563ab0ead3ab8f7b232483e20fcf9a3e5cf95208c82420947993dfcf783dd4f743adceb83c44f423ae4f341b1c5fa150cf293c8cf221474520115c4581164f033bf4efb3be823f3aa8ea23a8523a48e1225486521148091d1 else 0x32bd056317cf3f41ecc503118c443c7906930d4c033b24ec84118e9d2f0cbef2fb0bf42fb4bf72fb8bf92fc8eb34040bf540bd0113d38afc2c04af82c10af92bf8b062be8aff2c08f373ce0fa53ce4fa63f30aa62ab0aa83cb8f9b3ca8f153f2cf8a3c5cf8b3f28a3628c8f052754fc7) else (if page < 7 then 0x3104c092b30ab92964a442794999263c979238c85220ec7af1c046ea185455b14dc4700ddc2610418ffc40010013ffd0024014da23684d94364cd7e35fcfe73fa4feb4200fe841fcd7841d4fd63f6106e3f650704280d5b34ecd383f10fc54140d0033d0cee33accec3e40cde32c8cb0 else (if page < 8 then 0x1ed47731ddc7621c9c71a1c346b61ac06bb1a7066f198c658193c63e18c862317a45e3173c5a81680593162057c159c514141c4e913404c812ec4ae128c497122c42910b841810443d80f283bd2f250062c3cffa2b90dab3614d66357cd5834f8d0e3414cfd33ccce932dcc6b3170c4e else 0x91524549192fc07c924205b05613618d6e3544d233478d2b3448cd43334cc83364cbf3288c7b2a7ca992a90a8329e4a2628aca0e27a49ca26c899a2520942254093524b4924246c8fb23c08e522e88b423008a8228489921c08662168818204881e20187fe1fe47f01f647cf1f247c2)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4d512c74d4d352319134f4d3934d4d253484d1d2b94ae13424add34130192ad4ab133d4cf0b4f4a953372c393324a7d2994a40a4d4c7931d4c6931949d931549d48434c4130f4c3926b4c3130b4c28786498d2621bed3054c112534c0930111712504c012524bfc43d491d2fe49212fd else 0x4e3938d28dd2894e3138b277127c4e2938925892794e2138723412724e1938520ad268499c703497d3814e006d2497137e4df4601495937a149924d0df537636b52f64dccd824bc53724dc4d634dc136f4b912e34db0d0b4b793684d9cd034b613634d88cef4d7935d4b353594b30c72) else (if page < 12 then 0x2e0cb461cb47121c103dd0e3c37f0df81b206b01aa069c1270490daa4ec4d984ec0d7c4bb0d404b9d3ac4ead2db4ea52da4ea0cf54b592d54e993a5337d2d44b4d3a432e13a34e88cb64b0d3a131452bd4e7d39e30d92bc302d39b4e692b02dd92a82ce93924e452954e4138f2ab528c else 0x40c0f0f4054f0d41a90133b5108141bd06b2d34b0c37ecdf837bcdee3750dc53700dbe374cdc436fcdbd3528d422144b69213cb6733e07aa1eb4b2b1eacb2933887923314cbb32e47021d7875d339875c3310cba000455a155cc552d8c46f2ca0c390df04032df0b450624b130470020)) else (if page < 15 then (if page < 14 then 0x3f0c95d1bacef73b38b0a3f18b0b3d70b093c409583d5025e11946c525686f61be00072c9c8cb056021e368000f2b3c430236cab12788bdf4be92f94bd12ed4bec005292905c48fd3954e4cfc942d50b43e80f9f3e7903342a0f854060f844278f83426cf6042ad09f4270f333cc507c else 0x3788bde1b64dd7082cdcb3fd43653630dfd37343352084c4a380ccdd3b34012005c7a408f823428ecf5e2f74ecf08a41ae08582331df4bc725e8b4028e89851cb0d9e1824ce50788e062f9897213c4c5407088c120745f417c4e0108d4f5f3d74be94128ef808c48e93690ff23f84fa1) else (if page < 16 then 0x2bd8d293638aec37acdce1530ddb3778de53798dca3760de130b035f00546030d18bff2608de330c4bce17c001e41552d14b112b44ac52be496125e4a5d2744a3927e4a2d2aa49ed39c4ba90b74930d5a0cd85f60050e052f4ce021af0de8231422408443380848d9a34fcc3038105f2 else (if page < 17 then 0xd981eb0d6836f0dcc34d088412d25b0df625c096a0830dd125e0ef53a6c1e337d0605207c5f537e4dec0044acb0d642171b84dfe088c6e42308bc1093034c1e28dfc3758dff0d908c434a8de027409e304ace002bcd0b62ef0b9700388220ce4f503b008bb0058de905b4dc83b0400d else 0x13b22b0044f2b78cd80874cd20d6ccd30cdcdda2364cdc10502c408b86de37dcad537e860608283470d58dc71ec051a0d4c36c30c83510d203342fac2142fa0370084c226092811308541d3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4ebca3b4ebd3af4ebd3af4ebc5364ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af08993af4ebc2b525ec23a08a0292210823f0900ef808f0209304c52537a02182fe42202b442511e0021f2b9423b1934f231eb4ae713c8cdc000083c2b90b30082c1d1379400e3670bc92ba4dcb else 0x4ebc2644ebd3af4ebd3af4ebc22c08653af4ebd3af4ebd3af4ebcae84ebd3af4ebd3af4ebd3af4ebd3af2fe93af4ebd3af08f93af4ebd3af18013af4ebd3af3ad436137093af25b53af26002394ebc3454ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af08cc1124ebd3af37293af) else (if page < 3 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebc5c11a213af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af089d3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af)) else (if page < 6 then (if page < 5 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebcdec) else (if page < 7 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else (if page < 8 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af) else (if page < 12 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af)) else (if page < 15 then (if page < 14 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af) else (if page < 16 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else (if page < 17 then 0x4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af else 0x13af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af4ebd3af)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4a015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520240046901c80a404f26053019806c028013808800db80bc04e007ce02f014809ef014809c00fb80bc05202792840e480a403200d00500250110013501680a404b84082021008e1020808403304042019008e1020808403b0404201d008c101080740338408202100fc1010807c0230404201f00cc1010807c03b1f08ec7c2231e04f00f804001f00d005801d1e04f017807c02000f806801d1e04f017807c02000f805801d1d088c7013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a0065b00f806c017d807c03a01bf807403600b8c84463009802c00e004001900b00523009802c00e004001900a0023900c805401364032017004e402e015004d700f806402fb807c032017f806402e0078a02500a801c00c00540240048a02500a803400e0054024004d403a01900ac40120030010004401c00c004440120050018008002200e006440120050018008002200e004440120050018008002200c0045101080440134402200f004cf017807c01f3c03e00f003de01f008803ef008803c0173405a011006cd00e804401b6807402200db402200d005f402200d005c900c804401348064022009c8044012007,0xef30e8f0e2b0dc70d990d350d080cda0cad0c800c6a0c060bd90bab0b7d0b4f0b210af30ac50a970a690a3b0a0d09f709e1097d091908b5089f083b07d707730745071806ec06d60672060e05e105b305870559052c0500049c0438040b03a7034302df027b024d021f01f101c301960169013b010d00e000b300870059002c0000) else (0x1fc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bfd02080f403bf408203d016c101e80b403bf408203d01ac101e80d403b0407a035016fd02080f40770407a03b00ec101e80ec05b3b097cec25b3b08fcec23b3b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d7902080e4033e4082039014c101c80a4033e408203901ac101c80d403304072035014f902080e406f0407203700cc101c80dc0530407203701af701b80cc04f35096cd016807401e00e006a0320124d016807401e00e006a02400a6a033012805788104062011e204101880a6080c40520118203101680478810406202f8203101780465e12d97847e5e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e968446580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600f006002d0150032580ac03600f006002d0120033680f405a02bd602f01680aef01680ac017d80bc05a02b94847e52111,0xd510d230cf50cc70c990c6b0c3d0c0f0be10bb30b850b570b290afb0acd0a9f0a710a5b0a450a2f0a190a03099f093b08d708730845081707e907bb078d075f0731070306d506a70679066305ff059b056e0540051204e404b60488045a0444042e041803b4035002ec02880272020e01aa014600e200b400860059002c00160000)) else (if page < 3 then (0xb08466c2111b0038010006102f01700a0020b0038010006102f01600a0020fe05f027807ff817c0ae01ffe05f02b813ff817c0b601ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02b807f0817c0b601ffa06102e8077081740b601dfa06102e816eb40da03d01780b805b025006bc81840b2019c205902b8067c81840b2057ab03580ec05e02c015c08c016a9840f881840a2011e205102680478814409e011c205102780468813c092011a204f02680478814409e04da784be9e111a701b80bc050027812808c00ecf027811c01f9e05f027811f3c09e04b007e7817c09e04bcf027812c08f9e051027803f3c0de051027e7817c0a204fcf028813c08f9e051027812f3c19604f025eb02d813c09747081e7831c09e047a2849e8a115a084ee82135a084be8212da0847e8211da084468008002080f807803801800830408203d01ce0810407e021c102080fc0738204101f80f7f810407e01ffe04101f80be080fc05e01f,0xb6c0b560b400adc0a780a4a0a1c09ee09c0099209640936090808da08ac087e0850082207be07900762073406d006ba068c065e0630060205d405a605780562054c04e804b9048a045b042c03fd03ce039f03700341031202e302b5029f0270025a0244022e0218020201ec01d601c001aa0146011700e800b9008a005c002e0000) else (0x2fe13bbf84befe11fbf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa179be85c6fa13bbe03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01b00b803cfe07b035816ff81f40f603bfe07d03d81aef2171bc8506f2135bc84b6f2129bc847ef00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81dc0ea069fe077033815fc81dc0ae037fe07903b80dff81e40ee057fe07903b819ee2161b8853ee2141b884eee212fb884b6e2129b8847ee2111b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030fe06f02780bf881bc09e02ffe07103780bff81c40de04fe206d02680b7e81c40da02dfa06d03580b7881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029e206903380a7c81c40d2067b18516c6103b08506c211f,0xc3a0c240c0e0bf80be20b7e0b1a0ab60a520a3c0a260a1009ac094808e408b60888085a0844082e0818080207ec07d60772070e06aa0646061805ea05bc058e05600532051c050604f004da04c404ae04980482046c040803a4034002dc02ae02800252022401f601c8019a016c013e011000e200b4008600580042002c00160000))) else (if page < 6 then (if page < 5 then (0x1e00b105702b0150090018788304162091f106082c4153820b10548247c41820b1056e082c415a091c105882b4153e20c105882bf041620af048e082c415e0a9c105882bc15bdc0be05802bc1540a60177702f81600af055023805ddc0be05782a814c08e0175782ac14e08fb1057829c11f620af055823ec415e0ab053f602f015a0aa0520230059740ae05602ac14408a0157502b81580ab0510228055d60bb05782afac1760ad055f582bc15a0abb805802a414c0a404400a3a01600a90530290110028e805c02a414c0a404400a2d815c0a8053828810c026e705b82bc14fce0b7054829f9c15e0a9053db82bc1520a7c10508264123820a104e82470414209d04cf0830414209fc1050827c123820a104f82777817c0a004f826811c01edc05e028013a09404600736817409c04d824811401adb05d827c137b609f04e826eec13e09d04ddc028013209604a0220031b00b8050026412808800c6b0278130097049021802dac0b604c025c12408600b6b02d813c097049021802dae0b704f825f5c16e09904beb827c132097b704f826412f5c09e048023c1140860076782bc13e08fcf057824411f9e09f048823efe179bf85c6fe161bf856efe157bf853efe141,0xe1d0dc70d980d690d3a0d0b0cdc0cad0c7e0c4f0c200bf10b9b0b450aef0ac00a910a620a3309dd09870931090208d308a4084e07f807a2074c071d06ee06bf069006610632060305d405a50576052004ca04740445041603e70391033b02e5028f0239020a01db01ac017d012700f800c9009a0084006e00580042002c00160000) else (0x2000e106f03601a00a00307083741b20d1e006e83681a80cc04e0173841ba0db04efe83841ba0dbfa06f03701b60ca04d016be01c00d906b0350190058f806c83581a80c804c0163e41c20d904cfc83841b20d7f606f03601ae0c604b015bc01c00d10660320120050f1068833c123c20d10678247c41c20d1067f703781a00cf065031811ddc0de068033c19408e02777833c11e04fcf063823c09fde0cf063813f3c19608f027f7833c19604fd1067823c09fde0d1067813f4419e0c7027e8833c18e08fef068833c18fa20cf065813fac1b60cf065f3835c19e0c780030417c0bc05c02c01410106082840830106082c4083820b10508106020c105c8107041720a1020e082e416204180830417a041c105e8284083820bd05881070417a0b9020e082f415a09dc105e82d413b820bd05a82b70417a0bb04ee082f41760adc105e82ec16b7c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec15409a01d7d82ec16609bfb05d82cc157760b3055826f041720a904cfc83041720b5c105c82d4153820b905b8267041720b7054e082e416e0b5f605f02e016e0b205300dbd817c0b805b829812c036b7059829c12fe80bc05a82c814809401a5d82dc16a0b3,0xe360ddf0db00d5a0d2b0cfc0ca60c500bfa0bcb0b9c0b460af00ac10a920a630a0d09b709880959092a08fb08cc089d086e083f081007e107b20783075406fd06cd069d066e063e060f05e005b005810552052304f404c5049604670438040903b3035d030702d802a9027a024b021c01ed01be018f0160010a00b40085002f0000)) else (if page < 7 then (0x35c0afa2051bd01edd80eee40736e037b501ad980cec40635e02fad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f85002c041e20e1060c041f20f1060c041fa0f1060c041fe0e1060c041fe0f1060c041fe0fd060c001fe0f6077037817c07eff07d03d81dc0de05f01fa000fd07d03b01b80bc03e4001fa0f4076037017807cfc07d83c81d40da05d01ebf81f60f2075036817407afb075836c177fe0fb06d82effc1f60eb05dff83ec1d60dbfd07d836c177fa0fb075836e000f907b03a01b00b803c7c83d41d20d9ff07b835c16ffe0f707382dffc1ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839fe01ea0f207203501680748003c41dc0ec07403400e10007883b81d80d005801c3c41d20d1058f883b41a20b1ff077839c19ff80f007683901980ac0367d03b81d80eb06502a80d5f00f007483981c80c80347c03a41cc0e406402a00d1f00f007483901900a80347883a41ce0a9f607703a01ce0c6053019a000e106f03701b00a00304001c20de06e0340140060,0xc360c210c0c0bf70be20bcd0bb80ba30b8e0b790b640b4f0b3a0b250b100afb0ae60ad10abc0aa70a920a7d0a680a530a2309f309c309930963093308dc0886082f07d80782072c06fd06ce069f06700641061205bb058c055d052e04ff04d004a10472041c03c5036e033f031002e1028b023501df01890133010400ae00570000) else (if page < 8 then (0x2b015008501600a3f810a07e011f98214047e0085038008eb810a02e011d60214058023a804280a0047fc09e04281f803df809e04281f003de609e042807bc013c085038007ae813c08501d007ad813c08501b007ad013c08501a007ab813c085017007ab013c085016007aa013c085014007a7810a02300f7f027010a07e00e7e027010a07c00e78027010a07000e5d027010a03a00e5b027010a03600e57027010a02e00e56027010a02c00e54027010a02800e4f027010a01e00e7f026010a07e00c7c026010a07800c70026010a06000c5d026010a03a00c5b026010a03600c57026010a02e00c56026010a02c00c54026010a02800c4c02140460189e04c021403c018fe04281f8027e6085009f802140e001385032804eb810a02e009d60214058013a804280a0027cf02771c18dc7023704181c10207f81ffec0f7ee077f503af981cfc40e3de06fed036f581afa40d3ce067e1030ee81776c0b7b2059,0xb020ac60a970a750a460a1709e809b9097d0941091208d6089a085e082207e607aa076e073f070306c7068b064f061305d7059b055f052304e704ab046f043303f703bb037f0343031402d802a9028702580236020701d801a90193017d01670151013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x41c08e0075802ab106d7c20daf8557060230019550826080440022e813c09c01d0078039fc0fc04281f80f9fc0f804281f80f1fc08503f01cff81e008503f01c3f01e008503e01c3cc1e00850387802140e6070fe04281f80cbf808503e0197e010a078032f982140cbe00850380197f81c008503f01838010a0650307f02e810a07e01d7e02e810a07c01d7982e810a03af005d02140e003aba0428194075fc0b604281f806de60b604280dbc016c08503800dae816c08501d00dbf816808503f00d2d010a06501a5b02d010a03601a7f02b810a07e0177e02b810a07c0177982b810a02eae04281cc05de00ae04281c005d5c08503280bb8015c08503000bae815c08501d00bad815c08501b00bad015c08501a00bbf815808503f00b3f015808503e00b3cc1580850165602140e602cf005602140e002cac0428194059740ac04280e80596c0ac04280d80595c0ac04280b8059fc0a804281f8051f80a804281f0051e60a804280a2a010a0730147802a010a0700145402140ca028e005402140c0028ba0540214074028b6054021406c028b40540214068028ae054021405c028,0xd130cef0ccb0cb40c9d0c790c620c3e0bf50bb90b7d0b4e0b120ad60aa70a780a490a1a09eb09c9099a095e092f08f308b70888084c081d07e107b20776073a06fe06cf06930657061b05ec05bd05810552051604da049e0462042603ea03bb038c0350032102e502a9026d023101f501c60197015b012c00f000b40078003c0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x45c224c5a22289762d111e2c11165c06e01722410d62310ce2210c61a108619107e18107610102c4a307881225183c40b838407128c1c204ca00d002840a1fa892e040fcc4970207eb0187e7250328095fa0f7c48ff90f7e46063011bde1e5f943b511ff6839f11ef3c38911cc700b801c714377e206ebbb0d8f741b0ec434d115ec434fd8069622b8a815402ad38677a60ce74a19be74325112e74327ce064b9b0c8e2405200932618888872418788862005000831017ee1c2fbbf05ce217bf05d37d0b9e1604b005ae81698856e816adcc215b985a70a02500296a0afc41f6a0b06d2107da42bf,0x73f0727070206ea06d206ae0696067e0666064e0636061e05f905d405bc0597057f055b0536051104f904e104bd04990482045e0447042303ff03db03b703a003890372035b0337032002fc02d802c102aa0293026f02580241022a020601e201be019a0183016c01480131011a00f600d200bb00a4008d00690045002e00170000) else (0x31b188f1a18863605b00db11183446b888c1f880c1b1a02d0069838bf222fc1c5fbc185f98b815c02ebf45e5116dfa2f3df82f2c580ac0165e62e888a6f3174ef217462805400a2e916f4447740b76223888144022b785a710fdbc2d4dba2d3c3c09e00f5a82c98876d41656d3164e1c04e0072ca15fc433648aff0c02600315f8ad2213848124012ad0555a002000809fc4e913dcfe275cf40fa03d4ea26a89de75135e7413567607b01da6b130e6a13066112b44df30095626f9804ad9b81dc06e958497136cac24ccaa24bcd80ec03649824189a64c12164b120e6807401a24211c64111be38116c4bf1c08bb1b88b225f9781bc05e,0x7b6079e07860762073d0725070d06e906c406ac06940670064b0633061b05f705d205ba05a2057e05590534051004eb04d304bb04970472045a0442041e03f903e103bd03980374035c0338031302fb02d702b2029a0282025e0246022e020901e401cc01a80183016b0153012f010a00f200da00b6009e00860061004900240000)) else (if page < 12 then (0x65026e5024e6023ac0472808f3009ec0277009d4027b007802e5803401758034017b006802e7004801ee009003cfc0fe03f7923bfcf80fc03e77e3b5cf00f803c76a3aa89ce7207901cbab1d044e3d58e87d50e83d08e5a26be8472fe8072b135f40396cd40ea03572e38c899f961c5c4cfcb0e33ca8e2f3303980cdc60e06265e2c701132f16381cc80e4032702377f00376cc00e00306ee36c896f771b6e5a06d016b6d1b144afb68d8fb60d8b2b03580adb18d622559501a8054d6069dd5c69bd38687126c980cc02668833989264806401232f192f2e19272518d4477928c6f920c6b1d02e80758d8c42237,0x76b075707430730071d070a06f706e506d306c106a20681066106420622060305df05c705a3058b05670542051e04f904e104c904a4048c0467044f042b040603e103c903b1038d03680343032b030702ef02d702b3028e02760252022d021501fd01d901b4019001780160013b011700f200ce00b6009e00790061004900250000) else (0xdd06d832fdc1ae097f706b831f641ae097f706c835f641ae0c7f206d03581a8092f306df9835f6c1afd40da066032c11404ae606b032018e0860237282175410b9a085c9042d282165410b1a08589042d182164c10b1608587042fb039f7039fb03580afd81ac097b40d602bda06b025fb03681af3811c04fdc0ce027ee067023e9033809f4819c08fdc0d2067ca025ea065da065d2065b101c80d4066032008b5808f3808f9819f2808f981975819738197d816c0376c09601bf605d02ddd02d812fb815c02fdc0ae047ee05902bd480e405a02b01500256c027b40a204dd2059024c902380268812408f4606301980ac048023801a8806402a0130090004,0x7f807d607b407920770074e072c06f006db06c606b10668061f060a05f505e005cb05b605a1058c05770562054d05380523050f04fb04da04b90498047704560435041403f303d203b10390037c03680354034002f602e202ce02ba02a60292027e026a02490228020701e601c501a4018301390125010400e300c200a1004a0000))) else (if page < 15 then (if page < 14 then (0x10007883b81d00d00584001e20eb06802f81600af04700bab810006e02080f807803701800bc0540290107b02f81700b7059025bc81740b405982881253087be25f128833c0dc04f025011bca1c587041630207be0cf027812808de40ef072033c15e0a29843df068833c0dc05e027812808dc20de06e03581a80d006403041400988b81dc0be058029811c02e8003841bc0d80680282f813c01ffc08003f81b80c205e02b814007c02000bf0833c1820be04f825811c01eee073830417c0af054823805d6004001840bc0580280082c008003081780b805001055400500180099c0ae0478b01d60bc058029011802c88024009e03001000440180088002f010407c03c01c00c004001f00d003a7e07d03b81c20de06082f80fd2e05701c80dc06401f00ec06e030017808802400e0025f81fc08003f81e80ec04f01f4b4256009dc01e008003e81c40dc05002080b6f80fc04001fc0fa07402e01040777c07e02000fa07a03c81b00820359684ac07f02f813fc989ffbf89f7b589e7ab89ce7f8a0604022009002800c004bc03e010007903b0194071f80f807a83c81c80d4e7071b3a197f391977cc167f60f3f7079fd83ac157de0eb055f683ac157da0eb065fd83b41d7ee0e7053fb839c18fde0e7053fb83bc1cfd20e7053fb83a41cfe40ea0730390145e60ebf3073f5839fec1b609bdd06d826fec1ba0db,0xfd50f8b0f1a0e830e3a0df10d7e0d4d0d010cb80c450bc80b700b260b050a7b0a1809b5095e090708d508b4085c07f8076e0709065705f305cf055e04ed047c043e0426040e03f603de03c6037c032502dc02c602ae02960281026c02570235021301f101cf01ad018b016901470125010300e100a50090007b0066004400220000) else (0x10007f83e81e40de05782177817c09f740b6042810407e01fe605b02a014e0858f02780fe04f020807c0340110075d027813809b042c001fe0fa077037817d7007802000fe071036013c082011e383f01e40e606782140f9f80f007683a810bf80dd06d027010b200850084500f707382c010a0288601700a004281e40c2059cea085e84719035019a000fb07b83c81e20e106f035019e0a004955409702b80dc03e01800bc05a0290070012aa013c05e00f0024d42660b803c0100071037014006002b013cd426612d095829c07f03d81dc0a004f0074d426609701ec0ee06e01f00c005e00e9a84cc25a12b05f81fc08003f813c07c037f207883bc1c80cf0514b4256030817c09ffe0fb07b83c81c80d406582881252e05700f806002f011803ba11c6425c0ae033013c07c030017803801710048012408e030010004401d2e057019c08e03e01800bc01d2805401a008203701800a404c0249381ce04ef804001e40ec0710370160092038018710288126fc0fe04001fc0dc05702780f806f7004001c40dc0650184b815c06e01f00c005e0238003fc1ec0ee075833c17c0b005781fbc010007d03d01c40dc06b02e014008203000eff037819e3809c02e010407602000f8074019cc0ae054029c1440869a84cc071037813e6a13301bc09e02fd8050025810a06500c4c01c106f036014008503281740b72c03600f006002d012002f041780bb05782b410a02c8a01d00b005302140510e036c1780a004280736c1780a004e8214039a70ce60859a84cc1700a703c010007d03881780a004f02500c001dfe0f2077839019e0a28003fc1dc0e406f035c17c0bb0514d426603f81bc09fc706b833fcc17c0b805b825a5c0ae03701ac08203e01780b401dfe0f207703901bc0c105f02ec16e0af05101f808203a01b00ba000ff079837817c07e8003fc1d60de06d833c17dfc0fb075035c175e00ed07503901980ac,0x15e915921571152814ec147b143f13f51384132d12f112b51293124811f011d811a6111b108e104f0fc30f370eb80e2c0de30da50d350cde0c510bed0b890b180af40a770a5609e5099b094408c6082f080e079d0754071606d8068f061d05c60570052504da0491046c03b9037002ff02c1029e026201f1012600dc008500490000)) else (if page < 16 then (0x2000fd07903c41c20d6067830410a0418003f01f20f1077039c1a00c104281c38e0fc04281f2000fb07b83c41c20de067830410a070020c001fe0fd07d833c17c085bc05d028013c09d042f802e813c0850380074037780b005682a810bd40ba05702ac10b780b805a82c810be40ba05b02cc10b780a004e826810bcc0b6057029c10bfa0f807883b81d60c105c02d81600ae042c28156e007f03e81c409e0410168046aa00bc02200f0025000fe07102080f807002d014807c03b1c02e010405a01d00a0046600b0038010005e02e01600a13805c01e008003701a00a0030fd07903c41d60d006782c010bb1c0b4056ce60cc06401c40a204fba009c04280735883500d40660320150098048011001363899438e0f2067eef130edb12de9d127e89126ec712bd9210cda610ee4811dde4114e3411be0c117e2011ae86124df8116eec357ec71396c7079ec71096c7039e7830415a0a00428042e803f41c20c10500214039d08e3255411704b815c06e02080f806002d0070013620217f81c0085039017c0b404fd8c673042dd004f021403de80bc05c02d410b1607042020ff04280b3f01e00ba057027010a080037014008203001780b405401c0077e03c01740ae04281b80a004101800bc05a02a00e804401d9e0b0050021402110028010406002d00e804401d0007f83e81bc0be04281fb8183f810a07e0396ee36281680ada6810b7401780ba050027810a01c,0x107a0ffc0f7e0f4e0ec30e6c0e230dcd0d910d550d190cdd0ca10c650bdb0bc60b620b230aa50a4e09e90984092108fc08b0087e07fe07bf07a7078f0777075f0747072f071706ff06e706cf06b7069f0687066f0657063f0627060f05f705ae055504ae04960440041b03e903ad0362029701d9019d013900e200a3007100590000) else (if page < 17 then (0x1a7010a061028811c0232c03280f006002d00670027810a021008f8038010a0510278046700b803c010a07f03e81ac09e011b002000fa06102f013c04001d008dd008f027810a05e01f008003400ee084b82200ae04801b80a003001780a402200e003cfc25a12b05f82000f207383781b40cf04281b80d604f017c001fe0f207383781ae0cf042f2b07903c01d4085037813c05f74047409d04d821407e02fba023609704781ec0d705882b814c08503700f805e02900d004401d9c0a0042c001ec0de04281c40de02fde05f028013e09a04b6f02f814009f04b023bf010a07d036017007c03801a80c005a02000e80324d06702178010a07f03081700a003c01c00c003e01d8a01d00b805802140517401b80bc0500214039f80e006e836810b7e085d8e55408f02780bc03e010007c03a00e0025d02d013808501ecf027010a021008ec707f02b813c08502780f806e02f013004401dfc08502f813c03fc70750216e802e815c09e04280f806002f016808003a01b0076c702f813c03f1602f01740b005702140599cc10a04eae042813c02200fe383c819e0b4056021407c03801680a805202000e80478e0f206782d010a02d01480978e0f207382171c16c0a805382178e0f3042ff02140fe07a03881b00bc04f01f00462c08003f41f40eb06e0214059d041e40f004281c3f41e20ad042f98214069f80f804281f40f407903b01b00b003588011c060020008803000fc0042e08214102041ddc6c5079ff02140fc04ef207002140c004eaa8110048014006002d014808002200e0024500f9078830410a028f1070830410a0108003c41c20d806b833c1410007083781b00cf0608247f81fa0f106082140fc02caa804f008803c009fa0f906082d410b0a06402600b004a0220090044014009f806c83581300858003841bc0dc067830412355022009002800c004001d00c804401c004,0x1599154d150314c7147e140c139b1328128311c3115f10f910a00fc50fa30f4c0f030eba0e160df20d680d1d0cd10c950c800bf30bb70b7b0ae10aa50a8209db09a90951092c08f0083e07da07aa076e074b06ce0669062a05fb05d9055c050504ef04c0049b046c043003a30358031c02c5026e021801d9019d012000e4008d0000) else (0xf907802140d4065f9042819407974023c09e042817807c02000d005a140fe06501fdc01de085032c7815e08f04281940bc03e00b003be410a07e032dd005e02ec10a021008c001fa08503f01973c15e0a00428043b819e0af05682a810b1a03e410a06501e80b73982140d4066eb0428198027740458140075833c16008501f00c00520109f847412e07582c415c08503700bc04c00e9a84cc17e07f02140fe07602f013c03ffe0f9075836c19e085bf02000fe07302f00fb7c10b9cc2c008503081780ae05001000762005002080a4040019008803bc813c09804281fc0c205e02b014009e03e00f80600233c08503f81b80bc05d02d813c07c01f008ec02e0132096042e0c07903b81700b0047021405c02c0145d004c02140316105e028013c09804281fc0bc056028013c06002000f80478c85801ae0ca058827813008503f81840bc05002780464905882140c205d02b6b82c413c09804281fc0c205e028013c03c011b083c816209e04281fc0c205e028013c03c019008e8023810a0108003cc19e08503f013eaa053c13c08503f81780a004f018007c02200ee320ea07301fc0de04fd38085028813c02310028010405a01d008803afc0fe079027810a06102f014009e03e010007801d3c085027804401f15042812004a012008803400dc008003081780a004902380c00400110077002140c205e028011c06002000e804401c00c,0x102c0ff00fc10f4e0f1f0eef0e7e0e4f0e030dc60d8a0d410cf60cc40c950c080b7c0afd0ab40a6a0a5509e2097e08cd0843080707870755069605e205970500045b042c03e2034802fc02bd026601c10185012100970000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1131 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5042 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x201000000000000000000000000002000000420000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5043 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5043 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5043 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5043 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5043 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5043 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5043 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5043 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5043 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5043 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5043 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5043 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5043 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5043 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5043 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5043 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5043 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 43, refAt (1088+i.val)<5043 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1131) : refAt i<5043 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5043, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1131) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5043, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1131
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa30141c075c0507009d0141c0d94050700b90141c043c050706b30141c072c050703630141c017c050700630141c0e04050706110141c1e04050708a10141c1c9c0507021902cf402e6046a00b9822e802e6104200b981d0802e6073e00b9832f802e60cb200b981bb802e6019600b98205802e604f6024e805bc0dac016f0353005bc1884016f061f005bc22f4016f06ab005bc162c016f0585005bc15f4016f0575005bc1ed4016f056b005bc1954016f03af005bc14ec016f0657005bc1894016f0555005bc15b4016f0565005bc1574016f0557005bc153c016f0547005bc1504016f053d005bc14e4016f07df005bc2084016f039f005bc0294016f0235005bc1174016f07b3005bc18d4016f0631005bc0e84016f081f005bc197c016f0659005bc0dec016f02af005bc0ac4016f00b7005cc15cc017302a3005cc0aac0173044b005cc1f3c017300f5005cc02140173005f005cc024401730117005cc028c0173010f005cc0274017300cb005cc0d940173024f0205402de104200b781d0802de073e00b7815a802de06f600b781a9802de0c4200b7830f802de117a00b78355802de0b1600b782c2802de0afa00b782ba802de0f6a00b782b5802de0caa00b781d7802de0a7600b7832b802de0c4a00b782aa802de0ada00b782b2802de0aba00b782ab802de0a9e00b782a3802de0a8200b7829e802de0a7200b783ef802de014a00b7811a802de08ba00b78457802de103e00b78428802de018e00b7805b802e6054e00b983e7802e600be00b98005802e610fa00b9808b802e603ae00b98087802e60d6600b98081802e6073200b981a281182016f0235005bc1174016f0821005bc0e7c016f00c7005bc0dcc016f03a1005bc0abc016f037b005bc0dac016f0621005bc187c016f08bd005bc1aac016f058b005bc1614016f057d005bc15d4016f07b5005bc15ac016f07b7005bc116c016f0635005bc18cc016f0631005bc207c016f0851005bc195c016f0655005bc112c016f06f7005bc03d4016f0085005bc0244016f00a3005bc075c016f00b7005cc0274017306b3005cc02d401730365005cc0e64017300b90141c0a240af500b38310802ce0c3e00b3845e802ce0d5600b382c5802ce0b0a00b382be802ce0aea00b383da802ce0ad600b38410802ce073e00b38052802ce0cae00b38333802ce0cc600b382ff802ce0b2600b3842d802ce08b600b383a8802ce046a00b3822e802ce0ada00b382b2802ce0aba00b383d7802ce0c6a00b38319802ce0c5e00b381d0802ce103e00b3832e802ce0cb200b38332802ce0ac600b38414802ce04ee00b3822f802ce0d6200b38141802ce06f600b38157802ce056600b38152802ce055200b38156802ce089600b3821f802ce0f9e00b3807a802ce018e00b3802f802ce021e00b3808d802ce03b600b3805980a4e03960293801280a4e07020293811282282050706210141c187c050708bd0141c1aac0507058b0141c16140507057d0141c15d40507056d0141c1ebc050705630141c1ed40507056b0141c20840507039f0141c0294050702350141c1174050705650141c1574050706630141c17fc050705930141c1984050705fd0141c163c050707b10141c1654050707c50141c116c050708af0141c21440507065f0141c196c050706570141c1954050706650141c199c0507083f0141c1b54050707f10141c231c0507068d0141c0da4050707410141c0a4c050702830161c10fc058700c70161c0a64058704610161c1e4c058707890161c1c4c05870337033940a6606a60299831080a660c3e0299845e80a660d56029982c580a660b0a029982be80a660aea029983da80a660ad60299832a80a66075e0299829d80a660cae0299831280a660aaa029982b680a660aca029982ae80a660aae029982a780a660a8e029982a080a660a7a0299829c80a660fbe0299841080a66073e0299805280a6607420299840f80a66119e029980d180a66021e0299808c80262052f0821014bc0e84052f039f014bc207c052f00fb014bc01bc052f010f014bc04640139028381b480a0e0c420283830f80a0e117a0283835580a0e0b16028382c280a0e0afa028382ba80a0e0f6a028382b580a0e0ada028382b280a0e0f720283833280a0e0fc6028382cd80a0e0cc6028382ff80a0e0b260283833080a0e0bfa028382c780a0e0f62028382ca80a0e0b32028382ce80a0e0b46028382d480a0e0b62028383db80a0e0c460283845780a0e1042028381d080a0e073e0283840f80a0e10a20283832f80a0e0cba028381b980a0e0f2a0283814180a5e05760297814580a5e05220297814c80a5e0af6029782ad80a5e0ee60297807d80a5e0df6029780d181e1a052705750149c15b4052705650149c1574052707b30149c2084052703a10149c0e7c0527065f0149c1974052700f10149c03ac052707cf0149c15cc052707950149c0a0c052702b90149c0a5c0fd10235832a808d6075e0235829d808d60cae02358312808d60aaa02358310808d60c3e0235845e808d60d56023582c5808d60b0a023582be808d60aea023582b6808d60aca023582ae808d60aae023582a7808d60a8e023582a0808d60a7a0235829c808d60f72023583d7808d60f6a023583d9808d60f6e02358332808d60fc6023582cd808d60cc6023582ff808d60b2602358330808d60bfa023582c7808d60f62023582ca808d60b32023582ce808d60f76023583e2808d610b60235822d808d61042023581d0808d6073e02358428808d606a60235832f808d60cb602358333808d61192023581ce808d6119e02358469808d606f60235845f808d60ac60235846a808d60726023581a7808d60ea20235840a808d610520235813b808d608be0235836a808d601e202358075808d601ca02358346808d60f9e023582b9808d60b06023583a0808d60ffa02358149808d60fda02358390808d605ce02358161808d60502023582b5808d60ed20235811a821260af6084983ef8212600de0848846ac188411a9) (ReplayFast.packedGroup 3 0x6570051c199c014706630051c17fc014705930051c216c0147045b0051c1d44014700b30051c02dc0147036b0051c0d4c014706210051c187c014708bd0051c1aac0147058b0051c16140147057d0051c15d4014707b50051c15ac014706550051c0ebc0147053b0051c1894014705550051c15b4014705650051c1574014705570051c153c014705470051c15040147053d0051c14e4014707df0051c20840147039f0051c0294014702350051c1174014706650051c1f8c0147059b0051c1984014705fd0051c163c014707b10051c1654014705990051c1674014707c10051c18d4014706330051c18c40147062f0051c0e840147081f0051c112c014700f50051c0214014700910051c045c0147))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ff00e2c164c038b085b00e2c116c038b075100e2c08d4038b045d00e2c1994038b07e300e2c166c038b066100e2c17f4038b058f00e2c1ec4038b059500e2c1664038b059d00e2c1f04038b08af00e2c2084038b03a100e2c2144038b01c50141c070c0507059f0141c118405070349038940a061042028181d080a0605020283814581fb20147) (ReplayFast.packedGroup 0 0xe2c195c038b066700e2c198c038b))))
def a0 : List (Nat × Nat) := [(81,0x3c41740ae0428194078011), (89,0x1e20ae0428194058011), (91,0x3b817a0ae042819405a011), (92,0xf105302140ca039), (226,0x1e20bb04281dc0ca037), (282,0x3e410a065), (320,0xbc05d82dc16a085), (331,0x2b810a03c01c00dc06002f01500a404000e), (332,0x15c08503f819409e03c01c00a8040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8383198020e0c5e008384578020e1042008381d08020e073e0083840f8020e010600fd80ea803f60d6600fd80e5803f6073200fd8308803f6070200fd8145803f60fa600fd82cf803f6119e00fd80b8803f60e1e00fd8465803f60d5e00fd81ac803f6074e00fd816d80baa018f06630063c17fc018f05930063c216c018f00a30063c0294018f08210063c0e7c018f06570063c199c018f045b0063c1d44018f00b70063c098c018f08c10063c1074018f00a90063c1884018f061f0063c22f4018f06ab0063c162c018f05850063c15f4018f05750063c15b4018f05650063c1574018f02130063c1e5c018f00590063c02e4018f03a10063c09c4018f02350063c1174018f07b70063c207c018f02430063c0904018f068d0063c15ec018f07d50063c03f4018f045f0063c03bc018f010f0063c076c018f06b30063c0e64018f01c30145402e6014600b9811a802e608ba00b98310802e60c3e00b9845e802e60d5600b982c5802e60b0a00b983db802e6104200b981cf802e6019600b98060802e6017200c782058031e0482057a805bc198c016f05ff005bc164c016f085b005bc028c016f00a5005bc2084016f03a1005bc09c4016f036d005bc195c016f0667005bc116c016f0751005bc08d4016f045d005bc1894016f0555005bc1884016f061f005bc22f4016f06ab005bc162c016f0585005bc15f4016f0575005bc15b4016f0565005bc1574016f0557005bc153c016f0547005bc1efc016f0665005bc1f8c016f059b005bc1984016f05fd005bc163c016f07b1005bc1654016f0599005bc1674016f05a3005bc16a4016f07c9005bc16c4016f07b5005bc188c016f039f005bc2144016f06e9005bc02dc018f02b50063c0aec018f02c10063c0d24018f034d0063c0d44018f07870063c1ac4018f05ad0063c117c018f07950063c1d94018f043f0063c03ac018f010d0063c019c018f08cf0063c031c02370235008dc117402370633008dc18bc02370821008dc0e840237039f008dc207c023701cb008dc076c021d010d8331804360bfe010d82c98043610b6010d805180436014a010d8410804360742010d81388043606da010d832b804360cce010d822d804360ea2010d8310804360c3e010d845e804360d56010d82c5804360b0a010d82be804360aea010d81cf804360156010d80548228a016f0821005bc0e84016f0271005bc0db4016f0851005bc195c016f0667005bc1bfc016f06fd005bc1a440d1900b582d6802d6029601788059c0d84016708af0059c2084016703a10059c2144016703870059c0d44016706e10059c08e401670679017f402960ed200a581088029605ce08948051c08d40147045d0051c1954014703af0051c14ec014706570051c1894014705550051c18840147061f0051c22f4014706ab0051c162c014705850051c15f4014705750051c15b4014705650051c1574014705570051c153c014705470051c15040147053d0051c14e4014706650051c1f8c0147059b0051c198c014705ff0051c164c014706610051c17f40147058f0051c1ec4014705950051c16640147059d0051c168c014705a90051c1f24014707b50051c216c014706330051c18bc014708210051c0e840147039f0051c207c014703530051c15ac014700a30052c1da4014b08130052c09f4014b02e70052c16b4014b078d0052c2254014b03630052c08dc014b023d0052c08fc014b03550052c1e5c014b07cf0052c2284014b01010052c0334014b015b0052c072c014b01d30052c213c014b01650052c059c0fa500a383108028e0c3e00a3845e8028e0d5600a382c58028e0b0a00a382be8028e0aea00a383da8028e0ad600a3832b8028e0cce00a383318028e0bfe00a382c98028e10b600a3822d8028e0ea200a3811a8028e08ba00a382b68028e0aca00a383dc8028e0f6600a383db8028e0f7600a3831a8028e0c6600a383178028e104200a381d08028e073e00a3840f8028e014a00a380598028e016e00a38051802d6021a00b58073802d601c200b58077802d60ae600b582c1802d608be00b58140802d60af600b580e2802d603a200b580ea802d6016a011b81b38046e04f6011b81488046e10ae011b83f28046e060e068c805ac156c016b006f003e4028e0cae00a383338028e0cc600a382ff8028e0b2600a3842d8028e08b600a383a88028e016600a3805b8028e0c4200a3830f8028e117a00a383558028e0b1600a382c28028e0afa00a382ba8028e0f6a00a382b58028e104200a381cf8028e014a00a3811a8028e08ba00a382b68028e0aca00a382ae8028e0cca00a383f18028e0b3600a383308028e0bfa00a382c78028e0f6200a382ca8028e0b3200a382ce8028e0b4600a383e38028e0f8200a383db8028e0c6a00a383198028e0c5e00a381d08028e103e00a384288028e014600b581bc802d6118e00b58141802d60af600b58140802d6087e00b58063802d603b200b58359802d6039600b581cc802d60c2200b582cf802d60e1e00b58357802d6074e00b58145802d6073a00b58467802d60d8200b580d1802d6053200b58087802d606d200b5808d802d6040200b5805a80a4e03e6029381b880a4e0736029e8145c195c051706670145c198c051705ff0145c164c0517085b0145c116c051707510145c22bc051708210145c0e84051708510145c11840517034901a240766046a01d9822e80766104201d981cf80766087e01d98063807660c4201d9830f80766117a01d98355807660b1601d982c2807660afa01d982ba807660ada01d982b2807660aba01d984638076606f201d981b580766014a01d9831a807660c6601d9831880766074201d9840f8076610a201d980ed8076603ae01d980ec80a2e021e028b843e80a2e0122028b805a80a2e0202028b800580a2e06d2028b81b880a2e0f2e028b83e780a2e045202a08141c08d40507045d0141c18cc0507062f0141c2084050703a10141c0e7c0507081f0141c03ec050701c50141c03040507010f0141c076c03a1) (ReplayFast.packedGroup 3 0x661007ec17f401fb058f007ec1ec401fb0595007ec166401fb059d007ec1f0401fb0621007ec187c01fb08bd007ec1aac01fb058b007ec161401fb07b7007ec18cc01fb062f007ec208401fb03a1007ec0e7c01fb081f007ec214401fb06b3007ec072c01fb0399007ec184401fb01c3007ec167c01fb057b007ec086c01fb028f01434020e0c420083830f8020e117a008383558020e0b16008382c28020e0afa008382ba8020e0ada008382b28020e0aba008380518020e0cc6008382ff8020e0b260083842d8020e0426008383cb8020e06aa0083805c8020e046a0083822e8020e0cca008383f18020e0b36008383308020e0bfa008382c78020e0f62008382ca8020e0b32008382ce8020e0f82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10d82fe804360b1e010d83d8804360b2a010d82cc804360b3a010d83e0804360c42010d830f80436117a010d8355804360b16010d82c2804360f6e010d8410804360742010d8428804360386010d80e0804360af6010d82cf80436051e010d810d80a1a01fb0235007ec117401fb0665007ec1f8c01fb059b007ec198c01fb05ff007ec164c01fb) (ReplayFast.packedGroup 1 0x436046a010d822e804360cca010d83f1804360b36010d8331804360bfe010d82c9804360cc2))))
def a1 : List (Nat × Nat) := [(65,0x129078823c10a065), (81,0x7882b810a065), (82,0xf106782bc10a010), (89,0x7883841ae0d0067827c11c085), (90,0x2600b0038010005e02c013c040011), (91,0xf1068023810a065), (92,0x7882140ca039), (99,0x1e20d0054829c10a065), (126,0x5e014c09904281fc0ca038), (134,0x3d814c09904281fc0ee065), (325,0xf607882140fc065)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61d0060c2284018302870060c018c0183021d0439402e6081600b98410802e6074200b981cf802e6103e00b98041802e608b200b98310802e60c3e00b9845e802e60d5600b982c5802e60b0a00b982be802e60aea00b983da802e6014600b982b5802e6014e00b98332802e60fc600b982cd802e60cc600b982ff802e60b2600b98330802e60bfa00b982c7802e60f6200b982ca802e60b3200b982ce802e60b4600b982d4802e60b6200b982da802e60b7a00b983e2802e60e8200b9822d802e60d0e00b98435802e60e7200b980f6802e6035e00b9832a802e6075e00b9829d802e60cae00b98312802e60aaa00b982b6802e60aca00b982ae802e60aae00b982a7802e60a8e00b982a0802e60a7a00b9829c802e606a600b983ad802e60f7200b983e3802e60f8200b9842d802e60ed200b9813c802e60ece00b983c6802e6015200b981b1802e6046e00b9811e802e6119e00b98360802e60f2e00b9842781f3a014706630051c17fc014705930051c1984014705fd0051c163c014707b10051c1654014707c50051c1d04014700830051c11640147085b0051c116c014708210051c0e840147039f0051c207c014708510051c195c014706670051c0db4014706ef0051c028c017300ab005cc02b4017300af005cc102c01730769005cc08440dbd00ab8318802ae0c5e00ab80d2802ae026207388051c116c014706630051c17fc014705930051c216c014706570051c199c014706ef0051c08d40147045d0051c18840147061f0051c22f4014706ab0051c162c014705850051c1edc014706330051c18bc014708210051c0e840147039f0051c207c0147020b0051c0774014701ed0051c028c015704610055c02a4015703990055c0c9c015701d10055c03040af500a98230802a60c4200a9830f802a6117a00a98355802a60b1600a982c2802a60afa00a982ba802a60ada00a983d7802a60c6600a98318802a6115e00a98410802a6074200a981cf802a6103e00a98428802a6068600a981a2802a6073600a983c9802a6068e00a9822f802a601de01e68051c116c014706630051c17fc014705930051c216c014706570051c199c014706ef0051c1984014705fd0051c163c014707b10051c1654014707c50051c1d04014700830051c1164014702350051c1174014706650051c1f8c0147059b0051c16640147059d0051c168c014707c70051c1f04014706210051c187c014708bd0051c1aac0147058b0051c1614014707b70051c18bc014708210051c0e840147039f0051c207c0147065f0051c19640147039d0051c233c014706c10051c0674014701f10051c0e64014701c30051c07040147057b0051c167c014702470051c0b14014703050051c0c24014703670051c09b40147028d01274020e046a0083822e8020e0c420083830f8020e117a008383558020e0b16008382c28020e0afa008382ba8020e0ada008382b28020e0f72008383da8020e0f6e008383318020e0bfe008382c98020e10b60083822d8020e0c6a008383198020e0c5e008384108020e0742008381cf8020e103e008384288020e0cae008383338020e0ea2008380518020e06da008381388020e014a0083805c8020e010600a9805b802a60dd200a981b2802a6015200ab8346802ae0dbe00ab834c802ae048e00ab82ad802ae051600ab82bd802ae015600c783a18031e038600c780ea80742015300a30054c0db4015308510054c195c015306670054c198c015305ff0054c164c0153085b0054c116c015307510054c2084015303a10054c09c4015300830054c02dc015302670054c0da4015300a50054c0e7c015306650054c1f8c0153059b0054c1984015305fd0054c163c015307b10054c1654015305990054c1674015305a30054c16a4015307c90054c0b8c015305ad0054c019c015300b90054c08d40153045d0054c18d4015306310054c207c015302510054c09540153041d0054c112c015300a90063c0384018f00910063c045c018f01d70063c043c018f06b30063c03e4018f03990145402de05a600b78166802de074e00b781d281aba010708210041c0e84010700a30041c09c40107036d0041c195c010706670041c198c010705ff0041c164c0107085b0041c116c010707510041c0e4c0107039f0041c21440107065f0041c196401070083005bc102c016f00c7005bc09a4016f024d005bc093c016f0307005bc0aec016f068d005bc1a7c06310083805b8020e0106011b84108046e073e011b83318046e0bfe011b82c98046e10b6011b80518046e014a011b83108046e0c3e011b845e8046e0d56011b82c58046e0b0a011b82be8046e0aea011b82b68046e0aca011b82ae8046e0426011b83cb8046e00b2011b81aa8046e0172011b832a8046e075e011b829d8046e0cae011b83128046e0aaa011b82ab8046e0a9e011b82a38046e0a82011b829e8046e0a72011b831a8046e0c5e011b81a98046e06ce011b80558046e00fa011b803d8046e06ca011b82f28046e0006011b836c8046e1142011b808d80596119e0040808dc2084023703a1008dc028c02370271008dc195c02370667008dc198c023705ff008dc164c0237085b008dc116c02370751008dc08d40237062f008dc198402370461008dc0a2c02370349008dc1bfc0237068f0185401060c420041830f80106117a00418355801060b16004182c2801060afa004182ba801060ada004182b2801060aba004183cb801060caa004181d7801060a760041832b801060c4a004182aa801060aae004182a7801060a8e004182a0801060a7a0041829c801060f7a00418332801060fc6004182cd801060cc6004182ff801060b2600418330801060bfa004182c7801060f62004182ca801060b32004182ce801060b46004183e3801061042004181d080106073e0041840f8010606a60041807e8010603a6004180ed80106021e004181bd801060082011b83e98046e0b4e011b80ba8046e109e011b83e78046e0476071c8020c1e5c008301710020c010410e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa982ba802a60f6a00a98051802a60ad600a98053802a60cca00a983f1802a60b3600a98331802a60bfe00a982c9802a60cc200a982fe802a60b1e00a983d8802a60b2a00a982cc802a60b3a00a982d1802a60b5200a982d8802a60b6a00a982de802a60f8a00a983a0802a608b600a98343802a610d600a9839c802a603da00a982b6802a60aca00a983dc802a60cbe00a9832c802a6081600a9805c802a6018200a980548031e0d3200c783478031e0ece00c7815b8092a018308210060c0e840183039f0060c207c018300830060c1164018306210060c187c018308bd0060c1aac0183058b0060c16140183057d0060c15d4018307b50060c028c0183056b0060c029c018306650060c1f8c0183059b0060c198c018305ff0060c164c018306610060c17f40183058f0060c1ec4018305950060c16640183059d0060c168c018305a90060c16c4018305b50060c16f4018307c50060c1d040183045b0060c1a1c0183086b0060c1ce40183020b0060c06d4018301af0060c1954018303af0060c14ec018306570060c1894018305550060c15b4018305650060c1574018305570060c153c018305470060c15040183053d0060c14e4018303530060c1d6c018302350060c1174018307c70060c1f04018307b70060c18c4018308510060c0e74018308cf0060c1b040183082f0060c07c4018300970060c0e64018301c30060c0704018303650060c15ec018307d30060c167c0183010d0060c0a340183) (ReplayFast.packedGroup 1 0x2a6104200a981d0802a6073e00a9840f802a6010600a9822c802a60c4200a9830f802a6117a00a98355802a60b1600a982c2802a60afa))))
def a2 : List (Nat × Nat) := [(32,0x53027813208503f819407c038018008001c00b), (65,0x3c410a065), (81,0x7382bc10a065), (84,0xee07382140ca028), (85,0xb803c019e080038819409e030), (91,0x34419e08f), (96,0x1ce0a904281fc0ca011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b0054c2084015303a10054c0e7c0153081f0054c197c0153065b0054c102c015300a90057c215c015f03770057c0ae4015f02af0057c0a44015f028d0057c0a54015f078d0057c1b54015f043f0057c15ec015f08a10057c02bc017300e7005cc018c017300b90060c233c018301c30060c043c018301db0359402e60c4200b9830f802e6117a00b98355802e60b1600b982c2802e60afa00b982ba802e60ada00b983d7802e60cce00b9832b802e608b600b98051802e60d1a00b98054802e60cb600b9832f802e6104200b981cf802e6074200b982b2802e60f7200b98317802e6010600b9811a802e60cc200b98186802e610ae00b98157802e60daa00b98205802e6052200b9821f802e601ce00b9805c80306051a00c183f380306057600c181bb80306014e00c1822e803060cc600c182ff803060b2600c1842d803060c6600c1831880306115e00c1840f8030610a200c1823080306118a00c1839a803060efe00c1822f80306073200c181cd803060d6600c180f78079a015300b90054c0d940153040b0054c199c015306570054c116c015300a30054c1a34015300830054c1164015306550054c0ebc0153053b0054c1894015305550054c18840153061f0054c22f4015306ab0054c162c015305850054c15f4015305750054c15b4015305650054c1574015305570054c153c015305470054c15040153053d0054c14e4015307b50054c198c015305ff0054c164c0153085b0054c22bc015308210054c0e840153039f0054c2144015303530054c1994015302bf0054c09b4015302790054c15ac015307e70054c1da4015307df0054c02a40183019f0060c218c018304610060c0ca4018307050339402a60c4200a9830f802a6117a00a98355802a60b1600a982c2802a60afa00a982ba802a60f6a00a982b5802a606de00a9822d802a60c4600a982ea802a60cca00a983f1802a60b3600a98331802a60bfe00a982c9802a60cc200a982fe802a60b1e00a983d8802a60b2a00a982cc802a60b3a00a982d1802a60b5200a982d8802a60b6a00a98051802a60b7600a982e0802a60b8e00a982e7802a60bae00a982ed802a60bbe00a9835f802a60cce00a9832b802a60d1a00a98041802a608b200a983dd802a6104200a981d0802a6073e00a9840f802a60e7200a980da822da014f062f0053c020c014f02350053c199c014f06610053c028c014f030d0053c1164014f06550053c0ebc014f053b0053c195c014f06250053c1554014f06210053c187c014f08bd0053c1aac014f058b0053c1614014f057d0053c15d4014f056d0053c1594014f055d0053c155c014f054f0053c151c014f05410053c14f4014f05390053c1ee4014f06650053c1f8c014f059b0053c198c014f05ff0053c164c014f05fd0053c163c014f07b10053c1654014f05990053c1674014f05a30053c16a4014f05b10053c1ed4014f085b0053c116c014f06230053c2084014f03a10053c0e7c014f03530053c0e44014f06ef0053c1c54014f08cd0053c15ac014f07870053c06d4014f00a70054c233c015300a90060c102c018300b90060c0d94018307e70060c025c0183028d0060c1f7c018308570060c09e40ed100b98205802e60c5e00b98041802e6046a00b98333802e60cc200b98051802e6061a00b98310802e60c3e00b9845e802e60d5600b982c5802e60b0a00b982be802e60aea00b982b6802e60aca00b983dc802e6104200b981d0802e6073e00b9832f802e60cb200b9838f802e6056e024a8054c188c015306650054c1f8c0153059b0054c198c015305ff0054c164c015306610054c17f40153058f0054c1ec4015305950054c16640153059d0054c168c015305a90054c16c40153085b0054c116c015306570054c199c015307150054c1e1c015308cf0054c020c015304590054c20840153039f0054c18840153061f0054c22f4015306ab0054c162c015305850054c15f4015305750054c1ed4015306ef0054c15ac015300a70054c2334015301dd0054c06c4015301b90054c028c0153068d0054c08d40153045d0054c15b4015305650054c1574015307af0054c18d4015306330054c18bc015308af0054c0e840153081f0054c1944015303670054c032c0153007b0054c1cb4015301cb0054c03f4015303810054c2284015300030054c056c015307690054c22e4015304550054c0afc101d00a380418028e08b200a3811a8028e08ba00a383328028e0fc600a382cd8028e0cc600a382ff8028e0b2600a383308028e0bfa00a382c78028e0f6200a382ca8028e0b3200a382ce8028e0b4600a382d48028e0b6200a382da8028e0b7a00a383108028e0c3e00a3845e8028e0d5600a382c58028e0b0a00a382be8028e0aea00a382b68028e0aca00a383dc8028e0aba00a383da8028e0f8e00a383e08028e0f8a00a3842d8028e08b600a3831a8028e0c5e00a383118028e104200a381d08028e073e00a3840f8028e0d0e00a383a08028e014600a982b5802a610d600a98053802a60e7200a98105802a6036200a98054802e6062600b9834a802e60d2600b9816e802e605a200b983c3802e6112a00b98467802e60d8200b98060802e603e200b982ad802e6021a00b98065802e600f600b9800182282015308210054c0e840153039f0054c207c015300830054c1164015306210054c187c015308bd0054c1aac0153058b0054c16140153057d0054c15d4015307b50054c028c0153056b0054c029c015306650054c1f8c0153059b0054c198c015305ff0054c164c015306610054c17f40153058f0054c1ec4015305950054c16640153059d0054c168c015305a90054c16c4015305b50054c16f4015307c50054c1d040153045b0054c1a1c0153086b0054c1ce4015301dd0054c06c4015302350054c1174015307c10054c216c015306350054c18cc0153062f0054c199c015300a9005cc0d9c017300cb005cc01f401730309005cc1acc017301cb005cc0d9401730399005cc184401730305005cc0b140b3d) (ReplayFast.packedGroup 3 0x19829e800660a72001983d7800660f6a00198331800660bfe001982c98006610b60019831a800660c62001983178006607420019840f8006610a2001981a98006603b6001980ea8006603ba0019845c8006600fa0019803d80066034a0019839c8006606ca001982f28006600060019800c8006e0036004180cf801060dd20041836c8010611420041821880106042600408054c18bc015300830054c08d4015306670054c1984015300a30054c0c34015306570054c116c0153068d0054c11640153045d0054c18840153061f0054c22f4015306ab0054c162c015305850054c15f4015305750054c15b4015305650054c1ee40153055d0054c1ebc015307b70054c198c015305ff0054c164c0153))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19805480066015a0019811a8006608ba001980658006606ce00198053800660cce0019832b8006608b600198051800660d1a0019832a80066075e0019829d800660c4a001982aa800660c420019830f80066117a00198355800660b16001982c2800660afa001982ba800660ada001982b2800660aba001982ab800660a9e001982a3800660a82) (ReplayFast.packedGroup 0 0x66119e001980418006608b20019841080066073e))))
def a3 : List (Nat × Nat) := [(12,0x17905802140fe065), (81,0x39c10a065), (83,0x3bc10a065), (84,0x2140ca028)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b30056c16c4015b05b90056c170c015b083d0056c09f4015b04330056c16fc015b05cd0056c1cac015b08410056c1984015b06630056c1f44015b02790056c0adc015b036f0056c207c015b00a70056c0824015b020b0056c05e4015b06db0056c069c015b06090056c226c0b1d00a781ce8029e086e00a7821a8029e0baa00a7835c8029e0ba200a783338029e003200a782d98029e0ad600a783da8029e0aea00a782be8029e0b0a00a782c58029e0d5600a783cc8029e0b4600a782d48029e0b6200a782dc8029e0b7e00a782e68029e0b9600a782e18029e0f8e00a783e08029e107a00a784108029e074200a781cf8029e103e00a783a98029e014e042a8054c2194015308af0054c21440153020f042f4029e073a00a783338029e003200a782d98029e104200a781d08029e073e00a7840f8029e10a200a7832b8029e0ca200a782d18029e0f5600a783e08029e0fa600a782d48029e0f8e00a7835c8029e0d8200a782d88029e0ba200a780f88029e03e600a782dc8029e073200a780f18029e050e00a783b08029e0712072c8051c15ec014707b70051c16140147058b0051c1aac014707990051c168c014707c70051c1f04014706c10051c0e74014708210051c0e840147039f0051c207c014703e70051c1ddc014701050051c187403e5008384328020e115e008384288020e0426085e803ec070c0399004181ba80a1a0037065d000dc19640037022501e240066115e00198410800660742001981cf80066103e00198332800660fc6001982cd800660cc20019832b800660cc600198312800660bfa001982ff800660c3e00198310800660c5e00198318800660c660019831a800660aaa001982c7800660b260019845e800660f620019842d800660d56001982ca800660b16001982cc800660b0a001982ce800660afa001983db800660f82001982ba800660ada001982b2800660aba001982ab800660a9e001982a3800660f7e0019811a8006608ba001980418006608b2001980548006606ce0019806580066015a0019800c8006e057a001b815b8006e057e001b800d801060082007d80e8801f60396007d81cc801f60386007d80e0801f60702007d83b2801f60af6007d82cf801f608aa007d817f801f60e1e007d8407801f606fa007d8357801f60ed2007d80d2801f6074e007d80d8801f6059e007d803d801f605d6007d8001801f6043608a08020c006c008308210020c0e840083039f0020c0064008302b10020c0af4008300830020c1164008300a90020c02b4008302350020c1174008300cb0020c0d9c008306550020c0ebc0083053b0020c195c008306250020c1554008306210020c187c008308bd0020c1aac0083058b0020c16140083057d0020c15d40083056d0020c15940083055d0020c155c0083054f0020c151c008305410020c14f4008305390020c1ef4008306630020c17fc008305930020c216c0083045b0020c18d4008306310020c18bc0083081f0020c0d4c008306650020c0754008301d70020c07740083007d0020c01ec008307390020c02ac008305e50020c067c008303a70020c1b64008304310020c1abc0083026b0020c1c3c0083041d0020c19cc008307230020c03b40e39001b84108006e073e001b81d08006e0032001b815f8006e057a001b80538006e0cce001b832b8006e08b6001b80518006e0d1a001b83328006e0fc6001b82cd8006e0cc6001b82ff8006e0b26001b83308006e0bfa001b82c78006e0f62001b82ca8006e0b32001b82ce8006e0b46001b82d48006e0f92001b83e38006e10b6001b83198006e0c62001b84578006e103e001b84288006e0caa001b82308006e003600418462801060e0a004181a2801060ee6004180f78010608be00418339801060b4e004181cd8010603d20041833b81c9200330083000cc116400330821000cc0e7c003300a9000cc02b4003300a7000cc116c00330623000cc175400330665000cc1f8c0033059b000cc198c003305ff000cc164c00330661000cc17f40033058f000cc1ec400330595000cc16640033059d000cc168c003305a9000cc16c4003305b5000cc187c003300a3000cc16ec003305c1000cc171c003305cf000cc175c003305db000cc177c003306bf000cc199c00330657000cc1a34003307c9000cc216c00330631000cc18bc003308af000cc0e840033081f000cc214400330655000cc0064008304610020c006c008301dd0020c0694008300ab0020c0e9c008306af0020c1c3c008306730020c0ccc008307050020c1b3c008302c10020c16b40083015103c64006e08c2001b811a8006e08ba001b84108006e073e001b80548006e0196001b80538006e0cae001b83128006e0aaa001b83108006e0c3e001b845e8006e0d56001b82c58006e0b0a001b82be8006e0aea001b82b68006e0aca001b82ae8006e0aae001b82a78006e0a8e001b83df8006e0cca001b83f18006e0b36001b83318006e0bfe001b82c98006e0cc2001b82fe8006e0b1e001b83d88006e0b2a001b82cc8006e0b3a001b82d18006e0b52001b83e48006e0c66001b83178006e115e001b81d08006e103e001b84288006e03a2001b80e58006e0732001b81a28006e0576001b81608006e0696001b83b2816b200330083000cc116400330821000cc0e7c003300a9000cc02b400330235000cc1174003300cb000cc0d9c00330667000cc195c0033045b000cc028c0033068d000cc18840033061f000cc22f4003306ab000cc162c00330585000cc15f400330575000cc15b400330565000cc1574003307af000cc1994003307e3000cc166c00330663000cc17fc00330593000cc1984003305fd000cc163c003307b1000cc165400330599000cc1674003307c1000cc216c00330635000cc18cc0033062f000cc0e840033081f000cc233c00330019000dc0744003701c1000dc167c0037070f000dc1abc003703a7000dc02ac003701b9000dc06c4003708b9000dc01f40037007b000dc0d9400370003000dc03f41141) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1582b8800560aca001582ae80056015a0015806480056086e0015821a800560baa0015835c800560ba2001582e5800560cce0015800c800560b66001583da800560aea001582be800560b0a001582c5800560d56001583cc800560b46001582d4800560b62001582dc800560b860015841e8005604fa00158219800560b7e001582e6800560e560015832a80056075a0015829d800560cae001581fb800560aaa001582ab800560a9e001582a3800560a820015829e800560a72001580548005607c600158420800560f8200158330800560cc6001583e8800560f7a001583d180056082e0015815b80056103e0015808280056002a005b81bf8016e014e005b802d802be040200af8105802be0fba00af8363802be0f420438800ac2084002b039f000ac0414002b0057000ac0324002b03a1000ac0ac4002b02bd000ac0d4c002b0655000ac1994002b0673000ac167c002b071d000ac00bc002b07dd000ac0454002b08d1000ac012c002b05ed000ac00540db100ad8410802b6073e00ad81d0802b6056e00ad815e802b60cba00ad832c802b6044e08a0802dc208400b703a1002dc0e7c00b702bd002dc219400b708c3002dc1da400b700a9002dc0f8c00b70105002dc15ac00b707b5002dc15d400b7057d002dc161400b7058b002dc1aac00b70799002dc168c00b705a9002dc1f2400b705ad002dc016c015b04370056c10d4015b05d50056c1ae4015b05d10056c172c015b06670056c0064015b) (ReplayFast.packedGroup 1 0x158410800560742001583b48005604f2001581cf80056057a0015843280056118600158200800560ec600158356800560b1a001582c3800560afe001582bb800560ad6))))
def a4 : List (Nat × Nat) := [(10,0x16209604281fc05c010), (12,0x10a065), (13,0x3801b00b805002140c0018), (32,0x1ec0be05c02dc14c096), (62,0x17807c02000fe0790340160070037), (65,0xaf050027c12c085), (81,0xbf047816c09e04281fc0dc05b02780d802200e), (84,0xa004f8258122085), (86,0x5d0058825810a018)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc782aa8031e07e600c7839b8031e019200c08045c1e5c011701770045c005c011701a30045c0e74011708210045c0e7c011701010045c0dbc011706670045c0064011705b30045c1d8c011706ad0045c1634011705870045c15fc011705770045c0e840117081f0045c0d4c011706610045c1954011706630045c022c018f055b0063c0ea4018f040f0063c1ee4018f053b0063c1754018f05650063c14f4018f06b90063c15b4018f05710063c14e4018f05d10063c15d4018f05cb0063c15f4018f05850063c162c018f06ab0063c1e64018f07d10063c168c018f07c10063c16a4018f07c70063c16c4018f05b90063c16fc018f05c30063c1e7c018f05cd0063c050c018f01fd0063c07cc018f075700f84022e0f2e008b80bb8022e002e008b80d18022e1042008b81cf8022e00ae008b80808022e06de008b81d08022e103e008b81a98022e0caa008b80648022e0182008b83ae8022e0a72008b829e8022e0a76008b82f98022e0da2008b80268022e035e008a8060c1e5c018308210060c0e840183039f0060c0ac4018302bd0060c0284018301190060c21cc018307dd0060c0d74018307e903e7402fe0f2e00bf80bb802fe002e00bf80d1802fe073a00bf8410802fe073e00bf802b802fe020200bf8333802fe003200bf82d9802fe074200bf840f802fe0f3a00bf81a9802fe0cae00bf832a802fe076200bf8206802fe105600bf820f802fe07f200bf829d802fe0b8e00bf82aa802fe0b7e00bf82ab802fe0b7200bf82a7802fe0b6200bf82a3802fe0a8200bf829e802fe0a7200bf83ae802fe014200bf80fe802fe10e600bf8025802fe03e600bf8017802fe0c3a0784802dc208400b7039f002dc1e5c00b70057002dc040400b703a1002dc09e400b7027d002dc0af400b70865002dc0afc00b7036f002dc1e0c00b70597002dc1eb400b705af002dc199c00b70019002dc16cc00b705b7002dc16f400b708af002dc207c00b70851002dc0d4c00b70657002dc195400b700b9002dc005c00b70893002dc016c017f03b1005fc1034017f082b005fc107c017f03f9005fc11a4017f053b005fc0324017f05c7005fc1724017f0555005fc1c54017f0773005fc1704017f0729005fc155c017f07f7005fc153c017f0467005fc151c017f00ef005fc1504017f010f005fc14f4017f0119005fc14e40eb900b98410802e6074200b981cf802e6057a00b98432802e6057e00b98457802e610a200b9832a802e60cca00b981d3802e6103600b98357802e60e0e00b98422802e60e1e00b98382819ca00b70821002dc0e7c00b70797002dc015c00b70101002dc0e8400b70279002dc0af400b70865002dc0afc00b7036f002dc22bc00b7081f002dc214400b70353002dc195c00b70655002dc199c00b70017002dc224c00b7005b005cc158c017303ff005cc0eac017303f5005cc109c017307af005cc03240173053b005cc155401730715005cc1dcc0173056d005cc155c017307f7005cc15d40173054f005cc10940173057d005cc151c017307bd005cc161401730541005cc162c0173053d005cc1aac01730539005cc1e6401730841005cc02bc017300f1005cc213c017301150087402be104200af81d0802be073e00af8158802be057a00af832a802be0cca00af83c0802be0e3a00af8053819ca00b70821002dc0e7c00b703a1002dc0afc00b702bd002dc219400b70893002dc1e5c00b70017002dc015c00b70101002dc09e400b7027d002dc0ac400b7036f002dc195400b70665002dc016c015f00ed0057c1f3c015f07810057c1fa4015f071b0057c0d74015f06730057c029c015f04150057c211c015f004d0057c0284015f01af00454029e104200a781d08029e073e00a7815e8029e10ca00a7815f8029e115e00a784288029e0cae00a783338029e0e2a07128045c0684011700190045c2084011703a10045c0e7c0117081f0045c1f8c011703530045c1984011706650045c198c011707370045c025c011700990045c1c2c011700730045c022c014f01a90053c1cf4014f01450053c163c014f05930053c1f34014f07b10053c16640b29005b83cb8016e002e005b80d08016e1042005b81cf8016e00ae005b80808016e0742005b813c8016e06de005b840f8016e06a6005b832b8016e0caa005b802d8029e014e00af8064802be021e00af808a802be023200af839b802be0eba00af82aa802be0a7200af82ab802be0a9e00af82a3802be0a8200af829e802be0a7600af82f9802be0be2004e8053c2084014f039f0053c0e84014f02bf0053c0af4014f08650053c224c014f02790053c09f4014f08af0053c207c014f08510053c1984014f06570053c198c014f06670053c156c014f04150053c1ee4014f07150053c1dcc014f05650053c1fdc014f056d0053c104c014f05750053c1b1c014f057d0053c1f44014f05850053c1aac0b15005b84108016e0742005b81cf8016e0562005b81b78016e103e005b80dc8016e036a005b80878016e0132005b80648016e018a005b805f8016e010a005b82018016e080a005b81408101a002b0821000ac0e84002b0769000ac09f4002b039f000ac0af4002b0865000ac1e8c002b08c3000ac0afc002b02b1000ac199c002b0019000ac16cc002b08af000ac1d8c002b06ad000ac1634002b0587000ac15fc002b0577000ac207c002b0851000ac1984002b0657000ac198c002b0437000ac10cc002b056b000ac10d4002b0417000ac1ed4002b0571000ac1754002b0575000ac1594002b06b9000ac15f4002b055d000ac1744002b0585000ac172c002b058b000ac1aac002b0799000ac20f4002b07d1000ac168c002b05a9000ac16c4002b07c9000ac16e4002b05bf000ac170c002b05c7000ac1734002b05cf000ac1cac002b05d7000ac176c002b05df000ac1afc002b0015002dc178400b70715002dc1dcc00b7039b002dc1fdc00b70439002dc066400b700ef002dc1b1c00b701ed002dc079400b70385002dc200c00b70855002dc058c0b59) (ReplayFast.packedGroup 3 0x718331801c6017e00718045801c60ac600718210801c607fe007181d5801c607ea007183d7801c60baa0071829d801c60aaa007182b6801c60d72007182ab801c60aea007182e8801c60a9e007182be801c60b96007182a3801c60b0a007182a0801c60b160071829e801c60d560071829c801c60f32007183e8801c60b46007183e0801c60b52007183e3801c60b62007182dc801c60b7e007182e1801c60b9a00718063801c6012e007180388039e00e600e783a481b62018f039d0063c050c018f01fd0063c07cc018f075700f84022e0f2e008b80bb8022e002e008b80d18022e1042008b81cf8022e00ae008b80808022e06de008b832b8022e011600c782a08031e0a8e00c782a78031e0aae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36f0045c2144011701a30045c005c011701770045c01c4011708270045c11940117070d0045c108c011704110045c0314011704470045c03040117006f004b401c60f2e007180bb801c6002e007180d1801c61042007181cf801c60202007181b7801c60cce0071800c801c60b66007181d0801c6103e007181a9801c60cc20071832b801c60caa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3a1002bc0e7c00af02bd002bc219400af08c3002bc1e8c00af00a9002bc005400af00ad002bc016c00af0797002bc015c011701010045c09e40117027d0045c0adc0117) (ReplayFast.packedGroup 0 0xaf0769002bc208400af))))))
def a5 : List (Nat × Nat) := [(10,0xb104b021405c010), (43,0xba00b104b021409e010), (45,0xba00b105702b013c09104281f805e019), (56,0x5d007903c01620ae05602a013c08503f813c05e019), (83,0x1fe0f206b82ec162085), (87,0x2e808701fe0f2058827810a01c), (92,0x5882140fc04e), (99,0x26a13309684ac12f04001fc0dc05e028013c07c00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6610054c198c015305ad0054c21ec0153074f0054c02a401df066d0077c0ccc01df059f0077c1a3401df031f0077c1a5c01df05d90077c0b8401df01570077c0ba401df06dd0077c0bcc01df02770077c05f401df08a50077c22ac077900a98428802a6104200a981d0802a6073e00a9815e802a610ca00a9815f802a6115e00a9832b802a60cce00a9838a802a60ee600a983fb802a6073600a9800a802a6056e00a98158802a6103e00a9832f802a60cb600a9832a802a60cca00a98339802a60b4e00a98053802a60cee00a980af802a6067a00a98452802a60db600a98351802a60d3600a980be802a604b600a9845580ef2011308510044c2084011303a10044c0e7c011302bd0044c2194011302bf0044c22bc011306570044c199c011307150044c1dcc011307f70044c0ac40113065d0044c196c011306550044c1994011306530044c217c011308610044c02dc0113035d0044c1a14011306730044c029c011306770044c08bc011306e70044c0d7c0113085301184015e0f4a005782d18015e0b52005782d88015e0f0e005784288015e1042005781d08015e073e0057815e8015e10ca0057815f8015e115e0057805c8015e11260057832b8015e0cce0057838a8015e0ee6005783fb8015e0f560057800c8015e0b66005782dc8015e0b7e005782e38015e0b9e005782eb8015e0bb60057835e8015e0bba0057835d8015e0d72005782e88015e0b9a005781a28015e0f92005783e38015e0f820057800a8015e1076005781b38015e06ae005781588015e06de0057832e8015e0cb60057832a8015e0ca6005781b58015e04fe005781c98015e0ff2005782d68015e00ce005783a78015e0296005780448015e0e0a0057819a8015e00ae00a98429802a610c200a981ae802a6045e00a981af808c2011308210044c0e7c011300ef0044c2144011303a10044c0af4011308650044c0afc011308af0044c195c011306670044c1c54011307730044c1fdc0113039b0044c0e64011302b70044c0ac40113036f0044c19940113068d0044c1714011303250044c0c9c0113031f0044c0224015301970054c167c015305d90054c1ac4015300cb0054c055c015307950054c0a5c01530825021e4015e1042005781cf8015e00ce005780778015e10a2005784578015e07420057815f8015e057a005784328015e0cae005783338015e0e2a005783b98015e0562005781b78015e103e0057832a8015e0cca005783828015e066a005783398015e0b4e005783fa8015e0642005780af8015e0bb20057836d8015e0196005780c18015e02fa005780878015e11160057807a8015e02020470800ac2084002b03a1000ac0e7c002b02bd000ac2194002b02bf000ac0adc002b02b1000ac0dbc002b0667000ac0064002b05b3000ac22bc002b0763000ac1ab4002b058d000ac161c002b057f000ac15dc002b056f000ac159c002b081f000ac2144002b0661000ac195c002b0663000ac1da4002b08c3000ac1e8c002b027d000ac09e4002b00a9000ac005400af00570086c1574021b05610086c1594021b05690086c156c021b056d0086c158c021b05750086c15e4021b057d0086c1614021b058b0086c1aac021b07990086c20f4021b05a30086c1e94021b07a70086c1ea4021b07ab0086c16a4021b07c70086c1ae4021b05b10086c1f24021b05d10086c16e4021b05cb0086c16fc021b05c30086c171c021b05cd0086c173c021b082b0086c1cac021b05d70086c1f44021b05db0086c1aec021b06bd0086c03f4021b00e70086c1e1c021b07150086c1dcc021b039b0086c1fdc021b05dd0086c0664021b00ef0086c1b1c021b01ed0086c06cc021b01e70086c0794021b03970086c0e14021b07950086c200c021b05730086c16b4021b00690086c1b0c021b015f0086c0244021b05d90086c169c021b00890086c22cc0b8900fd83b1803f60d5a00fd82c6803f60b0e00fd82bf803f60aee00fd82b7803f60ace00fd82af803f606a600fd832b803f60eb600fd800b803f60a7200fd82a6803f607ba00fd829e803f60aaa00fd82a0803f60ab200fd82a98151a01cf07990073c168c01cf07c70073c20f401cf07c10073c1b0401cf08210073c0e7c01cf01030073c1eac01cf06b90073c174401cf06670073c006401cf05b30073c16a401cf05b10073c16e401cf05bf0073c173401cf05cb0073c170c01cf03a10073c207c01cf00c70073c1c2c01cf00970073c01cc11790057800a8015e1042005781d08015e073e0057815e8015e0ed2005780548015e04f20057813e8015e10ca005783d18015e1186005783c18015e0b2e005783d68015e0b5e005783338015e0032005782d98015e0b6e005783ce8015e0caa005783328015e0f2e005780568015e00b60057802b8039e074e00e7841e8039e0d5e00e783558039e074600e784188039e106a00e783878039e0b1600e783398039e0b0a00e781c18039e0afa00e782ba8039e0ada00e782b28039e0f7200e782ad8039e019200e780608039e105600e782e38039e0b7e00e782e08039e0b7200e782dd8039e0b6200e7836b81e12018308210060c0e840183039f0060c0af4018308650060c1e8c0183083d0060c1aac0183058b0060c16140183057d0060c15d40183056d0060c1ebc018305630060c0e9c018306af0060c20c4018306650060c19540183070f0060c19cc018300bf0060c03b4018307690060c09e4018305650060c1ee40183055b0060c2114018303a30060c04040183027d0060c230c018302bf0060c0ac40183036f0060c207c0183019f0060c1f74018301190060c06e40183008b0060c0d54018308950060c0df4018302e50060c1b1c018301a90060c2064018308590060c1fec0183038f0060c0e140183032f01a0402fe104200bf81d0802fe073e00bf8158802fe057a00bf838d81f3a011703530045c195c011706550045c1cdc0117075d0045c1d14011705550045c14e4011708bb0045c155c0117053b0045c153c0117053d0045c151c0a81) (ReplayFast.packedGroup 3 0x5782ee8015e00ae00a98044802a6042a00a98086802a60b5a00a980a5802a2021b08510086c2084021b03a10086c0e7c021b02bd0086c2194021b02bf0086c22bc021b06570086c199c021b07150086c1dcc021b07f70086c0ac4021b036f0086c1954021b06650086c0e1c021b075f0086c09fc021b00ef0086c19cc021b00a70086c19dc021b07f50086c1dac060500ef832f803be0cb600ef8199803be066e00ef83f7803be0eda025a8054c20840153039f0054c0e84015302bf0054c0af4015308650054c02e4015308930054c2144015306570054c199c015307150054c22bc015303450054c0224015306550054c1994015307730054c1d34015300150054c0d5c015302b70054c207c0153))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5784328015e1126005781ab8015e0cce0057800c8015e0b66005784578015e10a20057832b8015e0ca6005783288015e0b46005783d28015e0f56005783e08015e0b52005783e38015e0b62005783e48015e0b72005783c38015e0b7e0057838a8015e068a005783b98015e0b8e005783fb8015e0b9e005782eb8015e0bb60057835d8015e0d7a) (ReplayFast.packedGroup 1 0x15e002a0057805c8015e1076005781b38015e1042005781cf8015e07420057815f8015e057a))))
def a6 : List (Nat × Nat) := [(10,0x58825810a010), (43,0x36382c415c09604281f805e029), (68,0x3fc1ee0f2058827c12c085), (69,0x5d009703ac15c085037011c07c03001780b405200e), (95,0x5d006d82c410a01c), (96,0xba00b104281fc0e204e01c00bc03e010), (115,0x19cc15c08503f81b80a003001780b405200e), (119,0x1fe0fc07d83c01b60bc05702b410a02c), (126,0x42609e042813c05e00f), (134,0x3fc1ee0f207082c415c0a804f024010a02c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa982c6802a60b0e00a982bf802a60aee00a982b7802a6103e00a98330802a60cba00a9832c802a60cc600a98054802be0aba00af82b2802be0ad200af82b6802be0ac600af82ba802be0afa00af82c2802be0b1200af82c5802be0b0600af8355802be01c200af83cc802be0b4600af83d5802be0b5200af835c802be0b6200af82e8802be0b7200af82e5802be0b7e00af82e1802be0b8e00af82e6802be0b9e00af8415802be0bae00af83e8802be0e5600af82ed802be0d7a00af82ee802be0d8e00af80dc802be035a00af8087802be115600af807b802be044e03b68054c2084015303a10054c0e7c015302bd0054c0ac4015300450054c020c015302bf0054c2194015300b90054c224c015308510054c22bc015306570054c199c015306ef0054c1dcc015300a70054c1fd4015303450054c0054015308870054c09c4015302b70054c0dbc0153081f0054c02b4015307970054c0d6c015300630054c02a4015f066d0057c0ccc015f068d0057c0c9c015f031f0057c1fac015f077b0057c2014015f07ed0057c2134015f010f0057c0444015f08ab0057c0df4015f06e7043c402a6104200a981cf802a600c600a981d0802a6057e00a9815e802a610ca00a9805c802a6112600a98428802a6115e00a9832b802a60cce00a98377802a60ee600a98053802a60fee00a981cd802a6068a00a98138802a606da00a981b3802a6056e00a98158802a606de00a9840f802a60caa00a98332802a60ce600a9819e802a610da00a98194802a60cee00a98351802a60ef200a983f5802a60ef600a98132802a60fda00a9805b802a6109a00a98373802a6021e00a9843c802a6022208aa8053c1954014f06650053c029c015303370339401161042004581cf8011607420045815f80116057a004584328011601720045844980116002a004581b780116115e004583b1801160d5a004582c6801160b0e004582bf801160aee00458428801160cae0045832a801160cca0045833380116107600458022802a60ad600a981fb802a6087600a983da802a60ae200a982aa802a60e2a00a981a2802a60ee600a982ba802a60aca00a98044802a60fee00a982be802a60aba00a983cb802a6087200a982c2802a6015a00a982ab802a600b200a982c5802a6019200a982a7802a60d5600a983de802a60f3200a98057802a6108200a98078802a600ae00a98216802a6014e00a9819b819ca00af0821002bc0e8400af039f002bc207c00af00f7002bc00fc0da10045841080116073e004581d080116057e0045815e8011610ca0045805c801161126004584578011610a20045832b801160cce0045805480116008a0057838a8015e0fee07728022c02a4008b08210022c0e7c008b00150022c02e4008b06650022c1f8c008b059b0022c015c008b059d0022c1664008b088d0022c1e64008b06ab0022c162c008b05850022c15f4008b05750022c15b4008b05650022c1574008b00ad0022c018c008b083b0022c22ac008b01ad0022c027c008b00490022c00ec008b00c90022c000c008b07bb0022c0e84008b02bf0022c0af4008b08650022c224c008b036f0022c1e0c008b05970022c1eb4008b05af0022c199c008b00190022c16cc008b05b70022c16f4008b06570022c1954008b05e10022c11ac008b03b50022c0ff4008b06bf0022c1754008b053b0022c1554008b05df0022c155c008b05db0022c153c008b05d70022c151c008b05cf0022c1504008b05c70022c1724008b053d0022c1704008b07290022c14e4008b00450075c03d401d700370229401161042004581d080116073e0045840f8011606a60045804b801160132004583ae80116101a004583ac811a2006f079d001bc1684006f046b001bc1e1c006f05b1001bc16ac006f0821001bc0e7c006f0015001bc02b4006f0063001bc0d6c006f03a1001bc0af4006f0865001bc0afc006f02b1001bc22bc006f0851001bc041c006f00fb001bc0404006f0449001bc0fc4006f0281001bc217c006f0861001bc1104006f00b7001bc0d74006f0869001bc08b4006f03db001bc169c006f0025001bc00dc008b00450075c0e0401d701610075c1b9c08ad00a98410802a6073e00a9800a802a6017200a98332802a60fc600a982cd802a600ae00a982ce802a60b3200a98446802a60f3200a98355802a60b1600a982c2802a60afa00a982ba802a60ada00a982b2802a60aba00a98056802a600c600a9841d802a6115600a980be802a6013e00a98088802a6019200a983d7802a60f6600a983dd802a6074200a9815e802a610ca00a9815f802a6115e00a98428802a6015200eb8237803ae01de00eb81c3803ae01d6011b807a8046e0202011b82298046e07e2011b842f8046e10c2011b805b8046e10d2011b81168046e0ed603008075c02e401d707830075c165c01d707ad0075c16bc01d706670075c006401d705b30075c16dc01d708210075c0e7c01d703a10075c0afc01d702bd0075c219401d708930075c11ac01d705d50075c178401d706bf0075c177c01d705db0075c175c01d705cf0075c171c01d705c10075c16f401d705c90075c1ca401d702b10075c0dbc01d7081f0075c043c01d700970075c03ac023700e5008dc01bc02370573008dc114c023702810224403be0f3a00ef8235803be0f0e00ef82d8803be0b5200ef82d2803be0b4200ef82d5803be017200ef8410803be074200ef81cf803be056200ef815e803be103e00ef822b803be0e9e00ef80bd803be10ea00ef81c282152015308210054c0e7c015300150054c02b4015300630054c02e40153083b0054c0e84015302bf0054c0af4015308650054c224c015302b10054c0dbc015308af0054c207c015308510054c195c015306550054c1994015306670054c1c54015303450054c1dcc015300890054c1e5c015301010054c043c0153074b0054c1554015305570054c153c015307bd0054c02bc015300ed0054c03c4015300e30054c158c015304510054c09dc015300ef0054c029c0ce5) (ReplayFast.packedGroup 4 0x1161042004581cf8011607420045815f80116057a004584328011601720045844980116002a004581b7801160f06004582cb801160f5a004582d7801160cce0045800c801160b66004582db801160b7a0045840f801160fc6004581a980116008a00a98138802a604d600a98041802a6110e00a98054802be0bc200af8235802be07fa00af83c3802be08d200af8213802be07e200af835f802be0baa00af82d8802be029a00af802c802be0bbe00af82d4802be0bb600af82d1802be0bae00af83cc802be0b9e00af8355802be0b8e00af82e4802be0b1600af82e0802be0e5600af82c2802be0afa00af82ba802be0ada00af82b2802be0aba00af8056802be115600af80d6802be034e00af80d4802be031e00af80c5802be032a00af80cd802be0c0200af80c3818b2015308210054c0e7c015303a10054c0afc015302bd0054c2194015300b90054c224c015306570054c199c015300450054c1bbc015302b70054c22bc015308510054c1974015306590054c0d14015300a90057c0324015f00bd0057c032c015f02270057c0f04015f032301e3402a6104200a981d0802a6073e00a9815e802a6008a00a98041802a6002a00a98158802a6057e00a98432802a6017200a98449802a610a200a98457802a60cae00a98333802a60dde00a983b9802a6014e00a983fa802a6109600a983fb802a6110e00a98135802a604e200a9815b802a606de00a9800c802a60b6600a983b1802a60d5a))
def a7 : List (Nat × Nat) := [(27,0xba023a08e04601fc0bb058825810a07e01f80e005e008), (34,0xb104b02140fc029), (43,0x10a05e01e00ec070030010007c03a00e), (83,0x1fe0fb07902ec162085)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b0022c1594008b05d70022c1d44008b027b0022c09c4008b055d0022c1ee4008b06bb0022c1474008b02150022c02b4008b07970022c156c008b047f0022c0d6c008b00030022c018c008b04730022c127c008b04750022c11e4008b04870022c123c008b04970022c1274008b04a30022c12ac008b04b30022c12e4008b04bf0022c130c008b06f30022c1334008b06f10022c1384008b04eb0022c13c4008b04f90022c140c008b05090022c143c008b05170022c1484008b05250022c14bc008b00450067c14a4019f00890067c19b4019f06750067c0bb4019f02e10067c1764019f066b0067c06fc019f068702dd402260cae00898333802261042008981d080226073e0089815e8022610ca008983a880226057e00898457802260dce008981c0802260cc200898332802260ffe008982cf8022605e2008980e3802260ffa05ba8022c0e04008b039d0022c0e64008b06770022c22d4008b059f0022c0814008b002f00aa400de002a00378410800de0742003781cf800de057a00378432800de057e00378333800de0032003782d9800de115e00378332800de0fc6003782cd800de10a20037832b800de0caa0037805c800de112600378022800de006e0089838a80226068a008983b980226011200cf806780396029a00e5844680396029600e582cc803960b3a00e582d1803960b5200e582d8803960f9200e582dc803960b5a00e582df803960ebe00e584158171a019f08210067c0e84019f039f0067c0af4019f02b10067c2144019f08af0067c0afc019f08650067c195c019f06670067c1c54019f07730067c029c019f07f50067c221c019f07f70067c03ac019f00cf0072c0f7c01cb03cb0072c09cc01cb088b01f04033e10a200cf84578033e104200cf81cf8033e074200cf815f8033e057a00cf84328033e0cae00cf83338033e0e2a00cf83b98033e014e00cf83b18033e0d5a00cf82c68033e110e00cf83fb8033e01d600cf80a88033e0ada00cf82ba8033e0afa00cf82c48033e0b0600cf82c28033e0b1600cf83558033e0f3200cf83d58033e003200cf82d98033e0b4600cf82d48033e0b6200cf82dc8033e0b7e00cf82e38033e0b9e00cf82eb8033e0bb600cf835e8033e0bba00cf80728033e0d7200cf82e88033e0b9a00cf82e58033e0b8600cf83e48033e0b0e00cf82bf8033e0aee00cf82b88033e056200cf83fa8033e109600cf81cd8033e06ae00cf840f8033e108200cf806780436079a010d8078804361116010d80c08043607fe010d843a8043604d6010d8086816b2019f08210067c0e7c019f00f70067c0e84019f02bd0067c0ac4019f07f50067c0dbc019f081f0067c09ec019f026d0067c09cc019f082b0067c15ac019f072b0067c033c02af03cf00abc02140f2100cf808d8033e007e00cf80508033e01b600cf80d78033e019e015783ac8025a02a3082100a8c0e8402a3039f00a8c0ac402a302bd00a8c159402a307af00a8c157402a307b900a8c1e0402a3055b00a8c222c02a3027302b1403ae104200eb81d0803ae073e00eb815e803ae056200eb83fa803ae109600eb8443803ae10ca00eb815f803ae115e00eb832a803ae0cca00eb8028803ae01d60151813d805460ebe015181ef8054601e2015180b58102201d700510075c208401d703a10075c0e7c01d702bd0075c0ac401d707f50075c212c01d708870075c03ac02a3077d00a8c03c402a3026d00a8c038402a3014300a8c013402a3014500a8c1fcc02a3011b00a8c06840859014581e880516034203d680a1c0f8c028701a101f54046e007e004c8078c1d8c01e306ad0078c163401e305870078c15fc01e305770078c15bc01e305670078c208401e3039f0078c156c01e303df0078c101c01e303cd0078c158401e300f70078c00fc10e500eb80d6803ae013e00eb81b7803ae104200eb81d0803ae073e00eb840f803ae01d600f180d4803c601e2011b81368046e04d6011b82098046e033203fe8078c0dbc01e308210078c0e8401e3039f0078c207c01e301ad0078c027c01e300eb0078c06a401e3038f0078c069c01e3038b0078c0af401e302b10078c1fd401e303570078c038401e300ef0078c03c402370401008dc09cc082d00f18410803c6073e00f181d0803c6056e00f18158803c606de00f1832f803c60cb600f1832c803c6012e00f1804c803c606ca00f181b4803c6049600f1812d809fa01df08210077c0e8401df039f0077c207c01df06c70077c10e401df04510077c0f6401df008503c7403ae06de00eb8410803ae074200eb81cf803ae081a00eb8226803ae07d600eb8136803ae04e600eb807b803ae086600eb820f803ae010a00988070c208401c3039f0070c02bc01c303e30070c03dc085900af8410802be073e00af807a802be020203e8801bc0114006f0821001bc0e7c006f03a1001bc0afc006f02bd001bc2194006f00b9001bc224c006f0015001bc0dbc006f0783001bc165c006f07ad001bc16bc006f0667001bc0064006f05b3001bc16dc006f05bd001bc207c006f0665001bc1f8c006f059b001bc0d4c006f0661001bc195c006f0655001bc198c006f05e1001bc11ac006f03b5001bc1054006f03fd001bc1e1c006f06bf001bc1754006f053b001bc09ec006f026d001bc09cc006f0555001bc16c4006f05df001bc11a4006f083b001bc10ec006f0427001bc16a4006f05db001bc0684006f014d001bc168c006f05d7001bc1e64006f059d001bc173c006f06ab001bc1664006f05c7001bc1724006f058b001bc1704006f0585001bc1eec006f057d001bc15d4006f056d001bc1594006f055d001bc02b4006f0557001bc018c006f054f001bc151c006f0541001bc14f4006f0539001bc0024006f003b001bc0124006f01ad001bc02a4006f01a9001bc0424006f00f5001bc066c006f0453001bc164c006f00370057c1654015f00050057c1ec40b1d000981ab80026003e000980108002600020009800481b620153009f0054c06b4015300970054c1d640131) (ReplayFast.packedGroup 4 0x5cd0067c1c44019f07c10067c1b04019f07a90067c0114019f00150067c221c019f039d0067c0d5c019f08210067c0e84019f039f0067c0af4019f08650067c0adc019f036f0067c207c019f08510067c195c019f06630067c194c019f01c30067c06fc019f05bb0067c1d84019f06870067c078c019f01270067c19ac019f00cf0072c1d4401cb06ef0072c1a5401cb082b0072c0a1c01cb042b0072c0f9c01cb01010072c031c01cb082f0072c191c013100cf84108033e074200cf81cf8033e057a00cf84328033e115e00cf83308033e0ca600cf83288033e0cce00cf81708033e042a00cf81388033e04da00cf81308033e060a00cf81c580c22008b00150022c221c008b00370022c0d5c008b08210022c0e84008b039f0022c207c008b02bf0022c14dc008b06b70022c14cc008b02bd0022c2194008b06670022c0064008b05b30022c22bc008b06650022c1f8c008b059b0022c1984008b06590022c195c008b06630022c194c008b06510022c0df4008b01470022c0534008b088d0022c0524008b01310022c052c008b012f0022c04ac008b012d0022c164c008b05990022c163c008b05010022c1f0c008b059d0022c1644008b05a30022c1ea4008b07ab0022c1f04008b06ab0022c16a4008b06b90022c162c008b05b10022c1f24008b05d10022c1614008b05b90022c16b4008b05cb0022c15f4008b05bf0022c1b9c008b05c30022c15d4008b05c70022c1734008b056d0022c173c008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a90067c16c4019f05b90067c16fc019f05c70067c173c019f05d70067c1aec019f05d90067c1f1c019f05a70067c1ae4019f05d10067c172c019f05c30067c00dc019f) (ReplayFast.packedGroup 0 0x67c1eac019f06670067c0064019f05b30067c168c019f))))
def a8 : List (Nat × Nat) := [(4,0xaa811002800c005a02000c804401c004), (27,0x58825810a07e), (34,0x16209e04b02140a204f), (68,0x26612b03c81e20e106b034016209804281fc0ee070), (84,0x26a13304441e00ae04001c40dc05001f00c005e00e), (87,0xba04f021407e02f), (103,0x36383e01ec0da068031816209e04b02140ee04f), (112,0xba057027810a03f), (119,0x2e00fc07802e815c09c04281c40dc05001800b402200e), (120,0x23c0ba054027813808502f00a004000e), (141,0x11e04f017807c03b010007c03a00e), (161,0x3c015c09e04281bc09e01e), (162,0x3c015c09c04281bc09e01c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d81c780c42006304970018c123c0063065d0018c1964006304830018c121c0063048b0018c1244006304790018c1264006304890018c11d4006304930018c00c408e500cd8332803360caa00cd8339803360cfe00cd817b80336104200cd81d080336073e00cd815e8033610ca00cd815f80336115e00cd8330803360cae00cd8329803360ca200cd833380336072600cd83a88033604e200cd817180336042a00cd83738033605c200cd81c08033605e200cd8091803360ffa06688044c1f040113059f0044c1ea4011306650044c1954011306730044c0d6c011303870044c1eac011306670044c0064011305b30044c168c011305a90044c16c4011305b90044c16fc011305c70044c173c011305d70044c176c011306bd0044c1ae4011305d10044c172c011305c30044c0114011300370044c0054011308210044c0e7c011303a10044c0afc011302bd0044c0dbc011308af0044c184c011306150044c071c011304930044c1d84011300cd0044c0c04011303850044c0bdc011302f90044c1774011300eb0044c0e4c011100eb80ef803ae0cce00eb800c803ae0b6600eb82d1803ae0b5200eb82d8803ae0b7200eb83d5803ae0d7200eb82e8803ae0b9600eb82e1803ae0b7e00eb82e6803ae0e2200eb82e3803ae0f8e00eb83e0803ae0d8200eb83d4803ae073a00eb8410803ae074200eb81cf803ae103e00eb8415803ae0e6600eb80c8803ae079600eb8082820ba019b08210066c0e84019b039f0066c0af4019b00150066c018c019b049f0066c199c019b00190066c16cc019b05a30066c16a4019b05b10066c16e4019b07ab0066c1ae4019b05d10066c172c019b05c30066c00dc019b05bf0066c1734019b07110066c171c019b07c70066c1f04019b06c10066c1ea4019b00450066c221c019b039d0066c207c019b02bf0066c14dc019b06b70066c14cc019b052d0066c149c019b08650066c0dbc019b02e30066c02dc019b082b0066c11fc019b04830066c122c019b04990066c1274019b04a30066c12ac019b04b30066c12e4019b04bf0066c130c019b06f30066c1334019b06ed0066c1924019b06450066c06a4019b082f0066c06b4019b01030066c0414019b08ab0066c0f8c019b026d01ef4028e104200a381cf8028e002a00a380318028e0f5600a383338028e003200a382d98028e0b4600a382d48028e0b6200a382dc8028e0b7e00a382e38028e0b9e00a382eb8028e0bb600a382ef8028e0d7e00a3835d8028e0d7200a382e88028e0b9600a382e18028e006e00a382e68028e0e2200a383e38028e0f8200a383d48028e008a00a384438028e074200a3815e8028e10ca00a3815f8028e056e00a384578028e10a200a383368028e06fe00a382d38028e021a00a381718028e059e00a381758028e070200a3817e8028e05da00a382ec8028e019a00a380e18028e037e00a382dd8028e0ec200a380758028e035e00a380d68028e041600a384558028e0146012584378049600820125812380496048a04008075c1ea401d706670075c006401d705b30075c168c01d705a90075c16c401d705b90075c16fc01d705c70075c20ac01d700370075c005401d708210075c0e8401d7039f0075c207c01d707710075c0e3c01d700370075c168c01d707c70075c169c01d706670075c006401d705b30075c16a401d705b10075c16e401d707ab0075c1ae401d705d10075c16fc01d705c70075c173c01d705d70075c1aec01d705d90075c06fc01d707610075c078c01d705cb0075c170c01d705bb0075c1a1c01d701c30075c1ea401d7082b0075c176c01d706bd0075c173401d707110075c174c01d7039d0075c005401d708210075c0e7c01d703a10075c0afc01d702b10075c0dbc01d7081f0075c199401d707d70075c1dc401d708770075c063401d701c90075c065401d705dd0075c0d0401d7033f0075c0cec01d7031d0075c0a0401d704190075c09cc080900cd841080336073e00cd83d5803360cce00cd800c803360b6600cd82d1803360b5200cd82d8803360b7200cd82df803360b8e00cd82e7803360bae00cd835d803360bb200cd8066803ae0f5200eb8415803ae0f8e00eb8336803ae0b4e00eb82ed803ae0d7a00eb835c803ae0ba200eb82e5803ae0b8600eb801b803ae0b9a00eb8388803ae0f8200eb8360803ae073a00eb800a803ae074200eb815f803ae056200eb81b7803ae103e00eb8075804960c2e0125830c8049603ee0125810180496041601258106804960ee20125838b80496039e012581c7804960bba012581cb80cfa021b066d0086c0e1c021b07a90086c0114021b00150086c221c021b00370086c0d5c021b08210086c0e84021b039f0086c0af4021b08650086c0afc021b036f0086c22bc021b06610086c195c021b06630086c194c021b06510086c199c021b06e70086c0c04021b03810086c19d4021b02ed0086c0e14021b00cf0086c03ac021b03930086c1d44021b027b0086c09c4021b02150086c0b84021b01290086c19ac021b06870086c1a74021b031b0086c0e2c061500eb8410803ae073e00eb83d5803ae0cce00eb800c803ae0b6600eb82d1803ae0b5200eb82d8803ae0b7200eb82df803ae0b8e00eb82e7803ae0bae00eb835d803ae0bb200eb8066803ae0d7200eb82e8803ae0b9600eb82e1803ae0b9a00eb8388803ae0ba600eb83d4803ae074200eb840f803ae105600eb839f803ae01ca00eb80c4803ae0fae00eb80ee8073201cb05a30072c1f1c01cb066d0072c169c01cb037f0072c208401cb039f0072c018c01cb06670072c006401cb05b30072c16a401cb05b10072c16e401cb07ab0072c1ae401cb05d10072c172c01cb05c30072c16fc01cb05cd0072c1c4401cb07c10072c1b2401cb06c10072c0e7401cb03570072c0e8401cb081f0072c0d4c01cb07610072c18ac01cb01e30072c049c01cb01f70072c07e401cb02070072c080c01cb001f0072c008401cb015d0072c04fc01cb00010072c179c01cb06030072c04940d69) (ReplayFast.packedGroup 4 0x8af0044c1f1c011307c10044c1b04011305010044c1ea4011300450044c0054011308870044c0d5c011308210044c0e840113039f0044c207c011302bf0044c14dc011306b70044c14cc011302bd0044c21940113036f0044c1984011306550044c1994011306510044c0d6c011300630044c127c011300a30044c19cc0113059f0044c0224019b05290066c14bc019b05250066c048c019b04d90066c0494019b03010066c0e14019b06810066c0bdc019b02f90066c19fc019b00cd0075c177401d700eb0086c1714021b07610086c1a1c021b010d0093c1b5c024f06690093c11fc024f04cf0093c00c4024f04d30093c1274024f04cd0093c128c024f06f30093c12ac024f04c30093c12cc024f04bf025c4049609b201258410804960742012581cf80496057a0125800a8049600c60125824f8049610ca0125805b80496059e012581648049608fe0125801880496093a01258251804960956012582598049609720125825f8049609860125837980496099a012582688049609a60125826d80496099e0125809a813520247051f0091c1464024705110091c142c024705070091c13ec024704f30091c13b4024704e10091c139c024704eb0091c137c024704f10091c0b44024704f90091c1474024705030091c1484024705090091c145c0a1d010d8410804360742010d81cf80436057a010d8432804360cc6010d8329804360ca2010d83338043605ba010d810a8043604d6010d812f80436061e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a90044c16c4011305b90044c16fc011305c70044c173c011305d70044c176c011306bd0044c1ae4011305d10044c172c011305c30044c00dc011305cd0044c1c440113) (ReplayFast.packedGroup 0 0x11303870044c1eac011306670044c0064011305b30044c168c0113))))
def a9 : List (Nat × Nat) := [(24,0x2fc107825810a019), (68,0x6c707b038416209e04b021409e019), (114,0x1b1c1ae0c604281fc0ec06602e014009e048018006402200e), (145,0x130081225f06781b80a004f), (146,0x2040344162096042813c03200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa381de8028e077e00a380828028e018e00a384548028e0e1600a380e381d82011308210044c0e840113039f0044c207c011302bf0044c14dc011306b70044c14cc0113052f0044c14a40113052b0044c14d4011302bd0044c127c011308650044c02dc0113047f0044c120c0113048b0044c12540113049b0044c1284011304a90044c12c4011308af0044c168c011307c70044c00dc011307c10044c1b04011305010044c14b4011305270044c199c011300190044c16cc011305a90044c16c4011305b90044c1eac011306b90044c1744011305cb0044c170c011305bf0044c1734011307110044c0b440113051d0044c148c011305190044c14440113050b0044c141c011306630044c1984011300150044c0d5c011302e90044c09c4011302770044c09ec011303170044c0b3c011303150044c1f24011305ad0044c0e74011302b70044c0ac40113036f0044c2144011306570044c1994011306530044c1944011304f90044c13f4011305030044c14240113050f0044c144c0113051b0044c1434011305150044c18dc011305bb0044c1d84011303050044c1a1c011306450044c191c011306430044c0d94011302570044c14c4011302490044c12d4011306f90044c12ec011304bf0044c130c011306f30044c1334011306ed0044c220c011306130044c163c011307d30044c167c0113089b0044c0e0c011307030044c13dc011302fb0044c0a6c0fd100298333800a60032002982d9800a60b46002982d4800a60b62002982dc800a60f560029835c800a60ba2002982e5800a60b860029801b800a60b7e002982e6800a60e2200298457800a60f8e002983e0800a60d8200298280800a60d92002983d3800a6008a0029800a800a6110e002981ce800a61042002981d0800a6073e0029840f800a6057e0029829b800a60d6e00298299800a6057a00298432800a6056e00298158800a606de002983b1800a60d5a002982c6800a60b0e002982bf800a60aee002982b7800a60ace002982af800a606a60029832e800a60cb20029832b800a6011200298113800a60a7e002981dc800a6076e002983df800a60aaa0029802c800a6020a002982ac800a6093e002982a8800a60a92002982a5800a60a860029829e800a60a7200298448800a6019a0029823f800a6005200a382598028e097200a3825f8028e098600a383798028e099a00a38051803ae059e00eb8164803ae019e00eb8091803ae0a4a00eb8297803ae0a5200eb83ab803ae03e600eb80fd803ae0eee00eb8427803ae06ba00eb83f481512019f04d10067c1364019f04db0067c134c019f04d50067c04d4099d00a384108028e002a00a384438028e008a00a382d18028e0f8e00a3801b8028e0f8200a383608028e0d9200a383338028e003200a382d98028e0b5200a382d88028e0b7200a383d58028e0d7200a382e88028e0b9600a382e18028e0b7e00a382e68028e0e2200a380448028e074200a381cf8028e057a00a3832c8028e0cba00a3815b8028e044e00a381db8028e00b200a3824f8028e0f4e00a3829f8028e0ec600a383568028e0b1a00a382c38028e0afe00a382bb8028e0ade00a382b38028e0abe00a3832b8028e077200a382aa8028e0ab200a382a88028e0a9200a382a18028e0a7a00a3829c8028e06de00a384488028e019a00a3823f8028e005200a382598028e097200a3825f8028e098600a383798028e099a00a384578028e0a0200a384328028e09be00a380678028e0a4a00a380918028a019f08af0067c2084019f039f0067c0e84019f02bf0067c0e1c019f02bd0067c0c04019f06e70067c0224019f06590067c1974019f02b70067c089c019f03b70067c168c019f07c70067c00dc019f07c10067c1b04019f00450067c0054019f08870067c0dbc019f07a70067c14fc019f07630067c1ab4019f058d0067c161c019f057f0067c15dc019f056f0067c159c019f055f0067c195c019f03b90067c1554019f05590067c1544019f05490067c150c019f053d0067c14e4019f08910067c1eac019f06b90067c1744019f06670067c0064019f05b30067c16a4019f05b10067c16e4019f05bf0067c1734019f05cb0067c170c019f07a90067c207c019f05370067c1adc019f05330067c1954019f06650067c14ac019f052f0067c14d4019f05290067c1d5c019f05310067c1a04019f06730067c19d4019f02ed0067403360f4e00cd832c803360cba00cd841080336074200cd81cf80336057a00cd815b80336044e00cd829f803360ec600cd8356803360b1a00cd82c3803360afe00cd82bb803360ade00cd82b3803360abe00cd832b80336077200cd82aa803360ab200cd82a8803360a9200cd82a1803360a7a00cd829c80336006e00cd81db80336020a00cd800a8033600b200cd83d5803360d7200cd82e8803360cce00cd800c803360b6600cd82d1803360b5200cd82d8803360b7200cd82df803360b9a00cd82e5803360b8600cd83e3803360f8200cd802280336110e00cd81ce8033606ae00cd81b780336103e00cd84288033606a600cd8329803360ca200cd810a8033604da00cd81358033604c200cd81dd80336077a00cd802080336102e00cd81e08033603f207528051c1344014700a30066c135c019b02d50066c138c019b051d0066c13ac019b05210066c13c4019b05170066c13e4019b050f0066c14240a0500298241800a609160029824a800a6093600298250800a60fc6002981a9800a60cbe0029832e800a60cb60029832c800a6095600298256800a6094600298252800a6093a0029824b800a6093200298247800a6092200298249800a6090e00298244800a608f20029823d800a608ea0029823b800a608e6002982f1800a60db2002982f5800a6000e0029809f800a6005200cd830382212014704d90051c1344014704d30051c135c014704db0051c138c014704d50051c13ac014701350051c13c4014704cf0051c13e4014702d90051c140c0147051d0051c1424014705210051c145c0a1d) (ReplayFast.packedGroup 3 0x2270051c0edc014703bb0051c0ef4014703bf0051c0414014700c70051c1c2c014700970051c01cc0ec1008984108022607420089833180226008a008983308022600520089800a8022606ae008981748022604e20089813b802260b46008982d4802260f92008982d68022610f600898333802260032008982d9802260b62008982dc802260f560089835c802260ba2008982e5802260b860089801b802260b7e008982e6802260e22008983e3802260f8200898360802260f520089844380226073e0089840f80226057e0089829b802260d6e0089829980226056e0089815e802260cba0089832c802260a5e0089829480226011200a382788028e09d600a382708028e024a00a381138028e076e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5bf0044c1734011307110044c22bc011307c70044c1f04011306c10044c1404011300450044c0054011308870044c0d5c011308210044c0e840113039f0044c0af4011308650044c0adc0113036f0044c207c011306610044c1974011306590044c198c011302e90044c09ec011302770044c09c4011300890051c1494014701230051c04940147) (ReplayFast.packedGroup 1 0x11300290044c199c011300190044c16cc011305a30044c16a4011305b10044c16e4011307ab0044c1ae4011305d10044c172c011305c30044c00dc0113))))
def a10 : List (Nat × Nat) := [(20,0x36383d81c20b104f025810a04f), (68,0x36383d81a20b104f025810a04f), (102,0x6c707b02c413c096047821409e018), (103,0x8103df067832818c04f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3382aa800ce00b200338082800ce116a003382ac800ce03f6003380fc800ce0aa200338025800ce0eee0033800f800ce0042003382a4800ce0bce003382f1800ce0a860033836c800ce0a7a05388002c00b4000b07ab0002c1ae4000b06670002c0064000b05b30002c168c000b05a90002c16c4000b05b90002c16fc000b05c70002c174c000b05d10002c1734000b00370002c172c000b05c30002c1c44000b00290002c0e64000b07c70002c1f04000b06c10002c1e9c000b00450002c0054000b08870002c0e74000b036f0002c1d8c000b06ad0002c1634000b05870002c15fc000b05770002c15bc000b05670002c157c000b08210002c0e84000b039f0002c207c000b06570002c00140067054d0019c0f74006705550019c1564006705530019c151c006705410019c14f4006705390019c00cc014701ad0051c07e4014701f10051c040c014703e30051c09c40147026d0051c09ac014703eb0051c1f5c014703df0051c0f84014707710051c062c0147019503b0400ce1042003381cf800ce00c6003381b7800ce0742003381a9800ce115600338004800ce07be0033813980f82000b08210002c0e7c000b00150002c018c000b002d0002c1eac000b06b90002c199c000b00190002c16cc000b05a30002c16a4000b05b10002c16e4000b05bf0002c171c000b05d30002c1744000b05cd0002c00dc000b05cb0002c170c000b07110002c1f24000b00290002c0e64000b07c70002c1f04000b06c10002c0114000b08870002c0e74000b03570002c0e84000b02bd0002c2194000b02bf0002c0dbc000b081f0002c0414000b08b50002c07ec000b01f90002c080c000b02090002c082c000b004b0002c1ddc000b001f0002c00bc000b00050019c00cc014707d30051c167c014700b50051c229c0147061b0051c19dc0147067b0051c03940147013f0051c20440147063903eb400b6008a002d800a800b6110e002d801b800b61042002d81d0800b6073e002d8158800b6057a002d81b7800b6103e002d8332800b60fc6002d82cd800b60f32002d82ce800b60d56002d82cc800b60b16002d82c2800b60f76002d82be800b60f6e002d82ba800b60f66002d82b6800b60aca002d83d7800b60aba002d83dc800b6015a002d83cb800b600c6002d8082800b602ee002d8007800b600a2002d8088800b60096002d83bb800b6005a00a381ae8028e0af600a383f48028e0f9e00a3808d8028e0b0600a381408028e0ae600a380748028e018a010e8044c199c011300190044c16cc011307e30044c1e74011303530044c167c0113066f0044c1754011306b90044c17440113060f0044c1e14011301530044c16c4011306b50044c16e4011306290044c18ac0ec1000f84108003e073e000f80318003e06ae000f81b78003e0742000f83308003e0cc6000f84558003e003e000f80108003e0ab6000f80028003e04e6000f82c78003e0ac6000f83d88003e001e008982ca8164a006301590018c00bc006306dd0018c0604009500298022800a6002a00298443800a6006e002981ce800a61042002981cf800a607420029815b800a6057a00298333800a60032002982d9800a6103e0029832e800a60cb2002982d1800a60f52002983d5800a60f82002982d4800a60f8e0029835c800a60d82002982d8800a60f92002982e8800a60b72002982e5800a60b7e002982e1800a60b9a00298388800a600520031843d800c60b5a0031801880226044e008981db80226020a00898454802260dc600898025802260302008980fd80226016a00898308807c2006308af0018c168c006307c70018c00dc006307c10018c1b04006305010018c0114006300890018c137c006308210018c0e840063039f0018c0af4006300150018c00a40063087b0018c127c006307a90018c199c006300190018c16cc006305a90018c16c4006305b90018c1eac006306b90018c1744006305cb0018c170c006305bf0018c1734006307110018c1f24006305ad0018c221c006300cd0018c11fc006300310051c1274014704a30051c12ac014704b30051c12e4014704bf0051c130c014706f30051c1334014704d10051c135c014704e30051c13ac014704f10051c13e4014705030051c14240147050f0051c145c0147081f0051c0afc014705370051c1adc014705330051c14b4014705270051c2194014702b10051c0dbc014706610051c0d6c014700eb0051c0414014700a30086c0b54021b01290086c1474021b06f50086c1484021b08830086c1494021b058f0086c14bc021b05290086c184c021b089f0086c226c02f500eb81ad803ae0b5a00eb800a803ae10f600eb8022803ae006e00eb8410803ae074200eb81cf803ae103e00eb844b803ae113200eb805a803ae02b2059e8066c168c019b05a90066c1f24019b00290066c16b4019b00150066c21ec019b06670066c0064019b05b30066c16c4019b05b90066c1eac019b06b90066c1744019b05cb0066c170c019b00370066c16fc019b05cd0066c1c44019b07c70066c1f04019b06c10066c1ea4019b08870066c0d5c019b08210066c0e84019b039f0066c0af4019b08650066c0adc019b08510066c194c019b06510066c0b5c019b02150066c033401d7026d0075c098401d700410075c03ac021b00ff0086c041407cd00eb8022803ae002a00eb8443803ae006e00eb81ce803ae104200eb81cf803ae014600eb8444803ae07be00eb80fc822aa0147035b0051c0114014700150051c221c014700370051c0e74014708210051c0e840147039f0051c207c014700a30075c1b8c01d701590075c012c01d70181036e4028e008a00a3801b8028e002a00a384108028e074200a381cf8028e056200a3815e8028e06de00a382cf8028e113e089c8018c0114006300370018c0e74006300150018c20840063039f0018c0e84006302b70018c0af40063081f0018c1974006306590018c120c006300310051c122c014702270051c1264014703b70051c124c014701050051c1b8c1151) (ReplayFast.packedGroup 3 0x2b0014c00bc0053003d0014c17540053060f0014c1e14005306b90014c054c005305b10014c1744005306b50014c16e40053062903b040016006e000581ce80016002a000581ab800161042000581cf8001607420005815b80016057a000581b7800160cce0005800c800160b66000583b1800160d5a000582c6800160b0e000582bf800160aee000582b7800160ace000582af8001606a60005832e800160cb20005832b80016110e0005802280016005a000582d1800160f4e000583d5800160f8200058014800160b52000583e3800160d7200058360800160732000582d8800160ba2000582dc800160b96000582df800160b86000582e680016000a00338113800ce0a7e003381dc800ce076e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b81cf800ae103e002b8313800ae0e62002b831c800ae0c82002b82ea800ae0d72002b82eb800ae0ba6002b82ed800ae0fae002b82ef800ae04e2002b835f800ae116e056a8014c20840053039f0014c0414005306670014c0064005305b30014c0e840053081f0014c1f8c0053079d0014c0d4c0053004b0014c0134005308b10014c17c40053) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b841e800ae0d56002b82c5800ae0b0a002b82be800ae0aea002b83da800ae0f76002b81d3800ae0d5e002b8422800ae1062002b81d1800ae06de002b8410800ae0742) (ReplayFast.packedGroup 0 0xae0b9e))))))
def a11 : List (Nat × Nat) := [(2,0xb104f025810a04f), (7,0xd3822c1140440162085028006402200e), (20,0x2fc11e079027810a07f03501780b402000f807403200e), (21,0xe8217009702c410a07f033814009c00e), (24,0x27810006102f015c0a003e010007c03200e), (68,0x12b02140e405a02b0048014006)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33809b800ce099e0033826a800ce09ba04d28017c0e74005f064f0017c19340d95002b8013800ae10a2002b8410800ae0742002b81cf800ae057a002b8457800ae000a002b842f800ae06aa002b8041800ae006e002b800a800ae056e002b8158800ae06de002b8333800ae0032002b82d9800ae0cca002b83f1800ae0b36002b83ce800ae06a6002b8353800ae0d12002b8345800ae0d52002b81ca800ae0f52002b81d9800ae07f6002b840e800ae1062002b8386800ae086e002b83cc800ae0b3a002b82d8800ae0d5e002b8223800ae0206002b8355800ae0b32002b82dc800ae074e002b82c5800ae111e002b82c2800ae0afa002b82ba800ae0ada002b82b2800ae0f5e002b82ae800ae0f72002b8056800ae001e002b804f800ae0132002b8366800ae06d2002b814f8113a004f00150013c1994004f07e30013c166c004f00270015c1ea4005708310015c1674005706af0015c16640057088d01d34009e10a2002784108009e0742002781cf8009e057a002784578009e000a0027842f8009e002a0027840f8009e057e0027829b8009e0d6e002782998009e0a5a002782938009e10ca002783338009e0032002782d98009e0cca002783f18009e0b36002781a98009e0cc20027832f8009e0cba0027832d8009e0cb2002783318009e00560027816e8009e05b60027816b8009e028e002780a68009e111a002780a48009e0262002780978009e0256002780968009e0b26002783008009e0b32002782c78009e0a3a002782808009e09aa002782678009e0f860027808f8009e0b3a002782918009e0b22002782d18009e0f820027828c8009e0d56002782d48009e0f8e002782888009e0b16002782d88009e0d92002782858009e0b0a002782dc8009e0a0e002782be8009e0b7e0027827d8009e0aea002782e38009e09e6002782b68009e1056002782768009e0aca002783d78009e04f60027813b8009e09ca002782ae8009e0f72002782ad8009e0ac60027826e8009e015a002780018009e09a6002780318009e08e6002782668009e093e0027823a8009e0de60027823c8009e0986002782408009e097e002782458009e09720027824a8009e09660027824d8009e0956002782508009e0946002782568009e093a002782528009e092e002780348009e091e002782488009e090a002782448009e08fa00278013800be001604768015c2084005703a10015c0e7c005702bd0015c2194005708510015c22bc005700050015c217c005700b70015c2184005700150015c0afc005706670015c0064005705b30015c1994005707e30015c166c005706550015c0e9c005706af0015c0e8c0057070f0015c1f2c005706730015c1674005706830015c16640057087f0015c0c0410310005800a8001606ae00058410800160742000581cf80016057a0005843280016057e000583c1800160b2e000583d6800160b5e00058333800160032000582d9800160b6e00058457800160cca000583f1800160b36000583ce800160cc20005832b800160caa00058331800160ca60005832880016000a002b81d3800ae107a002b8357800ae0d56002b81d1800ae1062002b841a800ae108a002b8387800ae0f96002b82c5800ae0ce6002b82ce800ae0b0a002b81c1800ae058e002b82cc800ae0afa002b82ba800ae0ada002b82b2800ae0aba002b83cb800ae0056002f81be800be0c0a002f843f800be0b1e002f840c800be0f62002f8180800be0b2a002f8340800be05ee002f82c9800be029e002f8305800be005a002f8017800ce042a0033816f800ce0ea200338415800ce0b8e003382df800ce0b82003382dc800ce0b76003382d8800ce0dae07848017c0e9c005f06af0017c2114005f08210017c0e84005f039f0017c0af4005f08650017c20c4005f06650017c1954005f070f0017c19cc005f02c70017c0e34005f08af0017c195c005f06630017c199c005f06ef0017c09c4005f026b0017c0b7c005f03110017c097c061d002d841e800b60d56002d82c5800b60b0a002d82be800b60aea002d83da800b6074e002d8357800b6108a002d8418800b60cca002d832a800b60e1e002d8339800b6058e002d8457800b60cae002d8333800b606aa002d8009800b605be002d8377815aa005700370015c20840057039f0015c00140057083d0015c1aac0057058b0015c16140057057d0015c15d40057056d0015c15940057055d0015c1e5c005701050015c0054005700ad0015c018c005703a70015c1abc005708310015c1994005706550015c0e84005702bd0015c21940057070f0015c19cc005700bf0015c1ee4005707af0015c1ed4005703570015c0dbc0057081f0015c00ac005b00130016c15ac005b026d0016c09ac005b055b0016c158c005b00030016c0324005b00ed0016c002c005b010f0016c04440039002b801b800ae1042002b81cf800ae000a002b841e800ae0d56002b82c5800ae0b0a002b82be800ae0aea002b82b6800ae0aca002b82ae800ae0f2e002b8082800ae002a002b8056800ae00c6002b81d3800ae0d5e002b8418800ae0cca002b832a800ae0742002b815e800ae10ca002b8387800ae0ce6002b805f800ae0f72002b83d7800ae0fc6002b82cd800ae0cce002b800c800ae0b66002b83e5800ae0b3a002b82cc800ae0706002b8422800ae071a002b81ce800ae06ae002b840f800ae0f3a002b8007800ae00a2002b8088800ae013e002b80d6800ae03f2002b8014800ae02da002b80ba800ae1032002b83c2800ae0b62002b82dc800ae0b7e002b82e3800ae0056002d83b0800b60ba2002d835c800b60baa002d8327800b60c9a002d80fa800b60722002d8016800be08c6002f80cf800be086a002f8136800be04d6002f8207800be0ac6002f806481f72005b03a70016c1abc005b08450016c2084005b03a10016c0e7c005b02bd0016c2194005b08310016c1994005b06550016c1c3c005b06730016c0b1c005b08af0016c194c005b06510016c09c4005b02e30016c085405bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x55d001ec02b4007b07af001ec009c007b07b9001ec003c007b01f9001ec00bc007b05d5001ec1ae4007b05d1001ec172c007b036f001ec068c007b009f001ec025c007b0365001ec0144007b07b7001ec2184007b035d001ec2194007b00b7001ec0e74007b02bf001ec199c007b0019001ec16cc007b079d001ec1954007b0665001ec05a4007b016f001ec05cc007b079b001ec1e14007b06e7001ec0c04007b05b1001ec1a0c007b05b9001ec19cc007b05bf001ec170c007b0677001ec219c007b05c7001ec1734007b055b001ec09ec007b00a90415400ce0a0a0033827f800ce09ea00338277800ce09d200338067800ce09ce00338276800ce09e60033827d800ce0a0e00338280800ce0276) (ReplayFast.packedGroup 2 0x1ec00ac007b0821001ec0e84007b039f001ec207c007b0037001ec0af4007b0005001ec020c007b0719001ec1aac007b058b001ec1614007b057d001ec15d4007b07b5001ec15ac007b0103001ec0054007b0851001ec22bc007b085f001ec0d54007b056d001ec1594007b))))
def a12 : List (Nat × Nat) := [(2,0x58827812c085), (19,0x58825810a051), (21,0x7982c412c085), (22,0x34019e085027007c02200f), (23,0x2fc08003f81cc09e03e), (25,0x2380f7c4a20de067832818c04f), (30,0xd380b104b02140be04f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5841e800160d56000582c5800160f760005832880016000200058410800160742000581cf80016057a0005843280016074e00058357800160e1e000581ac800160caa000581ad80016044600058418800160cca0005833980016045a000582c180016010a000581ae800160b0a000582be800160aea000582b6800160aca000582ae80016017e000580058001600be000581ab8001601da000581b58001606be000583d98001607460005815b800160562000581b78001600320005840f8001606a60005832f800160ae6000583f68001606e20005806a80016023a0005806b8001601b20005806e80016021e0005841180016008e00058049800160192000582f780016006a000582fb8001600d6000580118001600da0005800881ad2000308210000c0e840003039f0000c0af4000308650000c0adc000302b10000c0dbc000306670000c0064000305b30000c22bc0003081f0000c1994000307e30000c166c000308510000c1954000300150000c00dc000300050000c217c000308610000c020c000303550000c0d74000300270000c00ac000300010003c0e9c000f083d0003c1abc000f06ab0003c1c3c000f07cb0003c162c000f06730003c1674000f05850003c1eec000f022d0003c08ac000f05990003c15f4000f05830003c15d4000f07b30003c03e4000f056d0003c1ed4000f05650003c1ebc000f056b0003c1574000f07b90003c02b4000f07cf0003c003c000f00630003c038c000f01110003c035c000f010f0003c0324000f00c50003c156c000f05730003c09cc000f07ed0003c158c000f03710003c021401a900018410800060742000181cf80006057a000184328000610a20001845780006000a0001842f80006016e000180138000609be000180418000610c20001801b80006002a0001840f80006057e0001829b800060d6e00018299800060a5a0001829380006056200018333800060032000182d9800060ec600018356800060b1a000182c3800060afe000182bb800060cca000183f1800060b360001832f800060cba0001832d800060cb20001816e8000605b60001816b80006007a000182cc800060b3a000182d1800060f56000183e0800060b52000183e3800060d72000182d8800060d92000182e8800060b72000182e5800060b7e000182e1800060b9a00018388800060a3a00018291800060a3200018288800060a160001801980006099a000183798000609860001825f80006097200018259800060956000180008001e0216000780818001e01f20007807f8001e093e000782b58001e07ee000782168001e0856000782518001e0ae2000781148001e05020007824e8001e0aca000781e88001e08520007824b8001e0aba000780568001e004a000782448001e091a000782488001e092a000782408001e09360007823c8001e08f6000782508001e08ea0007823b8001e095a000782398001e0016000780068001e000e0021840381292000306650000c1f8c0003059b0000c00f4000305990000c1674000307ab0000c1ae4000305d10000c199c000300190000c16cc000305a30000c16a4000305b10000c16e4000305bf0000c1734000305cb0000c170c000307c70000c1f04000307a70000c009c000308510000c2084000303a10000c0e7c000302bd0000c22bc000300050000c217c000303550000c020c000300370000c00540003036f0000c1d8c000306ad0000c1634000305870000c15fc000305770000c207c000303530000c195c000300450000c00040043056b0010c0fdc004305710010c1554004305650010c1ebc0043055d0010c02b4004305570010c018c0043054f0010c22ac004305470010c1004004305410010c09cc0043053d0010c158c004305390004400061042000181d080006073e0001840f80006006e0001842880006057a0001845780006000a0001842f8000606aa00018013800060cca000183f1800060b360001801e800060b32000182ce800060f82000182d1800060f8e000183d5800060d72000182e8800060b9600018333800060032000182d9800060b52000182d8800060b72000182e1800060b7e000182e680006008a00018360800060e2200018063800060b8e000183d3800060056000180418000606de000183b1800060d5a000182c6800060b0e000182bf800060aee000182b7800060ace0001832b800060e960001804b800060132000182aa80006009a00018105800060002002182ae800860ac2002182b2800860ad2002182b6800860aea0021800f800860afa0021813d8008604ee002182c2800860ab6002182b1800860b160021807381aaa003f0821000fc0e84003f039f000fc207c003f0759041540006004e00018428800061042000181d080006073e0001815e80006115e000180028000610be000181aa80006002a000181ab8000606de000181a980006015a000182ab8000600c6000182a78000600420001800f800060a8e000182f4800060002005982a0801660db20059829e814e2009b039d0026c07cc009b075500f8401160e220045836080116073a004580a08011603f2004580f9801160eae01f0801ec00ac007b0027001ec2144007b0821001ec0e84007b039f001ec0af4007b08af001ec0014007b085f001ec0d54007b0083001ec00dc007b039d001ec0054007b02b7001ec0dbc007b0667001ec0064007b05b3001ec207c007b079d001ec0d4c007b0719001ec1aac007b058b001ec1614007b057d001ec1edc007b0575001ec15b4007b07b5001ec1594007b07af001ec15ac007b055d001ec1ee4007b0103001ec068c007b00ad001ec003c007b009f001ec07e4007b074b001ec025c007b0099001ec0d94007b002f001ec1754007b06b9001ec1744007b003d0022c07cc008b01f10022c192c008b03990022c18fc008b062d0022c0104008b07610022c0614008b057b0022c16e4008b073b0022c01bc008b00750022c16c4008b07850022c156c008b060d0022c09cc008b06b50022c021c0ac5) (ReplayFast.packedGroup 3 0x782b68001e0aca000782ae8001e017e0007802f8001e01da000783f18001e0b36000783338001e0032000782d98001e0f96000782ce8001e0b32000781d18001e057e000781b78001e115e0007840f8001e018a000780128001e021e000780888001e0226000784458001e0fb60007843f8001e070a0007818082062000b03a70002c1abc000b08310002c1994000b06550002c2084000b03a10002c0e7c000b02bd0002c2194000b070f0002c19cc000b083d0002c1aac000b058b0002c1614000b057d0002c15d4000b056d0002c1594000b055d0002c02fc000b000b0002c017c000b00ed0002c0d7c000b036f0002c207c000b035d0002c0014000f00c50003c0094000f010f0003c044c008d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1170006c0464001b08230006c222c001b07470006c008c001b008f0006c1d14001b074b0006c0274001b060b0006c1804001b00030006c048400ed000784108001e073e000781d38001e0d5e000784188001e0cca0007832a8001e07420007815e8001e10ca000783878001e0ce60007841e8001e0d56000782c58001e0b0a000782be8001e0aea) (ReplayFast.packedGroup 1 0x1b000b0006c2084001b039f0006c017c001b03570006c03b4001b036b0006c0db4001b00190006c1f8c001b03530006c0444001b))))
def a13 : List (Nat × Nat) := [(0,0x2c412c085), (2,0xb104d821409c03e01780b4032011), (3,0x1a00b1042813807c035016806402200e), (6,0x2820a6042811c07c03601800bc05a02a00e806402200e), (15,0x3a089a84cc17007903c010a06e02800c0056027), (34,0x9a84cc25a12b044410007f028013c07c00e), (38,0x13509982fc12e04001fc0dc05e01f00c005e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1183c1800460b2e001183d6800460b5e00118333800460032001182d9800460b6e001183ce800460b7e001182e0800460b72001182dd800460b620011836b81e12000f083d0003c1aac000f058b0003c1614000f057d0003c15d4000f056d0003c1594000f07b90003c2084000f03a10003c0014000f07690003c09e4000f055b0003c0e9c000f06af0003c20c4000f06650003c1954000f039f0003c0af4000f08650003c1c3c000f06730003c1574000f00bf0003c03b4000f036b0003c0db4000f08450003c0b1c000f07bb0003c0e34000f03a50003c0004000f02b70003c0ac4000f036f0003c22bc000f081f0003c2144000f06570003c194c000f03610003c083c000f02330003c2254000f035d0003c08b4000f06850003c0b2c000f02e50003c160c000f08190003c0214000f00610003c0964000f030f0003c0e3c000f00070008c085c002308a10008c03240023010f0008c045c0023011d0008c0244002300d50008c20dc0023037103f64001e074e000783578001e1062000783328001e0caa000784108001e0742000781cf8001e057a000784328001e0e1e000783398001e107a000783558001e0b16000782c28001e0afa000782ba8001e0ada000782b28001e0aba0007805f8001e01da000781b58001e0f6e0007815b8001e0562000781b78001e103e000782bd8001e0fd60007805e8001e0fda000780878001e106e0007808b80242000b03a70002c1abc000b08310002c1994000b06550002c2084000b03a10002c0e7c000b02bd0002c2194000b070f0002c19cc000b083d0002c1aac000b058b0002c1614000b057d0002c15d4000b056d0002c1594000b055d0002c02fc000b00ed0002c0db4000b07b30002c1f8c000b059b0002c199c000b00190002c16cc000b07cb0002c1674000b05990002c20d4000b03a30002c0004000b02bf0002c0adc000b02b10002c0dbc000b08af0002c207c000b08510002c1984000b065d0002c1964000b06630002c0d5c000b005f0002c002c000b00050003c2284000f02250003c0044000f03610003c085c000f0007000ac043c002b0111000ac0054004302330010c0d54004300b70010c222c004307470010c21fc0043058f0010c2064004307b10010c0bbc004303010010c1654004303850010c0bdc004305930010c1ac40043076f0010c182c004307950010c21740ae500158410800560742001581cf80056103e001581d3800560d5e00158418800560cca0015832a80056057a00158432800560e1e0015833980056107a00158355800560b16001582c2800560afa001582ba800560ada001582b2800560aba0015805f8005600be001580768005606de001581b6800560cb20015832e80056000a0015815b800561142001581128005600020015800880056042e0015800380056021e0015808e80056022e00158089800560016001581b58005606be001583d9800560f76001581588005606ba0015811680056008e001582c1800560fd600158042800560fda001580498005601aa00158058815ca0023083d0008c1aac0023058b0008c16140023057d0008c15d40023056d0008c15940023055d0008c1e5c002300130008c20f4002306ab0008c162c002305850008c15f4002305750008c15b4002305650008c1574002307970008c0e9c002306af0008c20c4002306650008c1954002308210008c0e840023039f0008c0af4002308650008c1c3c002306730008c02fc0023000b0008c017c002300ed0008c0d7c002307e30008c166c002306670008c0064002305b30008c1f2c0023059d0008c1664002300b90008c0004002303590008c0afc0023036f0008c22bc0023000d0008c0e1c00230011000ac013c002b0051000ac014c002b088b000ac010c002b037d000ac0e140601001181b780046017200118332800460fc6001182cd800461042001181d080046073e0011815e8004610ca001181d3800460d5e00118418800460cce0011800c800460b66001183e5800460b3a001182cc800460caa00118387800460ce60011841e800460d56001182c5800460b0a001182be800460aea001182b6800460aca001182ae80046017e00118005800460f2e00118006800460ca6001183288004606da001181ab80046042a0011832c800460cba0011800280046056e0011845080046044a0011802f80046108a001181638004607060011815880046115e001184288004606ba0011801f8004610860011819c8004605ea0011814e8004605fa0011835080b7a001b08210006c0e7c001b005f0006c0e9c001b06af0006c20c4001b03a30006c2064001b087f0006c05b411010007841e8001e0d56000782c58001e0b0a000782be8001e0aea000782b68001e0aca000783dc8001e0f66000783db8001e074e000783578001e10620007841a8001e1042000781cf8001e07420007815b8001e0562000783308001e0cbe0007832c8001e0cce000783f38001e0af60007805e8001e0176000782ad8001e0ae60007813d8001e0496000783ca8001e07160007819580c32000b08210002c0e7c000b03a70002c1abc000b08310002c1994000b06550002c0e84000b02bd0002c2194000b070f0002c19cc000b083d0002c1aac000b058b0002c1614000b057d0002c15d4000b056d0002c1594000b055d0002c02fc000b005f0002c03b4000b07b90002c1ecc000b07bb0002c20d4000b03a30002c02e4000b00010002c0d64000b02bf0002c0adc000b02b10002c0dbc000b08af0002c207c000b08510002c1984000b065f0002c1964000b06510002c199c000b035b0002c088c000b02210002c0d84000b03750002c0014000f02330003c0d54000f00b70003c001c001b05730006c1e54001b07ed0006c0a04001b03970006c0dc4001b02850006c160c001b00850006c00340023010f0008c03240023055b0008c09ec0023024b0008c0e2c0023030d0008c0cac002308090008c1b9c0023076f0008c2064002301e10008c058c002300d30008c07ac0d89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6650002c1954000b08210002c0e84000b039f0002c0af4000b08650002c1c3c000b06730002c0e0c000b00110002c171c000b083d0002c1aac000b058b0002c1614000b057d0002c15d4000b056d0002c1594000b055d0002c02fc000b07b90002c1ecc000b07bb0002c02e4000b00010002c0d64000b02b70002c0ac4000b036f0002c207c000b06510002c03b4000b00050003c1da4000f027d0003c09e4000f055b0003c001c002b021f000ac1e5c002b0055000ac20ac002b019f000ac0304002b00c3000ac15cc002b07ed000ac0a04002b0371000ac160c002b003f000ac0214002b00d5000ac036c002b00df000ac06dc002b004f000ac026c002b0355000ac01e4002b0895000ac0df4034d) (ReplayFast.packedGroup 2 0x1e1042000781d08001e04ee000781b68001e073e000781588001e06de0007840f8001e0cbe0007832d8001e01420007808a8001e035e0007804b8001e0132000780878001e00f2000781b48001e0356000781c78096a000b036d0002c0e9c000b06af0002c0e8c000b08310002c20d4000b))))
def a14 : List (Nat × Nat) := [(2,0x16208502700f805e02d), (3,0x11f05882b410a07103700f807802f01600a404000e), (6,0x1a701c008503f813806001f00e804401c00c), (8,0x72c07302140b4047)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8650011c1c3c004706730011c02fc004707af0011c1ed4004700050011c15ac0047026b0011c158c004708c30011c002c0047005f0011c0d7c004708450011c0b1c004703830011c1eec004708af0011c044c004700230013c0954004f06a30013c160c004f02f50013c0e140e5d0023808b8008e02260023808a8008e00260023841e8008e0d56002382c58008e0b0a002382be8008e0aea002382b68008e0aca002382ae8008e000e002383cb8008e0ca20023832a8008e0002002381ac8008e1042002381d08008e073e0023815e8008e10ca002381d38008e0d5e002383878008e043e002384188008e0cca002383398008e017e002383d78008e0f6a002380028008e0ad6002381358008e0ac6002380768008e1186002380058008e00be002383dc8008e04da002382ad8008e07460023841a8008e0706002380088008e0b8e002381388008e10560023832b8008e0cce002383778008e06be002384228008e058e002383dd8008e056e002381588008e06de002384578008e10a2002380108008e0b060023801f8008e0e5e002380278008e070a002381aa8008e05ea002381328008e065e002381428008e0ede002383f68008e03320023841b80232004303790010c0ce405390013841e8004e0d56001382c58004e0b0a001382be8004e0aea001382b68004e0aca001382ae8004e000e001383cb8004e0ca20013832a8004e0002001381ac8004e1042001381d08004e073e0013815e8004e10ca001381d38004e0d5e001383878004e043e001384188004e0cca001383398004e017e001383d78004e0f6a001380028004e0ad6001381358004e0ac6001380768004e1186001380058004e0f72001381368004e0ab6001381d18004e106a001381c18004e0022001382e38004e04e2001384158004e0cae001383338004e0dde001381af8004e0f66001384228004e058e001381c68004e0172001381588004e06de001383ba8004e0d0a0013812a8004e0502001381878004e0ae60013841b8004e071e001380618004e011a0013808b81f72000f03a70003c1abc000f08310003c1994000f06550003c2084000f03a10003c0e7c000f02bd0003c2194000f070f0003c19cc000f083d0003c1aac000f058b0003c1614000f057d0003c15d4000f056d0003c1594000f055d0003c02fc000f07af0003c1ed4000f00050003c15ac000f026b0003c158c000f00ed0003c230c000f000b0003c017c000f07b90003c09b4000f055b0003c09bc000f06570003c199c000f06ef0003c2114000f02c70003c0e94000f00010003c0adc000f02b10003c0dbc000f08af0003c207c000f08510003c0d84000f00150003c084c000f010f0003c08cc000f02df0003c0444000f022d0003c0df4000f001d0003c000c000f08a10003c085c000f08330003c1fac000f02650003c1fb4000f0369041c40016074e000583578001607460005841880016106a00058332800160caa00058410800160742000581cf80016057a00058432800160e1e0005833980016070600058008800160b8e0005841e800160d56000582c5800160b0a000582be800160aea000582b6800160aca000582ae80016017e000583dc800160f5e000583dd80016108a0005805c800160002000581588001606de0005845780016103e0005842880016000a000782b18001e04ee000783d18001e04e6000784158001e00be000782ad8001e033e000780038004e06c20013800a8004e0046001380718004e021e001380108004e06aa001380098009e06ba02328011c160c0047022d0011c0ce400470253014e400861062002181d180086106a00218332800860caa00218410800860742002181cf80086057a00218432800860e1e0021833980086070600218008800860b8e0021813b8008610560021813a800860f46002181b6800860fc6002182cd800860cce0021800c800860b66002183e5800860b3a002182cc800860562002181b780086103e00218330800860cbe0021832d800860cc600218088800860232002180dc800860e8e0021804c800860b1e002181b4800860f620021812d800860b2a002181c7800860b26002180a7806a2002b057d000ac15d4002b056d000ac1594002b055d000ac1edc002b0821000ac0e7c002b00c9000ac02f4002b08a1000ac085c0af5001380038004e06c20013805c8004e074e001383578004e1062001381d18004e106a001383328004e0caa001384108004e0742001381cf8004e057a001384328004e0e1e001383398004e0706001380088004e0b8e0013841e8004e0d56001382c58004e0b0a001382be8004e0aea001382b68004e0f5e001380028004e0ac60013813b8004e1056001380cf8004e0f46001381b68004e0aca001382ae8004e017e001383dd8004e108a0013815f8004e06de001384578004e10a2001381a98004e0cae001381aa8004e0fbe001381198004e0a72001381168004e0d0a001383418004e0b06001384168004e01c6001383b78004e03c200138009800560a760015829e800560a82001582a3800560a9e001582ab800560aaa001582fc800560bf60015839b8005601be00d48009c0e74002708210009c0e840027039f0009c207c002705f50009c22ec002700d10009c18f4002701ff00fa4001e0172000781d38001e0d5e000784188001e07460007841a8001e0cca0007832a8001e1042000781d08001e073e0007815e8001e10ca000783878001e0ce6000781c18001e0022000782e38001e107a000783558001e0b16000782c28001e0afa000782ba8001e0ada000783d78001e000a000782b18001e04ee000784158001e033e000782b28001e0f72000781398001e0ab6000782ae8001e017e000783d18001e00be000783d98001e0f76000784228001e0002000781ac8001e0562000784288001e0ca20007810f8001e0f2e000780098001e002a000780278001e000e002180718008601d2002182c18008605020572800ac0d74002b003f000ac160c002b0339000ac094c0539) (ReplayFast.packedGroup 4 0x2c0e9c000b06af0002c0e8c000b08310002c20d4000b06650002c1954000b08210002c0e84000b039f0002c0af4000b08650002c1c3c000b06730002c0e0c000b00110002c171c000b083d0002c1aac000b058b0002c1614000b057d0002c15d4000b056d0002c1594000b055d0002c02fc000b035f0002c1ee4000b07af0002c1ed4000b07b30002c1f8c000b059b0002c199c000b00190002c16cc000b07cb0002c1674000b05990002c2114000b02c70002c1eec000b00b90002c0004000b03590002c0afc000b02b70002c0ac4000b036f0002c22bc000b08510002c195c000b06510002c0014000f056b0003c1bbc000f02710003c09b4000f026b0003c230c000f082b0003c156c000f05630003c017c000f000b0003c03b4000f00070009c087c002707970009c004c004700230013c1f74004f00c30013c15cc004f07ed0013c0a04004f03710013c0a14004f05830013c00fc004f00270015c0994005703550015c02dc0057004f0015c0034005700530015c0e1c005703010015c0e140e5d0027801f8009e06be002781c18009e115e002784108009e073e002781b48009e0d460027806a8009e05ea0027806c8009e070a072e8011c004c0047083d0011c1aac0047058b0011c16140047057d0011c15d40047056d0011c15940047055d0011c001c004707970011c0e9c004706af0011c20c4004706650011c1954004708210011c0e840047039f0011c0af40047))
def a15 : List (Nat × Nat) := [(2,0x58821409c03e), (10,0xc6809f04b8214072029), (16,0x3ac1b60be05e02ec15409a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3581ed800d60882003580a6800d600d200358005800d60f160035804a8024a005708210015c0e840057039f0015c041c005700050015c0af4005708650015c0dbc005701030015c0414005703e30015c0f2c005703e50015c09c40057026d0015c09ac005708c30015c0fac005703df0015c0f84005708870015c0534005700690015c002c0057078b0015c0254012500258011800961042002581d080096073e0025815880096057a002583f4800960ce2002581c180096000a002580008009610ca00258457800960ec600258356800960b1a002582c3800960afe002582bb8009610a200258330800960cae0025832a800960cc6002581b0800960466002581aa80096016e0025810980096041e0025816e800960ed20025801580096006a002580818009601fe002581fb80096075a002581e8800960ad600258215800960aaa0025829d800960f6a002582b880096042e00258140800960aea002582b280096077e00258214800960afa002582ae80096004a003782c2800de0aae003782c5800de0a9e00378355800de0a8e003783cc800de0a82003782d1800de0f82003783e9800de0a7a003783e3800de0d820037829c800de006e003980a3800e60292003982c9800e60b1e003983e181642006f0799001bc168c006f05a9001bc1f24006f0769001bc2084006f03a1001bc0e7c006f010b001bc0424006f0001001bc0d64006f02bf001bc0af4006f036f001bc22bc006f0353001bc2004006f003b001bc05f4006f0039001bc22b4006f0381001bc1b9c0b5900358410800d60742003581cf800d6021600358084800d6000a00358000800d606b20035815f800d605620035815e800d6115e00358332800d60fc6003582cd800d60f3a003581ed800d608d6003583c3800d60876003582d8800d601f6003582d4800d60f0a00358224800d60b460035810b800d60502003583cc800d60b3a003581e4800d6088200358355800d60b3200358012800d60b1600358446800d60b0a003582be800d60aea003582b6800d60aca003583d7800d60f7200358007800d600760035801c800d60702003580ac800d60dce04568015c20840057039f0015c0e84005702bf0015c22bc005708510015c029c0ee5002383388008e000a002384108008e0742002381cf8008e057a002384328008e057e002384578008e10a20023832b8008e0cce00238011800ae06c2002b8119800ae0426002b816e800ae004e002b8015800d601ea00358079800d6087600358215800d6068a00358382800d6064e068c8015c009c005706710015c2084005703a10015c0e7c005702bd0015c2194005702bf0015c22bc005708510015c195c005706670015c114c0057042d0015c0d14005707050015c03ec0057068d0015c0c9c0885002784108009e073e002780818009e01f2042c8011c20840047039f0011c008c004f00f90013c041407d1002383388008e1042002381d08008e073e0023815e8008e10ca0023832b8008e0cce002380708008e0dde002383288008e0caa002380008008e06b2002383368008e043e0023815f8008e115e002384288008e0026002381a28008e0e0a0023819381a32002708210009c0e7c002703f10009c03dc08a5000784108001e0742000781cf8001e05620007815e8001e0fd2000783388001e0cda000780838001e000a000780008001e06b2000784328001e06de000784288001e0caa000783288001e06f20007814e8001e014e000783408001e0662000780038004e06c2001380828004e02020013810f8004e07b6001382378004e0876001381408004e04e2001381368004e04d6001384618004e0882001382348004e082a001382138004e110e001380a68004e00d2001380058004e0332001383c58004e012a008c8003c2084000f03a10003c0e7c000f02b10003c0af4000f07e90003c0014000f08650003c0dbc000f07630003c1ab4000f058d0003c161c000f057f0003c15dc000f056f0003c001c002703f10009c1e5c002703cb0009c0fbc002701030009c1574002703e30009c15a4002702710009c09ac002708c30009c0fac002705630009c221c0027014d0009c1f84002701ad03c54001e1042000781d08001e073e0007815e8001e10ca000784578001e0ec6000783568001e0b1a000782c38001e0afe000782bb8001e10a2000781198001e06aa0007805b8001e0426000781078001e000e001382ae8004e0aca001382b68004e0ae2001382ba8004e0ad6001382be8004e0206001382c28004e08d6001383c38004e0b16001382d88004e0d56001382d48004e0b4607988003c1da4000f03830003c19b4000f08210003c0e84000f039f0003c042c000f01090003c0014000f00010003c0d64000f02b10003c0af4000f08af0003c207c000f079d0003c1984000f06650003c02fc000f00070009c11ac002707870009c11bc0027043b0009c16c4002700fb0009c1e14002704490009c085c002702810009c0f24002706eb0009c1104002704570009c1e6c002700250009c0564002708750009c05fc00710007805f8001e0ed2000781c18001e0cda000784108001e0742000781cf8001e0216000780028001e00020007815e8001e06de000784578001e103e000781a98001e0cc20007832b8001e0caa000783328001e02060007807f8001e07ee0007821a8001e075a0007821c8001e0856000782aa8001e0a760007810b8001e0aae000781df8001e0dd6000782a78001e0f36000782178001e0a8e0007843a8001e0296000782a08001e02fa0007829e8001e0a7208008002c2084000b03a10002c0e7c000b02bd0002c2194000b02b10002c2144000b06550002c1994000b03a70002c20f4000b00b90002c1abc000b06ab0002c20c4000b08450002c1c3c000b058b0002c19cc000b05850002c1eec000b057d0002c15d4000b056d0002c1ed4000b05650002c1574000b00050003c040c000f00f90003c0414000f056b0003c160c000f07970003c0954000f022d0003c0ce40539) (ReplayFast.packedGroup 4 0x2383c38008e0d7e002382ea8008e0a76002382aa8008e0b62002382ef8008e0b52002382ed8008e0b46002382eb8008e0f32002382ce8008e0b9e002383558008e0b32002382e38008e0b92002382c58008e0b82002382c28008e0afa002382ba8008e0ada002382b28008e0aba0023805f8008e0aae002382a78008e0a8e002382a08008e0a7a0023829c8008e00460025821d8009604e2002581358009611860025823480096084e0025844680096101600258395800960f16002580d6800960d8e002580d48009608de002581c780d020047046b0011c1e1c004705b10011c16a4004705a30011c1e64004706ab0011c162c004707bb0011c20840047039f0011c0404004700f50011c0fc40047022d02c14001e0ce2000783368001e1042000781d08001e073e000780838001e0002000781ac8001e05620007815e8001e0caa000783288001e0fd2000780118001e000e002581b480096004a002b810f800ae0502002b8015800d6006a0039801b800e607e200398080810ea006f0821001bc0e84006f039f001bc0af4006f0865001bc0afc006f08af001bc2144006f0657001bc199c006f0715001bc029c0ee500358410800d60742003581cf800d6056200358140800d606ea003581bc800d6000a0035815e800d610ca003581b7800d6115e00358428800d60cae00358333800d606da00358377800d604e200358136800d604d600358461800d60e1200358234800d6082a00358213800d6110e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2380028008e1042002381d08008e073e0023815e8008e10ca0023815f8008e0562002381b78008e0f06002382cb8008e0f5a002382d78008e0cce0023800c8008e0b66002382db8008e0b7a002384578008e103e002383328008e0fc6002382cd8008e10a2002381a98008e0cae0023832a8008e0f12002382f08008e08d6002381da8008e07fa) (ReplayFast.packedGroup 0 0x2380038008e0d06002383428008e0ce2))))
def a16 : List (Nat × Nat) := [(2,0x2c410a04e), (3,0xdb058826810a03f), (9,0x1fc0ba04f02140fc03f), (17,0xdb05882140fc03f), (19,0xba05702140fe03f), (27,0xff07902ec162085)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8333800ee0032003b82d9800ee0b46003b82d4800ee0b62003b82dc800ee0b7e003b82e6800ee0b96003b82e1800ee0f8e003b83e0800ee0006003b8002800ee06de003b8410800ee0742003b81cf800ee103e003b81a9800ee1076003b8031800ee008a003b8004800ee1156003b82b1800ee04e6055a801cc20840073039f001cc0e84007302b7001cc0af40073065d001cc1964007302250450400d600020035833c800d60f560035835c800d60ba200358333800d60032003582d9800d60b46003582d4800d60b62003582dc800d60b7e003582e6800d60b96003582e1800d60f92003583e3800d60f8200358001800d6000a00358410800d60742003581cf800d6057a00358432800d6057e003581b7800d6103e003581a9800d604fa0035813d800d604ee00358408800d60ed2003582ad800d60ac6003582d6800d6107600358033800d6008a08168015c18a40057062b045e400960cce0025800c800960b66002583cc800960b46002582d4800960b62002582dc800960b7e002582e3800960f9200258002800961042002581cf8009607420025815f80096057a00258457800960cc2002583318009606fa002583e8800960dce00258415800960b5a0025813e80096029607688005c15ac001703530005c00140017075b0005c1eac001706b90005c1744001706670005c0064001705b30005c168c001705a90005c16c4001705b90005c16fc001705cd0005c172c001705c30005c1c44001707c70005c1f04001706c10005c171c001700030005c0dbc001708210005c0e840017039f0005c207c001700c70005c025c0017004d0005c02640017079f0005c082c0017001f0005c09dc0ac5000782d18001e0b52000782d88001e0f4a000784108001e0742000781cf8001e057a000784328001e057e000784578001e10a20007832b8001e0cce000783c38001e0e2a03448001c0014000700010001c2084000703a10001c0e7c000702bd0001c2194000702bf0001c22bc000708510001c195c000706550001c1994000706670001c001c000700030005c224c001706730005c19f40017000b0012c0074004b05850012c162c004b06ab0012c1e64004b05a30012c1e94004b05a90012c16c4004b07870012c1c540689001d841080076073e001d82be800760f6e001d82ba800760ada001d83da800760aca001d82b5800760aba001d80808007601f6001d83cb80076043a057a8005c0004001700070005c1994001706550005c20840017039f0005c0e84001702bf0005c0014001702bd0005c2194001700030005c224c001706730005c19e40017067d0005c042c001702b70005c0dbc001707830005c165c001707ad0005c16bc001706670005c0064001705b30005c16dc001705bd0005c22bc0017081f0005c2144001703530005c195c001702710005c09b40017026f0005c09ac001708c30005c1bbc001703450005c17840017046b0005c0ed4001703fd0005c1e1c001704690005c1054001704270005c1afc001705d50005c14ec001705550005c16c40017014d0005c177c001705a90005c176c001705a30005c175c001707990005c173c001706ab0005c171c001705c90005c162c001705c10005c16140017072b0005c15f4001705750005c15b4001705650005c1574001705570005c153c001705470005c15040017053d0005c14e40017080b0005c205c001701ad0005c069c0017038b0005c06340017032d02364000e000e000384108000e0742000381cf8000e0216000380848000e000a000380008000e057a000384328000e0562000381b78000e103e0003832a8000e0cca000380818000e01f20003807f8000e020a000380118000e04e2000381368000e04d6000384618000e0016000381f38000e07d2000383cb8000e110e000381f58000e07be000381f08000e07da000381408000e0aba000380a68000e033a000383398000e07ca000382b28000e0436000380348000e0ada000381db8000e0aea00038001800761156001d82be800760102001d80d6800760b0a001d803f8007600f6001d80d4800760b16001d831d80076032a001d845e81aaa001708210005c0e840017039f0005c0af4001708650005c0004001700070005c040c001700ff0005c0414001700230005c230c0017026b0005c09bc0017026d0005c09c4001700f90005c042c001701070005c0014001702bf0005c0dbc001708af0005c2144001706550005c1994001702130005c08cc0017035d0005c0094001704470005c15ec001704450005c1064001704430005c1014001706730005c1edc0017014d0005c08a40017037f0005c19e4001702190005c1614001703d30005c0f040017058b0005c002c003b0003000ec1aac003b001d0015c1e64005700490015c168c005707d30015c010c005705a90015c0e14005701610015c1f240057030302d64009600020025841080096073e002581d080096056e002581588009610a20025832a800960cca0025810e800960ce600258352800960d4e0025835480096089e0025814f8009604ba02888011c1954004706650011c0f8c0047042b0011c10dc0047021d03394001e1042000781d08001e073e000780858001e000e002380118009602060025807c8009601fe0025808280096004a002b8013800ae045a03e28012c00e4004b00050012c0004004b08210012c0e84004b039f0012c0af4004b08650012c0dbc004b02710012c09b4004b026f0012c09ac004b08c30012c00ac004b00350012c0534004b0025001dc06b40077000b001dc222c007706d3001dc221c0077022d001dc101c00770443001dc000c0077021701e1400e61042003981d0800e6073e00398158800e6057a0039838d800e607aa0039811680f2a006b03e1001ac08b40835002b81f5800ae045a044c8012c1a0c004b06850012c0014004b08210012c0e7c004b03a10012c0afc004b02b10012c0dbc004b081f0012c0674004b06c70012c06a4004b038f0012c0d04004b04510012c08b407dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x358002800d60b96003582e1800d60cfa00358003800d60e22003583e3800d60f8200358360800d6073a003582d3800d60b8e003583e4800d6000600358410800d60742003581cf800d6057a00358432800d6057e003581b7800d6115e0035840f800d6006a003b8415800ee0076003f83b4800fe0f46003f813c800fe101e003f82b1800fe0ab6003f82d6800fe00ca003f801e800fe0416003f80de800fe03e6003f830c805ea007b0799001ec1eac007b06b9001ec199c007b0019001ec16cc007b05a3001ec16a4007b05b1001ec16e4007b05bf001ec171c007b05d3001ec2084007b03a1001ec0e7c007b081f001ec1f5c007b01a9001ec062c007b0195045e400ee0f56003b835c800ee0ba2) (ReplayFast.packedGroup 2 0x358000800d60cca0035832a800d60ce60035833c800d60aba0035801c800d60f32003583d3800d60cae00358015800d60aaa003582ab800d60a9e003582a3800d60a820035829e800d60a72003583dc800d6004a003583d5800d60d72003582e8800d60cce0035800c800d60b66003582d1800d60b52003582d8800d60b72003582df800d60b9a))))
def a17 : List (Nat × Nat) := [(1,0x2c410a03f), (3,0xd8e0f607902c410a07e), (5,0xd8e55411708b01e40b105702140fe050), (14,0xc680d7057025c10a03f), (17,0x36815c09704280d805c01e), (18,0xce60f206c02c410a051), (21,0x19cc10a023), (26,0x33997904580f206d02c415c085), (28,0x5d006c02c410a018), (30,0xce617007802140e206e02800c005a029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780c58011e031e0047845e8011e0b1e004780c98011e0b22004783e18164a008707110021c1b040087039d0021c082c008701bb0021c07cc0087075700f8400f60f32003d83d5800f60d72003d82e8800f60cce003d800c800f60b66003d82d1800f60b52003d82d8800f60b72003d82df800f60b9a003d8002800f60b96003d82e1800f60e22003d83e3800f60f82003d8360800f60f92003d8410800f60742003d81cf800f6057a003d8432800f606de003d840f800f606a6003d81aa800f61076003d83ad800f6112a003d83b4800f60f46003d8172800f604f2003d82b1800f60b5a003d8200800f600c2003d801e8010e037a06dc8005c00ec001700350005c0e04001706670005c0064001705b30005c1e64001705a30005c16a4001705b10005c16e4001705bf0005c171c0017082b0005c1eac001706b90005c1744001705cd0005c0014001705cb0005c170c001707110005c1f1c001707c10005c1b04001700250005c1d8c001706ad0005c1634001705870005c15fc001705770005c15bc001705670005c157c001706570005c00ac001705550005c1564001705510005c1f24001707a70005c2084001703a10005c0e7c001702bd0005c21940017036f0005c22bc0017081f0005c21440017056b0005c002c0087003f0021c005c008700fd0021c14e4008703550021c20ec0087053d0021c2254008702330021c1da4008707a30021c1504008702e50021c08ac008702790021c158c008705470021c152c008705ad0021c15140087054f0021c0184008705570021c1b74008705610021c06f40087003d02ad400ee0cae003b8015800ee0aaa003b83cc800ee0f4e003b8002800ee0ec6003b8356800ee0b1a003b82c3800ee0afe003b82bb800ee0ade003b81a9800ee0f5e003b82b4800ee0ae2003b82ae800ee0ad6003b82ab800ee007e003b82a7800ee0eb6003b82a3800ee0a72003b82a0814f2006b0657001ac00ac006b0555001ac1e64006b07a7001ac1d8c006b06ad001ac1634006b0587001ac15fc006b0577001ac15bc006b0567001ac00d4007707b9001dc158400770565001dc155c00770571001dc153c0077000b001dc151c00770539001dc15040a7900358333800d60032003582d9800d60f32003582d1800d60b52003582d8800d60b72003582df800d60b8e00358415800d60f8200358012800d60cda003582cf800d60f560035835c800d60ba2003582e6800d60b96003582e1800d60f8e00358001800d6000a003581b7800d60ec600358356800d60b1a003582c3800d60afe003582bb800d61042003581d0800d6073e0035840f800d6006a003b841d800ee008a003b801f800ee0ad6003b82b8800ee0aca003b82ae800ee017e003b801c800ee0f16003b802e800ee0ac6003b8455800ee04e6055a801ac1e64006b07ab001ac1ae4006b05d1001ac199c006b0019001ac16cc006b05a3001ac16a4006b05b1001ac16e4006b05bf001ac1734006b0005001ac172c006b05c3001ac1c44006b07c7001ac1f04006b06c1001ac0e74006b05c7001ac173c006b05d7001ac176c006b06bd001ac1f24006b0003001ac2084006b03a1001ac0e7c006b02bd001ac2194006b02bf001ac0ac4006b036f001ac22bc006b081f001ac198c006b0769001ac1e8c006b0279001ac203c006b0563001ac156c006b003d001ac082c006b01bd001ac07cc006b01f1001ac0e6c006b01c7001ac1844006b08bd001ac1f64006b038d001ac077c006b0385001ac1c04006b034102ee400960cae00258015800960aaa002583cc800960f560025835c800960ba200258333800960032002582d9800960b46002582d4800960b62002582dc800960b7e002582e6800960b8e002582e5800960b86002583e3800960f82002583d38009600060025800280096000200258410800960742002581cf80096057a002584328009606de002583b1800960d5a002582c6800960b0e002582bf800960aee002582b7800960ace0025840f800960caa00258332800960ce60025833e800960cf20025800380096073a0025838880096004a0035801a800ee0aca003b82b4800ee0ada003b82b8800ee0aea003b82b5800ee0016003b82c0800ee0a72003b829e800ee0a82003b82a3800ee0a9e003b82ab800ee0ac2003b801d8010e10560043801f8010e10760043807e8010e0ed2004383d18010e043a0043813c8010e0ac6004382bd8010e0ab60043801e8010e04160752801fc1eac007f06b9001fc1744007f0667001fc0064007f05b3001fc168c007f05a9001fc16c4007f05b9001fc16fc007f05cd001fc0014007f05cb001fc170c007f0711001fc1f1c007f07c1001fc1b04007f05c7001fc000c007f036f001fc2084007f03a1001fc0e7c007f081f001fc031c007f0097001fc0134007f0099001fc082c003d003b83cc800ee0f56003b835c800ee0ba2003b8333800ee0032003b82d9800ee0b46003b82d4800ee0b62003b82dc800ee0b7e003b82e6800ee000a003b82e5800ee0b86003b8388800ee06de003b8410800ee0742003b813e800ee04f6003b813b800ee0ed2003b82ad800ee0ac6003b841d8039a006b0001001ac1994006b0655001ac19cc006b0679001ac0094006b0799001ac1eac006b06b9001ac1744006b0667001ac0064006b05b3001ac168c006b05a9001ac16c4006b05b9001ac16fc006b05cd001ac0014006b05cb001ac170c006b067d001ac001c006b0711001ac1f1c006b07c1001ac1b04006b0657001ac00ac006b0555001ac171c006b07a7001ac000c006b036f001ac1d8c006b06ad001ac1634006b0587001ac15fc006b0577001ac2084006b03a1001ac0e7c006b081f001ac0d4c006b055d001ac1ee4006b0557001ac153c006b0547001ac1504006b053d001ac14e4006b0039001ac00d4007707af001dc15c40077056b001dc1d6c00770045001dc031c00770097001dc013400770099001dc082c0077001f001dc09f40077027b001dc1da40077055b001dc018c1155) (ReplayFast.packedGroup 3 0x5d10005c199c001700190005c16cc001705a30005c16a4001705b10005c16e4001705bf0005c1734001700050005c172c001705c30005c1c44001700250005c195c0017002b0005c1554001705c70005c174c001707c70005c1f04001707a70005c000c0017036f0005c1d8c001706ad0005c1634001705870005c15fc001705770005c2084001703a10005c0e7c0017081f0005c20ac0017003b0005c00d4001703810005c002c007b0571001ec1594007b055d001ec1ee4007b00bf001ec155c007b054f001ec151c007b0541001ec14f4007b0539001ec00f4009300450024c010c009307d70024c06a4009300470024c156c009302730024c09e4009305630024c222c0ed1004783308011e0cc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c1001dc1f1c007705bf001dc173400770003001dc20ec00770045001dc1c44007702b1001dc0af40077036f001dc039c0077088b001dc1c6c07a1003583b1800d60d5a003582c6800d60b0e003582bf800d60aee003582b7800d60ace00358410800d6073e003582ad800d607fe003582b0800d6111600be8005c1e64001707ab0005c1ae40017) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39f001dc207c00770799001dc1eac007706b9001dc1744007705cb001dc199c00770019001dc16cc007705a3001dc16a4007705b1001dc16e4007705c3001dc00140077) (ReplayFast.packedGroup 0 0x770821001dc0e840077))))))
def a18 : List (Nat × Nat) := [(5,0x33983c81e00b105702140fe050), (18,0xce60f206d02c415c085), (26,0x2200db05882b015008502800a002200e), (29,0xce60db05882b810a07f02800b4052011), (31,0xd8e0f207802c415c08503f814005e00e), (33,0x9a84cc25a12b05c410007f028013c07c00e), (35,0xce608503881b40d2029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56d001ec1594007b055d001ec02fc007b039f001ec1ebc007b02bd001ec2194007b07a3001ec158c007b00ed001ec1ee4007b0279001ec156c007b0003001ec0004007b02bf001ec0dbc007b08af001ec207c007b0851001ec00f400a3004b0028c0d8400a300150028c083c00a3010f0028c08cc00a301190028c1a1400a3022d0028c026400a307890028c021408a5004f80028013e1042004f81d08013e073e004f815e8013e10ca004f815f8013e0f06004f82cb8013e0f5a004f82d78013e0cce004f800c8013e0b66004f82db8013e0b7a004f84578013e10a2004f84358013e0342004f8382811a2009708210025c0e7c0097000b0025c1aac0097058b0025c16140097057d0025c15d40097056d0025c15940097055d0025c1e5c009700550025c1ed40097056b0025c000c009700050025c0004009703590025c0dbc0097004b0027c013c00a308470028c00dc1085003d801d800f60016003d8355800f60b16003d82c2800f60afa003d82ba800f60f6a003d82b5800f60f76003d8001800f606de003d8410800f60742003d81cf800f6103e003d8050800f6022a003d80d7800f6012e003d804c800f6021e003d803c800f6010a003d80d3800f60b06003d801b811a20077000b001dc1aac0077058b001dc16140077057d001dc15d40077056d001dc1594007707b9001dc1574007707b5001dc15ac007707af001dc1ecc007707bb001dc000c00770005001dc000400770359001dc2084007703a1001dc0e7c007702bd001dc2194007702b1001dc0dbc0077081f001dc1994007707e3001dc166c00770655001dc19440077037d001dc04cc00770131001dc04bc0077003d001dc001c0077059d001dc16640077088d001dc1da4007707a3001dc225400770279001dc158c0077020f001dc156c00770797001dc016c00770039001dc19e400770673001dc087c007700bf001dc03b400770055001dc012c007700a1001dc045400770099001dc043c00770085001dc030c00770583001dc0a040ae5000780008001e0caa000783328001e000e003b801d801460cfa0672801ec0df4007b000b001ec1aac007b058b001ec1614007b057d001ec15d4007b056d001ec1594007b055d001ec0014007b0001001ec2084007b039f001ec0e84007b02bf001ec0af4007b08af001ec1994007b07e3001ec166c007b0655001ec00f400a306730028c19e400a300390028c1b9c00a300490028c052c00a3088d0028c16b400a305990028c1f2400a3059d0028c16a40b4500498005801260d56004982c5801260b0a004982be801260aea004982b6801260aca004982ae801260f6a004982b580126000a00498410801260742004981cf80126057a00498432801260ed2004983d180126112a0049813e8012604f200498107801c2007b0821001ec0e84007b039f001ec0af4007b0865001ec0014007b012f001ec04c4007b0133001ec0df4007b000b001ec1aac007b058b001ec1614007b057d001ec15d4007b056d001ec1594007b07b9001ec1574007b07b5001ec15ac007b07af001ec1ecc007b07bb001ec000c007b0001001ec0d64007b02b1001ec0dbc007b081f001ec1994007b07e3001ec166c007b0655001ec1944007b066d001ec02fc007b003d0024c1674009305990024c2234009307690024c1e8c009308950024c09e4009305630024c083c0093055b0024c03b4009307970024c087c009300550024c012c009300a10024c0454009300990024c043c009300850024c030c009305830024c0a040ae5003d8410800f60742003d81cf800f6057a003d8432800f6000a003d8097800f60262003d8099800f606fa003d8001800f60002003d81ac800f606de003d8333800f60032003d82d9800f6103e003d82d1800f60f56003d82d4800f60d72003d82d8800f60f92003d82e8800f60b72003d82e5800f60b7e003d82e1800f60b8e003d82e6800f60b9e003d82eb800f60d76003d8012800f6007a004983b480126112a00498107801260f2e0049802a801260096004980508012603f6004c801ec0df4007b0003001ec0014007b0821001ec0e7c007b03a1001ec0afc007b02bd001ec0dbc007b08af001ec207c007b014d001ec052c007b005f001ec20ac007b05ad001ec09ec007b0277001ec1b9c007b055b001ec158c007b00ed001ec043c007b00c9001ec032c007b08a1001ec0bbc0bb10025808c800960402004c8005c0014001706670005c0064001705b30005c2084001703a10005c1984001706630005c1e64001705a30005c16a4001705b10005c16e4001705bf0005c171c001700250005c00ec0017000b001ec1f44007b082b001ec09f4007b0769001ec051c007b0149001ec164c007b058f001ec1f0c0b21003b8336800ee0b46003b82d4800ee0b62003b83d2800ee0002003b81ac800ee1042003b81d0800ee073e003b815e800ee10ca003b815f800ee056e003b8457800ee10a2003b8330800ee0cba003b832c800ee0cae003b832a800ee0cca003b8328800ee0cce003b83c3800ee000e003b838a800ee0ee6003b8382800ee0d02003b8342800ee0d1a003b8193800ee063e003b810f800ee0442003b81b0800ee0466003b81ad800ee044a003b805b800ee0702003b8179800ee070e03008005c0094001706570005c00ac001705550005c1e64001707ab0005c1ae4001705d10005c199c001700190005c16cc001705a30005c16a4001705b10005c16e4001705bf0005c1734001705cb0005c170c001707c70005c1f04001707a70005c000c001700050005c0dbc001707630005c1ab40017058d0005c161c0017057f0005c15dc0017056f0005c2084001703a10005c0e7c0017081f0005c0d4c001706c10005c1c440017000b001dc09f40077027b001dc09dc00770769001dc20ec00770045001dc031c00770035001dc00ec007b0563001ec105c007b0569001ec025c007b0871001ec1574007b0073001ec155c007b0749001ec153c007b06d9001ec151c007b0539001ec15040a79) (ReplayFast.packedGroup 3 0x2f0139000bc04f4002f06e5000bc005c00a704a70029c225400a706ed0029c1e5c00a704af0029c133400a700150029c08cc00a704cb0029c131400a706850029c08b400a704c90029c1e2400a704530029c131c00a700850029c130400a702590029c12d400a704bd025b401460ed20051805f801461042005181d080146073e0051815e8014610ca0051815f80146115e005184288014600c20051802a801460f2e0051810780146112a005181198014605ca00518342801460f120456801ec002c007b06ab001ec162c007b0585001ec15f4007b0575001ec1ed4007b056b001ec2084007b03a1001ec1da4007b027d001ec013c007b))
def a19 : List (Nat × Nat) := [(3,0x6c707902c410a07e), (5,0x67307902c415c085), (11,0x31a174098432311f88f42000de06d833c17c0b805702b01440a004b823811408503f01b809e02f01680a402000f), (18,0x9a84cc14104001fc0dc05e01f00c005e00e), (29,0xf205882b810a051), (30,0xf206d82c415c08503f008002000e), (36,0x7903401620ae04281fc032010), (37,0x11e07902c415c09e04280b403a00e), (39,0x7903c01b60b104281f80de02f), (40,0x17401b60b104281f8042010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s20 := by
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
  exact h20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1131 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1131 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1131 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1131 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1131 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1131 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1131 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1131 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1131 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1131 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1131 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1131 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1131 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1131 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1131 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1131 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1131 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1131 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1131 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1131 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1131 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1131 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1131 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1131 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1131 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1131 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1131 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1131 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1131 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1131 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1131 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1131 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1131 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1131 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1131 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1131 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1131 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1131 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1131 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1131 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1131 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1131 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1131 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1131 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1131 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1131 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1131 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1131 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1131 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1131 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1131 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1131 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1131 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1131 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1131 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1131 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1131 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1131 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1131 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1131 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1131 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1131 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1131 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1131 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1131 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1131 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1131 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1131 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1131 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1131 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1131 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1131 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1131 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1131 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1131 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1131 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1131 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1131 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 47, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1131 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5039) : outRef i%2≠0 → outRef i/2<1131 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5039 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5039 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5039 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5039 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5039 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5039 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5039 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5039 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5039 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5039 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5039 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5039 → wantedMask (newAt (704+i.val))=get4 s20 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5039 → wantedMask (newAt (768+i.val))=get4 s20 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5039 → wantedMask (newAt (832+i.val))=get4 s20 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5039 → wantedMask (newAt (896+i.val))=get4 s20 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5039 → wantedMask (newAt (960+i.val))=get4 s20 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5039 → wantedMask (newAt (1024+i.val))=get4 s20 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 43, newAt (1088+i.val)<5039 → wantedMask (newAt (1088+i.val))=get4 s20 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1131) : newAt i<5039 → wantedMask (newAt i)=get4 s20 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
