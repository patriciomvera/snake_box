import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6951fd47cd1a047f11d3471919f24b860846785324674514470d19c0c043020c2c306478119b0ac82ad46e81f9251423a08e094121dc8a8067419a229488647011990bbc2f014ac2fa0bcd19809a826b09c426d08b861a08b4193152004d14741ab093432508a82280c8031e0618225 else 0x47291a33324a7a2a00a7c29ed22627c0a662990cad2994a6f32bccaa32b098927189c031489bf3144c5023709272494dd448a121b47fd1f547591c946887e01f7075b1f147cc1f08ca11b9c6e617ec4471118c461114c4331091d546843120c54be530bcc2e2f80bdf309c23e30981a7) else (if page < 3 then 0x3ec8fa310584153d783170c60f593c30f503d3cf4e3c24f083bfc2003ba0ee548f123948d122b487d20347691cd4698d492efcbbc2eed23a48e1233486521348091d947311a534d8ba82e9cba52e98b562e68b9b37c523748c91a42ce0b362cd4b413478b30376cad948c521c485d1f6 else 0x3ca4f2743f8bf42fecbf32fc8bf82fdced843510d32e24b8f2e30b8b2e28fe4428cfbe2b20acf2b30aca2934a3a290ca3d28ed04041c09b326c09ae24ecf223c8505f3c80f1f417505b3b7890e410c89e4110ed340cc7a31ea07a61e906143c68fe03c60f1717885e51790fb01504ecb)) else (if page < 6 then (if page < 5 then 0x4221123421108a4499085422d1274489089449517737e4df641ed07a41e4de8415505443d0d9b3648d953650d93352cd4d3530fff446d0023ff511e400cffe447d11a400514c4474d3834e4d3a4528d243f410f13f3cfd243bccca3decf773dd91173d28c8f32d0cc332c8cbb3304c37 else 0x3830dfd37c8de63770da33560d473484cd63160bc92ed4a9129c094c22cc7ee1f3462b156452a143033109141a83aa0ea63a8cea23a8515b3a64e953a50e93455ce8242f10bf45410be453d0c0454917a42b4e79398ce64429d0a944f913d450117138ece3738cce3538d0e02380d086) else (if page < 7 then 0x266499d260497323e88fe239c8df395ce543858d733204b742c20a1e27d099b23f08b91e0078d1dc475c1cc878b17405b716b8e53141ce1513ecd723200b731344b072ae0a1d26684b023ec49f17343f10ffc3e00f4c3a60ff43aa0ff03470cf50d22f54eaf3aa8e9c3a1ce693970e44 else (if page < 8 then 0x2fbcdd637c0dda13f0c4e3114c2b30a8c2807fc1660448c4f3120c0a131447d11b846d08d02320680197065418c05f127449cd27049b0e52392ce133848e593958e5035c4d7035bcd6535d4c7f31f8c773198b722dc4b692dd8b5a2d2cb062c28ab72870a1b2868a1228049f227909da else 0x40ad164458d1613fa91013fa514d4400fe8452d0ff4524fc443850e03e2cf9d3e711513e6d13f44ecc1a306cefa43c8ef7435d0d64354eb443cd02640910234088f973e3cf8e3e34f233c64f0b3bf4ed63b38ecc3b14ebf3e44f1c3c48ecf3b18ec02a7ce513924e48252cded2fc4bf0)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x3d84cb73a910ca43210b5419d0922918330407102a430900d42450cb0cbca334000a3822447e1009824e38f4f543d48bb83e0516732ac9ad4598c4445a102544b4f2d3f59099460d1824605065441106445e106345d917441290e445b10394594001458902140b902d45e502c45c116d else 0x3e0c2b7148c29807ec1f70c1cf53423511540c91143dd50073ad4d9114582cb0b242ce4394eb0099c309011c2ec3f5cbb70bf0f602e3430a3d20180403d00501180453264d0332950cc3e20040012501f3e2441e06a48923e60e8d1ec8e5b29247ae0ba4dd93d1ce9d3b5c202408101e) else (if page < 12 then 0x38f8e3f3690dcd36a0de9369cdd11bf08092020e753aa4e9a49dd27636b92753404d083364d0249b8c0949bcb2349a8b252e4126929412682949267245d26622f891926d5265498d26249840253a30e7d3670d9d3360c593244b922b489b736b4cda49ac02800c5113324cd002e90458 else 0xcb445038bce29373c6f035647281bf8e360a14a4c38c8071326c2f440c1153369472732c07ad3630a682fb87a11cdce3a362cdcc115c00c11ac46a11a4467118445f117401d00600130acc93624dc93222542c40b182c30af02c70b002bb17ac5ed008c33311b0e0d3838e463914e47)) else (if page < 15 then (if page < 14 then 0x4200ffb3664fca3fe0f6742f50a4420918746210b8457cffc46007d526e09ca26ec92010f4921246c91e39f8e9b3680e41110042c11090b440450af42502b029100340954a4e0604f4b1fd0ea00a5c26828c817d091c256093017e00c8530013c7df0b942700c101f036acdac291cd04 else 0x2ed11863daca903db904f41b46ce1b547e91fb50683db107f41f8b281ef8bc71fb0a8d2ebd09e425506f41c50b63f1cf6640410123908d9e3900ffa3fe501342590c32e50b2b1efcda14065097431d0d1457115d45f915e45fcb981b7c5f317d0b271ef45f517b8a572960a5b1ef0a54) else (if page < 16 then 0x1290281ba0c41310048e31282f829cc24a0994f7d0998a3e00cce980ae443110c06f60ac40381bc86f317a003c38ac9b900f89ba0888308352076f10b842d35287d3094c2462f2018e0bacf7a3de4eae28d1078112c2ea3e587ab424c2753a9cf463da87cb2904a353f306d81b806e1 else (if page < 17 then 0x148cff0a002940a086db1b3c27e1b7027c29a46ea39987f209890e901446e51ba42900a986ed0a8508c1070f5125f86da0a44c54458027b43a8c493a482a4057825041a826935682781f0c2771bec79d4238a781b34edc3b6c3800f407f30a806d340750c9057d01a202c6d229f8916 else 0x12780a7914e0a702930a5429d0a04da60a246dd3930f903850f62012cf2c0a891280a642ba0a1907c0a582920a2c27f2e8c28a38c427d095c44f09e42870a206d00a8c27a0a3c0530a0c284)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1b90ffe09f82a337702850a982870a9028629406ed4504fea0a800774438e220144e4100d4a49293426d423c7f3438914309a828b4a487f0386903c40d0a4709ac05231242594a48ec308d8a44000427007d87ed2b48cd428b8d0b0a647f1447c9a836d909e28b027c0a302900a44292 else 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a48e6b4a486e329192920a200621b552924a48cb43ff52924a48a7e018028a0a94c5b4a486ce1fb829e4a480550a592920a600611b5929243ad2922920c4c4a492920a382891bec297312ca4c4061292) else (if page < 3 then 0x4a492924a492924a492924a492924a492924a492924a492924a492924a482bc4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292 else 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292)) else (if page < 6 then (if page < 5 then 0x4a492924a492924a492924a4929239292924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a4828f4a492924a492924a492924a49292 else 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292) else (if page < 7 then 0x4a492924a492924a492924a492924a492924a492924a49292391d2924a492924a492920a692924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292 else (if page < 8 then 0x4a492924a492924a492924a492924a492924a492924a492924a492921ba12924a492924a492924a492924a492924a492924a492924a492924a4929201512924a492924a492924a492924a492924a492924a492924a486d44a492924a492924a492924a492924a492924a492924a49292 else 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a48ea94a492924a492924a492924a492924a49292)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292 else 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292) else (if page < 12 then 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292 else 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292)) else (if page < 15 then (if page < 14 then 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292 else 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292) else (if page < 16 then 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292 else (if page < 17 then 0x4a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292 else 0x12924a48c99392d2924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a492924a49292)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xc7027811c00f41097d0425b41088cec25f3b08fcec23b3b088ce817407a01f00f00760320154e817407a01f00f007603200d4dc2233605b01d807c03801b80c802d35088cd016807401e00e006a03200a4bc23b2f088cb815c03e01800bc0540260074b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b42532d088cb015806c01e00c005a02a0064b015806c01e00b40540240064ac2372a05501a807402c0158088015ac07602f015f602f015802fb01680ac017ac05e02d015ca015006801c00c00520260126901c80a404fb80bc04e007bc052027003ee02f014809f501680a404b1f08ec7c2231e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1d088c7013803c010007403401400647013805c010007403401400647013805c01e008003a01a00647013805c01e008003a0140067601d00d802fb00f8074037f00e806c017b807c02e007dc03e01900bc5012805401a006002a0120026a01d00c805620090018008002200e00600222009002800c00400110070032780bc03e00f9e02f007802e7807c01e00b9e02f008803e7807c02200f9e011007801e7804401e00b,0xeec0ebd0ea70e910e7b0e650e4f0e390e230dbf0d5b0d450ce10ccb0c670c510c3b0bd70b730b0f0aab0a950a7f0a1b09b709a1093d090f08e208b50887082307f507c8079b076e0741072b071506b1064d05e905850521050b04a7044303df037b034e032102f502c8029b0237020a01a60142011400e600b8008a005c002e0000) else (0x5c423b71088dc01e008003881b80d80680285c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500185bc2976e07701f80de06a033013805dfc0de04f017ef035813c05ffc0de06b027f1037813c05ffc0e206f017ff03881bc09fc40de067027f103781ac09f6c07601f00e006d0350190059f40da04d016f1036813405bf40e206d026ed035813405bf40da06b026f103681ac09b6807401e00d20660320120051e40e2069014f1034819c053e40e2069033d8429f610a0d8425f61096d8423f6108ed842236007002000c205e02e01400416007002000c205c02c01400415e06f01f80be05a02b013803dfc0be04f00fff030817c03f840be04f00fff030817c09ff40ba04d00ee102e813403be40c205900cf10288134023840a204d008f1030814409b4409e04d008f1028813c09b840a204f026d3c23f4f088d380dc05e028013c09404600753819c06e02f014009e04a00767817c09e047cf037813c0979e05f027812f7813c096047be04f025811f2c09e04d025cf026812c017ac09e04d025e3819c08e007,0xd230d0d0cf70c930c2f0bcb0b670b030aed0a890a5b0a2d09ff09d109a309750947091908b508870859082b07fd07cf07a1073d070f06e106b3069d06870671065b0645062f061905b5055104ed04bf049104630435040703d903ab037d034f032102f302c502970281026b020701a301740145011600e800ba008b005d002f0000)) else (if page < 3 then (0x6b827c132097b905a826412ba00b0050024411c0880086802c01400910460220021de0cf057823f3813c090047822810c00ece057024011e08a043003b3c15e09f047d7827c11e08bcf057824411f9e09f048823ebc13e091047d7824411e08b9f048823c1175a091046822f2815409a047023011600ac90548244113920990488226fe17dbf85c6fe161bf853efe141bf84befe11fbf8476fe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be8586fa13bbe84defa12fbe847efa11dbe8446f80fc04001f40f40740360172f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f2f40fa03e01ec0e406a02d00ebf81ec0d603bfe07d03d80eff81f40f606bbc85c6f2161bc8446f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e3c81a40b2039f20750348167f81dc0ce037fe07903b819fe81e40ea035b88586e2141b884eee212d,0xcbb0c8c0c5d0c070bb10b820b2c0ad60aa70a780a490a1a09eb09bc098d095e090808d908aa0894087e08680852083c0826081007fa07e40780071c06b80654063e0628061205fc05e605d005ba05a4058e052a04c6046203fe039a0336030802da02ac02960280026a020601a2013e011000e200b4008600580042002c00160000) else (0x3ac1b60cb045ed833c19608beb06d833c197ae0c7043811f9c1ae0c7023e7831c10e047c9063821c08fce0c9063811f5c1920c7023e7832418e087e7067832418fae0cf064831ef81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05f02f01760aa04d00ebe81780bb05902a813403afb05d82ac137fe0f705f82dfdc16e0a704bde02e016a0b20520250069e80bc05c02d41640a401a7a02f01700b50590250069e80bc05a82c814809401a7702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805d620af055829ff41da0bd056f602f01600ad0550290059d80bc05802b415408c0167602f015a0aa0520230059d40ba05602ac14408a0157582ec15608beb05782ac117d60bb05782aeec15e0ab045f582b415608beb05d82b4157d60af05682afa01700b00548298148088e805802a414c0a404400a2fc16e0af053f302d81500a7051021804dce0b7057829edc15e0a7043da82b41520a5de050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01eda04f0270136092045006b6c17609b045ed82ec13e09bdb04f826c1177609f04d822f6014009904b0250110018d805c02801320960440063601700a004c8250110018a104f826412fac0b604c025c12408600b6b827c12e087,0x105210230ff40fc50f960f670f380f090eda0eab0e7c0e4d0e1e0dc80d720d1c0cc60c700c410c120be30b8d0b370ae10a8b0a3509df0989093308dd08ae087f082907d3077d072706f806c9069a066b063c060d05de05880532050304ad047e044f042003ca0374031e02c802720243021401e501b60160010a00b40085002f0000))) else (if page < 6 then (if page < 5 then (0x3fc1de0e7057ff83bc1ce0cfef075833c15ffe0ef07582bffc1de0eb067f883bc19e0afff07883bc15ffe0f1077833fc41de0e7067f883bc1d60aff107783ac19ffe0f107783aff01e00ed075039019806cfc07683a81c80cc05601b3f41e20ed056fe83b41d60adf107683ac15bf40ee07603ac1940aa0357c83a41920a9f10748324153e20e90738326000e106f03701b00d00307083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e006f83681ac0ce04f017bf81c00df06b033813c05efe06f83681ac0ce04f017bfc1be0cf04fff837c1ae0cfff06f836c13fbe0db067827ffc1be0db067ff83841be09fe106f833c13ffe0e106f833f841be0d7067f0837c1b609fff070837c1b7c20df06d833f801ba0da06a033013805cfc06e83681a80cc04e0173f01c00dd06a033013805cfd07083741b7f40de06e036c19409a02d708364192099f90708364193b20d70648267841b20d704cf083641ae0c9e006883381980c80480143c41c20d1048f8834419e091e1068833c123e20e1068833fb81bc0d0067832818c08eee06f034019e0ca047013bbc19e08f027f7837c19e04fcf063823c09fbe0cf063813f7c1a20cf027ed832c11604b,0xe820e530e240df50dc60d970d680d390d0a0cdb0cac0c7d0c4e0bf80ba20b730b440b150abf0a900a610a3209db0985092e08d70880082a07d4077e074f072006f106c2069306640635060605d705a80579054a04f4049e0448041903c3039403650336030702d802820253022401f501c60170011a00eb00bc008d005e002f0000) else (0x3bc0dfda06deb035f481a79c0cfc2061df02fee8177640b3a2051cd026df80fef407b62031af017d580ae9c04f420219f00fcd806e5c02f2a01593009c7803e2c0170e0078003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa020ff07d837e000fd07d03d01d80dc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41f60ed06efe03ec1e40ea06d02e80f5fe0fb06d82effc1f60eb05dff83ec1d60dbfd07d83ac177fa0fb075836ffc1fa0fb05dff83f41f60dbff07e83ec1d70007c83d81e80e806c02e2000f907b03a01b00b803c7c03dc1e40e606b02d80edfc0f707903981ac0b603b7f83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0e706bff83e41ee0d7ff07c83dc1cf0007883b81d80e806801c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00387803bc1d40e606702b80ddfc0ef075039819c0ae0377f83bc19e0af,0xc5e0c490c340c1f0c0a0bf50be00bcb0bb60ba10b8c0b770b620b4d0b380b230b0e0af90ae40acf0aba0aa50a900a7b0a660a510a3c09e5098e093708e0088a085a080307ac075506fe06cf0679064a061b05ec05bd058e055f0530050104aa045303fd03a703780349031a02eb02bc028d023601df0189013200db0085002f0000)) else (if page < 7 then (0x7f02b00fc0730167282b00e602ce005601cc0c002cce05601cc09c02cfe05401f80e6028e505401cc051c00a803981800519c0a80398138051fc0a303f01cff014607c039f8028c0e6070e005181cc0c19c0a3039813ae814607301d5b028c0e6036ae05181cc05d9c0ae051813805d580a303980b2a01460730145602a014602c0147802780e607000f7282780e601ee004f01cc0c001ece04f01cc09c01eae04f01cc05c01ea304f01cc03dca0980398063801300730300063381300730270063f012607c039fe03cc0f8013f004981cc0e1e60f0038004f8012607303067024c0e604eba04981cc0759c0ba02700e80276c09303980dad012607301a57024c0e602eac04981cc0599c0ac02700b00275009303980a3cc13c01e009cc024c0e6018f004801cc0e0010e504801cc021c009003981800219c09003981380215809003980b0021460900398042b014609001600424c120073008798240026010ce0480138026010e3831b8e046808207fc0fffa07dfb03dfb81dfcc0e7e2071,0xbf70bbb0b8c0b500b140ad80aa90a6d0a310a0209d309a409750946091708e808b9087d084e081f07e307a70778073c070006c406950666062a05ee05bf059005610532050304d404a50469043a040b03dc03ad03710342031302e402a80279023d020101c50196015a012b00fc00c000aa0094007e00690054003f002a00150000) else (if page < 8 then (0x1a40ce047ee069033f3035f3033f3009ed02e8136e814409bb409a04bba04d025d1026812e940ca035016809c04b0055180cc056027012008e0069a005ca04daa04d9a049cc027b009dc0275009cb00d802eb00d802e3809c00f1c02e0079c02e0078e00f003c7004801f8b1c0f811bbf581a772f192ff81f807e03e01cff81f007e03c01cff81e007e03981c3f01e007c03981c3f81ca07e039fe03940f8073f807281e00e7fc0e003f01cc0c1f80e003e01cc0c1f00e003c01cc0c1e00e003981c00c1ca0e00398183f819c07e039813bf019c07c039813bc019c073038013b8019c073030013bf817407e03980ebf017407c03980ebc017407303800eb9417407301d7002e80e606001d6702e80e604e01d7f02d80fc07301b7282d80e6036fe05a01f80e6034fe05701f80e602efc05701f00e602ef805701e00e602ef005701cc0e002ee005701cc0c002ece05701cc09c02eba05701cc07402eb605701cc06c02e,0xb1d0afc0adb0ac70ab30a9f0a7e0a5d0a3c0a1b09fa09a3094c09380924091008fc08e908d708c508b30892087208510830081007ef07ce07b6079e0786076e073206f606ba067e064f062005f105b50579053d050104d20496045a041e03e203a6036a032e02ff02c30287024b021c01e001a40168012c00f000b40078003c0000) else (0x394147e60e5eb072f38397ec1b609bfb06d832f7c1b609bfb06f836f7c1b60cbdd06d826fec1ba0dbdd06d832f7c1ba0dbf706b825fdc1ae0c7df06b831fc81b40d606a024bcc127b6093f306deb824fcc1afb60d7ea067033019608a0257503681980cb045012ba4192089e906c83272418e089e9064831f641920c7d1064831f981ac0ce064031c10dca0c9b3051d5828e9c1474a0a3b3049cd824e5c1272a093cb055822eac13608b9b047822e3c11a08bc7053821f1c12e087a704b821f1c11e087c7044821e8c1274608b93045d1821e4c10f16087e6033f6073ee073ea073f606b015fb03681afb819c08fbc0ce047,0x78e07790764074f073a071806f606d406b20690066e064c062a060805e605c405a205660551053c0527051204fd04e8049f04560434041203f003ce03ac038a0341032c0317030202ed02d802c302ae0299028402620240021e01fc01da01b8019601740152013d0128011300fe00e900d400c000ac009800840063004200210000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x6f833c11f0007f83cc19e0be027c001fe0f306f02f80fd0007f83f41d60de06782fa000ff07583781b60cf05f7f03ec1d40d705d7803b41d40e406602b2000f107703a01a00b08003c41d60d005f02c015e08e0176f027803fc81de0e406782bc145fc0fc07c03c81e00e4051c001fa0fa07a03b01790007083781b00d00504001e20ec0740340161fe0f3077037817d7c09e00feb06782f81600af047022c05dbe0d704fdf02c015e0a304700ba6c07601f00e006e03201358010006102f01700a0020aa800a003001220050018008002200e0067803940e1ca0cf057824811fca0cf04f824811f7e07f02000fe07a03b013c07de40e106f835013e092d880e5e3819c09f7e01ca0bc058022c059a70ce60e5b803c010007d03881b80d004f026f4038b83a81cdd80bc05802b4147f80f807a83c81c80d4ec05802b41540a40467d02f81760b2055026bcc167f60f3f7079fa83cfec1d60abfb075832fbc1d60abfb07783afb41d60abfb07683afbc1da0ebf7073829fdc1ce0c7f7074839f9414bea0e5ed072f48397c81d40e6072028bcc147d60a3f3075f3828fcc1cfd60e7,0xd070ce50c9b0c510bfa0ba30b670b1e0ad40a630a4209f909a30959090f08c508890868080507e3079a074306ec06ba06630641060505c90565051c050404e10495047003ff03cd0391034802ff02b602a1028c027702620240021e01fc01da01b80196017401520130010e00f900e400cf00ba007e00690054003f002a00150000) else (0x2000f907903901c20de06e833c1400929601ec0d603c01800b40197403c01d40e406402a009402bf808003e81e80a004d02500f005a01d0064a80d403a01700ac04400a8d016807401e00d80480152e03700f806002f013003b3c15e0a2049023e000f107703a01c80d406782c3c41c80d4068833eb01500a5e407083501a20cfe406a034419e0918003901c20de06e035019e0a0db067832c1900868003901c20de06e035019e0a00306a027013009504900533015809c04682280199809c048023411400ccc056027012008d0067203501980c8a2049022810d1c01e008003a0130064b80fe04f01f00c005e02a007554027807c01e004fc04001f40e80610280134078030016808002200eeb06d82f81780bb055026afc08003f81cc09e03e8f02780bc03e01d808003e01d00768833c11fe60be05e02ec13403af005702000e206e036014007c03001780a801dbc0be050027c12c08e88011c060020008803000f0007883841b80d70504001c20dc06b831c14155009e0110078012aa00bc02200f00269c07281c40a204fddc6c502d015b7817c09f0007f83e81dc0de05f7903841be0d4067824aaa04b815c06e01f00c005e02d014803800955009e02f0078013c81e20ef072033c145fe0f206f835019e092ce04982400219c093003cd80e603e01c00dc04dca0ce049fe033812607ccf05f028012601ed8a093039ec4057024c05d3c09300f7e024010007d03d013c09a03c01800b404001d008803bf81bc0cf00078839019e0be05802bc12608efe04981fb9c19e0be05802bc10f5808a036012807803001680a803400e006002ffc1e40ef072033c1450007f83b81c80de06b82f81760a2,0x134a12cc127512111187113010d9108210460fe20fa60f840f480f0c0ea80e6c0dfb0db20d690d200cd70ca80c790c2f0bcb0b8c0ae80a920a4809d709b5096c08d5088c083507eb07a10762072306e406b20691064705fe0571053204e904a00471044f040503e303b403780353032102ff024e022d01bc019a015100ba00710000)) else (if page < 12 then (0xed474107801c3a183c00e1c0c1d40e607201a80cc064e8471707503980d4066e8470307503900d4064e8071707501aba11c0c1cc0e40330193a01c5c1cc066ba45a7051027804401eba45a9051008ae8169c144022ed20fe07c01f80f1dac1fc07eed60fc03e76a3a1f683a0f4038183900c9cf8e2fb141b40d602d015b771b141ac056d620da06a01680a9bb81b40d602d015b4e197f4d0320091a68ce7928c420b601b64a311e4805b00db25188417403ac90621c445f905700bb1117ef1002b805d880bf37e8ba20a80145fa2e9dfa05602a0058028bf00a80145fa2e882b00597e0ba3740b536a0b03698aff5f81140860050018009da41fc0fc03f01f3b583e00f1c08dda0e00306ef07001835883581a805602a6c406a03380a804ed6069b067013b2402e8075880168034bf00ac01671637683900c9b10d360d402a672324d54043001800955011400a00271819dc60276c507f03c80fc06402d015af80fc03e81cc0d805c01e7f03e81ec0cc06402b0150044012,0xbc00b8e0b690b100ac40a780a4609fa09c8097c094a091808d908b4088f0877085f082d081507d607a407650726070e06e906d1069f068706620630061805e605ce05a90591055f0547050804e304b10499048104690451040503c603a1036f034a030b02cc029a02750250022b01f901c701af017d014b0135011f00c6006f0000) else (0x27812c01f748aaa0a204f008803c0128003c41dc0ec072035019e0b00384001fa0f207883901a80cf05802880e1d00e2e06a03364807903b81c80cf05f02c0074036017008803dbb41e40e406a034419e07203801900c1928bf20ee06782f81600a204f00e806c02e00f5d004f008803d000770394160070ed674238185e025812a08e03c41da0e9072035010007f03e81ec0c803f01e00e807003001700b404001d00678833c17c0b005782a814c02e8003941a00b003869a2aa071c09e004e801c707203240c8056027c780bc03e010007c02c00ee80717051c001fa0fa0728373a11c0c1c806a0330193c81e00d406782f814007303800e806c02e00f74038b81c40de04f8003f41e80f207603981c20de06b035019c0c8050027c12401e8003f41e40e407083781a00a00490183a01c5c0de04f017f0308003f41e40e406a034018e07203801980c8047de050024c11c01eee06f02f81600af050027c11c02e00f4001dc0e506801c2000fd07903901c20de068033014009203074238b828c0d4066e406a03301900b405602a0088025c80b405602a008802400a0030012f607202d01580a8012ba81c80b405602a004ada07202d01580a8012af81c80b405602a004a5607202d01580a80128d81c80b405602a004a2a07202d01580a8012b4808802400a00300128e022009002800c0048d808802400a0030013a819807a03701b00d605c028013409402a0065c41d407a03701b00d604a0155f41d407a03701b00d604a0154bc1d407a03701b00d604a0154741cc07603701a00ce0460135c419806c02e014009a04a0065f419806c02e014009a04a00658419806c02e014009a04a00647419806c02e014009a04a0065fc19806c02e014009a04a0064bc19806c02e014009a04a00644419806c02e014009a04a0065a82bf8260031698130018b00092045021802400a0030012c015541240900090042bf1554124012ed473f07903c00e4070e820f207801c80e1da8e820f203976839f83c80e5d0c1e4072,0x171216f11698162715a9157714dd145d13c31391135411f711941157111810bf1068104310060fba0f230ee40e180d9a0d5b0cb40c780bfb0bbe0b330af40a850a1609cc0982093808ee08a4085a081007c6077c0732069b063705d3056f050b04a7044303df037b031702b3024f021d01f801920146011400c80089005700250000))) else (if page < 15 then (if page < 14 then (0x17e0bb057df82ec13fc20de06c0340162060e105082678414209fe10508246000ff07e8394177fe0bf05bff82fc15f0107f83e6020ff07eff82fc1770107f8387fc17e09f8083fc1e34004000f80780380180083101780b6e00f004001f40e206e02800b7880c405bc80dc053880a4023e4072029c405a029e2031014c081f40f30207f03ec081f40c30207d038e202f008c201d008f10188046020b9b9050df82e6e41635806c02e014009a04a01e00c005a02a0067702ec15e0ad04700bb24155017e0af030817009e0220100074018004c900bf05781840b804f011008003a00e00678833c17c0af055029805d10028011c040011006001f3c144092048823fb597402000f607701840be04f0117f83e81e20de06782f80fd2c035813405e02d00e80323805c010007402600cee05f02bc15a08e04580bb3019408e04581b00b805001800b403a0110070030014007880140052020008803801992017e0af02f017004402000e80380191002800bc04001100700333019409a047022c0d805001800b403a011006002800f5500dc05e02800bc04001f0088038018004c9013605b01d807c032013005ae8071c144092043019c024004b001c40c205e02e0140041700a003001680740340110077302e00ec05e02000e8068019e807803b01900bc05a02600747023405c02d00fc05e02000e804801800ae060f207503981c8064e8470307503981c8064c400ee06782f81600aa051024805dbb00b4056,0x10f110cf10ad1064104210200ffe0fc10f9f0f7d0f5a0f370f150ef20ed00ead0e560e360dd20db10d910d710d500d300d0f0ced0ccb0ca90c870c670c470c260c100bfb0be60bd10b470afe0a6409d70981092a08ee087b082507ce0784072e067006190599054204910404039e033802e1027f021d01bb013000e4009800250000) else (0x8101ec041fa0f9b1056824604063e20b1048f882c4153e20b1056c201f00ee101080771010c08086c415e0adb10578246fc16e0aff105882bff01d80dff01d807e0407ff8087f018fe03dfd05e82d6f41637a0bb056fe82f415bfa0bd05dd0827c1334209f048d88286f41430207f038c081c40c302079038df82dc13f7e0af04fdf8286fc1637e0bdfe03f01dff01f80dff80fc03f0207f030c0414301058c0417b0105fc041e20e18083e41c30107c83c6020fd070c041fa0f1be03f010007f03e81d00b803bf406a01de406a019e406e019f203901bfe03700ff901c8066100e8067f01b80bff01d80bff80fc05ff80bc03fc406202f,0x7bc07a707840762074d072b070906e706c706a60693067e065c063a061805f605d605b605a1058e057b056805460531050f04ed04cb04a904870472045d043b041903f703d503b3039e0389037403530332031102ef02d902c302ad029702740251022e020b01e80184016401440124010300e300c200a200820062004100210000)) else (if page < 16 then (0x15f81200100026d03581a80a3ed6100075836c1780ad02e813403bb101a804e026eb83500b404e026f282f00ba04d00e804f540ac04d8f02780bc02f010007c03400ee847030b803c01c808003881b00c805002780c3601700a004d02500bc0400110070033a11c5cb000c7056028c12408603601700a004d025011c07802f0168048019e20ee0740384123ac09a02f016808003a0130067883ac1a00b0057829811c02eaa811002800bc0400110060013f41f40f407603700f9e008003881b80d805c02801340940300064001fc0f206a01fc0e404f01800b403a0118003f81e40d403f81c80c804f01800b403a011e040d405081800b405602a008803dfc0e2050027813407803001680a80190007f03c81a807f03901900bc04f01800b403a01100700131117401fc0f206a033c15e0a004d01f805c02200f62006d833c1440a004d00b804401ed806482a414009904a006324155023c0fd06d82bc0bc02000f807402c00e0024001fa0f107703901a80d006382bc0e17003f81c40a004f02680c005b55025c11e037017806002f010007c01c004b801fc0e206e028013406002d9701fc09e03001780b401c00b9701fc0dc030017809801d7e07f01fc0e606e02f4001e40e106782f814009f04902380e006000f4441f807e03e81c40c805c028013c06002d00e8046000fe07e03c814007f03e818009e03e01800b403a011bf03f80fe07a03b01b80bdfc08003f81e40dc05e01f00f006e0300104f01780b803e01d808003e01d00700320007c03c01800a404001900880380199201740b601fc400a0030016807402200788014005a01d008803a000e106f037019e0918003841bc0d80678247b583f81f0081f2077039017c0af054828812408e0177e83e81d60e106d82b6e00f004001fc0e206c02780462005001800b403a01100758824ebc12609100f7e83c41dc0eb07402c23809c02e00ec04001f00e8033fc1f40f607703780fddc0be057829812208eee06782f815e0aa048df80fe07603701840bc01fb705782a815208e0177703ac17c0af054828812408e0175c82d4133e80b403be80ec03bf407a01d,0x1859182717f817851753171716ce16ac164815ae1532143d1401139f133c12d6128d1203117810e0106d0ff10f320e8b0e180dc20d1b0c9d0c390bac0b480ae40a8d0a4309ab0906085407fd077306f60679064705f005a6055c051204e00463041a03b6035f034a031b02d2026e022501dc0193013c00f300830061004100210000) else (if page < 17 then (0x17e02000fe07902b01440a0048013c06002200e8012000f207503901b40d606a033c19207203801900b4056c900ff05f81840b804f017808804001d00675835819e09c02d015809a02f0110074019d041f80f207802000e407103701a80cc05a02b014009a030011008003a00ce820fe07e03c81e0080038013c09a02f00edd00b003c81c00de06d835019e0be0510280100079038818409e04d011008003bdac2020f2072038019e0a204901c40d406602d015809a02f011008003a00ced60fc04001e80e8071037014009a03000edd007f03f01c00de06782f81440a004e024810007e039818409e04d017808804001d0065f81fc07f03d01d80e204f017df01f807d03d01d00e204d00ec001fe0eb070836c1ac0d406781dbb59c082fc10007f03c81c80e106f034012407303701680ac04f02680bc04510027813405e0200088032000ff07883ac1bc0db06b035019e0c9afc100079038419e093027808403a004ed617c07e01e80e807102e013403bd0cbf010007583501a00cf04981cc0e004d00edd0075836c1a80cf04e013404402100e8032bf03f81d60e006a033c12407303881b80c004d01780800197e02000eb070035019e0c905801cc0e006002e0076fc04001fc0f107703ac1a80cf05801f80e6070030813409401d0064001f20f107703901a80cf06482c3401920ad051028012409104700433c14409f049023e000fd07d03c81d80e006d03581a80cc04e01f00e605c01676b07f01d80dc061027813405e01d9c03381680ac04d017808803a00ce825f808083c81460720368137f81f80f807903c01d40e60726ed07903a81cc0e4070035817c0bc04f015809e04d017808804001d00671c19e0c9ea06b03380ce05a02b0136000fd07a03b01b60bc03e6781c40dc06c030817009e04d01780800193c09c03901840b4056027813407c022010007c03a00e006001a780bc05c01f008003e01d00980380190007883ac1a80cf05802b77783c01d60e003901780a004d00e804c019bbc2020eb03901c00c8060ed664808e04001fe0ee075837819e0be04e013403e01d0066ed07f03ac1c0072032017c09e01f96047015809c02680ec06002f016807c03a00cba00f206d835019e0be050023811602200f79035019e0be050027c134092047007a000f107583a01a80cf0585c01e007903881b80ce0500185800e2061028013c09a02000f80774017a0910458223401600a0048822c111d40e6072035812005a02b0134044010f207503981c80d6048015809a010b4e0e406b834019e0a204e01c80e006002e01680ac04d01176b37785c42020ff038814009a04a00e8032c007f030814009e04d0100076000ff072035c19e0be05b828a000ff075836c19e0be8e01c80b4056027813409602201000740180068003c81e20e406a033c1920b0054828b4e169c1ca022ed614008003c81e20e406a033c1920b005100f80700300100077a085c01e40f004001c80dc06802800c32418e0b805802a414c028,0x2201215a20a8201b1f911e9c1e0f1d0d1c181b8b1a6f1a0b19a71936184117ea176c16ec167915df1552149113ea130f129e122e11f2113310c010500fea0f870e9f0e7c0e260dcf0d450c7a0bfd0ba60b190ac009ff098c08f4086707ea0793072f06be0682063905bc054c048b03fe039a033602ec025401d601a400d600560000) else (0x1d04e2e6c532417e0ba05a62bf04001e80ea07303941c20de06d83581a80cf05202480e406602d015809a02f0110074019f40e206e035814009a03000e8033fc1fa0f407603841b77e0afc100072838419e09203801ac0b405602680bc03a00ce406b033c13805a02b013405e02200e80338b83f01e40f004e02000e407103701a80cc05a02b014009a03c018008803a00cfc07803a81c80da06b024810007103701980b4056027813406001d00671707e03c81e008003901c40dc06a03301680ac05002680c004402000e80338183c01c807203801980c9dacb0010007f03901c20de06802480e6071027813405e02000e8033b584001fe0fc077039c1bc0db03d01d00e206e028013406001d8003fc1dc0e7070837819209303c01cffc1c20de04f824e000e7072034019e0c904981cc0e10007703841bc0db068033c18c0a20490246bf03841a00cf06482b41440920080012f01600ad0550290119c08afc0e105082480fe06e02d015809e04d017808804000c8003fc1fa0ee07203841bc0db0684001fc0f207503981c80e106b028413807f039015809e04d0178074019fc0fc03f81f40f406e036017009e04d02500f807800cafc092035813c09a03e01780b404001d0064001fa0fa07a03c415bac0b8050026812806002f0168074019c00d606782700b405602680bc04401d00676b2bf15502020ff07803941c009c039818409a02f0100074019c5cbf010107503941a80cf04e02480e4066030813405e02201000740197c07e03940e606102e00f2fc15f82000e506782480e006b030813405e02000e8032000e506782c00e10107903901c00cf03901c40d406602d015809a02f011008003a00ced25a607f03f41ea0e006f02f813e09a04702000fc07303081700a0030010007401c00cba00a204f02480e2061027813405e02201000740259e07f03901c40cc06102d015809e04d017808804001d00674037683901c00cf038819809e04d017808003a00ce8210107f83801a80cf04e01cc0e004f02680bc04001d0067f039818409e04d017808003b5f82020f207883a81ce0e406a033c14409203801700a004d02500bc04000ce8210107903901c009c03901c00b4056027813405e02201000740190107f83c81c80e004e01c80e006602d015809e04d01000740197e02000fe07903c41ce0e406a033c1920a201100740090007f03f41e40f1072038019e07f03901c00dc06602e01680ac04d01f008804001d00674238184001fc0fd07903c41c80e006781fc0e006602e01680ac04d011008003a00c,0x1d251ba11b321ae91a28199e189c17b716c21669158e14c0144214061395130a128a12411180110f10290f780eeb0ea10e250d9b0ccd0be50b8e0ada0a9d09c408a808010743069c05db0579048403a902dd0229010f0000))))))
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
noncomputable def rootMask (i : Nat) : Nat := if i<4728 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000008000000000000000000020000000000000000000000000000001000000000000000000010000000001000000000040000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010010046248508000000000100004000000040040044020000000800420001000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4729 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4729 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4729 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4729 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4729 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4729 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4729 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4729 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4729 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4729 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4729 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4729 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4729 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4729 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4729 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4729 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4729 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 43, refAt (1088+i.val)<4729 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1131) : refAt i<4729 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4729, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1131) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4729, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1131
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x357835680d5e06ae03ed83a480fb60dca019a81cec090c073b045701cec0b74073b06c501cec1c2c073b077101cec1dbc073b032101cec0d24073b035301cec1ab4073b017f01cec1b940331031d83f980c760ada031d822a80c760fee031d812180c76056a031d81ef80c7604ee031d824080c760812031d820680c7605d6031d82ab80c7607c6031d81f280c76073a031d82c780c760b9e031d82c880c760a62031d81e380c760b42031d82f980c760136031d82f180c760bca031d83c080c760d96031d809680c760262031d809e80c7610c6031d805c80c76011a031d82bc80c760c3e031d817e80c760512031d83bb80c760ee6031c81efc02a407bf00ab01d840e760b8a039d82de80e760ada039d80f480e76073a03df839b80f7e10f6085481cec1714073b05bd01cec16c4073b027701cec1224073b024301cec0c2c073b045701cec1404073b06a901cec1664073b04a701cec1a34073b020f01cec0074073b084d033740ad6091202b5827c80ad605d202b5839b80ad60dd202b5837280ad60cf202b581ce80ad6075a02b581ab80ad60ede02b5805480ad6001a02b5805781eca042301370108c090c0423030b0108c1a04042303e50108c164c042307f30108c0bac042305570108c1fdc042304550108c114c042308470108c0844056b03df015ac0fb4056b0529015ac0a5c056b027d015ac0b14056b0793015ac1ba4056b0307015a414a6010605298185814a60d02052981f2814a60b26052983f9814a607c605298175814a60d0e052982f8814a6078e052982d1814a60c0e05298302814a60a62052983b7814a601520529804d814a60bca052982c8814a60f0205298069814a60d96052982e7814a60c3e052982c7814a602560529843d814a6060e06a881f6c115407db060101f6c090c07db030b01f6c19dc07db05f901f6c181c07db029701f6c09f407db056d01f6c095c07db02c501f6c1cdc050d03df812180f7e0d0203df81f280f7e0b2603df83f980f7e0fee03df822a80f7e07be03ed829480fb601d603ec8294c090c0a53030b0294c1fcc0a5307f70294c11540a5306810294c0f8c0a5303e50294c12140a5302970294c09f40a5302c50294c1cdc0a5306790294c23140a5303c70294c168c0a5305310294c1dbc0a5300a90294c21ec0a5305910294c173c0b1d03ed804180fb6061603ed834080fb607ca03ed82c980fb60fe603ed81f180fb605d603ed834380fb60be203ed81e380fb60b4603ed830380fb60a6203ed83b780fb6015203ed804d80fb60ada03ed813880fb60b2203ed82e780fb60b1e03ed82e280fb610f603ed82de80fb60d5203ed818380fb6055203ed82cc80fb6009603ed831580fb605fa03ed806a80fb6051203ed83b98165207bf045501efc180407bf024301efc0c2c07bf067701efc17e407bf064501efc181c07bf029701efc09f407bf067901efc1cdc05890211809b8084608aa0211830080846048602118185808460d02021181f2808460b26021183f9808460fee021184238084607c6021182408084609120211817d8084604ee021182f8808460be602118321808460c0e021181e3808460b46021181ec8084607ba021181ef808460a62021183b7808460152021182c880846004a021182e78084600e6021182c78084610f602118280808460d5202118407808460b3202118183808460f5e021183c1801b2026f0847009bc1fcc026f03e3009bc0f94026f059f009bc0f14026f0879009bc2294026f08cd009bc11e4026f047d009bc1244026f0495009bc1314026f04bf009bc201c026f05db009bc14c4026f058f009bc16ac026f045b009bc0f1c026f05c5009bc0f24026f05bd009bc16c4026f01370108c0c34042307290108c1c9c042306e70108c1c74042307230108c1614042304cf0108c0394042300450108c0fdc042303fb0108c182c042305f90108c209c0bc500458072801160e02004582f8801160c0200458302801160bf2004582f28011601a200458469801160f020045805580116023e004581f6801160256004583138011605c2004580228084603820594809bc0f8c026f07f3009bc167c026f03c5009bc12fc026f058f009bc1714026f05bd009bc16c4026f04c5009bc14c4026f03c7009bc0f24026f05db009bc08bc026f045b009bc201c026f05ab009bc11e4026f03e7009bc2354026f040d009bc0fdc026f03fb009bc102c026f060b009bc17e4026f05e3009bc236c026f03b9009bc1c14026f01370108c1c04042300e50108c1d0c042308270108c051c042302270108c052c042307a90108c0c8c042306c50108c0294042305350268404de0e0a01378204804de081a01378117804de092201378247804de05ea01378171804de099e0137844d804de042201378147804de05ca013783a3804de0eee013783ba804de0ee60137817f804de04a201378191804de06ea013781be804de05e201378113804de0a6a013783c2804de0a52013781db804de026e08dd8366804b211b70409046dc103411b7022f046dc116c11b70493046dc124411b7047f046dc10fc11b703e7046dc234411b703b7046dc235c11b70701046dc21a411b70131046dc209c11b702ff046dc039c11b70587046dc0c4411b7030f046dc07d411b70563046dc163411b708d9046dc0c8c11b706c5029e423660d5a08d9810980832104f03b70413c1024104f040d0413c21a4104f01370413c1b24104f07010413c116c104f047f0413c11f4104f03e70413c21bc104f009d0413c0294104f05870413c0c8c104f03110413c0c3c104f06ad0413c1bd4104f01f50413c1554104f058d0413c0f4c104f03cd0413c15cc104f02e90413c1c0c104d08d782488235e091e08d782678235e042208d7813880a3a11ab03e3046ac1fcc11ab059f046ac0f1411ab04bf046ac163c11ab05c5046ac16f411ab05b1046ac11e411ab04c5046ac14c411ab03c7046ac0f2411ab05f1046ac176c11ab022f046ac116c11ab0807046ac16ac11ab0495046ac124c11a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa900b5c14c402d7059100b5c173c02d7058f00b5c171402d7087b00b5c16f402d706a900b5c0b1402d705b100b5c0aa402d7029300b5c119402d7029b00b5c16bc02d7036500b5c169402d7036300b5c1ebc02d705ad00b5c1a3402d7001d00b5c007c02d7071100b5c183c02d702d900b5c0d3402d7003f00b5c065c02d7016b018ec135c063b031b018ec01ac10c502b5810880ad6081202b5820680ad6026e02b5812180ad60fe602b583fb80ad608ae02b5822a80ad6108e02b5824480ad6056a031d81ef80c76073a031d818e80d5e075a035781dd80d5e0136035783c080d5e0d960357809680d5e02620357809980d5e027a0357843180d5e00460357805c80d5e064a0357816c80d5e015e) (ReplayFast.packedGroup 2 0x2d7027100b5c103c02d7040b00b5c0fec02d703f700b5c090c02d7030b00b5c1a0402d703e500b5c164c02d707f300b5c1fdc02d7045700b5c115402d703e300b5c0f9c02d7048d00b5c1a1c02d705f900b5c105402d7041900b5c0da402d703c700b5c178c02d7))))
def a0 : List (Nat × Nat) := [(34,0x1c5cbf00fc07903b01d40e605e02c014808003f81c80e206602680bc03a00c), (155,0x1ac0cf04e01680ac04d017808803a00c), (181,0x8003fc1fa0f107503981c80e006b833c0e606602d015809a02f011008003a00c), (264,0x4001fe0e4070033c13807203801680ac04d017808803a00c), (346,0x4001fe0eb072038019e09c03801680ac04d017808803a00c), (462,0x7f83801ae0cf05101cc04201d), (495,0x1f80e0039817409a01d), (1131,0x2000ff072838419e070), (1132,0xee070837819e0ca051024812204e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10381528040e05d2010383748040e0dca010383c98040e0b32010381a98040e0526010383c18040e003a010381d78040e0d1a010380368040e0e7e010381fa8040e020600f68232c04dc08cb02b50232c122408cb039d0232c09dc08cb03fb0232c0fdc08cb02430232c0c2c08cb07f30232c1fdc08cb016b0232c039c08cb04570232c114c08cb08470232c0f8c08cb03e50232c0bac08cb00a90232c20e408cb022d0232c0bf408cb00d70232c105408cb05e50232c178c08cb065b0232c0f1c08cb05310232c164408cb05cf0232c163c08cb05c50232c21ec08cb05bd0232c0b1408cb05010232c16c408cb04650312c0e7c0c4b08950312c1a340c4b02db0312c21340c4b02d900cb4105609f204158152810560e6a02ba815ac05ac056b0137015ac1154056b0847015ac1804056b02b5020ac10540c4b076f01f641056048604158185810560fe6041583fb8105601ce041583808105608aa04158171810560d02041581f18105607ca041582d0810560b4604158298810560d0e0415832d810560b220415814b8105604fa04158068810560106041582e781056058a041583c9810560b1e04158174810560dd20415837281056060e041582e2810560b32041582de810560096041582d8810560c4a0415802d81056001a066e81f6c090c07db030b01f6c1fcc07db07f701f6c039c07db068101f6c0f9407db059301f6c115407db03e301f6c02a407db083901f6c034407db065b01f6c191407db05f901f6c0f1c07db050301f6c0a5c07db053101f6c0b1407db059101f6c21ec07db05cf02c740ad6026e02b5822a80ad60c0202b5812180ad60fe602b583fb80ad602d602b5804e80ad601ce02b5838080ad6060202b5834080ad607ca02b582c980ad608a602b5842380ad605d602b5824080ad605f602b582f880ad60be602b582d180ad60ede02b5805480ad60e8202b5841c80ad6045a02b5843b80ad605fa02b5806b80ad609f202b5815280ad60e6a02ba80b5c1fcc02d7013700b5c1fdc02d7045500b5c0bac02d7016b015ac0ad407db041501f6c14a407db048d01f6c0fb4101f026f0407c0eb4101f03bd0407c1dbc1119052981b4814a606de052983b782232082b07f3020ac1fdc082b0489020ac0fb4082b03df020ac135c082b076f020ac1fcc082b07f7020ac0f7c082b04d7020ac1224082b03e3020ac0c74082b0591020ac173c082b058f020ac1714082b05bd020ac16c4082b05eb020ac16ac082b088d020ac1054077904d782048135e081a04d781d88135e076604d783c08135e0d9a04d780968135e0e0a04d780ad81522082b026b020ac0f7c082b0409020ac1034082b03e7020ac026c082b088d020ac0f04082b0781020ac1b2c082b012d020ac04c4082b013d020ac218c082b00b9020ac1ffc082b008d020ac1ddc10a503ed822a80fb60fe603ed81f6810560d8a041583b781056075a04158190810560eee067881f6c1fcc07db07f701f6c115407db03e301f6c0f9c07db031d01f6c164407db05cf01f6c163c07db05c501f6c16f407db03bb01f6c0eb407db088d01de40eee0cf203bb817280eee0e8e03bb83bb80eee0ee6087e818ec1fcc063b07f7018ec1154063b03e5018ec14c4063b0585018ec22340b4102b580b580ad60d0202b581f280ad60b2602b582ee80ad60fe602b5809b80ad60fee02b5822a80ad6108e02b5817580ad6042202b5818e80ad60ede02b5805480ad6056a03bb81ab80eee04de03bb830380eee0c1203bb832880eee0cee03bb82f380eee0bca03bb804180eee0e0a03bb83c080eee01a603bb808f822b204df05570137c15b404df02570137c09bc0777028701ddc0a3c0777077301ddc0bf404c90357830080d5e0be2035782fc80d5e0c0a0357804180d5e01d6035782f380d5e0bca0357838280d5e0f020357806980d5e023e08ac818ec1fcc063b02eb018ec155c063b0681018ec0f8c063b03e5018ec0f9c063b05a1018ec168c063b0531018ec1a1c063b08c5018ec1644063b0485018ec2214063b05cf018ec16f4063b058f02e240ad60d0202b581f280ad60b2602b582ee80ad605d602b5815a80c76118a031d830380c760c12031d82d180c760ca2031d833b80c760bce031d805480c760136031d804180c760e0a031d839680c76015a031d840880c7602ae031d830e80c76080a0144815ac1804056b07f3015ac0bac056b0557015ac0f8c056b03e5015ac0f9c056b02b5018ec1214063b0885018ec16f4063b05c5018ec163c063b05cf018ec1644063b0531018ec1614063b03c7018ec1684063b00a9044040ad60c0202b5834080ad607ca02b582c980ad60d0e02b582f880ad60bf202b582d180ad60c0a02b5807580ad6015202b582f380ad60e0a08828108c1154042306010108c1a04042303e50108c164c042307f30108c1fdc042303e30108c1204042302fb0108c17c4042305f30108c190c042306050108c168c042303d90108c0f74042305e70108c1dbc042300a90108c026c042300250108c02f41021016b83f9805ae05d6016b82ab805ae026e016b83fb805ae08aa016b8423805ae0486016b8108805ae056a016b818e805ae0ada016b8138805ae02d6035781b180d5e091a035781b480d5e0ede035681b1c0c2c06c7029701b1c095c06c702c501b1c1cdc050d035781ef80d5e08120357820680d5e05d6035781b480d5e06da0357804d80d5e0f020357836580d5e025a0357809880d5e027a0357843180d5e01720357818d80d5e011a035783bb80d5e0c3e0357817e80a22063b03fb018ec090c063b030b018ec1a04063b03e5018ec164c063b07f3018ec1fdc063b0455018ec0f8c063b03ad018ec17f4063b036b018ec1dbc063b00a9018ec196c063b05f9018ec140c063b03c7018ec0a5c063b0531018ec0b14063b0591018ec21ec063b05cf02c7405ae08aa016b83f9805ae063a016b8246805ae02d6035783b780da2063b0271018ec090c063b030b018ec1154063b0485018ec0a5c063b0679018ec1cdc0589) (ReplayFast.packedGroup 3 0x7d82d8801f60b7a007d82e3801f60b9a007d83c1801f60d1a007d800e801f6003e007d833e801f60bde007d8269801f60a4e007d801f801f60ae6007d803e8030e00c600c3806180ebe0dc203af801080ebe016e03af836c80ebe0e2603af816a80ebe05de03af82dd80ebe0f9e06108081c0ad4020704090081c1034020707f30081c04dc020707f70081c05ac0207009d0081c039c020707010081c211c020706810081c0f8c020703e50081c1204020704650081c1684020705a30081c14c4020705f30081c1644020705e30081c173c0207058f0081c040c075f05e501d7c1b2410dd010382448040e073a0103813b8040e081e010382068040e0486010381858040e0e02010381808040e09f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d82e5801f60b82007d82dc801f608ae007d822a801f607ce007d8246801f60a06007d814b801f6058a007d8174801f60e72007d8374801f60dca007d8378801f6112a) (ReplayFast.packedGroup 0 0x7d83a0801f60152007d81fb801f60486007d8185801f6013a007d8073801f60e02))))
def a1 : List (Nat × Nat) := [(62,0x64a08003fc1d40e4070035c19e0c905102700e6071030813c09a02f011008003a00c), (129,0x2000ff07583901c00cf04e01680ac04d017808803a00c), (181,0x100072038019e09c03801680ac04d017808803a00c), (264,0x1fc0eb07203801ae09c03901980b4056026808803a00c), (311,0x2000fc07883a81ce0e406a033c198070), (346,0x2000ff072038019e09c03901680ac04d017808803a00c), (398,0x1b141fc0e006b81cc0b405602680bc04001d), (427,0xe2e0fe07e03c81d40e603901980b804f02680bc03a00c), (433,0x2000ff07883b81ce0de06b8340192070), (477,0x17e02000fe07e83c81e20e406a033c144070027808803a004), (502,0xe8410007f83a81c80d706781c40cc06102d015809a02f011008003a00c), (522,0x10007f83f41d80eb06f037019e07c), (619,0xfe07e03800e606002e013c05e01d), (660,0x7f0380146073027813405e01d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x611003bc136c00ef084d003bc05fc03310049842380126026e0049801f8012604220049800c80126061a004983408012607ca004982c9801260bba004983f9801260fee0049822b8012608aa004981f18012605d600498024801de1112007782ef801de0cbe00778328801de0be20077833b801de078e007782d1801de010600778298801de01520077804d801de0b22007782e7801de0b1e007782e2801de0b7a007782d8801de0bd6007782d5801de111600778304801de0bce00778382801de015a00778408801de02ae0077830e801de080a0144801fc04dc007f003f003bc01dc00fb076f003ec0da4073900778423801de0d02007781f2801de0b260077801f801de07f60077833b801de003200778375801de07be00778204801de07ee00778206801de026e00778121801de0e5600778392801de061a007783f9801de0fee0077822b801de07c600778447801de0e0200778073801de013a00778437801de0bc600778322801de0cb6007781e3801de0b4600778298801de0b22007782e7801de0b1e007782e2801de0b7a007782d8801de112a0077816d801de109a007780cd801de03320077816c801de030200778346801de0aaa007780c681662007f0019001fc1bac007f06e3001fc1fcc007f0137001fc1fdc007f0455001fc211c007f0681001fc0f94007f0601001fc00fc00ef076d003bc1dbc00ef05a3003bc177c00ef08c5003bc196c00ef0605003bc039c00ef009d003bc234c0bc9003f800c800fe0dd6003f83f9800fe026e003f83fb800fe08aa003f8423800fe0d02003f8443800fe1122003f8380800fe1132003f8073800fe013a003f8302800fe11a605e4800cc1fcc003302eb000cc155c00330137000cc1fdc00330457000cc0064007f0077001fc14a4007f003f003ec0b7400fb06c5003ec1c2c00fb0771003ec1dbc00fb0321003ec0d2400fb0353003ec1ab400fb015d003ec087c00fb017f003ec062400fb04db003ec1af40a7d003f8423800fe0d02003f81f2800fe0b26003f803b800fe07f6003f833b800fe0bc2003f83f9800fe026e003f83fb800fe0032003f8294800fe0816003f81fb800fe081a003f80b5800fe013a003f8073800fe0e02003f8175800fe0aae003f822b800fe07c6003f81f3800fe063a003f82c8800fe0b9e003f82c7800fe0b8a003f82de800fe0b62003f82f5800fe0b56003f8305800fe0a4e003f801f801f600fa00c381d98030e10d600c380a78030e029600c380a88030e02b200c384318030e0f8a00c381908030e06f600c382b38030e0d5a00c384278030e0e9200c381a98030e016607c6803ec0f9c00fb0457003ec0fdc00fb0529003ec17ac00fb05ab003ec182c00fb0527003ec027400fb00e7003ec1c0400fb0453003ec0bac00fb00a9003ec223400fb0741003ec20e400fb0895003ec08b400fb02fd003ec036400fb00d7003ec136c00fb084d003ec0dfc00fb05a7003ec1d3c00fb02b9003ec0aec00fb04f5003ec1bf400fb0897003ec063400fb01dd003ec155400fb0181003ec14fc00fb0747003ec1d2400fb055b00df400fe07ce003f822b800fe07ee003f8294800fe0bd6003f82d5800fe0c16003f8293800fe013a003f8073800fe0e02003f8175800fe0aae003f80f4800fe08a6003f8171800fe10ae003f8054800fe111a003f83a0800fe1072003f844a800fe045a003f817e800fe01b2003f806b800fe09b6003f8426800fe06fe003f82d3800fe0e9e003f815c800fe0576003f8251800fe094e003f8156800fe041e003f81d0800fe0ace003f8383800fe0d1a003f83ff800fe05b2003f800f800fe10c6003f844b800fe09a6003f8030800fe0e7a003f802c800fe007e0394803bc006400ef07f3003bc04dc00ef07f7003bc05ac00ef009d003bc039c00ef0701003bc0c0400ef02eb003bc155c00ef0457003bc115400ef0847003bc1a0400ef03e3003bc0f9400ef03e7003bc180400ef0211003bc012400ef02dd003bc1dac00ef06c5003bc1dc400ef076f003bc168400ef05a3003bc14c400ef0687003bc196c00ef0591003bc121400ef00d1003bc173c00ef00f7003bc163c00ef0101003bc171400ef06a7003bc16f400ef0595003bc16c400ef05eb003bc19bc00ef05ab003bc213400ef07ff003bc159c109d0049830080126013a00498073801260e0200498180801260fe600498175801260aae00498171801260d02004981f18012607ca004981f380126112200498302801260bce00498382801261126004983a1801260b42004982d1801260a6200498343801260cb6004982c880126090a00498068801260b9e0049807b801260b1e0049807e8012602b200498080801260b8a00498431801260d4e004982de801260b2a004982d8801260bd6004982d5801260ffe004982b3801260d5a00498427801260e920049833780126001a00498059801260a82004982038051200330137000cc0ad4003300190024c1dbc0093036901ce4006602060019815a80066081e001981fb80066081a0019809b80066048600198185800660fe6001983fb8006602d600198073800660e020019822b8006608aa00198171800660d02001981f18006607ca001981f38006600fa001982d0800660b46001981b4800660a6200198343800660a06001982c880066052e001982e780066058a001982c78006605d200198374800660dca00198378800660b8a001982cc8006606a6001982e4800660b7a001983c180066001a0019800e800660b6200198036800660bd60019803a8006600ee001982d58006600660019802d800660c160019800c80126009204d2803ec040c00fb02b5003ec1fcc00fb0137003ec1fdc00fb016b003ec039c00fb02eb003ec155c00fb03e3003ec114c00fb05d7003ec0f1400fb05d3003ec0f0c00fb0847003ec02a400fb0839003ec0fb400fb02fd003ec036400fb00d7003ec178c00fb05e5003ec01f4018704190061c10ec018704370061c0d740187074f0061c0704018701bd0061c1dec0ab5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x529003bc0fdc00ef072b003bc1c9400ef030d003bc115c00ef00a9003bc223400ef0077003ec1c6c00fb03bd003ec225400fb02db003ec136c00fb084d003ec066c00fb0199003ec0b6400fb0181003ec1a3400fb0555003ec06340b3100778446801de013600778054801de0a5200778204801de081a007781e0801de10da007783c0801de025a00778179801de027a04d48024c00640093072b0024c1c94009301370024c115c009304550024c211c009306810024c1fcc009303e30024c0f94009306010024c012400ef070b003bc1dc400ef076f003bc168400ef05a3003bc14c400ef05f3003bc164400ef0485003bc173c00ef058f003bc171400ef05bd003bc16c400ef05eb003bc19bc00ef) (ReplayFast.packedGroup 2 0x3f83f9800fe026e003f83fb800fe007e00778024801de0a52007781fd801de00320077822b801de08aa00778423801de0d02007781f1801de07ca0077818e801de0b22007782e7801de0b1e0077803b801f60b46007d832d801f60bc6007d8438801f60bfa007d838d801f607be04d6803bc171400ef05bd003bc16c400ef))))
def a2 : List (Nat × Nat) := [(12,0x8003901c00cf04e01680ac04d017808803a00c), (31,0x72038019e09c02d015809a02f011008003a00c), (36,0x72038019e09c03901680ac04d017808803a00c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8024800f60b32003d801e8012e0ed6004b83628012e0fbe004b83ff8012e05e207a88024c1314009304930024c1244009303e50024c1d34009306f30024c0ae4009305850024c0bc40093074300ae400f601d6003d8041800f605d6003d8383800f60096003d8455800f60b2a003d83a7800f60572003d8273800f605e2003d8183818aa002701370009c0064002702350009c0bd4002703e30009c1fcc002704530009c175c002703c50009c174c002703c30009c172c002705c10009c16e4002707f70009c115c002704550009c211c002702e30009c0f94002703e70009c0bac002705570009c15a40027021b0009c1bec002700c30009c093c002707a70009c0954002707450009c1ce4002702dd0009c1bdc002706f90009c0bc40027007d0009c0124002703f70009c0fec002704090009c103c002700550009c05ac002705ed0009c16b4002700f90009c1c04002700e70009c0274002708c30009c178c0027065b0009c0f1c002707d90009c14c4002707030009c0034002705910009c173c0027058f0009c1714002705bd0009c16c4002705eb0009c16ac002706110009c22cc002707ff0009c182c002708630009c1a5c002700610009c019c0027008d0009c01640027005b0009c1fb4002702e10009c0bf4002700d90009c0dfc002701c10009c06fc0027055b0009c0b3c002704d30009c00f4002705b50009c067c002703910009c1c5c002707150009c004c00c900f983f9803e60ad200f980b5803e60cf200f880b5c0fec02d7068100b5c0f9402d7059300b5c121402d7048900b5c191402d7036f00b5c0c6c02d7068700b5c178c02d700ed00b5c218c02d7014b0432403e60d0200f981f2803e60b2600f981fd803e60cee00f981de803e60bfa00f98192803e60bfe00f98076803e60cb600f98431803e602960864802ac0bac00ab04f9002ac00ec00ab0419002ac10ec00ab0437002ac10f400ab031b002ac0d3400ab055b002ac1b1c00ab0863002ac22d400ab0029002ac015401f3035d007cc20a401f30365007cc0aa403c900c3817a8030e0e5600c3838e8030e04a6007d8178808aa009301370024c1154009306010024c0064009307f30024c0bac009305570024c086c009305690024c1a04009303e50024c164c009302350024c0bd4009307f70024c211c009303e30024c093c009302550024c1afc009306f70024c0bc400930049003ec030c00fb007d007cc1c0401f300e7007cc040c01f3048d007cc03e402d7074300b5c057402d7064300b5c196c02d703dd00b5c0f6c02d706a500b5c1f6402d7003700b5c003402d700b3001840576013a015d8180805760106015d806881f7a01f3009d007cc0c0401f30455007cc177401f30603007cc0bac01f305e7007cc181401f30677007cc020c01f300d1007cc1f7c01f30621007cc03e402bb073f00aec0be402bb05e900aec0a540541010383008040e0d02010381f28040e0b26010383f98040e07c6010382408040e05f6010382f88040e0be6010383218040e0c0a010383ec8040e07ba010383528040e0bce010383818040e001a010380598040e006e002c8061c0124018701370061c0064018702350061c1fcc018705690061c0bac018705570061c086c018702f50061c0954018702f10061c093c018706f70061c1ce4018707450061c1154018706010061c1a04018703e50061c164c018707f70061c115c018704530061c211c018703e30061c1064018704850061c10ec0187043d0061c197c018705f30061c1814018703c70061c1f64018705e70061c14c4018707030061c0034018700b30061c1644018707b30061c173c0187058f0061c1664018701e70061c0b640329007d811a801f60fe6007d82b4801f605d6007d82ab801f60436007d817a801f604aa007d8229801f605e2007d8115801f6049e007d837d801f60d02007d81f2801f60b26007d82ee801f60fee007d822b801f608aa007d833c801f6102a007d8462801f60c0e007d8304801f60b56007d8328801f6116605e6803bc120400ef0489003bc17c400ef0679030340126026e0049800c80126046a004983f9801260ad200498175801260aae0049810d8012605ea0049812a8012608a60049817880126045600498127801260e72004983a2801260f4e0049822a801260c020049837d801260d02004981f2801260b26004983fb80126108e004981f18012609f20049801d801260832004982428012608760049821b801260cbe004982ad801260be60049845a801260fb20049800680126007e00498322801260e020049804e8012601a20049804180126114e004983f680c62007f030b001fc181c007f0271001fc1aa4007f02b70144400ee0616003b822a800ee0a06003b8246800ee052e02c4800cc0f8c003307f3000cc04dc00330453000cc175c003303c5000cc1fdc00330457000cc115400330847000cc0bac00330019001dc11e40077047b001dc1314007704bf001dc201c00770531001dc163c007705ab001dc0f1c007705a1001dc1714007703c9001dc1dbc007700a9001dc16f40077022d001dc00fc007703f7001dc0fec0077031d001dc182c007705f9001dc21ec007705e3001dc00ec009306e30451400ee0ede003b8446800ee0812003b8206800ee0136003b8054800ee0926003b8248800ee0076004983808012601ce0049841c801260e820049806c8012601ae004984378012606fa004983a780ae200770243001dc133c0077089b001dc09c400770777001dc1dd4007702c5001dc0c8c00770375001dc0a4c0077029b001dc218c007703b5001dc0e4c0077006b001dc1b5400770709001dc00ec0a39003f8054800fe0ede003f823d800fe08f2003f8300800fe1142003f82fc800fe113a003f8075800fe01a20838800cc04dc003307f3000cc0bac00330557000cc0064007f072b001fc1b04007f0049001fc00fc00ef06c5003bc1c2c00ef0771003bc1dbc00ef0321003bc0d2400ef0353003bc057400ef021f003bc05fc0311) (ReplayFast.packedGroup 3 0x4b8364821ba0093040f0024c10340093039b0024c1e0c009307070024c01240097068d0025c01b4009702f10025c01c4009707a90025c218c06450049816c80126003a004981aa8012609960049837b801260dca019a801ec11e4007b04c5001ec14c4007b03c7001ec0f24007b05f1001ec12fc007b058f001ec1714007b05bd001ec1254007b0491001ec11ec007b03e5001ec1804007b0605001ec17e4007b003d0024c0c34009307290024c1c9c009306e70024c1c74009307230024c21d40093004502c2400f601d6003d8041800f6097e003d82c7800f60b8a003d82de800f60926003d8248800f608f6003d81f3800f6119e003d8180800f60e02003d8299800f601a2003d8469800f60bca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x558299801560e8600558435801560296005580a88015602b200558431801560aa2005583e4801560646005581708015606fa005583bd801560382005583a7821ba0097047f0025c133c0097089b0025c0b94009707470025c1ddc00970773043f401260812004982068012611ae004983808012601ce00498299801260092004b83798012e076e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4982938012608160049820480126081a0049825f801260b1e004982e2801260b7a0049824a801260922004980248012e0772004b83828012e01da004b8025801560e02) (ReplayFast.packedGroup 0 0x12607ce00498403801260b56004981fb801260c16))))))
def a3 : List (Nat × Nat) := [(9,0x1c80cf04e01680ac04d017808803a00c), (12,0x1c00cf04e01680ac04d017808803a00c), (29,0x10007f83a81c80de06b833c17c0a2), (30,0x69c2bf03c81ca0e106f033c12407203301680ac04f02680bc03a00c), (31,0x74108003fc1fa0f206f03741a00cf05f02c00e4070), (36,0x76b34e04001e40e5070837819e092039813c09a02f011008003a00c), (59,0x38b84001fa0f207583901a80cf05801c80e0066), (62,0x1f80dd06d035019809c), (97,0x10107083781b40d806a034019809c), (129,0x3f81e40eb072028413c07203301800b805a02b013c09a02f011008003a00c), (174,0x8003881b80d605c027813406000c), (181,0x8003f81e40e407083781a00a304902400e606602d015809e04d017808804000c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e30019c1674006700eb0019c020c006705e30019c121c006704ab0019c1164006704af0019c0bd4006705910019c173c0067058f0019c1714006705bd0019c16240067030f0019c0c44006701f10019c110c006704450019c111c006702e30019c0bac006707e70019c1654006700330038c179c00e302830038c01c401f302f3007cc091c01f306f7007cc093401f302f1007cc01f401f308a9007cc17f401f30701007cc1d0c02b900718075801c60bc600718255801c6095a0071817a801c609ca0071837d801c604aa0071835f801c60dea00718278801c605e200718151801c6062a007182fe801c60f4a0071836380572006703db0019c0f74006705890019c0c44006704430019c1114006700670019c0bcc0067023b0019c0ca4006707030019c0034006700330038c20d400e300990038c0fcc0125006781858019e09ca0067839c813ea00cb00490032c0bd400cb07f30032c0f8c00cb03e50032c211c00cb00130032c162400cb030f0032c0c4400cb02eb0032c155c00cb01f10032c006400cb05910032c173c00cb058f0032c171400cb05bd0032c16c400cb04430032c111400cb06010032c17cc00cb03c70032c175400cb00650033c0b7400cf07710033c093c00cf02330337401960fe6006581f1801960026006581f280196108e006582c480196061e006581888019605d6006582ab8019603e20065800c801960b3a00658340801960b26006582f8801960c0a006580248019600ca006782f38019e01da006783008019e0be6006781e38019e0baa0067822d8019e05ea006782c88019e0b9e006782c78019e0b8a006782de8019e0b62006782218019e088a00678033801c608ce00718126801c6115e00718459801c60912007182f5816aa00cf00130033c162400cf030f0033c0c4400cf07f30033c0bac00cf05570033c07c400cf08470033c1a0400cf03e50033c164c00cf05f10033c181400cf00490033c019400cf05e70033c0bd400cf03e30033c006400cf059d0033c110c00cf04450033c139400cf02550033c1bdc00cf08af0033c0bc40205006581f2801960b1200658187801960622006583f98019605d6006582ab8019603e200658300801960be6006581e3801960baa00658340801960b26006582f8801960c0a0065817a8019607c60065800c801960b3a0065822180196088a006582238019605c6006581188019609ca0065837d8019604aa0065816e801960e720065837a801960fb20065817880196044e0065823580196001a006582f2801960a5a0065817f8019600ca006783038019e050a006783808019e013a006783648019e05f608c68032c012c00cb04e30032c17e400cb08170032c0bf400cb00830032c027c0fd900498009801260b1200498187801260622004983f98012607c6004981f280126108e00498175801260aae004980f8801260032004982ce8012600fe004980f98012607ce0049802480196095e0065822c8019608ba0065825580196090e00658245801960baa006582aa80196078e006582d080196059e006582fd801960ede006580548019601360065832080196010600658116801960d4a0065830d8019605fa0065806980196057e03428024c004c009305890024c0c3c009303110024c1fcc009303e30024c0f94009308470024c0bac009305570024c07c4009300190024c16740093007f0024c1a04009305930024c17c4009306010024c1814009305f30024c0f1c009305a30024c17540093076f0024c02a40093009b0024c012400cb05e70032c1c1400cb00ad0032c03b400cb08110032c1cb400cb01570032c02f400cb01450032c1a9400cb080b0032c190c00cb0405030e401260fe6004981f1801260026004982ce801260b22004982e7801260b1e004982e2801260b7a004982d8801260d02004981f2801260b120049818780126062200498175801260aae004980f880126108e00498300801260be6004982d18012600aa004981208012200ab076f002ac004c00ab0589002ac0c3c00ab0311002ac01fc00ab066f002ac1c0c00ab000d041b401260d02004981f2801260026004982c480126061e00498188801260fe600498175801260aae004980f880126108e00498300801260be6004982d1801260ede004981f1801260b3a004982c8801260b9e004982c78012601520049843d8012608b60049804d801260b26004982f8801260c0a004982e2801260b7a004982d88012603e6004981f380126009200558303801560e0200558073801560e82005580ae801560c8600558322801560d4a005582aa801560bd60055801480156017a005582d58015610c60055840f801560ffe005583378015602ca005583a480156031e019a8024c0f8c0093059d0024c026c009300a90024c1dbc009305910024c173c0093058f0024c1714009305bd0024c16240093030f0024c0c44009302eb0024c155c009301f10024c07cc00930049002ac08a400ab05e5002ac1e0400ab06cb002ac012c00ab048d002ac17e400ab0419002ac020c00ab00d3002ac114400ab061b002ac187c00ab0023002ac04ac00ab02d9002ac0c1c0449004b81348012e055e052c8024c116c009305b10024c16bc009305ad0024c0a9c0093052d0024c09a40093048d0024c17e4009300830024c00f4009305950024c1e14009307e70024c03540fd5003d83b9800f60e9e003d8131812e2003305db000cc14c400330459000cc0f1c0033060102f94004e108e001383f98004e07c60013809b8004e08a60013822a8004e08ae001383fb8004e0bae001381e28004e00320013811a8004e0026003d823c800f608f6003d8262800f6100e003d8298800f60b56003d81e3800f60792003d801e80126081a004981fd801260812004982fc801260bc6004980248012e061a004b83738012e0e3a004b83918012e0772004b82678012e01da004b83808012e0a66086e8024c08d4009304570024c1154009300490025c1b140097070b0025c0c8c0097034b0025c08740f4d) (ReplayFast.packedGroup 3 0x6050024c0c34009303e30024c168c0093076f0024c02a40093009b0024c2224009303010024c1c04009300e70024c0574009306430024c231c009306a50024c1bac009300bd0024c20440bcd00338009800ce0b1200338187800ce0622003383f9800ce07c6003381f2800ce108e00338175800ce0aae003380f8800ce0032003382ce800ce00fe003380f9800ce088600338222800ce0892003381f3800ce00920033817a800ce00ca0033822c800ce08ba00338243800ce0916003382ea800ce0aaa003381e3800ce059e003382f9800ce0bf600338320800ce01d600338019801c605ba007183b5801c60eda00718362801c6049a0071840c801c605e20071840d801c602ba007183bb817f20067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4982f8801260c0a00498024801960dce0065838e801960e4200658391801960bce006582f2801961086006583038019601da006583c08019605f60065838080196013a08ca8024c0f94009300130024c16240093030f0024c0c44009307f30024c0bac009305570024c07c4009308470024c1804009305f30024c1a04009305930024c17c40093) (ReplayFast.packedGroup 1 0x126061a00498009801260b1200498187801260622004983f98012605d6004982ab8012603e200498423801260d02004981f2801260b26))))
def a4 : List (Nat × Nat) := [(9,0xcf04e01680ac04d017808803a00c), (12,0x6c507303901ac07203301900b4056), (25,0x8003901ac09c03901680ac04d017808803a00c), (30,0x7e83c415a0a3), (36,0x101079039013807202d015809e04d017808803a00c), (37,0x4001fe0f107583781b60be), (42,0x5d004f02700e406102d015809e04d017808803a00c), (51,0x4001fe0f307083781b00d0)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182e7801060bd6004182c7801060b62004182e2816f2000f03e30003c1fcc000f059f0003c0f14000f05d30003c0f0c000f05cb0003c1704000f05b90003c1224000f05ed0003c16b4000f03e70003c004c000f05890003c0c3c000f03110003c0bac000f05570003c07cc000f004f0003c01fc000f058d0003c00cc000f03f70003c1034000f01f10003c110c000f04490003c211c000f03e50003c02a4000f00630003c116c000f060b0003c1554000f05ab0003c0b3c000f05eb0003c18b4000f06310003c16c4000f05bd0003c1714000f058f0003c173c000f05910003c14c4000f03c70003c17cc000f05e30003c001c008302f30020c11cc008302410020c19f4008307030020c0034008307b30020c171c008301b90020c1ba40083054b0020c0b9c0083074d0020c1d440083081d0020c1794008305b30020c1834008306cb0020c1b7c0a1d000782f18001e0912000781fb8001e08b6000783058001e0b56000782f58001e0b62000782de8001e059e000781578001e0136000780548001e0b96000782e08001e0b72000782f68001e0b5a000782048001e081a000782218001e088e000781f08001e07ca000780248001e0bfa000783808001e01ce000783a08001e10de000781848001e000e0041839b801060e8e004183a9801060a5a0041825280106093a0041815d8010608da004182a5801060b8e004183c1801060e0e0041834680106003a0041833e801060336004181688010602ca004183068010610c60041803c8010601760041807e80106009a0041837080106016e0041807a801060082007180888033a000f03090003c1d04000f00e70003c1c04000f04470003c110c000f00490003c1224000f03f70003c116c000f060b0003c16ac000f05eb0003c16c4000f05bd0003c0b3c000f02af0003c026c000f00a90003c172c000f05c10003c16e4000f05ed0003c16b4000f04490003c01c4000f06bf0003c1d14000f07390003c14b4000f04a50003c1274000f02bb0003c11b4000f054b0003c171c000f07830003c1c1c000f068d0003c0074000f067d0003c1d24000f074b0003c1834000f06130003c218c000f0007004bc1ec4012f004d004bc16ec012f02df0400401c60e8200718073801c60e020071822d801c60c16007182d5801c60bd600718167801c6013600718054801c60b72007182f6801c60b5a00718171801c6103600718306801c610c600718003801c6005200718030801c601760071807e801c60d120071802d801c6103e0071807b801c605c20071833e801c605fa0071806c801c60dca007180c7801c60336007182d9801c6084e007183a7806fa00c7004f0031c026c00c700a90031c122400c700130031c162400c7030f0031c0c4400c7007f0031c00cc00c704090031c103400c703030031c1fcc00c702eb0031c155c00c701f10031c07cc00c704430031c111c00c708470031c0f8c00c703e50031c0f9c00c705db0031c175400c7045f0031c164400c703c70031c105c00c705cf0031c17cc00c7058f0031c178c00c705c50031c16f400c705b10031c17ac00c705ab0031c16a400c700850031c017400c703010031c1c0400c700e70031c1d0400c707df0031c21bc00c702fd0031c036400c700d70031c0a941095005d83cd8017600b203408027c00cc009f040b0027c0fdc009f040d0027c0c0c009f00130027c1624009f030f0027c0c44009f07f30027c0bac009f05570027c07c4009f01f30027c110c009f04450027c1124009f04470027c0f8c009f059f0027c211c009f03e50027c0f9c009f07f90027c166c009f03670027c0cec009f03a30027c176c009f05310027c173c009f05550027c1234009f076f0027c02a4009f03c70027c163c009f05f30027c1714009f05bd0027c16c4009f05eb0027c16ac009f060b0027c1634009f03cd0027c0f4c009f03d10027c013c00bb03a9002ec1c1400bb072d002ec017400c707010031c039400c701470031c05440f81005d82c480176061e005d81e680176074a005d802c8017605ca005d835d801760e8e005d83bb801760eea005d83b980176063e005d81b88017606f2005d829e801760f0a005d8014801760042005d83d88017605aa005d80c380d1a00b304e3002cc1274050d004f83b78013e0152004f80328013e0812004f82068013e009e00598179801660482005981a8801660e0600598015801660f660059809a80166072e005980dc801660dd2005982a58016605ce005983a680166074e00598365804b2009f02af0027c0c2c009f00a90027c1dbc009f040f0027c102c009f00490027c17f4009f07010027c1d04009f00a10027c013c00b302ff002cc0b2c00b3052d002cc076c00b302e9002cc1cdc00b30739002cc1a5400b3081b002cc01ac00b3000f018f4013e0e02004f81578013e00ca004f81678013e05c6004f80268013e0d36004f818f8013e103a004f80278016610360059839c801660e92005982968016606a200598252801660e06005982a58016600b2005d82cc8017600c607948027c103c009f040d0027c1cdc009f077b0027c14b4009f03790027c1294009f07850027c1a2c009f01e101cb401360e02004d81fd8013607ee004d8171801360052004d80308013601fa004d802e801360ae6004d807b8013605c2004d8383801360d12004d806c80136009e004c8032c0b6400cb01930032c1a340b31004980258012604d20049839b813c2006700130019c16240067030f0019c0c44006707f30019c0bac006705570019c07c4006701f30019c110c006704450019c1124006708470019c0f8c006703e50019c0f9c006700190019c16740067007f0019c00cc009307290024c1cac009300490032c116400cb045d0032c121c00cb048b0032c175400cb05550032c0f1c00cb02cf0032c206c00cb05fb0032c190400cb03150032c020c00cb00eb0032c1b1400cb08630032c027c00cb00070032c00a400cb00970032c024c00cb06a50032c0bcc00cb00a90032c030c0b41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d82d8801360b5e004d82d6801360c1e004d80058013606d2004d804d801360152004d8171801360d02004d83a3801360ea6004d83bb801360ee6004d8420801361032004d80b98013606ba004d816d801360336004d816c81a3a0083009b0020c1064008304090020c1034008302eb0020c138c008302fd0020c18740083061f0020c1fb4008304d50020c0c6c008300af0020c19bc008307490020c05e40083055d0020c00f40083012f02f24001e07ce000780098001e0b12000781878001e0622000783f98001e05d6000782ab8001e03e6000780278001e00fe000782c68001e0066000781fb8001e07c6000782448001e000e004182d080106067a004182ec801060c16004182c8801060b56) (ReplayFast.packedGroup 2 0x1360b12004d8187801360622004d83f98013605d6004d82ab8013603e6004d81818013603e2004d8246801360836004d81fb801360832004d81f38013600fe004d81f18013607ca004d834380136078e004d82ec801360b22004d82e7801360b1e004d82e2801360b7a))))
def a5 : List (Nat × Nat) := [(3,0x4001fe0eb07203801ac09c02d015809a02f011008003a00c), (25,0x3901ac09c03901680ac04d017808803a00c), (32,0xed65d008003c41d00d0058028c13808804001cc0c205c027813409402f011008001c00c), (36,0x8003fc1e20eb07403781b60d0), (38,0x7883a81c80e006f035819c0be05881cc0b4056027813406002f011008003a00c), (39,0x10007203801ac09c02d015809c04d017808803a00c), (44,0x4001e20eb0740340160070), (46,0x4001d60e8068024c0e6070), (50,0xc900db04d822c0e605c017808003a00c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f81808013e0e02004f804e8013e0e86004f82908013e01ee004f80bd8013e07e2004f81688024a005700ed0015c17b4005705ad0015c0fdc005706f50015c1bdc0057067d0015c02cc005707bf0015c052c005708630015c14840c190011817a8004607ee001181818004607c6001183f9800460b3e001182c480046061e001181f3800460ff2001182cd800460676001181d4800460bb6001182e7800460e0a001182c7800460b8a001182de800460b62001182f5800460b5600118305800460b1a001181e6800460796001181e880046009e0011817980046098e001182338004606a2001181268004600560011837a80046006a0011818f800460d8e00108027c0bd4009f04090027c1034009f04e50027c0954009f06f50027c0bc4009f02270027c0c7c009f03a70027c1b1c009f00110027c1e04009f06cd0027c04c40259000d80038003605ea000d8019800360606000d8009800360b12000d8187800360622000d83f98003605d6000d82ab8003603e2000d822180036088a000d81f18003607ca000d80068013e0912004f821d8013e087a004f83fe8013e0d0e004f81188013e09ca004f812a8013e0e72004f83ec8013e05e2004f82358013e08da004f82598013e06ca004f800e81a32001b03e70006c004c001b05890006c0c3c001b03110006c1fcc001b02eb0006c155c001b01f30006c211c001b00330006c001c001b004f0006c01fc001b058d0006c0fdc001b03030006c07c4001b04430006c1114001b04470006c0f8c001b059f0006c0f14001b05d30006c0f0c001b05cb0006c1704001b05b90006c1234001b005b0006c0bcc001b02310006c08ec001b05db0006c117c001b067d0006c1644001b04170006c0174001b000d0031c173c00c700e70031c027400c7058f0031c171400c705bd0031c16c400c705eb0031c16ac00c705a90031c021400c7001b0031c024c00c7009903f84016e05ea005b81fb8016e0b96005b82e08016e0b72005b81f18016e05d6005b82728016e04aa005b83a28016e0e72005b837a8016e0dee005b81788016e0cfa005b802d8018e08660063822d8018e086a0063828a8018e062e0063803e8018e0b22006384318018e054a006382e78018e0052006382968018e0b1e006383ca8018e094a006380ef8166200b702f1002dc172c00b705c1002dc16e400b705ed002dc16b400b703f7002dc0c0c00b7045f002dc182c00b7060d002dc0abc00b7046d002dc16ac00b70863002dc14b400b705eb002dc00a400b704a5002dc16c400b70795002dc152c00b705c702de4013e05ea004f82048013e081a004f81818013e0b12004f81878013e0622004f83f98013e05d6004f82ab8013e03e2004f82218013e088a004f82238013e07ca004f83fc8013e06ce004f82ed8013e0a62004f82468013e055e004f81188013e078e004f82728013e04aa004f80248013e0be6004f839c8013e0dea004f81138013e074a004f82f18013e0a5a004f818f8013e074e004f83808013e0d92004f817f8013e014a086e8003c00cc000f00130003c1624000f030f0003c0c44000f07f30003c0bac000f05570003c07cc000f03e30003c0f9c000f004f0003c01fc000f058d0003c001c00b70529002dc010400b7004d002dc1dbc1119004d81fb801360b42004d819e801360bb2004d8305801360b22004d82d5801360b9e004d82f5801360b1e004d82d8801360b8a05bc8020c0fdc008303030020c1fcc008303e30020c0f94008305090020c16140083060b0020c1644008305ab0020c173c008305eb0020c163c008305b10020c17140b79000780198001e0026000782c48001e061e000781888001e0fe6000781758001e0aae000780f98001e000e0041816e801060d8a004183b8801060ede004181908010606a6004182d080106067a004181b4801060dca004182ea801060aaa0041812080106031e004180b28066a000f00130003c1624000f030f0003c0c44000f004f0003c01fc000f00330003c1024000f03fb0003c0fdc000f040d0003c0c0c000f07f30003c0bac000f05570003c07c4000f01f30003c1a04000f03e50003c164c000f08470003c0b8c000f03e30003c0f9c000f00070020c1234008306870020c17e4008304190020c106c008307fd0020c0da4008303c70020c178c008300a90020c026c008305d90020c1644008305cf0020c163c008305c50020c21ec008305bd0020c16c4008305af0020c16b40083060f0020c002c0083005b0020c0104009b03010026c1c04009b00e70026c1d04009b02850026c21bc009b02a7029640106009e00418009801060b1200418187801060622004183f98010605d6004182ab8010603e600418019801060606004180f880106091a0041820d8010607ee0041820c8010607ce0041803f8010607c6004181f2801060d0e004181e3801060bb2004182c8801060b9e004182c7801060b8a004182de801060b62004182d7801060b5a00418307801060016004180428010606d200418054801060d02004182c98010607f600418423801060bf2004182f18010608860041822480106088e004182fe801060082004c802dc10f400b7043b002dc0bcc00b70471002dc11cc00b70241002dc12cc00b7066f002dc0d9400b7070303d94010605ca004183bc80102009b06810026c0f94009b05930026c00cc009b03fb0026c004c009b05890026c0c3c009b03110026c1fcc009b02eb0026c155c009b01f10026c211c009b05f90026c17f4009b004f0026c07cc009b03030026c1234009b041b0026c0fdc009b04190026c0f9c009b007f0026c0f8c009b06870026c0f1c009b05d90026c1644009b05cf0026c163c009b05c50026c16f4009b05b10026c16bc009b05ad0026c183c009b000b0026c0214009b03690026c026c009b00a90026c178c009b04430026c1124009b04470026c0b8c009b004d002dc138c00b70287002dc010400b702fd002dc0bfc00b7075d002dc1dfc00b70617002dc186c00b7005b0031c0f540045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb82c88002e0b9e000b82c78002e0b8a000b82de8002e0b62000b82d78002e0b5a000b83078002e0016002b80158013e05e6004f82638013e0f7e004f81a68013e029e004f800d800b20057041b0015c0c0c005704e50015c1bd402d50011817a800460606001182c480046061e00118188800460fe600118175800460aae001180f88004603e60011822180046088a0011822480046088e001181f1800460b3e001181e2800460ba6001181e1800460b96001182e0800460b72001181f380046091a00118008800ae00fe002b82c6800ae0082002b8076800ae0056004f81278013e049a004f81798013e08ce004f83df8013e08be004f80a58013e02aa004f80ac8013e0f36004f802e8013e10c6) (ReplayFast.packedGroup 2 0xb80038002e0066000b81fb8002e0606000b80098002e0b12000b81878002e0622000b83f98002e05d6000b82ab8002e03e2000b80f98002e0886000b82228002e108e000b81f18002e07ca000b81f38002e001a000b80088002e0832000b820d8002e0912000b81b38002e06de000b83438002e00fe000b83828002e01da000b81e38002e0bb2))))
def a6 : List (Nat × Nat) := [(3,0x8003901c00d604e01680ac04d017808803a00c), (5,0x8003901ac09c02d015809a02f011008003a00c), (32,0x55507f02880fc07302d015809a022), (38,0xaaa0e006b035014407303001580a8022)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f002ac179400ab06e5002ac02ac06ad002b8003800ae07c6002b83f9800ae0b3e002b81e2800ae100e002b82d5800ae0026002b81f0800ae087e002b82e8800ae0b36002b8019800ae098a002b8298800ae078e002b81e4800ae08f6002b823c800ae108e002b823e800ae0c02002b82fc800ae0be2002b8302800ae097e002b82c7800ae0b8a002b82de800ae0bb6002b828d800ae0926002b8248800ae07ca002b8015801560b0a00558382801561156005582ca80156009e005581ab80156015605e48027c0c24009f074f041d400ce07ce00338176800ce013a0033804f800ce099e00338333800ce0eee07fe8015c001c005704c50015c14c4005703c70015c0f240057047b0015c11e4005708470015c11f4005706010015c17e4005705f10015c1814005700110015c176c005704930015c1244005708d10015c1794005700d30015c02ac005707810015c08c4005703e30015c1fcc0057059f0015c004c005703e10015c10fc005705d10015c166c005700830015c0f14005704bf0015c163c005705c50015c16f4005705b10015c1624005703110015c1104005704230015c107c005702cd0015c201c005705ab0015c0f9c005702eb0015c18540057061b0015c218c005706a50015c008c005707ff0015c1904005702d90015c006c005706f50015c06740cdd001181f1800460fe6001182cf800460026001181f080046000e0011821f800460ba2001182cd80046098a0011829880046078e001181e48004608f60011823c80046108e0011823e800460c02001182fc8004601d6001181e280046097e001182c7800460b8a001182de800460b62001182c4800460622001182208004608460011820f800460bb60011824880046091e00118175800460b42001183b78004601520011804d8004600aa001180068004610f60011812080046001600118395814fa001b009b0006c02a4001b076f0006c03ac001b00830006c0f94001b02eb0006c1614001b07050006c02b4001b072d0006c2044001b01570006c1874001b040500a24002e05b6000b83b78002e05c6000b843d8002e0482000b829f8002e032e000b83a38002e0e92000b823b8002e0432000b82968002e09c602848003c0f8c000f07f30003c167c000f03c50003c174c000f03c30003c172c000f05c10003c16e4000f00130003c1624000f030f0003c0c44000f08470003c1a04000f03e50003c0f9c000f02eb0003c155c000f05930003c1124000f04430003c07cc000f01f10003c17c4000f00330003c0c0c000f040d0003c0fdc000f040b0003c001c0017030d0005c1ca40017072b0005c002c001b06e70006c1c74001b07210006c1c8c001b04e90006c17b4001b05ad0006c00340023007f0008c21d40023058d0008c0274002300410008c0044005707050015c1324005705550015c052c0057081b0015c1834005706c50431400360816000d820480036081a000d81d480036074e000d81d2800360e0a000d83c0800360156000d80968003601ca000d80ad8051a001700070005c1cac001707290005c00cc001700130005c16240017030f0005c0c44001707f30005c0bac001705570005c07cc001704430005c11240017000b0006c1b14001b076f0006c0c84001b033d0006c0da4001b081b02aa4002e000e000b80198002e0026000b82c48002e061e000b81888002e0fe6000b81758002e0aae000b80f98002e07c6000b81f38002e0016000d8006800ae00fe002b8294800ae0b1a002b8026800ae111a00408006c1c9c001b072b0006c1ca4001b07250006c0c34001b04090006c0fdc001b03030006c1624001b030f0006c0c44001b07f30006c0bac001b05570006c07c4001b01f30006c110c001b04490006c0f8c001b059f0006c0b8c001b03e70006c1fe4001b059b0006c0d9c001b033b0006c0e8c001b03a90006c176c001b05cf0006c1234001b05550006c02a4001b07050006c163c001b081b0006c1714001b00650006c0c7c001b05bd0006c1b1c001b00a30006c16c4001b05eb0006c16ac001b060b0006c1634001b07e30006c14d4001b03d30006c0184001b01310006c1f04001b005f0006c0394001b02e10006c0e94001b054b0006c1c6c001b05990006c1c64074d000b80038002e0e56000b83948002e061a000b80198002e0812000b81fd8002e081a000b83408002e07ca000b82c98002e0026000b84238002e0fe6000b81758002e0dc6000b83758002e07be000b81148002e0016000d8006800ae0c8a002b81b4800ae06d6002b82f1800ae0136002b8380800ae01ce086e8006c0f9c001b05890006c0c3c001b03110006c1fcc001b02eb0006c155c001b01f30006c002c001b007f0006c1634001b03df0006c0fdc001b03030006c07c4001b04430006c1124001b03e30006c167c001b03c50006c174c001b03c30006c172c001b05c10006c16e4001b05ed0006c1234001b004d0006c16b4001b009b0006c0044001b05550006c00340057081b0015c0bcc0057060d0015c1354005700bb0431400460812001182068004606820011828c800460e02001180738004601ae0011843480046027e00f68006c0fdc001b03030006c117c001b05550006c182c001b02af0006c07fc001b05ab0006c0894001b05eb0006c0b64001b01930006c16c4001b068d0006c171c0b79000b81ef8002e0812000b82068002e0606000b82c48002e061e000b81888002e0fe6000b81758002e0aae000b80f88002e03e6000b81f18002e0b3e000b83fc8002e0b36000b81b38002e0676000b81d18002e074a000b81d38002e0bb6000b82e78002e091a000b82aa8002e0142000b84348002e055e000b82c78002e03fe000b809e8002e00ca000b83488002e05e602248003c00cc000f03030003c004c000f05890003c0c44000f07f30003c0bac000f05570003c110c000f04450003c1124000f00070005c0bd40017000b0006c0b74001b070b0006c093c001b024d0006c119c001b045f0006c10bc001b04310006c062c064d) (ReplayFast.packedGroup 3 0x1182de80046098a0011829880046078e001181e480046092a001182488004608fa0011823d8004608f2001184238004607ca00118008800ae005600458186801160e5200458393801160dce0045838e801160e46004582c280116008a04ce8015c0044005700070015c11f4005704790015c211c005704c50015c14c4005703c70015c0f24005705f10015c1814005703e30015c1fcc0057059f0015c0f14005704bf0015c163c005705c50015c16f4005705b10015c004c005705890015c0c440057043f0015c1104005704230015c107c005703e10015c17440057059b0015c176c0057051b0015c124c005704910015c11ec0057002b002ac0b7400ab0771002ac19bc00ab0233002ac195400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb81758002e0756000b80548002e0016002b817f800ae01ce002b8267800ae0c92002b8336800ae0eee02188005c0eac001704910005c123c0017047b0005c11e40017043f0005c002c005703550015c1c0c005700af0015c006c005700930015c02640059001181f1800460fe6001182cf80046078a0011800380046097e001182c7800460b8a) (ReplayFast.packedGroup 0 0xb80428002e087e))))
def a7 : List (Nat × Nat) := [(3,0x1c80d604e01680ac04d017808803a00c), (5,0x32404001fe0e5070036c19c09604701cc0a004f02680bc04402000e803801800b), (6,0x36283f81e406b03081680ac04f02680bc03a00c), (8,0x1ac09c03901680ac04d017808803a00c), (25,0xafc100072814409e04d), (39,0x2000fd07a03b01b60ad)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ca8005c0c2c001703e30005c1fcc0017059f0005c0f14001700070005c0f84001703e70005c0bac001705870005c1fe4001703110005c0c3c001705db0005c14c4001704590005c116c0017000b0014c10fc0053047f0014c12fc005308070014c17440053058f0014c16ac0053059b0014c17140053023d0014c07d4005305bd0014c16fc005305630014c1554005304cd0014c1bbc005302810014c0b3c005306a30014c0b1c0053020d0014c1654005303070014c11dc005302b30014c0a9c005302ed0014c1e14005305990014c00a4005b03f70016c0fe4005b03fb0016c1024005b03b70016c182c005b00ab0016c036c005b058d0016c04a4005b03cd0016c04c4005b013f0016c187c005b07ab0016c0fac005b03230016c03c4005b07670016c084c005b02150016c03bc005b089b0016c1684005b0741036e400a60f0a00298106800a605da0029823f800a60b0e00298187800a60622002980fa800a60aaa00298167800a608f6002983f9800a60ff200298298800a6078e002981e4800a608f20029825d800a60616002981f1800a607ce00298175800a60c0a002982f2800a601560029806d800a600260029846b800a611b20029836d800a60d92002983ff800a6025600298362800a60d3200298099800a60d4a06408009c16840027076f0009c1b2c0027012b0009c04cc0027013d0009c1a94002707950009c02e400270639005a4002e0fe6000b83fc8002e0a62000b81e38002e08b6000b822c8002e0b0e000b81878002e0622000b81858002e07c6000b81f28002e07ce000b81758002e0aae000b841f8002e088e000b82218002e03e6000b80f88002e0b36000b83438002e0b9e000b82448002e05f6000b81578002e0b1e000b82aa8002e0b8a000b82de8002e0b7e000b82d88002e0dde000b813c8002e036e000b82f58002e058e000b82d58002e05e6000b81188002e08e6000b81208002e0b42000b83378002e0ede000b80548002e0016001383498004e0c86001383058004e0be6001382068004e0812001382c68004e0bc6001381e68004e07a2001380068004e0bfa001383a08004e01420013805c8004e017e0013809e8004e0f9a085c8006c1d8c09e1000b81ee8002e07b6000b83528002e006e000b80178002e0062000b83af8002e05a2000b819b8002e03c2000b83a98072a000f07f30003c0f8c000f03e50003c0f9c000f02eb0003c0b8c000f08470003c004c000f05890003c0c44000f030f0003c001c001704530005c1154001704570005c1fdc001701ef0005c07e4001701f70005c175c0017007f0005c155c001703c50005c16340017047b0005c1314001704bf0005c201c001705310005c163c001705ab0005c0f1c001705c50005c182c001703c90005c16f4001703f70005c17c4001706010005c1814001705f90005c03ac0017000b0006c1614001b000d0014c0a0c005305a10014c00a4005b07270016c1c74005b07f501ab400a601d600298248800a6091e0029823f800a608aa002981f3800a60052002d8267800b60e02002d83a1800b602ba002d8178800b60fea002d83a2814e2001700eb0005c1714001705bd0005c115c001703e70005c16240017030f0005c0c44001701f90005c01fc0017058d0005c182c001702eb0005c07bc001705570005c11fc001705550005c002c005b030d0016c1ca4005b07270016c1b8c005b07f50016c1304005b04cf0016c1b7c02b9000b80758002e0106000b82e28002e0b7a000b822b8002e07ce000b82c48002e061e000b81888002e03f2000b803f8002e0b1a000b83058002e05d6000b80f78002e0aae000b823f8002e0aaa000b80fb8002e08c6000b82308002e05c6000b80198002e0016002d82d0800b6005a004583f3801160dbe0045816e80116114e00458178814e2005b030b0016c115c005b05890016c0c3c005b03110016c07e4005b01ef0016c155c005b047f0016c1554005b047b0016c07dc005b04630016c1184005b00110016c0a14005b02c50016c1cdc005b07350260400460b2a00118229800460ee600118260800460e8a001183a78004600fa053a8005c0c2c001700eb0005c020c001703dd0005c0f64001705c50005c16f40017047b0005c0b8c001702eb0005c1dbc001700a90005c21ec001707e70005c0094001702c50005c16540017061b0005c0a14001707730005c034c001704c10005c1d3c0bc9000780098001e0b12000781888001e108e000781718001e0fe6000781f18001e07c2000781f38001e0b3e000781e28001e000e000b821f8002e08f2000b823d8002e098a000b825f8002e100e000b828d8002e0ba2000b82208002e0bb6000b82988002e0b1e000b82d58002e0b36000b81668002e083e000b82118002e078e000b82e28002e0792000b82de8002e0022000b82068002e07ee000b81fd8002e0812000b82058002e0c16000b82fc8002e0a4e000b82698002e0bc6000b8005800b60772002d8382800b601da002d8141800b61092002d82d0800b6005a00458186801160e3a00458391801160992004581db80116099e004580ad821a2005b03b90016c03b4005b040b0016c1024005b040d0016c124c005b04910016c123c005b047f0016c11f4005b03e70016c00cc005b00290016c133c005b07010016c1d0c005b086b0016c21bc005b01510016c013c005b07c301be400a60602002983f4800a6051a00298172800a60e8e002983b9821fa0017051b0005c0fdc0017060b0005c00a40017000b0016c1b9c005b06e30016c228c0755000b81f38002e0a36000b81fb8002e0c16000b82938002e0066000a8014c0b74005307710014c1dbc005303550014c1684005302330014c1b940331000b82048002e081a000b82498002e0922000b82478002e001600298468800a60462002981db800a60f0200298055800a6005600298011800a60052002d8099800b610c6002d842e800b60646002d8267800b6042e002d83bb8138a005702d90015c006c005703550015c1bdc0339) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4fd002ac0a0400ab05bd002ac16c400ab07f3002ac0f9400ab080d002ac175400ab045f002ac0f1c00ab05a1002ac1e6c00ab05df002ac1dbc00ab00a9002ac026c00ab0045002ac13fc00ab0245002ac142c00ab01cb002ac19bc00ab0607002ac06d400ab081f002ac166400ab00bd03ca401160ede004582e2801160b7e004583778011609fa00458140801160b7a004582d880116061600458163801160052004581588011605a2004580b8801160b320045833780116015e003183af81eca005b06ef0016c13f4005b02810016c0814005b02070016c07ac005b00290016c1234005b04390016c10ec038d00298185800a60dde00298140800a6058e0029827b800a609520029822f800a60f36) (ReplayFast.packedGroup 2 0x5b804d8016e0152005b83008016e0fe6005b81758016e0aae005b81f28016e07ce005b82ea8016e0ffa005b822f8016e10fa005b81e38016e0bd6005b81808016e0e82005b82fb8016e0b56005b80418016e01be005b80688016e0fbe005b830e8016e0d86005b840f8016e0f3207fe802ac002c00ab0007002ac171400ab05bf002ac1bbc00ab))))
def a8 : List (Nat × Nat) := [(3,0x4e01680ac04d017808803a00c), (5,0x4001fe0d604e01680ac04e026808803a00c), (6,0x2000f107703a01a00af), (8,0x17e02000f107283841ae0d4066027011602c), (9,0x37783f01c00de04e01f80fa07a03901b00b805a02b01500a004e01e00ec03a00c), (20,0x4001fe0f207583781ac0d406782bc11c02e), (21,0xe5070837812c08e039807403600b), (22,0x4001fe0e406b035019e0c906382bc09e02e), (24,0x9e02f017007602000f807401c00c), (34,0x19202000ff07583781ac0d406781840b804f017008803a00c), (42,0x32404001fe0eb07203801ac0cf04e01c80b4056026808803a00c), (45,0x17402000f207503901b40d606782bc0e406102d015809e04d011008003a00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f82e28017e0b7e005f83778017e0b7a005f82d88017e07ce005f803f8017e03e6005f82c68017e0886005f82248017e088e005f83318017e0d02005f82c98017e00be006180308019608b20065830080196091a00658343801960bf20065821c8019608760065821b801960b46006580418019601520065804d8019600ca0071817f801c604e600718303801c60e8200718068801c60fbe00718172801c60da2007180d4816d200cb009b0032c020c00cb000d0032c073c00cb06070032c0b9400cb07410032c037c00cb00d103ef401860dde00618185801860fe6006182ea801860ffa006182d080186091a006182f5801860ede006180548018601360061825680186095e0061822e8018609f6006182d5801860592006183058018605e60061813980186067e0061835280186017a0690802fc001c00bf07f3002fc0f8c00bf03e5002fc002c00bf0055002fc162400bf04c3002fc0bac00bf0557002fc0c4400bf030f002fc07c400bf0019002fc164400bf05cf002fc163c00bf05c5002fc16fc00bf06ef002fc110c00bf0447002fc198c00bf030b002fc1a0400bf0487002fc0bec00bf0279002fc180400bf065b002fc190c00bf000d002fc0f1c00bf05a3002fc0f6400bf03dd002fc181c00bf05d5002fc1dbc00bf00a9002fc026c00bf0025002fc1d0400bf02af002fc02f400bf00b9002fc0bcc058d005583f98015605d6005582ab801560016005581f1801560b3e005581e2801560ba6005581e1801560b96005580038015607ca005581f38015600aa005f82b48017e046e005f802f8018600c20065822c8019608b6006583008019600c6006582df801960b86006582e2801960b62006582c7801960b9e006582c8801960a62006581e3801960bbe00658343801960bee0065830280196090a006580f58019604fa00658041801961172006582f5801961162006582d5801960bca006583ff80196015600658069801960d8a0065804f801960c2a0065830d801960d4a00658305801960a6e0065834f80196001e006582da8019605ca0065836180196101206068031c116c00c702370031c15a400c7030b0031c1bbc00c702810031c00b400c702c70031c11d400c7046b0031c083c00c705650031c15c400c707470031c10e400c7043b00e7401860fe600618175801860aae006181858018607c6006181f28018607ce006182ed801860baa006183fe801860b22006181e3801860b9e006182ef801860b1e006182e2801860b7a006182df801860b6200618377801860502006182f58018609fa0061816380186058a006182d5801860c020061822f8018610fa00618246801860c0a0061818380186093600618148801860bee006183cd8018606020061804e8018601be00618068801860392006180e7801860b4a006180418018602da00618170801860e7e006183ff801860c520061836181fba00bf0237002fc0c2c00bf07f3002fc09dc00bf005f0030c219c00c302af0030c0c140595005f82438017e0c02005f813b8017e0902005f811b8017e0fe6005f82b48017e05ea005f81758017e0aae005f81858017e07c6005f81f28017e0bb6005f82ea8017e08be005f82c88017e078e005f83cd8017e117a005f82898017e0b9e005f82ef8017e0be6005f82888017e0dde005f80148017e0b1e005f83028017e0ee2005f84168017e058e005f81628017e09f2005f81688017e0952005f81588017e060a005f803e8017e0bca005f80e78017e0b32005f812a8017e0156005f816f8017e0062005f82258017e0442005f82978017e0122005f80068017e0b4a005f83118017e01920606802ac1fcc00ab02eb002ac155c00ab000b002ac0c2c00ab03e3002ac167c00ab03c5002ac174c00ab03c3002ac001c00ab03e5002ac015400bf058f002fc173c00bf0591002fc176c00bf0531002fc116400bf023d002fc0f1c00bf05a1002fc177c00bf00a9002fc181400bf0061002fc1a1c00bf027d002fc018c00bf06ef002fc0b1c00bf0307002fc0a9c00bf05e5002fc1e0400bd0063822c8018e07ca006383438018e04fa0063817b8018e0136006380548018e0ede0063811e8018e0616006382e58018e0b7e006382e18018e0b620063803180196058e00658165801960e6e00658374801960dca0065824b801960ade006582e3801960cde00658462801960f2a0065805e8207a00c700a90031c116400c703070031c0acc00c702a70031c171c00c70783002f40186013600618054801860ede0061811e8018608b2006182e580186101a00618430801860dde00618374801860dca00618303801860b7e006182e1801860b8e006182d8801860cde006183ca80186017a081e802ac002c00ab0007002ac171400ab05bf002ac015400c300630030c1dbc00c1006383f98018e05d6006382ab8018e005a006383778018e09fa006383008018e0502006381858018e0d02006381f28018e0b42006382d18018e0baa006382ef8018e0d0e006382fb8018e08b60063811e8018e0c0a006382428018e058e006381628018e0ae20063823a8018e054e0063824d8018e0522006381078018e0392006382f28018e0b4a006383398018e05ca006380558018e0e7e0063806f8057200c305c50030c16fc00c306ef0030c13f400c302810030c16f400c305b10030c0c2c00c303e70030c02a400c3005b0030c116c00c3023d0030c0b1c00c302c50030c0c1c00c304770030c0acc00c302a70030c166400c307830030c018400c704850031c126c00c705eb0031c15c400c705ab0031c072400c707910031c1d1c00c707ff0031c1f4400c700050031c0b6c00c700af0018401860d02006181f2801860b26006182468018609760061821c80186087600618302801860f1e006180e380186039e006182f2801861032006181688018605ca006183b4801860d96006182878165200bf009b002fc180400bf03e5002fc0bac00bf05df002fc17dc00bf0605002fc020c00bf05e5002fc1b2c00bf00d3002fc187c0255) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4430032c111400cb030b0032c175400cb07fd0032c0f1c00cb048d0032c17ac00cb05fb0032c12b400cb04af0032c117400cb04ab0032c019c00cb05ab0032c020c00cb02c90032c08ec00cb060b0032c09cc00cb03290032c0f6400cb03dd0032c0cfc00cb07710032c027400cb00d10032c009400cb02f10032c02ac00cb024d0032c0d0c00cb0745015e4009605d60025830d8009200c306ef0030c0c2c00c304870030c0bec00c302790030c180400c3065b0030c0f1c00c305d50030c08c400c302af01634017e000e005f83f98017e07c6005f81f28017e0016005f802a8017e0b12005f82618017e05d6005f82ab8017e0622005f81878017e03e2005f800c8017e0b22005f82e78017e0b1e) (ReplayFast.packedGroup 2 0x32c0f9400cb000b0032c015400cb05890032c130c00cb00070032c1fcc00cb03e30032c0bac00cb05570032c0c4400cb030f0032c07c400cb00190032c164400cb05cf0032c163c00cb05c50032c16fc00cb005f0032c018400cb02f50032c1bbc00cb05bd0032c16c400cb03e70032c01fc00cb01f30032c163400cb))))
def a9 : List (Nat × Nat) := [(18,0x2700d805c028013409402000e806802800c), (42,0x10007f83901ac0cf04e01c80b4056026808803a00c), (47,0x10007f83901c00d604e01c80b4056026808803a00c), (48,0x8003fc1d60e4070835815e07203301900b4056), (49,0x8003fc1c80e106d83581a80cf06482bc09e02e), (50,0x10007f83901b40d604e01c80b4056026808803a00c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf814c8003e0522000f82d58003e0b8e000f81c68003e0702000f81c58003e0c16000f83c18003e0ec2000f83658003e0e22000f80968003e0276000f809c8003e00da000f828e8003e00d2000f800f8003e079e04d28004c0004001300550004c103c0013040b0004c1024001303fb0004c0c0c001307f30004c0bac001305570004c002c0013030b0004c001c001303e30004c0f94001303e70004c176c001305d50004c1ff40013045f0004c1644001303c70004c12340013042f0004c10d40013079b0004c0cc4001305cf0004c17dc001306ef0004c09fc0013058f0004c178c001305c50004c16f4001305b10004c17ac001305ab0004c017c001305890004c0024001f05a10007c15a4001f02370007c217c001f08bb0007c22f4001f02c50007c22fc001f009d0007c1cfc001f05110007c126c001f02990007c0a44001f01c90007c0cd4001f02d10007c05b4001f070f0007c1c44001f03170007c1b0c001f000f000bc01e4002f006b000bc0464002f06e1000bc01a4002f0117000bc0b9c002f0717000bc1e14002f0017000dc033400370333000dc0cbc00370327000dc0cac00370787000dc067c03ad0009802f800260b12000981988002604fe00098377800260616000983b78002601520009804d800260012001b81628006e0592001b83558006a00bf0311002fc07c4061d001b804d8006e0152001b83b78006e0812001b82068006e0406001b81228006e1176001b82888006e0d22001b805e8006e027a001b83ca8006e10ba001b815480ce2001303310004c1e6c001304990004c126c001303110004c0724001305890004c0b44001301710004c15140013016d0004c1444001308bb0004c0c5c001300af0004c1a44001306c30004c02ec09a10001802a800060816000181fb800060fe600018175800060aae00018005800060616000181f1800060b3e000181e2800060ba6000181e1800060b96000180038000607ce00018244800060002000980048006e08b6001b84338006e0462001b81578006e0b12001b81888006e00c2001b82228006e0886001b83058006e09ca001b82d58006e0e72001b82f58006e058e001b82d88006e04f205c28004c12240013040f0004c1034001303030004c002c001300070004c1fcc001303e30004c0f9c001305db0004c117c001305910004c10cc001304130004c105c001304350004c0cc4001305cf0004c1bbc001302790004c163c001305c50004c16f4001305b10004c17ac001305ab0004c017c001302f30004c08dc0013023b0004c147c001305110004c16a4001307710004c00240037001b0038c019400e303390038c1e0c00e3075f0038c151c00e300750036401960dde006580da80196056204b2802fc103c00bf040d002fc0c2c00bf02c7002fc22f400bf02b1002fc0a9400bf0511002fc0ce400bf0345002fc1dc400bf0783002fc007400bf075f002fc02ac00bf0023002fc01cc00d9000182448000609020001802a800060812000181fc8000607ee00018206800060fe600018175800060aae00018005800060616000181f1800060b3e000181e2800060ba6000181e1800060b96000182e0800060b72000181f28000607ce000180008017e08b6005f81578017e00be006583778019604f20065840680196058e006582c48019605e6006582398019604820065818880196061e00658030801960cfa00658223801960886006580f980196009a00658305801960ee200658006801960aaa00658054801960136006582d580196036e006582f5801960b62006582de801960b8a006582c7801960b9e006582c8801960a62006581e3801960be6006582f1801960bfa0065834880196017a0065809e801960f2a0065842e801960b8e006583a68152a00bf0001002fc116c00bf0489002fc120400bf0055002fc0fe400bf03f7002fc1fcc00bf02eb002fc155c00bf000b002fc0f8c00bf059f002fc0f1400bf05d3002fc0f0c00bf05cb002fc001c00bf03e5002fc0f9c00bf05bf002fc170c00bf0387002fc171400bf05b1002fc163c00bf05eb002fc173c00bf05ab002fc164400bf060b002fc14c400bf03c7002fc17cc00bf0061002fc162400bf023d002f401860622006181878018600fe006180f98163200bf009b002fc02a400bf076f002fc203400bf0861002fc1ba400bf06e5002fc17f400bf05c7002fc19bc00bf0795002fc02f4103d000182448000609020001802a8000607f200018181800060fe600018175800060aae0001800580006000e000181f18000607ca000181f3800060bb6000182ea8000608be000182c880006078e000182d08000608260001820b800060662000182e7800060be6000183b78000601520001804d800060b1e000182e2800060b7a000182d8800060bd6000182d58000600be000181798000600c2000182c4800060a3e00018125800060622000182d48000605b600018223800060886000183cc8000600ba0001818b800060d22000183618000600020065805d8134200c302f30030c0cc400c302790030c1bbc00c3009b0030c02a400c3076f0030c1e6c00c302030030c13fc00c302450030c216c00c301cb0030c144400c306910030c06d400c300bd0030c1e540671005f82448017e0b8a005f82de8017e0b62005f82f58017e0b56005f81988017e04f2005f83778017e0ede005f820b8017e0826005f82048017e081a005f81858017e008a005f81638017e0a3e005f81588017e054a005f82d48017e0672005f828c8017e0f06005f800f8017e0d96005f80118017e0266012c802ac1fcc00ab02eb002ac155c00ab000b002ac001c00ab03e3002ac0f9400ab0055002fc162400bf0311002fc0c3c00bf04c3002fc111400bf0443002fc07cc00bf01f1002fc006400bf0591002fc173c00bf058f002fc171400bf05bf002fc1bbc00bf005f0030c0bd400c300610032c019400e304590038c08c400e3048d0038c093c00e306fb0038c106400e306f50038c1bdc00e304d90038c0b4402e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2e50034c1d1c00d302e10034c006c00d305f70034c0f1c00d305d90034c164400d305cf0034c163c00d305c50034c166400d307af0034c1f4400d307830034c1e5400d3007300374006e05d6001b82f18006e0bfa001b82f28006e01ae001b84348006e1182001b80478187a002f076f000bc1024002f0439000bc10ec002f036d000bc073c002f01c7000bc1e3c002f0781000bc1b2c002f02e5000bc1da4002f02d1000bc0c6c002f054d01ae4003e08b6000f82078003e0816000f82048003e07ee000f82068003e0606000f81858003e0b96000f81f38003e0b7e000f81b08003e0b86000f81c38003e091a000f82818003e0b62000f80548003e058e000f81628003e0bd6000f81598003e054e) (ReplayFast.packedGroup 2 0xbc0c2c002f0281000bc0b1c002f02a7000bc0acc002f0477000bc11d4002f02c5000bc1fcc002f02eb000bc155c002f002d000bc116c002f040f000bc1024002f03fb000bc1034002f0303000bc0f8c002f03e5000bc1dbc002f009b000bc005c00d3048d0034c15c400d3049b0034c0a6400d3020f0034c072400d301c70034c15b400d3))))
def a10 : List (Nat × Nat) := [(0,0x8003fc1d60e406b02700b4056026808803a00c), (4,0x8003fc1c80da06b02700b4056026808803a00c), (7,0x32504001fe0ea07203801bc0db06782f815c07302680b804401d), (11,0x10007f83a81c80de06d835819e0be05782700e606102e015809e04d017008803a00c), (13,0x1d0c2000ff07e03c01dc0e706f036c19e07a03a01700a004f02680c003a00c), (42,0x8003fc1c80d604e01c80b4056026808803a00c), (47,0x71c1ce0c9), (48,0x5540e3832409e004), (50,0x1fe0eb05d82c815e09a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f30034c013c00d3039b0034c0df400d307830034c1b6c00d300470034c03640d71006382048018e081a006381758018e076e006384348018e01ae061e800ec0004003b047b000ec11e4003b04c5000ec14c4003b03c7000ec0f24003b04bb000ec001c003b03e3000ec1fcc003b059f000ec0f14003b04bf000ec163c003b05c5000ec16fc003b05bd000ec002c003b0807000ec16ac003b0033000ec176c003b0495000ec124c003b0491000ec123c003b047f000ec11f4003b043f000ec1804003b0605000ec007400c702310031c234400c705e50031c015400c705890031c20f400c703110031c17e400c704410031c104400c7041f0031c107400c704250031c006c00c702ff0031c09cc00c704cf0031c234c00c702e50031c1b4400c701a902da401560156005583c0801560922005582498015611a200558118801560dde00558019801560616005581f38015605d6005581408015611ae00558163801560d920055806b80156060e00558235801560256005583d48015602620055830f801560ffe0055833f801560d8a0055836181342003b0001000ec11ec003b0479000ec1314003b0531000ec0f1c003b03c9000ec12ec003b047d000ec1814003b0601000ec002c003b03e3000ec1fcc003b059f000ec0f14003b0807000ec16ac003b0033000ec176c003b045b000ec0bac003b05a1000ec1dbc003b00a9000ec007400ab02f3002ac148c00ab0471002ac119c00ab083d002ac197400ab05f9002ac179400ab0083002ac1b2c00ab00d3002ac18740171001d800080076098a001d8298800760b42001d80548007608f6001d823c80076078e001d81e4800760976001d823e800760c0a001d830080076000e001d81f1800760fe6001d82cf80076078a001d825f800760b1e001d82e2800760b7e001d82de800760016001d8403800760b56001d8019800760bb6001d824a80076091e001d823f80076087e001d8007800760b12001d841e800760622001d82fc800760882001d820880076083e001d820e80076084a001d800d8007605fe001d813980076099e001d83a08007602ba001d8172800760da2001d80d4816d2003706ef000dc0c2c003702c7000dc071c003701c9000dc0acc003702e1000dc1da40375000f82e28003e0b7e000f83778003e0b7a000f82d88003e08b6000f823f8003e0616000f82668003e0502000f81638003e058a000f823b8003e0566000f81538003e0b32000f82f28003e0d96000f80048003e0fa2000f83378003e0e8e000f83a58003e032e000f80e48003e05ae000f80ec8003e084201828004c1dbc001300af0004c1e54001300bd005c40006001600018003800060fe600018175800060aae0001802a8000606060001820680006081e00018000800260012000f80078006e05ea001b81188006e0036001d8174800760e72001d8377800760dd2001d83728007606c2001d81c180076069e001d8246800760f06001d800e8018e0ee20063802f8018e00da006382c48018e00e6006382b08018e05e20794800dc08c4003702f5000dc0c0c003702eb000dc155c0037001b0031c162400c703110031c0c3c00c7005f0031c111400c704430031c07cc00c7048d0031c139400c706fb0031c106400c703610031c1bd400c706f70031c1364005b02d100ba4006e0462001b817a8006e0816001b82048006e081a001b81818006e05d6001b82ab8006e0616001b80318006e0ad2001b81b08006e091a001b82818006e058e001b81628006e1162001b82358006e0522001b814c8006e071a001b812a8006e0716001b81c08006e0f02001b80558006e05de001b83678006e0e22001b808a8006e0282012c8007c0024001f045b0007c0004001f00550007c103c001f03fb0007c0fe4001f040d0007c0c0c001f07f30007c0bac001f05570007c001c001f06810007c0f94001f00170007c003c00370523000dc11cc00370241000dc11c400370589000dc017c003705fb000dc1234003705a3000dc10ec0037043d000dc0d340037076f000dc02a4003704b3000dc0d9400370783000dc00740037075f000dc1e540037007300364003e000e000f802a8003e002e000f80048003e08b6000f80008003e07f6000f81fc8003e07ee000f81818003e0fe6000f81758003e0aae000f80058003e0d02000f81f18003e07ca000f81f38003e001e001b82c48006e0622001b81878006e00be001b82238006e0886001b803f8006e03e6001b82fd8006e091a001b81e38006e0b46001b820c8006e06c2001b82ec8006e0152001b804d8006e0b22001b82e78006e0b1e001b82e28006e0b7a001b82d88006e0b5e001b82d68006e0c1e001b80428006e0036002d817f800b604e6002d81b5800b60e82002d8016801a605ca006983b4801a60fbe0069806c80d72005b036b0016c1d04005b009b0016c02a4005b076f0016c0d84005b04d90016c0b44005b002d0034c05a400d3034d0034c02bc00d3081f0034c031c0125002d81b5800b6086e002d821d800b60832002d8175800b60636002d82ad800b60d86002d83ef800b605fa002d806c800b6096a035c800dc0d840037043b000dc10e40037030b000dc0b1c003701cf000dc071c0037000d000dc0a9c003702e5000dc1da400370767000dc0b440037036b000dc0db40037035d000dc0c6c003707bb03ce4005e081e001782068005e05d2001783778005e0dd2001783728005e070e001781c18005e069e001783b78005e0152001783c18005e003a001783ca8005e00e6006c8007c0024001f045b0007c0004001f00550007c1024001f03fb0007c1034001f03030007c1fcc001f02eb0007c155c001f000b0007c0c2c001f03e30007c167c001f03c50007c174c001f03c30007c001c001f06810007c0f94001f000f000bc0a04002f002d000bc0b1c002f02c5000bc11d4002f02a7000bc0f7c002f0017000dc168c00370369000dc1a1c003705f7000dc15c40037049b000dc083c003701c9000dc0bb40037056d000dc0b940035) (ReplayFast.packedGroup 3 0xa9002ac0edc00ab0781002ac1b2c00ab089f002ac04f409a9000f822d8003e07ee000f83058003e0b8a000f82df8003e0066000f82498003e0922000f823f8003e08f6000f823c8003e087e000f81f38003e001e0055846880156076e005580558015600aa006982c4801a6062200698187801a608820069803f801a608220069820f801a6084a00698269801a6003600698042801a604e6006980318133a001f05c50007c16fc001f04930007c1244001f047f0007c11ec001f04790007c10fc001f03e70007c0eac001f00a90007c003c00d305890034c0c4400d3030f0034c110400d3007f0034c104400d3041f0034c109400d304d30034c006c00d300850034c09cc00d304cf0034c018c00d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e30000c1fcc0003059f0000c0f14000300070000c002c000300010007c11e4001f047b0007c1314001f04bf0007c201c001f05db0007c14c4001f058f0007c16ac001f03c70007c00cc001f03c90007c0074001f03f90007c0fec001f05f90007c178c001f000f002ac0bcc00ab0231002ac11c400ab0467002ac0eac00ab065d002ac1dbc00ab) (ReplayFast.packedGroup 0 0x3))))
def a11 : List (Nat × Nat) := [(0,0x2000ff06b02700b4056026808803a00c), (4,0x38013808003081700a004f01d807c03a00c), (11,0xff07002fc13807302680b803a00c), (13,0x8003fc1dc0ea06f036c15e0a6051023811402e), (22,0x19c09e048023c114086), (49,0x1f80e503981c40b8050026812803a00c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8240801be0912006f8157801be04ee006f83c9801be053e006f802a801be0b86006f81c4801be071a006f81c5801be0b62006f83c0801be01ae006f8093801be027a08728034c0f7c00d304090034c0fe400d303f70034c0f8400d303e70034c161c00d303110034c0c3c00d3083f0034c112400d304430034c07cc00d303a30034c0e9400d303a70034c0d9c00d305550034c1dbc00d300a10034c1e0400d300d70034c049c00d302cf0034c206c00d301310034c0c7c00d306af0034c18bc07d1001d80058007608b6001d822c800760d02001d81f2800760b26001d83f98007605d6001d82ab800760002001d8375800760dc6001d8373800760e4e001d8360800760e52001d8186800760c02001d800780076003a00698034801be0b12006f841e801be0622006f8331801be00be006f82fc801be088e006f8224801be0c0a006f8303801be091a006f8068801be01be006f82f2801be013a006f821c801be086e006f8133801be11a6006f80d5801be0972006f836d801be0da203588034c007400d300010034c0c3400d306e70034c1b8c00d306eb0034c002c00d304590034c116c00d3000f0034c180400d307250034c0f8c00d307f30034c167c00d303c50034c174c00d303c30034c172c00d300070034c1a0400d303e50034c01a400df05a10037c168c00df05d90037c177c00df06870037c17dc00df05910037c181400df06070037c121400df027d0037c037c00df05cf0037c179400df009d0037c163c00df08d30037c171400df06d10037c16f400df05bf0037c16d400df057103d1401a6047a0069822c801a60c020069822d801a60dda00698371801a60dce00698395801a60e5200698392801a6061a00698185801a6000e006983f9801a607c6006981f2801a605d6006983b7801a601520069804d801a600d2006f8140801be00d6006f8246801be0ae2006f817b801be0a0e006f80e4801be0396006f8443801be0aaa006f824d801be05c2006f8215801be0366006f8161801be060e006f8036801be0b1e006f82e7801be0b22006f8298801be078e006f82fb801be0106006f8068801be01be062a8036c171400db05990036c00240fa1006b8394801ae0e4a006b821c801ae087601ce8034c026c00d300a90034c1dbc00d304590034c180400d307f30034c0f8c00d303e50034c0bac00d305bf0034c170c00d305c50034c16c400d3058f0034c173c00d305910034c14c400d303c70034c177c00d306870034c17dc00d306050034c181c00d304850034c020c00d300d10034c169400d3061d0439400760002001d8186800760dce001d8371800760dd6001d80058007608b2001d822d80076001e001d8300800760fe6001d8175800760aae001d8003800760d02001d81f18007607ca001d817d80076003a006982c4801a6061e00698261801a60cc600698321801a60cb600698302801a60c0e006981ec801a607ba006982d1801a60bca0069804e801a601ae006983b7801a6015200698352801a6004a0069805e801a6011200b8800ec0abc003b0481000ec116c003b0459000ec1bb4003b06eb000ec1b8c003b06e7000ec1cac003b0725000ec0c34003b030b000ec1fcc003b03e3000ec09dc003b023d000ec1e4c003b0305000ec0a7c003b0055000ec16fc003b001d0034c171400d305a10034c163c00d305d90034c16440b9d00558244801560e5200558392801560ae2005580e48015609ba005580d081552003b076f000ec1224003b0481000ec1164003b03e3000ec1fcc003b059f000ec0f14003b05d3000ec0f0c003b05cb000ec0f94003b05bf000ec170c003b05c5000ec16c4003b058f000ec173c003b0591000ec14c4003b0019000ec0f1c003b05df000ec1814003b0607000ec1794003b05a5000ec0384003b0873000ec0324003b0107025e4003e0fe6000f81758003e0aae000f81f18003e07ca000f81f38003e0b0e000f83fc8003e0622000f81878003e107e000f802f8003e0a62000f80f98003e0032000f81e38003e0b42000f841e8003e0102000f81ff8003e0802000f82ef8003e0ede000f80548003e0912000f83028003e0c0e000f82aa8003e0bca000f80508003e01ae000f807d8003e059e000f807f8003e0d4a06408005c0004001706eb0005c1b8c001706e70005c1cac001707250005c1fcc001703e30005c0f94001703e70005c0bac001705db0005c1754001707fd0005c1644001707f90005c0f1c001705a10005c173c0017076f0005c02a40017009b0005c163c001705c50005c16f4001705b10005c17ac001705ab0005c002c001f03030007c1034001f03f90007c0fec001f04090007c117c001f065b0007c104c001f04170007c0d04001f03450007c178c001f00d70007c2174001f013d0007c187c001f081f0007c0214001f05170007c147c0b51000b83f98002e0ffa000b81f18002e0bb6000b82c88002e0b9e000b82c78002e0b8a000b82de8002e0b62000b82f58002e0b56000b80038002e0b7e000b83fc8002e0002000b83738002e0baa000b82d08002e0136000b80548002e0ede000b81e38002e0dd6000b83718002e0e4e000b83958002e0e4a000b81868002e07ca000b80058003e003a000f81408003e001e005581798015605820055827f80156048a0055826a801560cde0055805e801560012005582cc801560d6e005582ca801560f0a005580118015605b2005582a18015603c60055821a8117a003b07f3000ec0bac003b0557000ec0f94003b03e7000ec1624003b083d000ec0184003b005f000ec17ec003b08c5000ec1234003b0083000ec0344003b045d000ec186c003b06a503054003e0136000f80548003e0ede000f81f28003e0bbe000f81758003e0502000f82708003e08be000f83008003e0c0a000f83038003e0a2e000f82fb8003e0bca000f806b8003e103e000f804181872001704810005c121c0017045f0005c1804001704330005c10d4001705f30005c0194001704c30005c1664001705890005c00240a2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6f8395801be0dce006f8371801be0dd6006f83f9801be05d6006f82ab801be0016006f822d801be003a006f8034801be07be006f8204801be07f6006f81fc801be081a006f822c801be0d02006f81f2801be0b26006f8392801be000e006f8037801c60b46007181c3801c606d2007181d8801c6075a0071832d801c60502007182b8801c60f020071806b801c6024e0071804e801c60bc6007183d1801c60c3e007181b9801c6011e00718368821ba00df023d0037c0c3400df07290037c1cac00df06e70037c1b8c00df06eb0037c1fcc00df02eb0037c155c00df045b0037c01a400df03df0037c102400df03fb0037c0fe400df040d0037c116400df06ed0037c1c9400df03e30037c167c00df03c50037c174c00df03c30037c172c00df03e50037c026c00df006f0038c01cc00e306450038c17e400e3065b0038c140c00e30071003ac0f1c00eb0507003ac15c400eb05d9003ac155400eb01cb003ac164400eb01b3003ac10ac00eb05cf003ac163c00d90073804d801ce0ede00738175801ce0bc6007382fe801ce0bca0073842e801ce01ae0073809e801ce0c3e00738046802e200e3076f0038c0f7c00e304090038c116400e305c30038c0e2400e3038d0038c0e2c00e305b10038c1e0400e300d70038c049c00e3013d0439401be0ede006f811e801be0dce006f8375801be07be006f8205801be0812006f822d801be08b2006f8376801be0dc6006f8395801be0e4a006f8186801be0616) (ReplayFast.packedGroup 0 0x1be0002006f8186801be0e52))))
def a12 : List (Nat × Nat) := [(5,0x3fc1c80da06b02700b4056026808803a00c), (7,0x7e03c81e00e4070035812408003901680ac04e026808803a00c), (14,0x3fc1c80d604e01c80b4056026808803a00c), (42,0x8083b81d60cf05b82bc12402e), (52,0x3f01e00e006482c014009204001cc0ac04e026808803a00c), (53,0x10107702bc14602e), (54,0xc900e006d833c1740a2050027013408003081700a004f017008803a00c), (55,0x3fc1c80d606782700b4056026808803a00c), (57,0xe860fc078038019e08003d01d00c205c027813403a00c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2eb0007c155c001f00010007c001c001f03e50007c003c00d300130034c180400d300690037c162400df04c30037c017c0be5006983b7801a6013600698000801a60fe600698175801a6000e006983fe801a60baa006981e3801a607c6006982ed801a60b22006982e7801a60b1e006982e2801a6001e00698009801a608be00698284801a6102200698083801a602ae00698056801a607ca006982ef801a60c0e00698071801a60e82006983cd801a6082e00698300801a60612006982de801a60b62006982df801a600b600698275801a60902006982f9801a6003a0069817e801a601b2006982ca801a6035a006983a7801a6037e0069815d801a60ab600698183801a60f1e0069817480512003b00fb000ec03dc003b03fd000ec1d640285001381848004e095e001382558004e090e001383f08004e057a001380e1813ca001f05bd0007c16c4001f05eb0007c16ac001f05bf0007c026c001f00a90007c1dbc001f02eb0007c155c001f03e50007c0f9c001f03010007c1d8c001f000f0009c1624002703110009c0c3c002704c30009c01840027005f0009c111c002704430009c193c002700590009c138c0027045d0009c17ec002702fd0009c182c002700830009c186c0d49000f82df8003e0ec6000f81808003e0612000f82de8003e0136000f83b78003e05d6000f82ab8003e07ca000f81f38003e0776000f82b68003e04ea000f833d8003e095e000f822e8003e0956000f82418003e090e000f81438003e05fa000f81318003e057a000f83428003e04b2000f82ca8003e05ce000f839a8003e0bc6000f82da8003e0d06000f82f38003e0da6000f81708003e1022000f80608014a001707f30005c0bac001705570005c0f8c0017059f0005c0f94001703e70005c161c001707f90005c0c440017030f0005c20fc0017005f0005c176c001705310005c1124001704430005c07cc0017059b0005c0064001704590005c116c001705a10005c173c0017083d0005c0204001705850005c1dbc001700a90005c1cb40017058f0005c1224001705c50005c1554001705bd0005c16fc001702cf0005c16c4001706410005c1a94001700bd0005c002c001f07250007c1ca4001f072b0007c206c001f03130007c028c001f00b90007c0bcc001f00b10007c19bc001f016f0007c063c0335000b83f98002e0ff2000b82988002e0b42000b80548002e0ede000b81f18002e0b0e000b81878002e0622000b81f28002e05d6000b82ab8002e00be000b800c8002e0102000b81f38002e03e6000b82ed8002e08b6000b841f8002e107a000b82448002e0aaa000b81678002e0c82000b83528002e01fe000b81e38002e0bbe000b82008002e07fe000b822c8002e0886000b82238002e0016000f80078004e0ec600138136813c2001701b70005c0bac001705570005c161c001703110005c110c0017083f0005c002c002706070009c0284002700fb0009c200c002702fd0009c0364002702e50009c1b0c0027032d0009c0c4c0027074f0009c058c037d000b81808002e04da07ca8000c0f8c000307f30000c167c000303c50000c001c000303e70000c0c2c000300010005c0c34001707290005c1c9c001706e70005c1b8c001706eb0005c002c002704c50009c12fc002708070009c133c002705db0009c14c40027058f0009c16ac0027045b0009c1684002705c50009c1dbc002700a90009c0284002705bd0009c004c003b040d000ec0fdc003b03f9000ec0fec003b0409000ec0edc003b0063000ec182c003b0869000ec1e04003b0133000ec04f4003b013f000ec008c003b00b9000ec0f5c003b058b000ec1304003b0201000ec1b74003b02ff000ec14bc003b00ef000ec03c407d5001381f18004e0fe6001382cf8004e078a001380058004e097e001382c78004e0b8a001382de8004e0b62001381758004e0002001383758004e0dce001382628004e0a62001382d08004e0152001381148004e08f60013823c8004e078e001381e48004e0976001383718004e099e001380508004e0ede001382ed8004e07c20013821f8004e0ba20013823f8004e08fa001383768004e0e56001383948004e0e4a001381868004e000e001383008004e0c0a001382f28004e0b4a001383c08004e01ae0013800980076003a0069841e801a60bf200698041801a601be00698409801a60c3e0069830e801a601f600698093801a6021e00b6800ec035c003b0781000ec0bac003b00a9000ec08a4003b00a1000ec1dbc003b023d000ec21cc003b00bd000ec04f4003b061d000ec008c003b012b000ec021c003b02d9000ec0c1c04490013823d8004e08f2001382628004e0a62001381e38004e07920013825d8004e08fa001383028004e0bca001383c08004e078a0013825f8004e0b1e001382e28004e0b7e0013822d8004e08fe0013821f8004e0616001382c38004e0b36001381888004e061e0013811e8004e099a001381408004e03ea001380e58004e0ac6001382aa8004e0366001382158004e0b32001381128004e060e00128005c0004001706eb0005c1b8c001706e70005c1c9c001706c10005c1cac001707290005c1c940017030d0005c0f8c001707f30005c167c001703c50005c174c001703c30005c001c001706810005c0f94001703e70005c0bac001705570005c164c0017000b000ec116c003b001d0034c0fdc00d300690037c01bc00e305890038c0c4400e3030f0038c018400e3005f0038c111c00e304490038c07cc00e3060b0038c16ac00e30071003ac0da40099007181ef801c60812007181fd801c607f200718206801c608b20071804d801c600e200758246801d60bf20075821c801d608760075821b801d606c2007581b5801d60bc6007580d5801d6039e007581ad801d605fe00758368821ba00e3045b0038c172c00e305c10038c16e400e304890038c155400e305eb0038c16c400e305bd0038c170c00e302790038c06dc00e301cb0038c10a400e3016f0038c152c00e305ef0038c00240b8d) (ReplayFast.packedGroup 4 0x5b83f98016e0ffa005b81f18016e0bb6005b82c88016e0b9e005b82c78016e0b8a005b82de8016e0b62005b82f58016e0b56005b82df8016e0baa005b81e38016e0136005b80548016e0ede005b81f28016e07ce005b81758016e0602005b83b18016e00b60069822e801a6090600698243801a60d0a006982f1801a60bce006982f2801a60e5a00698408801a60f020069805e801a6027a00698352801a60c1600698332801a60b120069813a801a60cf6006982b8801a605fa00698132801a60d6e00698095801a602420598802dc175400b703c7002dc1fcc00b702eb002dc155c00b703e5002dc180400b7045f002dc142400b7005b0034c162400d304c30034c017c0be5005b83b78016e0136005b84088016e027a005b80608016e0236005b805e8016e018a005b81f28016e0baa005b81e38016e0bbe005b83028016e0bca005b83c08016e0e5a005b81f18016e0fe6005b822f8016e05a6005b831b8016e0c02005b82ed8016e0b22005b82e78016e0b1e005b82e28016e0b7e005b83b18016e0602005b82de8016e0b62005b83fe8016e0152005b81758016e0aae005b82b68016e04ea005b833d8016e1012005b802d801a6050e00698428801a605fa0069812f801a60b6a006982d2801a60256006982ca801a60da60069836a801a602420069833582012001f07f30007c0f8c001f05db0007c1644001f05cf0007c163c001f05c50007c1754001f03c70007c1ff4001f))
def a13 : List (Nat × Nat) := [(0,0xff06b02700b4056026808803a00c), (5,0xfe07203801ac07202d015809c04d017008803a00c), (7,0x8003f41c80dc06d035813807203081680ac04f026808803a00c), (9,0x4001fa0f307803901b80cc), (14,0xbf05c01fc0f004001fc0e206e036019c0bc050), (45,0x10007f03f01e20e406d03580e406102d015809e04d017008803a00c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d0048c020c0c85008f804d8023e0152008f83b78023e0d02008f81f28023e0b26008f83f98023e07c6008f81758023e091a008f82b88023e05ee008f8047802460c0a009182f38024610220091805e802460c3a0091835280246010606428047c16c4011f05eb0047c16ac011f07410047c026c011f00a90047c1dbc011f02eb0047c155c011f03e70047c195c011f05f50047c020c011f015d0047c1874011f06db0047c1b0c011f081f0047c1654011f07ff0047c19bc011f05670047c1d24109d008982e2802260b7e008982de80226013600898054802260ede008982ee8022605d600898303802260c120089832f802260bea008982f38022609d6008982b88022601060089807480226015a008983968022610220089830e8022602ae0089806a80226080a008982ca80226028a0089835b802260e660598803cc180400f3009b003cc02a400f3076f003cc0f9400f302eb003cc14c400f30585003cc0f1c00f30811003cc177c00f305f7003cc181c00f30083003cc03440c39000380038000e0002000380058000e001e0003822c8000e00de000381848000e08b60003804d8000e0152000383b78000e0d02000381f28000e0b26000383f98000e05d6000382ab8000e07c6000382cf8000e078a000382e98000e0786000382e58000e0b82000381f38000e09120003817d8000e03f6000381558000e000600798275801e60ae20079800f801e60e820079803a801e605fa0079806c801e604ba007980db801e6036a007980d6801e60aaa007982ca801e60b66007980f6801e60b7a007982f5801e60b8a007982e3801e60b56007982c7801e60012007982e7801e60cde007982c8801e6047e0079839d801e60a62007982c2801e6041e007983c4801e6015a00798408801e60ace007982db801e610620079805d801e60ffe00798305801e60a6e069e803ac1d0400eb02fb003ac026c00eb00a9003ac1dbc00eb03e3003ac0f9400eb0075003cc02b400f30811003cc038c00f30157003cc02f400f30107003cc1a9400f3001d0321401d60e8200758244801d60ae200758240801d6013600758054801d60ede007583f9801d607c6007581f2801d605d6007582f3801d60b0a00758302801d60b220075832b801d60be2007582e7801d60b1e007582e2801d60b7a0075803a801e6020e0079830e801e601f60079833f801e6011a00798065801e60d3a007983c4816d200eb05b1003ac1d0400eb0489003ac15c400eb009b003ac02a400eb076f003ac207c00eb00b9003ac19bc00eb008d003ac1cec00eb07df003ac1e2400eb06d102da4007e0912001f82b88007e09d6001f817d8007e0136001f80548007e0ede001f83408007e07ca001f82c98007e0bba001f80008007e000e001f83f98007e07c6001f81f38007e05d6001f83038007e0c12001f82ef8007e0bce001f81e38007e1022001f82ec8007e0176001f805e8007e0b22001f83528007e0b9e001f831d8007e0b1e001f82e28007e0b7a001f82d88007e0bd6001f82d58007e0c16001f835a8007e0f12001f82da8007e00e2001f830e8007e05fa001f806e8007e04ba001f83c28007e036e001f80da8007e0046001f82c58007e003e05988038c0f9c00e3067f0038c021400e3069f0038c162c00e307ff0038c1d9c09b9000380078000e0556000380fd8000e05f6000382448000e0902000380038000e0002000380058000e08b2000380378000e06120003822d8000e0136000380548000e0ede000381f18000e0fe6000382cf8000e078a000382e98000e0786000382e58000e07ca000381f38000e0b7e000382e18000e0b8a000382d88000e0b1e000382f58000e0b9e000382d58000e0b22000382988000e0b0a0003800c8000e078e000380568000e0e5a000384088000e0a1a000382ef8000e1062000380ab8000e017a000380638000e020e000383038000e0c7e000383058000e003a0003817e8000e07e20003806c8000e0b2a000383a78000e0576000382368000e00e20003812e8000e041600038001801d605d2007580a2801d6028600758092801d6021a00758004801d60b9a0075839e819ba0007050d0001c1cb4000700ad0001c1224000705eb0001c16ac0007045b0001c11640007076f0001c152c000705c70001c1e0c000700090001c1ccc000700230001c19bc000701430001c007c000708250001c100c000704d30001c1d24000700950001c000c0ffd007180d7801c60362007182e3801c60b16007183c1801c6003e00228037c026c00df00a90037c1dbc00df07f30037c0bac00df05570037c0f8c00df03e50037c01a400df05890037c0c4400df030f0037c130c00df06630037c017c00df04470037c110c00df007f0037c006400df06050037c164400df05e70037c173c00df08110037c163c00df00bd0037c171400df080b0037c16fc00df061d0037c1d8c00df02fd0271401a60152006983b7801a607c6006983f9801a60b3e006981e2801a60ba6006981e1801a60b96006981f2801a607ce0069802d801a6087200698242801a609120069821d801a60d0e006981e3801a60bb2006982c8801a60b9e006982c7801a60b8a006982df801a60ec60069813a801a60d62006980e6801a605a206b2802dc0c0400b70679002dc0eec00b7076302e14003e000e000f80008003e0016000f804d8003e0152000f83b78003e0fe6000f81f18003e07ca000f81758003e0baa000f81168003e078e000f82ef8003e001e005b802d801a600d2006f8241801be090e006f8342801be0bc6006f82fe801be0bce006f82f2801be0e82006f8071801be015a006f8408801be0f02006f806b801be02ae006f805e801be020e006f809e801be0256006f8352801be003a05808034c026c00d300a90034c1dbc00d307f30034c0f8c00d303e50034c117c00d306050034c181c00d302d30034c142400d305e50034c1d0400d300e30034c02b400d308110034c1e0400d300d70034c055c00d301070034c04f400d3012b0034c00740b01) (ReplayFast.packedGroup 3 0x380378000e08b60003804d8000e0152000383b78000e0d02000381f28000e0b26000383f98000e07c6000380018024600f2009182c8802460b9e009182c7802460b8a009182de802460b7e0091804480246011e0091817e8024601a20091806c802460bea009182ca802460c0a009183b4802460e9e009182f38024609720091840880246091a0091805e8024605ee009183528190a011f07410047c1fcc011f03e30047c01e4011f05910047c173c011f058f0047c1714011f05bd0047c026c011f00a90047c1dbc011f06810047c0f94011f05930047c0bac011f008f0048c197c012306050048c179c012300ad0048c2044012300e30048c055c012300bd0048c041c0123061d0048c1a940123))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10001c002c0007009b0001c02a40007076f0001c1fcc000702eb0001c155c000703e30001c0f940007006f0001c000c012305890048c0c440123030f0048c130c012306630048c01fc012306050048c181c012305e70048c2044012300bd0048c1a940123080b0048c190c012300d1030e4000e000e000380008000e0016000380078000e08b2) (ReplayFast.packedGroup 0 0x1c003c000704590001c001c0007))))
def a14 : List (Nat × Nat) := [(1,0x2000fd07203801ac09c03901840b4056026808803a00c), (7,0x2000e407003681ac09c03901840b4056026808803a00c), (15,0x1f40f207803ac1c80d6067832815e09c04901f00e407003081680ac04f026808803a00c), (45,0x18882000fe07e83c81e20e406a033c14404f017008803a004), (52,0x8003f81fa0f207883901ac0cf030815809e04d017008803a00c), (56,0x2bf15502200eb06782f815e08e028013c09a04b01700a404000c), (58,0xe2e0fe07903c01dc0eb070033c15e09203901c40d806102d015809e04d017008803a00c), (60,0xd8a0fe07903c01d40e403901840b4056027813403a00c), (68,0x71732403f81e40f0075039019e09203901c00c204f02680b803a00c), (71,0x3f81e40f0075039019e0af04901c80e206c03081680ac04f026808803a00c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x567005dc213c0177073903d14011e08b2004781f28011e0bbe004783038011e013a004780078011e08b6004782e28011e0b7e004782b88011e09d6004782de8011e0b62004782f58011e0b56004783028011e0bce004783008011e0902004780fd8011e05560047842c8011e0be60047805a8011e0146004781788011e07de004780608011e0176004783058011e008e00c580628031e0b2a00c783a781fea018b00e30062c0274018b07430062c0f9c018b06db0062c1f24018b07d70062c1f74018b01590062c0b84018b07ff0062c1e3c018b02e90062c1d94018b01430062c04340b91004782e28011e0b7a004782df8011e03f60047805a8011e08b6004782b88011e0b62004781f28011e07ce004781798011e10560047826f8011e044a004783378011e05b2004780c88011e0e76004780c78011e0b32004783c48011e012e004782c58011e0b6a004782ca8011e008e00c583688141201770459005dc1814017705e7005dc181c017700e3005dc02ec018b00bf02a94030605ce00c183c2803060ff60594805fc1d0c017f014d005fc03fc003900bb822c802ee0c0a00bb82f3802ee0c0e00bb8071802ee0e8600bb82e2802ee0b7a00bb82d8802ee0b7e00bb822d802ee05e600bb8415802ee044a00bb8337802ee032200bb839d802ee0b3200bb83c4802ee0f0600bb82da802ee0aa600bb8065802ee0da200bb807f8200a016b02fb005ac0bf4016b00d9005ac0974016b01ad02ca4028e01c600a3804e8028e0e8600a382e28028e0b7e00a382b88028e0b7a00a382d88028e0bd600a382d58028e05d600a382ab8028e07ca00a381f38028e00a200a383058028e013e00a3830c8028e0c4200a383ef8028e003a00a383cf8028e0db600a384158028e0ffe00a382ca8028e0cde00a382b38028e0e92084e804fc1714013f05bf004fc15c4013f05bd004fc0f9c013f067f004fc0214013f008d004fc1a74013f058b004fc025c013f04dd004fc0b94013f0747004fc1d9c10fd0091807180246013a009183a18024605d6009180a68024601fe0091830d80246011a001c8028c038c00a3009d0028c1d0c00a303d90028c0f7400a306a50028c009400a3014d0028c03fc00a3008d000e4003e090a000f824481a1a000700070001c00040007000b0001c1a04000703e50001c164c000707f30001c0f8c0007000f0001c11640007045b0001c000c00a3007f0028c162400a300510048c01c4012300790048c1644012305cf0048c163c012305c50048c0224012305bf0048c023c012300d10048c035c012305f50048c17940c0900718005801c600fe007182c4801c6013600718054801c60ede00718340801c607ca007182c9801c60bba007183f9801c607c6007181f3801c605d600718244801c605f600718048801c6015a00718396801c610220071805d801c602ae0071805e801c6020e00718352801c60c860071804a801c60bbe007181e3801c60bb2007182c8801c60b9e007182c7801c60b8a007182de801c60b7e007182d8801c604f6007182b8801c60bd6007182d5801c60c160071835a801c60f12007182da801c600e2009f830e8027e012e009f82ca8027e01b6009f806c8027e0bca0608804bc16fc012f027b004bc1224012f0769004bc06b40d0500958286802560c0a00958303802560bca0095806b80072012305dd0048c180c012307f30048c0f8c012303e50048c179c012305850048c169c012306090048c1644012300d70048c173c0123058f0048c1714012305bf0048c09ec00e9007f804d801fe0152007f83b7801fe0fe6007f8175801fe0aae007f81f1801fe07ca007f8188801fe061e007f8261801fe0cc6007f803f802460c0a009182f3802460bca0091840880246017a00918352802461016009183218024601a6061c8028c0c0400a300030028c003c00a304590028c02a400a3076f0028c001c00a300010028c002c00a306810028c0f9400a305930028c1fcc00a303e30028c0bac00a300510048c09bc012304bb0048c1a1c0123048d0048c1814012303c70048c10e40123043b0048c179c012305d90048c02b4012305910048c173c0123058f0048c1714012305bf0048c1d8c012302750048c19a40123069d0048c0b4403990051818080146001e0051822c80146000e00518000801460016005181f1801460fe6005182cf80146078a005182e9801460786005182e58014607ce005182448014604d6005180288024605fa0091833d8024605ca009183a3802460eee009183b1802460ee6009182e1821fa00a3000f0028c07ec00a3026b0028c122400a304810028c1fcc00a3056d0028c000c00a306810028c0f9400a305930028c177400a304590028c180c00a3045b0028c001c00a300010028c002c00a3009b0028c02a400a3076f0028c0bac00a305570028c0144012307630048c15c40123000d0048c2024012307e50048c13bc012304470048c0b7c012301a70048c1ce4012306ff0048c083c012301a50048c11cc012302cd0048c01bc012308110048c02f40123080b030e401be08b2006f804d801be0152006f8003801be0fe6006f81f1801be07ca006f82c2801be0b4e006f82c8801be0d96006f82e7801be0b1e006c8028c0bec00a304890028c120400a3009b0028c02a400a3076f0028c000400a303e30028c1fcc00a3059f0028c0f1400a305d30028c0f0c00a305cb0028c001c00a303e50028c0f9c00a302eb0028c16fc00a305c30028c171400a305b10028c163c00a305eb0028c173c00a305ab0028c164400a305310028c161400a300190028c0f1c00a300ad0028c1cb400a308110028c143400a305df0028c055c00a300bd0028c030400a3013d0028c187400a306050028c1a9400a300850028c179400a306350028c18dc00a3063d0028c182c00a307810028c162c00a301270028c008c00a300210028c04ac00a303070028c048400a305750028c171c00a305770028c1e3400a301b90028c042c00a3025d0028c15ec00a3025f0028c01440b29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9d0023c038c008f00470062c17dc018b00d10062c02ec018b00f70062c03f4018b01590062c0404018b00c70062c0bcc018b00b30062c03140197066f0065c0b74019706c50065c1cec0197064b0065c1ffc0197078f0065c07140f2100c780718031e0e8600c782e28031e0b7e00c782de8031e018e00cb82ca8032e0d6e00cb82cc8032e024600cb839980512018f00e30063c0274018f07430063c0f9c018f07850063c15f4018f07d70063c1f74018f01450063c0b84018f07ff0063c0ba40f1d00c5817980316016600c5826f803160cde00c58268803160e7600c583ff803160ece00c583a48192a01770571005dc13ac017706db005dc1b0c017706d1005dc1654017707ff005dc16d40177) (ReplayFast.packedGroup 2 0x316098600c5802f817ca008f05c50023c16f4008f05b10023c0f94008f04590023c003c008f05eb0023c16ac008f05bf0023c177c008f06050023c179c008f06010023c116c008f02eb0023c155c008f03e70023c016c008f04eb0023c15c4008f06070023c1d0c008f))))
def a15 : List (Nat × Nat) := [(1,0x10007203801ac09c03901840b4056026808803a00c), (7,0x7030790390146064), (35,0x7033769920c4410007f03f41c80e006d835019e09c039016809e04d017008803a00c), (40,0x3f81e00cf04e01fc0e206c033817009e04d010007402600c), (55,0x3b483f81f80e006d833c1740a2050027013407e03081680ac04f026808803a00c), (56,0x1fc0fc07903c01d60e4070035812407203081680ac04d017008803a00c), (63,0x38e0fe07e03c81c807203081680ac04f026808803a00c), (72,0x8e83f81e00cf03f81c40d806702e013c09a00c), (74,0xe8217e0b803f81f80f207802000fe07203381780a004d), (75,0x18801d60cf05f02b412402e), (79,0xc9055408003f81e40eb067828812405c027813409602e011008003a00c), (81,0x1bb4c9010007f03c81e00eb07203801a80cf051027012407f03901c40d806702e013c09a02e011008003a00c), (90,0x5f807d03b81d60ca05781c40da04d), (93,0xbf057e07903901a80cf06482bc14409203880c405c004), (95,0x23a0fe07801fc0e206e036019c0bc050), (96,0x76b2fc04001d60db02e813407a01d), (98,0x1d08e061c707203240c804f), (99,0xc9057e0bf04b02000fe07903b81a80cf04701fc0e4071035817809e04d01800b803a00c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d82c9801b60bba006d83f9801b607c6006d82f3801b60b0a006d8302801b60c12006d82c8801b60bbe006d82fa801b60b9e006d82d1801b601a2006d82c7801b6011e006d82e2816fa003f0015000fc001c003f0001000fc002c003f0003000fc0c34003f0725000fc1cac003f0727000fc1804003f0047000fc116c003f0729000fc1a04003f07f3000fc0f8c003f03e5000fc01b4003f001f0038c01c4016f05a1005bc168c016f05d9005bc177c016f0591005bc181c016f05cf005bc028c016f058f02e24007e000e001f80008007e0016001f80018007e061a001f83928007e0e56001f83938007e0c02001f80238007e002a001f80368007e03f6001f822d8007e0e52001f83408007e0fe6001f81f18007e0612001f83be8007e0556001f80538007e078e001f82d18007e0bb2001f82c88007e0b9e001f82c78007e0b8a001f82df8007e0146001e8053c1204014f06010053c1fcc014f03e30053c0f94014f05df0053c17cc014f06050053c181c014f050d0053c1694014f009d0053c042c014f00a30053c1714014f058f0053c173c014f05910053c14c4014f05a10053c1dbc014f00ad0053c2044014f01570053c041c014f01430053c1d64104100a3804e8028e091200a382de8028e0b7e00a3804b8028e04f600a382ca8028e0d0600a383c28028e0db600a3817081f5a00db01fb0036c116c00db000b0036c1a0400db03e50036c164c00db05dd0036c1fcc00db03e30036c179c00db05850036c181400db06090036c164400db05df0036c173c00db05a30036c163c00db00710036c171400db02ab0036c16f400db05bf0036c09ec00db00b5003a40056000e001580008005600160015800180056061a00158392800560e5600158393800560c02001580238005608b600158394800560fe600158175800560aae001581f18005606020015838d800560e3e001582b68005600da0015800a8028e00de00a381e38028e0bb200a382c88028e0b9e00a382c78028e0b8a00a382df8028e04ea00a380358028e091a00a382b88028e04ae00a382838028e051600a382aa8028e05fa00a383518099200df06010037c0f8c00df03e50037c177c00df05f70037c181400df00830037c03a400df05e50037c1e0400df00ab0037c034c00df011f0037c22b400df012b0037c1d6c00df072f0037c1ccc00df01330037c189c00df06a50037c008c00df03d50037c18d40ae9001583408005607ca001582c9800560bba001583018005607c6001581f38005605d6001582f3800560b4e001582f4800560c0a001583c0800560156001582ef800560bea001582d180056010600158069800560ede0015804d800560c3e0015830d800560c3a00158093800560d4a0015801080056016e00158084800560c660015816a80056014e00148036c1fcc00db056d0036c000c00db071b0036c001c00db00010036c002c00db030d0036c1c9400db072b0036c1c9c00db06010036c011c00db045b0036c1ca400db06810036c0f8c00db04890036c09ac00db006f0036c028c00db03c70036c168c00db05d90036c1dbc00db00a90036c026c00db05910036c204400db05cf0036c02f400db058f0036c171400db05bd0036c16fc00db00970036c1a0c00db05950036c06d400db07850036c01b4019f02d900114028e000200a380038028e001600a380018028e0e4a00a383948028e0e5600a381868028e0e4e00a383008028e008e00a3838d8028e0fe600a382b68028e04d600a380378028e03f600a382448028e090200a3838f8028e07c600a382cf8028e078a00a382e98028e078600a381f28028e05d600a382ef8028e0be600a383028028e0a1a00a382f28028e0b4a00a383c08028e015600a380858028e045200a380518033e0b1e00cf82e78033e0b2200cf82988033e0b4200cf83b78033e013600cf80568033e102200cf80ab8033e017a00cf83c68033e028600cf80a48033e004600cf83998033e0e6200cf81838033e05b200cf81128033e047e00cf83378033e0ce205b08051c1e04014704890051c116c014707290051c1c940147030d0051c1714014705bd0051c16fc014700970051c1a0c014705b10051c15c4014700550051c1654014701b50051c2164014707a30051c1ebc014705c90051c1664014705b50051c1c44014701210051c1b4c014706e10051c054c0991006f80fd801be0912006f822d801be0d02006f81f2801be0b26006f82ee801be0c06006f83f9801be05d6006f82ab801be000e006f81f1801be0bce006f82c2801be0c0a006f82c8801be0bbe006f82e7801be0b46006f82c7801be0b8a006f82df801be0d06006f82b8801be036e006f80da801be0aaa006f80378028e03da00a382398083a008f07f30023c0f8c008f03e50023c176c008f05d50023c117c008f05910023c0f1c008f05a10023c10cc008f04350023c1424008f05130023c145c008f05cf0023c1dbc008f00a90023c026c008f00ad0023c0024008f072f0023c163c008f08110023c1664008f01570023c078c008f01e70023c0c1c008f01b50023c0514008f00e902fb4000e000e000380008000e0016000383f98000e05d6000382ab8000e07c6000382cf8000e078a000382e98000e0786000382e58000e0d02000381f28000e07ce000380018011e0b42004782d18011e0bb2004782ea8011e0bbe004782c88011e08b20047822d8011e0c0a004782e78011e0c02004782f38011e0b1e004782e28011e0b7a004782df8011e0b62004780078011e0bd6004782d58011e018a004782c48011e0ae2004780238028e0bca00a380558028e0d9a00a380658028e0c0e00a380718028e017600a3806b8028e02ba00a382fb8028e0cb600a3842c8028a019703e50065c003c019704eb0065c0bac019705570065c0f9c019703010065c15b4019707630065c22140197000d0065c20240197067b0065c1a1c0197044d0065c16d40197025f0065c13bc019705950065c0ba4019707390065c1b4c019707b90065c05ec10fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x158005800560d02001581f2800560b26001583f98005607c60015830080056008e0015822d80056002a001f800f8034e00da00d3805b8034e0b2200d382e78034e0b1e00d382e28034e0b7a00d382df8034e019e00d382d18034e0ede00d380548034e013600d384088034e011200d380478034e017a00d380688034e0d4a00d382fa8034e0c8600d384228034e05ee048c8067c0f94019f05df0067c003c019f06870067c01c40c0d00b78298802de00f205a08038c027400e302eb0038c155c00e303e70038c16f400e305bf0038c16c400e304eb0038c15c400e305070038c17ac00e306830038c155400e305ab0038c0b8400e306a30038c02ec00e305950038c1e140fad006d8340801b607ca) (ReplayFast.packedGroup 2 0x860b8a0021825880086095600218393800860e4a00218186800860e360021838f800860bca002182d2800860f02002180118008600420047816c8011e05aa0047800f8011e02120047838c8011e0a860598800fc1c9c003f06c1000fc074c0b2d00158001800560e4e00158395800560e520015839280056061a00158003800560002))))
def a16 : List (Nat × Nat) := [(1,0x8003901c00d604e01c80b4056026808803a00c), (10,0xf207203801ac0cf04e01c80b4056026808803a00c), (15,0xc4010107a02c8128034), (16,0x76b32405f023810107983c413807f02e008003a00c), (54,0x1fc0f207803a81c80e006782480fc07202d015809e04d017008803a00c), (55,0x38183f81f80f2075039013808003f81c80b4056027813403a00c), (56,0xc400f207383901a80cf05f02c014409203f81c409e04d017008803a00c), (81,0x620075833c17c0b004901fc0e204f02680b803a00c), (83,0xe060fe07c03c81e00eb072038019e0be058024810007f03901680ac04f02680b803a00c), (91,0xd8a0fe07903c01d40e407001c80b4056027813403a00c), (101,0x38197e02000fe07e03c81e20e406a033c15e08e03f81f40c004f02680b804401d), (103,0x1c0cc400f207803a81c80d406782f816009203f81c809e04d017008803a00c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5804d80356015a00d582fe80356102200d580718035602ae07b6805ec1fcc017b02eb005ec155c017b083f005ec161c017b0303005ec0f8c017b03e7005ec1714017b05bf005ec027c017b033d005ec0da4017b004d005ec0eb4017b00b9005ec0ba4017b06ff005ec1cec017b0549005ec0e64017b0353005ec053c017b0771005ec02cc017b054f02a3402e607ce00b98175802e60aae00b982de802e60b7e00b982d8802e60bd600b982d5802e6017600b98275802e6107e00b982c3802e6017200bd8246802f600e200bd8069802f60e8e00bd83b3821fa017305bf005cc16f4017303e7005cc028c01730097005cc1d1c01730767043f4027e05d6009f82ab8027e107e009f82c38027e0606009f83b78027e0136009f80568027e1022009f80ab8027e0a92009f83df8027e05d2009f83978027e0e66009f83988027e05fe009f80718027e0cb2009f83a3819d2002b000b000ac1fcc002b02eb000ac155c002b083f000ac161c002b0003000ac0fec002b0681000ac0f94002b0593000ac0fe4002b0677000ac1784002b040b000ac1024002b0303000ac0004002b0007000ac0f8c002b03e7000ac0e3c002b0509000ac1614002b03b3000ac0dbc002b0041000ac0ef4002b0571000ac117c002b0591000ac1dbc002b00a9000ac026c002b04eb000ac1d04002b05cf000ac163c002b05c5000ac1ad4002b05bd000ac1e8c002b05b1000ac0ddc002b009f000ac1cac002b0015005cc1df4017303bf005cc0334017306d5005cc045c0173011b005cc02e4017b02f304394027e077a009f83688027e07ce009f81d98027e0152009f83b78027e071e009f835a8027e0b8a009f83a08027e0136009f82f38027e0bc6009f81b78027e0a12009f81fd8027e07f2009f833b8027e0bc2009f82068027e0606009f803d8027e0bf2009f804b8027e013e00bd805e8035606fe00d582d3803560f0a0578803dc1b4400f705c5003dc16f400f7036f003dc142400f7038f003dc0c0c00f703e7003dc034c00f7037f003dc1e1400f700d9003dc01ec01ab0747006ac1d9c10fd007b81c7801ee0a12007b81b7801ee01a6007b81bf801ee0ae2007b80e4801ee0396007b8283801ee0346007b8170801ee0aaa007b81ca801ee00a6007b80d9801ee0db2007b803d803560f5e06e08069c15c401a707690069c1a8c01a7050702aa402f60b8a00bd82de802f60e8200bd804d802f6015200bd83b7802f605d600bd8155802f603f600bd804f802f6016a00bd8310802f601ee00bd830e802f60a5e00b88005c1fcc001702eb0005c155c0017083f0005c161c001700030005c0fec001706810005c0f94001705930005c0fe4001706770005c1784001704090005c1034001703030005c0004001700070005c0f8c0017000b005ec0c34017b0725005ec1ca4017b072b005ec1c6c017b03df005ec0054017b007f005ec1524017b0757005ec1d6c017b00af005ec163c017b05cf005ec1644017b0531005ec0f1c017b05a1005ec196c017b009b005ec178c017b0811005ec1794017b013d0096402be0b8a00af8010802be04ea05be803fc0f7c00ff0157003fc056c00ff0069003fc0ec400ff076f003fc026c102100698204801a6081a006983c0804b20043072f0010c1ccc00430731033a4005607be0015820480056081a00158181800560002001581f1800560fe6001582cf80056078a001582e9800560786001582e580056000e001581f280056071e001582c2800560766001582d3800560b22001583b7800560136001583c0800560b9e00158096800560b1e0015809980056027a001582e28005600460015805c800560b7a0015816c80056015e001582d881f4a001707f30005c0bac001705570005c20fc001705870005c0fec001706810005c0f94001705930005c0fe4001706770005c1784001703030005c0f8c0017059f0005c0f14001705d30005c0f0c001705cb0005c002c002b0021000ac0f1c002b05a3000ac1764002b076f000ac026c002b072d000ac02b4002b0591000ac2044002b05cf000ac055c002b058f000ac1524002b07bf000ac0ba4002b072f000ac1ccc002b0731000ac0bfc0029002183f98008605d6002182ab80086107e002182c3800860812002181fd8008607f200218206800860606002181f18008607ca002181f380086001e0021832d800860a4a0021802d800860bc6002182f28008607be002183c0800860d9a002180968008602b60021809e800860a9200218174800860eb600218397800860e660021839880086002a002182c7800860b9e002182c8800860a62002182d08008601360810800ac1714002b0675000ac1d8c0b7d000b83f98002e0ada000b81808002e05d6000b82ab8002e107e000b82c38002e0816000b82048002e0606000b81c78002e0766000b81b78002e09d6000b83b18002e0152000b80348002e1012000b80068002e0cf6000b84288002e0b4e000b81bb8002e05f2000b817e8002e077e000b83c08002e0d96000b82c18002e0daa000b80a08045a000707f30001c0bac000705570001c0004000700070001c1a04000703e30001c0f940007000b0001c000c002b030d000ac0084002b0601000ac005400ff0589003fc130c00ff0663003fc031400ff0605003fc168c00ff05e7003fc1dbc00ff00a9003fc026c00ff007f005ec02b4017b0811005ec1c6c017b00bd0069c181c01a706a50069c011c01a700d103214008600060021818680086000e00218000800860016002183f98008607c6002181f28008605d6002182578008608b20021825580086090600218243800860bb6002182ea800860b22002181e3800860b42002182e7800860d0a002183b78008601520021804d800860b1e002182f180086045a002182f380086015a0021840880086017a0021809e800860d4a002180108034e0bfa00d380238034e05fa00d3806b8034e0fc205e48023c038c008f01070023c055c008f03e30023c0f94008f02eb0023c1874008f001d0023c020c0c85) (ReplayFast.packedGroup 3 0xbd83b1802f6091a00bd82aa802f604da00bd802c802f603fe00bd80db802f60f2e00bd8145802f60e4a00bd80e5802f6045200bd824f802f6085200bd80b7802f6044a00bd817980922002b0589000ac0f9c002b03a9000ac0dbc002b004100304002e0006000b82058002e07f6000b81fc8002e081a000b81818002e0fe6000b81758002e0aae000b80008002e000e000b81f18002e107e000b82c38002e00160015800a802f601aa00bd82ec802f60baa00bd82c8802f608b600bd82e7802f60b1e00bd82e2802f601b200bd805e8036e013e00db83928036e0e5200db81b48036e075a00db80518036e00e2048c806cc1cb401b3074301d64035607ca00d581e3803560b4200d5832d803560ede))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3010045c0bac0117076f0045c02a40117009b0045c02b4011708110045c055c011707bf0045c0bfc0117008b006dc0a3c01b702fd030e402f6060200bd83f9802f605d600bd82ab802f60b1200bd8188802f6061e00bd80f9802f6088600bd8223802f600be00bd8181802f60ff200bd819d802f6074600bd81c2802f606ce00bd82ed802f60152) (ReplayFast.packedGroup 0 0x117))))
def a17 : List (Nat × Nat) := [(1,0x3901c00d604e01c80b4056026808803a00c), (5,0x3901c00d606782700b4056026808803a00c), (10,0xfe06703240fc07302d015809a022), (16,0x19201e40ee072033c17c0b003f80fc05c022), (35,0x2c20fe07802000fe07203881b00bc05c02d01580a004f026808802400c), (52,0x5f01f808003e81cc0b801d), (61,0x19202000fe077039c19e0be04001f80e6071027813405c029011008003a00c), (63,0x17f07e038010007f039813c09a01d), (69,0x10007f03c41d00d003f81cc0c204f026811c03a00c), (79,0xc900fe07803901a80cf04001fc0e606102680b804401d), (87,0x19201e40f1072033c17c0b003f80fc05c022), (92,0x62008003f81e40e406a033c17c0a204901fc0e204d017008803a00c), (94,0x1fc0f107203801ac0ce04e01cc0b4056027013405c01d), (105,0xee073833c17c0af056828812402e), (106,0x6ef07f03c01c80e003f81e80ec06a033013c09a01d), (108,0xf007002040fe073)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398257800e608b20039822e800e6095600398241800e6090e00398245800e60962003982ed800e60baa003982c8800e6078e003982e7800e60d0a003982c7800e60bc6003982e2800e60b7a003982df800e60b62003983b1800e604ea00398006800e60cf600398428800e605f200398225800e604b20039817e800e60f4a003982d2800e60b6a0039836a800e6008600398454800e60b2a003983c2800e60da60039801c8014e05d20053839c8014e0eca0053837f8014e0e76005381268014e049e005382e48014e0b32005383378014e05e2005381798014e0ee2005380188014e09da07b4801cc16fc00730571001cc09d400730763001cc1a0c007301c9001cc0b84007302df001c4010e05fa004382e28010e0b7a004382d88010e0bd6004382d58010e0b7e004382b88010e05d6004382ab8010e107e004382c38010e0ad20043817a8010e07ce004382f28010e04ca0043803e8010e01560043845b8010e0d6e004381268010e04aa004383628010e0b320043837b8010e05e6004383378010e000a0030801cc16f4007305b5001cc22a400730595001cc15ac00730785001cc1b4c00730053001cc015c00730043001cc00e4015b05970056c1d54015b01d10056c0754015b02d50056c05f40abd00a18001802860e4600a183f9802860ad200a18175802860aae00a180038028607c600a181f280286014200ad821c802b6083600ad821d802b6001e00ad8295802b6078e00ad82ec802b60b2200ad82e7802b60b1e00ad82e2802b60b7e00ad83b1802b604ea00ad8006802b60cd200ad8225802b60e7204e48050c001c014300010050c000c0143000b0050c1c8c014307f30050c0bac014305570050c20fc014305870050c15a4014303e30050c167c014303c50050c174c014303c30050c172c014303e50050c0f9c014305250050c016c014300350050c17140143058f0050c173c014305910050c176c014305310050c116c0143022f0050c0f1c014305df0050c1814014305e50050c1b340143006f0050c07ec0143009b0050c22e40143020f0050c0b44014305710050c2134014305c30050c16c4014305eb0050c16ac014307ff0050c02a40143066f0050c02cc014100a98172802a60e8e00a983b9821fa014302eb0050c155c0143083f0050c161c014303e50050c0f9c014308090050c20cc014305b50050c1654014306d703ea4026e0e46009b817a8026e088e009b82228026e0df60822801bc0b6c006f03dd001bc0f6c006f06a5001bc00dc005d008b83918022e0602008b817a8022e0cde008b837b8022e109a07bc801ac1494006b0723001ac20fc006b0587001ac15a4006b05bd001ac16fc006b05b1001ac2214006b0763001ac0034006b05eb001ac1234006b0809001ac20cc006b044d001ac16ac006b05b5001ac1654006b06d3001ac1f74006b07ff001ac05b4006b06f500bd4002e07ca000b82f38002e0bc6000b8005800d608b200358241800d6090e003582ea800d60d0a03c68005c1424001705e70005c1c8c001707f30005c15a4001706810005c0f94001705930005c0bac001705570005c0f8c001703e70005c14ac001705850005c18140017045f0005c16440017065f0005c173c001705250005c163c001705c50005c16f4001705bf0005c22140017000d0005c15c4001704bb0005c111c001701fb01074000e0fe6000381758000e0aae000380008000e000e000381f18000e07ce000380018002e081a000b81fb8002e07f2000b81fd8002e0816000b8005800d60b120035800a800d601160035801a8026e00c2009b806a8026e009a009b82ec8026e0baa009b83b78026e013600a18056802860b2200a1822d80286102200a182e7802860c1600a180ab802860b1e00a182d5802860f7e00a182e28028601c600a182de8028606d600a182d8817aa006b07f3001ac0bac006b0557001ac0054006b00d9001ac1624006b0311001ac0c3c006b01f3001ac017c006b03fb001ac0fe4006b03f7001ac0c0c006b03e3001ac167c006b03e5001ac0f9c006b07f9001ac0cec006b059b001ac0e8c006b0385001ac0d9c006b03a5001ac176c006b0531001ac173c006b076f001ac02a4006b048d001ac0f1c006b058f001ac196c006b05c5001ac178c006b05bd001ac16c4006b05eb001ac16ac006b060b001ac1634006b03cd001ac00d40143073b0050c1a74014300b101a8400d60b1200358187800d607a2003581e6800d60676003581b3800d60aaa003580ff800d6014200358054800d60ede00358204800d6081a0035805e800d60d220035809e800d602ae0035842e800d60f7e00358155800d605fe0034805ec0e14017b033b005ec0d9c017b0555005ec06dc017b076f005ec0bcc017b00b1005ec0d44017b016f005ec063c017b0197005ec066c017b0185005ec1d14017b0749005ec0d1c017b0183005ec152c017b031f005ec1e2c017b0397005ec1b0c017b0371005ec1e0c017b073303d8400d60b1200358187800d6079a003581c2800d6036e00358167800d6014200358054800d607f600358175800d604ba0035805a800d604c2003581bc800d60db60035801a802f6039600bd8350802f60ece031e801ac1624006b030f001ac0f44006b03cd001ac1dbc006b0167001ac05bc006b031f001ac0d44006b07ad001ac02c4006b072f001ac00d40cc1008b80008022e0fe6008b81758022e0aae008b80018022e0016008b800a8022e0b12008b81888022e061e008b80f98022e0886008b82238022e00be008b81fb8022e0606008b81f18022e0b3e008b81e28022e0ba6008b81e18022e0b96008b82e08022e0b72008b80038022e07ce008b805e8022e00c2008b80268022e0ede008b80548022e0136008b83968022e011600db84088036e0e4a00db83938036e0e3600db80ab8036e027a00db80348036e0a9200db828c8036e071a00db81b68036e0e5e00db83998036e08be00db82468036e0aaa00db833e8036e073e00db80db8036e031e054a8026c0da40099) (ReplayFast.packedGroup 3 0x6830029c1e8c00a705a70029c17a400a705b50029c1e0400a700d70029c234c00a700cd0029c1b5400a700f30029c17d400a701050029c216400a700550029c06d400a707af03704010e09d6004382848010e0ae20043841f8010e0b0e0043832b8010e013a0043817a8010e0072004382468010e0bea004380f58010e11a6004381078010e0b4e004380fe8010e0ca6004382aa8010e0e8e0043839c8141a00730571001cc0bd4007301fb001cc083c00730445001cc07b4007306fb001cc139400730555001cc1ce409b9000b83f98002e05d6000b82ab8002e107e000b82c38002e0006000b82b48002e05ea000b80008002e000e000b81f18002e07ca000b81808002e0e46000b8005800e60142))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5690021c0004008700070021c0f8c008703e70021c179c008705090021c1614008706090021c18140087052b0021c117c008705910021c0274008706570021c173c0087058f0021c1714008705bd0021c16fc008705b10021c15c4008704eb0021c17ac008705ab0021c02ec008700430029c0c3400a707250029c1ca400a7071d0029c1c8400a7) (ReplayFast.packedGroup 1 0x8706810021c0f94008705930021c1774008706030021c002c008707f30021c0bac008705570021c20fc008705870021c000c0087))))
def a18 : List (Nat × Nat) := [(1,0x1c80e006b02700b4056026808803a00c), (5,0x7883901ac0cf04e01c80b4056026808803a00c), (26,0x31003f81e40f107203841a80cf06482880fe072017008803a004), (27,0x2f017007c02000f807402600c), (28,0x10007703ac1c20de06d834019e0c9057828812402e), (33,0x1e40e406b033c14409c03f01c80b4056026808803a00c), (38,0x55507003581a807303001580a8022), (69,0xba00f2078838419e0be051024804401e), (77,0xf107583841bc0d4068033c1920c7), (84,0x2fc04001fc0f207882c4144090027808803a004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52b005ec0f1c017b05d9005ec1644017b05cf005ec163c017b05c5005ec16fc017b00850041c020c017b071d005ec1c8409d10085821d802160872008583a3802160e72008580298021602ee04d88041c106c010702f50041c191c010702510041c15fc09d1005383a38014e0e7201ce8021c18040087000b0021c1fcc008702eb0021c155c0087083f0021c161c008700030021c0004008703e30021c0f94008700430029c014c0107030d0041c1c74010707210041c12dc010700830042c116c010b042f0042c10d4010b05db0042c1754010b05910042c0f1c010b05cf0042c177c010b006f0042c163c010b06050042c181c010b04810042c1714010b05e50042c1694010b00e30042c17cc010b001f0042c1e04010b00ab0042c035c010b00c90042c0424010b04bd0042c04fc024d008380018020e00a60083838e8020e0e52008383928020e061a008380218020e0fe6008381758020e0aae0083841f8020e0b0e008382b48020e0002008380038020e07c6008382958020e08be0083804180216091a008580378021603d6008581e3802160bb2008582c8802160b9e008582c7802160b8a008582df802160ae200858275802160a0e008581078021603fa05548041c1fcc0107045f0041c000c0107052b0041c014c010707290041c1c94010705690041c0bac010705570041c001c010701fb0041c020c010b05710042c13ac010b04dd0042c083c010b01ed02aa4020e05f6008382408020e0fe60083822f8020e0006008380298020e0e3a008380218020e0c02008380058020e05d6008382ab8020e107e008382c38020e0ad20083817a8020e0002008381f18020e0b3e008381e28020e0ba6008381e18020e0b96008380038020e07ca008381f38020e0b7e008382e18020e0b8a008382d88020e0b1e008382f58020e10b2008382e78020e0b56008382c88020e0a620083800c8020e078e008384178020e0bbe008380508020e0c0a008382f28020e0f02008380558020e01ae008380428020e00a206368029c010c00a706010029c002c00a707f30029c0bac00a705570029c20fc00a705870029c000c00a705690029c000400a700070029c0f8c00a703e50029c0f9c00a700530041c116c010704170041c1e6c010705db0041c1754010705910041c144c010703c70041c173c010704eb0041c177c0107058f0041c181c010705c50041c1d0c0107009d0041c038c010705bd0041c16c4010705eb0041c16ac0107085f0041c0334010700bd0041c1234010705f70041c07ac010700830063c0344018f015d0063c113c018f07ef0063c0bc4018f00fd0063c0564018f01010063c036c018f02f30063c13fc018d00db81078036e0f5200db81688036e09a207fe805ec0f9c017b02eb005ec155c017b0569005ec1e6c017b03e5005ec177c017b0607005ec1714017b05bd005ec0334017b083f005ec161c017b085f005ec038c017b009d005ec1d0c017b0605005ec13ac017b0413005ec1804017b0481005ec17cc017b00ad005ec036c017b00bd006ec02c401bb05e5006ec0b4401bb016d006ec035c01bb07ff006ec1fbc01bb00fd02684036e05e600db827f8036e039600db80e68036e05d200db835e8036e0eca00db837f8036e05be00db82e48036e034a00db82cc8036e021a00db83c18036e053a00db83da8036e0b4a00db81108036e04b602a08066c1b0c019b06d10066c1ffc019b05b50066c05b4019b06f50066c057c02f500bd81f3802f6107e00bd82c3802f610be00bd82e2802f60b7a00bd8071802f60e8600bd83cd802f6082e00bd81f2802f605d600bd8056802f6016200bd80b6802f60ab600bd83ff802f60fb600bd82ca802f604c200bd83a7806fa0163079b0058c0bd4016301cb0058c0ba4016307390058c1d94016306ff0058c093c0163064d0058c1724016305990058c0884016300b30058c1e0c016307b502d2402b60b8a00ad82de802b6013a00ad8170802b6036a00ad80d6802b60b3200ad82ca802b60f0607d68029c000c00a707f30029c15a400a702f50029c0bac00a705570029c001c00a7052b0029c117c00a700530056c15c4015b04eb0056c00e4015b048d0056c07ac015b020f0056c11a4015b01fd0056c0944015b05550056c1d1c015b073902834014e0fe60053822f8014e0006005382958014e0086005383008014e0016005381758014e0aae0053841f8014e0b0e005382b48014e05ea005380008014e07c6005382cf8014e078a005382e98014e0786005382e58014e000e005381f28014e07ce005382df8014e0b86005382e28014e0b62005382c78014e0bd6005382e78014e0b56005382c88014e0a62005381e38014e0bbe005383038014e0e860053804e8014e014200538029802b60bee00ad8037802b601a200ad8113802b60ca600ad83f7802b60f5200ad816e802b60dee00ad807e802b60ffe00ad8337802b6000a04d08029c0f9c00a707f30029c0bac00a705570029c000c00a705690029c001c00a703e30029c167c00a703c50029c174c00a703c30029c172c00a705c30029c16c400a705eb0029c16ac00a7000b0029c0f9400a705bf0029c171400a7058f0029c173c00a705910029c14c400a703c70029c177c00a706070029c028400a706050029c117c00a7052b0029c010c00a706010029c20fc00a705870029c000400a704810029c0bec00a708590029c014c015b00190056c1794015b07810056c02ac015b00d70056c0214015b0051031b402860db600a1836180286116e05948042c035c010b083f0042c161c010b00e30042c0274010b07430042c16c4010b05eb0042c16ac010b03e50042c0f9c010b07ef0042c1f7c010b00fd0042c04fc010b067f0042c02140143012b0050c1344014301210050c22dc014305770050c1f5c0b29005783a18015e1172005781078015e0ffe005781688015e0d86005783cf8015e01fa04d08029c0f9400a703e70029c089c00a702ab0029c1ea400a707a10029c1ffc00a705950029c1b0c0fb5) (ReplayFast.packedGroup 3 0x582438001607ca00058241800160baa000581e3800160d0a000582fe800160b62000582f5800160b560005805080016107e000582c38001601c60005804e800160e86000582f180016095600058257800160026000581788001602ba000582fd80016017a00058272800160f4e0005816e800160e8a0005837b80016103200058273800160cde000580028031e05fa00c782688031e01fa00f6805ec1d0c017b02ef005ec088c017b0221005ec1844017b05a5005ec1c34017b00c9005ec042c017b0821005ec04740225008781758021e010e00bd82168113a0087000b0021c000c008707f30021c15a4008700010021c001c008703e30021c0f94008702eb0021c010c017b041b005ec003c017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b10002c17ac000b05ab0002c0284000b083f0002c161c000b00010002c178c000b05e70002c038c000b009d0002c1d0c000b02f50002c0014018f007d0063c2324018f00bd012a4001607ce000583f98001605d6000582ab800160ad2000582458001608ba000581f18001608b2000582ed800160b22000582e7800160b1e000582e2800160b7a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x45d0002c0f8c000b04590002c176c000b05910002c173c000b058f0002c1714000b05bd0002c121c000b03e50002c120c000b05d50002c0f1c000b06850002c17f4000b) (ReplayFast.packedGroup 0 0x2c0f9c000b07f30002c0bac000b05570002c000c000b05690002c122c000b))))))
def a19 : List (Nat × Nat) := [(2,0x2000f307803901bc0d606782700b4056026808803a00c), (33,0x7903901ac0cf04e01c80b4056026808803a00c), (41,0x1dc0af055029814202e), (43,0x57e08003c01dc0e106f036c1a00cf065031814409203f81c40d80500278080018004), (65,0x3f81e40f007203841bc0d006783301460a0), (66,0xcf057828c14202e), (67,0x1d40da06582ac09e04d), (80,0x17e0afc0e1068033c1920a204901c4062004), (86,0x19201d60af05581fc0e204f02680c003a00c), (88,0x76b32404001fc0ee07083781a00c905782a812608e04001fc0dc04f01800b804001d), (94,0x3b596981e00e106c83240fe071037019c0a0030), (102,0x17e0afc0e1068033c1920b005781c4062004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8d8005802360c02008d817a802360d02008d81f2802360b26008d81278023604aa008d837d802360e72008d837a802360dee008d817880236044e008d8021802360832008d8244802360cbe008d801680236107a008d840c802360c0a008d83038023609b2008d82fc80236014a008d8361802360bca008d81af8023601be08d28021c0b74008706010021c1fcc008702eb0021c155c008705890021c0c440087030f0021c07cc0087005f0021c0f8c008703e50021c15540087048d0021c0b3c008702fb0021c008c008704c30021c198c008700c50021c190c008706050021c1f64008705e70021c02cc0087072f001b4008e0fe6002381758008e0aae002382c48008e00be002381878008e0622002381f18008e07ca002381f38008e0ff2002382988008e0b0a0023800c8008e078e002382868008e0102002381ff8008e0bbe002383208008e0c0e002383528008e0626002383a18008e01fe002380528008e0d8600f48005c0bd4001703010005c002c004704c70011c119c0047024d0011c1d1c004707390011c1bd4004704f10011c0164004702ff0011c1234004702830011c10640047002d026c4002e0602000b817a8002e049e000b837d8002e0e72000b837a8002e0dee000b82788002e00b2000b817f8002e091a000b81418002e0832000b801681362000b00030002c0bd4000b07f30002c0bac000b05570002c0004000b03e30002c0f94000b03e70002c20fc000b05690002c161c000b000b0002c010c000b04590002c1174000b04830002c121c000b048b0002c176c000b05d50002c1644000b03c70002c173c000b06850002c163c000b05e30002c17f4000b05c50002c179c000b07430002c0274000b00e30002c16f4000b05b10002c17ac000b05ab0002c0284000b00050011c1cac0047071d0011c1c84004705e50011c01f4004708c90011c1694004700ab0011c035c004700bd0011c042c004708210011c1f7c004702530011c05640047008d0011c08e4004701430011c1cbc0cdd000581f3800160fe600058175800160aae00058001800160ad2000582458001608ba000581f18001608b2000582ed800160b22000582e7800160b1e000582e2800160b7a000582438001607ca00058241800160baa000581e3800160d0a000582fe800160b62000582f5800160b560005805080016000e000582df800160ae20005841f800160b0e00058000800160bc6000582f38001601c60005804e800160e860005817a80016000a002381798008e04120023811c8008e0cde002383b88008e0e5e002380638008e0bca0023803e8008e1192002383c08008e01560023806b8008e017a002380488008e049a00238011803260f2a00c983a2803260e7200c9816c803260a8605988063c1dc4018f05c50063c16fc018f04870063c12ac018f045d0063c12bc018f03e70063c0bac018f00130063c0bc4018f00370063c182c018f054f0063c00c4018f05990063c1adc018f074d0063c13cc09cd) (ReplayFast.packedGroup 3 0x2f8303800be0fb2002f81ee800be07b6002f82f3800be0bca002f83fd800be01c6002f8397800be0576002f82ac800be005e008182508020602c20081804c8020605a200928013c0fd4004f03f30013c1fcc004f02eb0013c155c004f00050013c1624004f005f0013c0c3c004f03110013c0004004f03e30013c167c004f03e50013c0f9c004f07f90013c166c004f05310013c1614004f00190013c173c004f03c70013c1434004f00810013c163c004f05df0013c1904004f05c50013c1814004f06070013c0f64004f03dd0013c16f4004f00bf0013c0304004d008d83f98023605d6008d82ab802360b12008d802f802360622008d822380236088a008d822180236061e008d80f98023608be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2782338009e049a0027837a8009e0e8a0027816e8009e08e2002782398009e08de002782638009e05e60027802f8009e088e002781878009e03e6002780058009e0c02002781f18009e07ca002782aa8009e091a002780218009e059e0027817d8009e07e6002781f78009e015600278013800be0986002f8331800be018a002f8321800be0c0a) (ReplayFast.packedGroup 1 0x2780028009e0b12002781888009e08860027817a8009e088a0027822f8009e000e002780008009e011a))))
def a20 : List (Nat × Nat) := [(2,0x3901ac0cf04e01c80b4056026808803a00c), (5,0x8003f81e40f107403981c80e106d83601a80d0067024810c02e), (17,0x1fc0f207803901ac0ce04801c80b805a02b013809a022010007401800a), (19,0x2000f207203841ac0d4066032414409c04901c80b4056026808803a00c), (70,0x10007f03c81c80e106f035819c09203901680ac04d017008803a00c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1135 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1135 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1135 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1135 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1135 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1135 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1135 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1135 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1135 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1135 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1135 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1135 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1135 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1135 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1135 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1135 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1135 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1135 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1135 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1135 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1135 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1135 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1135 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1135 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1135 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1135 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1135 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1135 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1135 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1135 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1135 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1135 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1135 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1135 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1135 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1135 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1135 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1135 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1135 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1135 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1135 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1135 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1135 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1135 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1135 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1135 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1135 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1135 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1135 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1135 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1135 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1135 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1135 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1135 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1135 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1135 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1135 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1135 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1135 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1135 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1135 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1135 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1135 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1135 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1135 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1135 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1135 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1135 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1135 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1135 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1135 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1135 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1135 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1135 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 18, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1135 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4754) : outRef i%2≠0 → outRef i/2<1135 ∧ newAt (outRef i/2)=i := by
  by_cases he0_37 : i<2368
  · by_cases he0_18 : i<1152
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
      · by_cases he9_13 : i<832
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
        · by_cases he13_15 : i<960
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
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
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
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
      · by_cases he27_32 : i<2048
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
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases he32_34 : i<2176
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
  · by_cases he37_56 : i<3584
    · by_cases he37_46 : i<2944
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
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
      · by_cases he46_51 : i<3264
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
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
    · by_cases he56_65 : i<4160
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
          · by_cases he58_59 : i<3776
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := routePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
          · by_cases he62_63 : i<4032
            · have h := routePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
      · by_cases he65_70 : i<4480
        · by_cases he65_67 : i<4288
          · by_cases he65_66 : i<4224
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
          · by_cases he67_68 : i<4352
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
        · by_cases he70_72 : i<4608
          · by_cases he70_71 : i<4544
            · have h := routePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · have h := routePg71 ⟨i-4544,by omega⟩
              rw [show 4544+(i-4544)=i by omega] at h
              exact h
          · by_cases he72_73 : i<4672
            · have h := routePg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4754 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4754 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4754 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4754 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4754 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4754 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4754 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4754 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4754 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4754 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4754 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4754 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4754 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4754 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4754 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4754 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4754 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 47, newAt (1088+i.val)<4754 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1135) : newAt i<4754 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
