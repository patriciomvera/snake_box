import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xd2510a433821308504430870216115d0cd0758427076c1f81515087063054806d81b4150854106cd0cc056c426057815d10d817805dc45605e4433044c13c115045304e04350744158055c24f04c41ae0918245090c12e06ac1a900301f707bc1ee07b41a3068019f05cc172048411f else 0x28bc6d22a7c6d32584a2c18048d817f05ff2358600235d12244410d420e053814dc52820b4525275052620ac52720b09d344844451124448117843f0dd436020a43582350359209c95d0d70828234511f434422c44ed0d0077c1e206341be21001611dd418305fd088007077f0d505f9) else (if page < 3 then 0x436c6f41bc86f01bbc6d71b606e21b68bc53114bca18146091810b76181cc4314c452d14bcb39467117343ad0900dc436b2f00b330d9cb6d46411264360235096425a096cbc244481e50724b5405350bf4231186458d12344450d51b9c6f7260898328fc6fa2610a402acc6d425886d0 else 0x461516f452112f4384ac42b0d1eb465d18d446d0e02abcaae2ab4aa52a9cc482aa0c4a33810df28e4a4928d4c2e28d91f926749d947a5195462d14544b111943e90de25ec97925e09682f54bd8259c96e2f64bd42f5c87523748e020e48361e391cf45391c5464d169456512944590f9)) else (if page < 6 then (if page < 5 then 0x2bbcafc2bc0af82ac4f783e6cf763ec0f773e68a983bfcee93d70f9e3bacf5d3b689ca273095b255495123208ca20f083d3dacf693d9cf6620748203d44f4c3d206f53a30ee73a24f163a2cee61b046bc3bf4516146444d3b5cece0cdc23d08fce7e39dd20147f91f847d51ec466118e else 0x15545321194374097c1053f28fce3f30fcf3f44fcd3f40fd23f4cd8235e0d7541e0d603ed4fb73ee4fb8412d042410cfa43e98fa741a8d3d346cd1a40990273e30f8e4074ce33dfd0703360f643d88c9e3270c4d313cc403bc8bf32fd4e9b4050e722ee4fdc2fb0fde3ff4f222bc8afa) else (if page < 7 then 0x16ec5a3166c594163458215d856d158450e142050013e84f2138c4c813004b812c84a5126c48d120047010784190f183ab0e643884048bbe3f50b053f20adc3630d7a359cd413484cf233a4ce1335ccce328cc59312cc3e30c4bfb2ae8aa9292c9da264096f238484d20dc7a21bf06e3 else 0x2938a19284ca0d28089f427049bc26d49ad268c99c265c991250893c24d8928245c903238c8ba22d08ad22a08a0223886e218c85d2158811202c7f91fa47d11f207c21eec7a91da07631d387381c4c6b01aa86a31a746951a18672199c65b194064718d862918645e417785d717445ca))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x4ce4d8e4cd93354ccccef4cb13274c8929331813174a18c374c2d27d2fe12f549912f02b2525f4978ab249592e628f92e149149814b5d2d24b392274b2c6f64b212c74b152c448552c210c92c1482c1eb35a0d4f35f4d3334b8d0633ecc8f3220c8031e4c712ea4a8f2a24a8229d0a62 else 0x33152994a60ca44a553664d94ca24a2136431052824d893614a04bfd4d7935d49d4b6c49b4b314d5535449693534d48a9d49453514d40a29493934f4d389d2490534d4d3095c48f934b4d288d048dd3494d2082548b522c1bf92244d113431b312214d0534017d521b4cf451f484837a) else (if page < 11 then 0x3b80fe33b84fe13a9d0382c08dd13738dc73718db63698da1367cdb53694da0367898f3370cda2c88cc81bf475515505522d644642c78c290de41870618184007c7251c2c3d80e3037c0dec122362937435e53734ac0d234aad36f4aa936e4a8136c4a7d36b4da8cd94a6d29a4da5368 else 0x848c114acf333cc4bdb4060e8e1b58d843f009570974ecb3a84b002c04f302bfc9523ca025c11689532fb86c025509561bcc007232c156074821b2afc4252364aa135992be4af52b14afd2a9001506e40a4e5248153584d58f6e3dc50733dbd06f3d5cf553cd10663c1cf043c15048)) else (if page < 14 then (if page < 13 then 0x25e81d42f20c232ef45ea408d2964a2527949d928348412264971239494d243494126f490135f4ab92112368dda375c6b63700bc90ccc20c35ecd223088dd937288452f443611b54da30818dae0d8cdb90cc894900782313760cc33a7c01808eca2e3cc8d141e2cab708241dc2f688c3 else 0x2a88db306503722d8022b3b20e703688dcc3e0835618185f7206460a3720dc23710dcd004c3551b70dd41b7c8c22edc24a0d1cdd229286600d8819d3434dbb0768dd62ba8bb22e3081c36ac8ae3714da41fa8017006488f37042490034dc93430d6f35b46e82b8cdbd36f8c1e04d8341) else (if page < 15 then 0x205cdc31ea07ab36f0c96003c2341db4ad42b4882e2c7c1cd08ccabe091021808682202b68964003821f095822a08c8da80004e860d4433436fc44436d0db733046d937405f81454205369c2211e8c7a414501110cc43500db8208081c6eb0888ad809201ce0d181d50d903700d2021d else (if page < 16 then 0x2310342148021914a887c18088a12b5c4bd2138345080c2040db44852ae486a36b4daf19b0ad31b44db22b308bb222436c215c34e29186cd14e4abb36a8abc20bc6a8321850626e862e1b947b30d48ad61fd834c0d6c78d2f787da36b0dcf2f4cd5433087f736c48162060da90d5c7b1 else 0x4dd45fb082c5fd25c820d25c497f35f0ad9164c20a2ec434b0d28db0362c7b62b54492085c4ce08904cf18785fa12587aa)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4abd2af4abd2af4abc7544abd2af4abd2af4abd2af4abd2af080d2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abc22109e834129012af3444d034abd2af2cb12af0d0833d0d012af2c8001816f84f10ce82c60ad885033402012fc021813c00010ca05c108642c70d14cde else 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abc33f2c592af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af33312af4abd2af170c20f08592af4abd2af4abd2af) else (if page < 3 then 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abc5c04abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abc2be4abd2af4abd2af4abd2af else 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af)) else (if page < 6 then (if page < 5 then 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af else 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af) else (if page < 7 then 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af else 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af else 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af) else (if page < 11 then 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af else 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af)) else (if page < 14 then (if page < 13 then 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af else 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af) else (if page < 15 then 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af else (if page < 16 then 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af else 0x4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af4abd2af)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x8202100e80463e11d8f84463c09e01f008003e01a00b003a3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003bf00f806c02f1d088c7013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a0065d01e807401b7407a01d00dc6c2071a04d016807401e00d80480156c07601f00df601f00d802fb00e806c0176c03e01d00df601f00e806fe01d00d802e321118c026007002000c80580280088c02600b0038010006402c0148c02600b0038010006402c0088c02600b00380100064028008b203900c8056c806402a009e4032015004d901c806402fc806402e009e403201700ac5812c05601b006002e0120035700f805c00f5c03e01900bee01f00c805fe01900b801f500e806402b1004801400600200088038019100480140060020008803801110048014006002000880300113c05e01f007cf00f803c00f3c03e00f005cf017804401f3c03e011007de01f008803e7804401e0079e011007802fe011007802e1808c02600b003800d0050012680b403a00d9a02d00880366807402200db403a011006da01d006802ed0088034017d008803401724032011004d2019008802648044012007c8044012007,0xebc0e8e0e780e620dfe0d9a0d360cd20c6e0c410c2b0bc70b630aff0ad10aa30a8d0a2909fb09ce09a109730946091a090408a0083c07d807740746071806eb06bd0690066305ff05d105a30576054a051d04b9045503f103c3039503670339030b02de02b00282025601f201c401960168013b010e00e100b50087005a002c0000) else (0x7f02080fc06f0407e03700fff02080fc0770407e03b00fc101f80ec05f0407e03b01bfd02080f403bf408203d016c101e80b403b0407a03500ec101e80d405b0407a03b00ec101e80ec05b3b08fcec23b3b088ce817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d7902080e4033e4082039014c101c80a4033e408203901ac101c80d403304072035014c101c80dc03304072037014c101c80dc06b3708fcd816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601f00e006e02600b72037019805fa80e406a0159902c80e403601a00cc044012e20410188047881040620298203101480478810406202d820310168046080c405a029e204101880be080c405e0118203101780a6080c405e02d97847e5e1119702b80dc03e01800bc05400e9684a65a1119602b007803001680a804800c9602b00d803c01800b404800c9502a80d402e01600ac04400aec05a02b005f602f01680ae500a801c00c00520260120022500a803400e00600290130093480e4052009e4052025004c9420724052019006802c0128088009a80b4052025c204101080470810404201d,0xd970d690d3b0d0d0cdf0cb10c830c550c270bf90bcb0b9d0b6f0b410b2b0b150aff0a9b0a3709d309a509770949091b08ed08bf089108630835081f07bb075706f306c606980634060605d805aa057c054e052004f204c4049604680452043c03d803c203ac034802e402800253022601c2015e0130010300ed0089005c002e0000)) else (if page < 3 then (0x5842236007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c01400417c0ae04f00fdf02d813c03ffc0c205f00fe102f813c03f840be057027ff030817c0b7840be05b027fd02e813403bf40c205d00ee102e813403bf40c205d026e102e816c03bf40c205d02df90308164033840b204900ce102c815c033840b2057024d4c28b53099d4c22f53081f10308144023c40a204f008f1030814409f840a204f024d10278134023840a204f026d3c2834f08fd3c2234e03701780a004f025011801d9e04f023803f3c09e04b007e7814409e00fcf037814409f4d08ed3019806c02e014009a04a0066b027812c017ac0b604f025e3813c08e007a284368a103a084ee8212fa0847e8211da084468008002080f8078038018008304082031010e08104072031c102080f40638204101e80e70408203f010e0810407e031c102080fc0738204101f80f7f810407e01ffe04101f80be080fc05e01f,0xb870b710b0d0aa90a4509e109b309850957092908fb08cd089f08710843081507e707b9078b075d072f070106d306bd06a70691067b064d061f05f105c3059505670551053b052504c1049204630434040503ef038b035d032f030002ea02d402be02a80292027c0266020201d301a401750146011700e800b9008a005c002e0000) else (0x2fe137bf84befe129bf847efe111bf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe8586fa141be84eefa11dbe8446f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2111bc03e010007903a01a00b0038f207703a80e7f81dc0ce037fe077033815ff81e40ee037ba85b6e80f403c01d40e406402a00d3e81e40ea035b88586e2141b884eee2129b8847ee211db88466e2111b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030fe06f02780bff81bc0ce04ffe06f035813f881bc09e02ffe07103780bff81c40de04fe206f033813f881bc0d604fb603b00e006d035019009802cfa06d02680b7e81c40da02db503a80f406e03601ac09402af207103480a6cc0e603b01b80d0067023009ac6153b184aec214fb08506c212fb084b6c211fb08476c2119,0xb860b700b5a0b440b2e0b180ab40a500a3a0a240a0e09f809e2097e091a08b60888085a082c07fe07d007a2078c072806fa06cc069e0670065a05f605c805b2059c05860570055a0544052e051804b4045003ec03be039003620334030602d802aa027c021801ea01bc0158012a00c600b0009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0xc105c82840830106082f4083820bd05081070417a0b9020fe02f41740b40560270079fa0c105e82b7f41820bd05ae082f416a0adfd06082f4177820bd05d82b70417a0bb05afd02f81780bb05502680757a0bb055826f041720a904ce082e416a0a9f906082e416f820b905b8267041720b7054dc82dc14e097f405c02d41640a404a00d3d01780b805a8290128034ee05f02c015e0aa05300bbb817c0b005782a811c02eee05f02c015e0a604700baf01600ad055029011802cec05e02c015a0a404600b3a81740ac055828811402aea05d02b81560a204500abac1760af055f582ec15a0abeb05782b4157760af05682aee01600a90530290110028e805c02c01520a404400a39c16e0af053f382dc1520a7b705782a414fc00a104f0270130090010708304142091e10608284133820a104c8247841820a104fe0828413e091c1050827c133bc0be050027c13408e00f6f02f813e09a04b023803db60bb04f826ee014009904b0250110018d805c028013209404400635816c09804b824810c016d705b827c12f6e09f04c825f401600910470230110010ce04f024011e08a043003b3815c09e047822810c00ecf057827c11f9e0af048823efe17dbf85c6fe16bbf859efe161bf8506fe13b,0xe6c0e3d0e0d0dde0daf0d590d2a0cfb0ccc0c9d0c6e0c3f0be90bba0b8b0b5c0b2d0afe0acf0aa00a4a09f4099e094808f2089c084607f0079a076b073c070d06de06880632060305d405a5054f052004f104c204930464043503df0389035a030402ae0258022901fa01a4014e00f800c9009a0084006e00580042002c00160000) else (0x4d806e640332e01791008c7803e1400b0107883841830107c83c41830107e83841830107e83c41830107e83e41830107f83841830107f83c41830107f83e41830107f83f41830007f83d81dc0de05f01fa000fd07d03d01d80dc03e4001fa0fa076037017807c8083f41ea0edfc07d83c81d40da05d01ebec1d60db05dff83ec1b60bbff07d83ac177fa0fb07582eff41f60eb06dfc83d41d20d9f907b83a41b3fe0f706b82dffc1ee0e705bff83e41ee0b7ff07c83dc1cff00f507903901a80b403a4001e20ee07603401600708003c41dc0e806802c00e10107883a41a30107883b41a3fe0ef07382bffc1de0eb057f883bc1ce0cffc07683a81c80cc05601b3f41da0eb056fe83c41da0ebfa07703b01d60ca05501abe41e20e9054f883a41ce0a98003841bc0dc06c02800c10007083781b80d00500183801ba0da06a033013805cfc07003741a80cc04e0173e81bc0dc06d832813405af90708364133c00d106703301900900287803801a20cc06402400a1e20d10678247c41c20d1067f703781a00cf065031811ddc0de068033c19408e02777833c1960c7ef068833c09fde0d1067831fac1b60cf065c001820be05e02e01600a0808304142041808304172041,0xe1f0e0a0df50de00dcb0db60da10d710d410d110ce10cb10c810c510c210bf10b9a0b430aec0abc0a660a370a0809d909aa097b094c091d08ee08bf08900861080b07b4075d072d06fd06ce069f0670061a05eb05bc05660537050804b1045a040403ae0358032902d3027d024e021f01c901730144011500e600b7006000300000)) else (if page < 7 then (0x70027010a06000e5d027010a03a00e5b027010a03600e5a027010a03400e57027010a02e00e56027010a02c00e54027010a02800e4e021404601c9e04e021403c01cfe04c02140fc018fc04c02140f8018f804c02140f00189804281cc031e009804281c0031c009804281800317409804280e80316c09804280d80316809804280d00315c09804280b80315809804280b00315009804280a00313008501180627813008500f00627013008500e0063f810a07e009fe02140f8013ac04280b00273c08500f004e7010a01c009cc0214030013e7833b9e04ee3831b8e046e0830382040ff03ffe81f7ec0f7ea075f1038f781bfb40dbd606be9034f3819f840c3ba05ddb02dec81675c0afa2051bd01edd80eee40736a035b3019d780beb405b5602ba9014d3809e840433e01f,0x963092708eb08af0873083707fb07bf07900754071806dc06a00671063505f905bd05810545050904cd04910462042603ea03bb038c035d032e02ff02d002ba02a4028e02780262024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x6702e810a04e01d7f02d810a07e01b7e02d810a07c01b7c02d810a07801b7802d810a07001b7002d810a06001b7f02d010a07e01a7e02d010a07c01a7c02d010a07801a7802d010a07001a7002d010a06001a6702d010a04e01a5d02d010a03a01a5b02d010a03601a7f02b810a07e0177e02b810a07c0177c02b810a0780177802b810a0700177002b810a0600176702b810a04e0175a02b810a0340177f02b010a07e0167e02b010a07c0167c02b010a0780165602140e602cf005602140e002ce005602140c002cba056021407402cb6056021406c02cb4056021406802cae056021405c02cfe05402140fc028fc05402140f8028f005402140e0028e005402140c0028ba0540214074028b6054021406c028b40540214068028ae054021405c028ac0540214058028fe04281f8047f808503e008f8010a060011dd0214074023ac04280b0047fc09e04281f803df809e04281f003df009e04281e003d3c085039807bc013c085038007b8013c085030007b3813c085027007ae813c08501d007ad813c08501b007ad013c08501a007ab813c085017007ab013c085016007aa013c085014007a7810a02300f7f027010a07e00e7e027010a07c00e7c027010a07800e4e02140e601cf004e02140e001c,0xe8b0e4f0e130dd70d9b0d5f0d230ce70cab0c6f0c330bf70bbb0b7f0b430b070acb0a8f0a530a1709db099f0963092708eb08bc08800844080807cc07900754071806dc06a00664062805ec05b005740538050904da04ab047c044d041103d50399036a032e02f202b6027a023e020201c6018a014e011f00e300a7006b003c0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xad0555a002000809fc4eb9d44d79ac4c39b81dc06e95c49b93448790c4738e445d12fcbc0de02f45c224c4821989665806c016219107e0f10244a32803400a1ef0f2fca1da88ffca1dbc7c0be01f76c3a111ef6839f11ec780bc01e74038b11cf3c38b8e0170038e286efbb0d844631802c0061b00d374c19ce70325c9061e221c90623100280041880bf70e17ddf82e9be85cf740b4c42b730b4e1404a0052d215fd7c20d83011800cfe07e02140fc07cfe07c02140fc078fe07982140fdfc08503f01cff010a07c039ff03c010a07e0387c03c010a0780387f038010a07e0307e038010a07c0307c038010a0780307002140e6060f007002140e0060f806702140f004efe05d02140fc03afc05d02140f803af805d02140f003af005d02140e003ae005d02140c003a,0x9500938091408fc08e408cc08a8089008780860083b081707ff07da07b6079e07790755073e071a070306df06bb06970673064f0638061405fd05d905b5059e05870570054c0535051104fa04e304cc04b50491047a0456043f0428040403c8038c035d032e02ff02c30287024b020f01d301a40168012c00f000b40078003c0000) else (0x9981cc066e30703132f163808996640720193811bb44c3c08ddfc00ddb3003800c1bb8db225bddc6db9681b405adb46c512beda363ed8362ec635889565406a0153581a77571a6f4e1a1c49b260330099a20ce6249920190048cbc64bcb8649c9463511de4a31be4831ac740ba01d63631088df1b188f1a18863605b00db11183446b888c1f880c1b1a02d0069838bf222fc1c5fbc185f98b815c02ebf45e5116dfa2f3df82f2c580ac0165e62e888a6f3174ef217462805400a2e916f4447740b76223888144022b785a710fdbc2d4dba2d3c3c09e00f5a82c98876d41656d3164e1c04e0072ca15fc433648aff0c02600315f8ad2213848124012,0x7dc07b80793076e074a0725070d06f506d106ac06940670064b0633061b05f605d205ba05a2057d05590534051004f804e004bb04a3048b04670442042a041203ee03c903b10399037503500338032002fc02d702bf02a70283025e0246022e020a01e501c0019c0177015f0147012300fe00e600ce00aa0085006d004900240000)) else (if page < 11 then (0x35c18e097f706b831f641ae097d906b831fc81b40d606a024b6c1afcc0d6064031c10c046e5042ea82173410b92085a5042ca82163410b12085a3042c982162c10b0e085e6033f606d035ef03681afb819c08fdc0d2067b101c80d4066032008b5808fd816c037740b601bba05b025f702b805fb815c08fdc0b2057a901c80b405602a004b481240136409200992047004d100c805402601200099808eb011e6013d804ee013a804ee009003cfc0fe03f7923bfcf80fc03e77e3b5f6a3aa89ce7207901cbab1d044e3d58e87d50e7e271ea8741e8472d135f42397f4039589afa01cb79f1cae6a07501ab971c644cfcb0e2e267e58719e54717,0x7ca07a8078607640742070606f106a80693067e06690654063f062a0615060005eb05d605c105ac0598057705560535051404ca04b60495047404530432041103f003a603850364034302f902e602d302c002ae029c028a026b0247022f020b01f301ce01aa0185016d01480130010b00f300ce00b6009e007a0055003000180000) else (0x1b60ce0428013041780bb05782b410a02c8d038210005f02ec1600a001c8067fc1e40ef072033c1450007f83b81c80de06b82f81760a29a84cc07f037813f8e0d7067f7033c1820be05782a81237e03f81d80dc06102f010403f0007f83cc1bc0be03f4001fe0eb06f036c19e0be8003c41d60d005f02c015e08e0176f027803fd817c0b805b82c812de40ba05a02cc1440929843df12f894419e06e027812808d0207be0cf027812808de40ef072033c15e0a29843df068833c0dc05e027812808d1703b817c0b0053023805d0007083781b00d00505f027803ff810007f03701840bc05702800f8040017c105b82bc1540a904700ba660e3835c09fba0db05f027c12c08e00f77039c1820be05782a411c02ee706382f81600af04700bac008003081780b805001055400500180091603ac1780b0052023005910048013c06002000880300111002800c00400110070032000bc04101f00f0070030010007c03400ebf03f810007f03d01d809e03e9684ac013b803c010007d03881b80a0041016df01f808003f81f40e805c02080ef9683c81d407f03e81efc989ffbf89f7ab89ce7f8a065789be04022009002800c004e5e0f20757e03e01ea0f20720353b01600ad0550290119ce0e367432fe7232ef5832c157f60eb055fd83bc1d7da0eb055f783b41d7ee0e7053f4839c14fe40ea0730390145d60e7fb06d826f6c19609bdd06d826fec1ba0db,0x105110220fcc0f5a0f110ea00e620e3f0de90d850d3b0ce40c730c520c090bc00b4d0b010ab80a4509ed09a3098208f808a20871081b07b80762070b06d90681061d05c6053c04d804b4044303d20386036e0356033e0326030e02c4029f0256020d01f701df01c701a501830161013f011d00fb00d9009d00880066004400220000))) else (if page < 14 then (if page < 13 then (0x4e017007802000dc06802800c23805c02080f003a01400880336383800be05a027ec702d015b63899449c0f20275d004e0214039b1c4ca1c7079033f7789876d896f4e893f44893763895eb40846dd087f2408eef208a71a08df0608bf1008d7430926fc08b7761abf6389cb63884bf010007d03a01c40dc06802e010405bb1010bb18ce6085ba009e042807bd01780b805a82173810a07202d013f3c1600a004280422005002080c005a01d008803a000ff07d037817c08503f70307f02140fc072ddc6c502d015b4d0217c81ce0ce042c580bc058021407602f015ef02f813fc015808502080c4023740b6042810407e01faf05682a81200858f02780fe04f020807c0340110075d027813809b042dc01e008003f81c40d804f0208047f41600ad05502164010a0108b81dc0ea06082c015e0ac053023810a02eaa812e037013c07c03b01800bc05a004ce626a13309684ac17e0a702140fe06e030813c08203e007675042f4238c81a80cd0007d83dc1e40f107083781a80cf050024aaa013c05e00f0024b42560a701fc0f6077037019c0a004f0074d426612d09582fc0fe04001fc09e03e01bf903c41de0e4067828a7008003c81c80d006782c015a0a905101c26c07301f00e006e026e085f81fc07f03b01b80bc03dfc04802000fa07a0278134078030016808003a01100747013805c02080ec04001f00e80326a13301c40de04f8b01fa0eb06082c010a02c,0x107f101a0fb60f770f520f130ee10ea20e8a0e720e5a0e420e2a0e120dfa0de20dca0db20d9a0d820d6a0d520d3a0d220d0a0c8d0c750c500c1e0be20ba60b6a0b060aaf0a700a3e0a2609f7099f097e093508ec08b0083f080307920756073406a806280567054f051d0492045303c7033b02f20266021c01b80107009600580000) else (0x4fc26a13309684ac17e07f02140f404f01de7028010b9c085027002b8019c08502880473810a04bf005702000e206e036014007c03001780a801dbc0be050027c134096de05f028013e09604767027812008f042c9a0ce042c001fa0f107583a01600aff006702140b804f01e00c005a024008f0033810a05d02700778010a07f03081700a003c01c00c003e01d8a01d00b80580214051c00ce04281f40ba01df0070034419c085e907302e416e085bf042e73067021763955023c09e02f00f804001f00e80380093c09c0428084023fc08502f813c03fc7075021763817c09e01f8b01780ba05802b810a02cce608502757021409e011007f1c1e40cf05a02b010a03e01c00b40540290100074023c7079039c10b83416c0b404280e6d816809e04280e403dfc08503f81e80e206c02f013c07c011cc04801b00b805002680c00560200088030017d041e40f004281c3f41e20ad042d602700d805c01e00c005a02a010007403400ce002170410a081020ff02140fc04ef207002140c004e8a01f20f10608214051f20d80608280132085fd07c03c418208503c00b2000fd07c03c81e20eb068033c1820859c02000fd07c83c81e20cf060824410bf20f1070030410a060014554027804401e004aa8110028013c0820300168074022004fd078838018208503000b3f41f20c105a8216aa08b84200c1050021409e011007d5408802400a0030010007403201100700135819c0858003f01f20f1077039c1a00c104281c38e0fc04281f3f019c08503e4001fc0f9078838419e0c104281f80e006002080f00700300104001f60f707883841bc0cf06082140e0041bc05c02d4164085f205d02d81660858502ac400a004101800b403a011003c700b80410168074028011,0x1423139713751346130a12e81251120811bf1183115f1108108b10420fb80f6d0f240ee80eac0e970e720de50da90d6d0d4a0d180cc00c9b0c5f0bad0b7d0b3e0af50a7809e109a2097308dc08c608970868082c07e10798074206c4064505ef05b0053004da049e042b039e037c02fe02ce029f01d30148010c00d000bb00570000)) else (if page < 15 then (0xf807802e01520850147e03c01da0bc042dc01e40bc05c028010a07f03880b00517e01d80e804280b005162085ba056907002140c155022005001800a404001d00880380093509984b42560b882000fe05002780f801d9cc10a023ba05702140fe03ffe05d027810a07e01fe3404f825c10a039014f2c07302140b4047d380e004281fc09c03000f807402200e0064d426612d095822208003f814009e03e0075f810007f039813c07da00cf042813803e011007df823c0f204f02140fe06a02f016804001f00e806401d3c08003081780ae05001f008003e01900747813c05e01f00ec04001f00e803ae815c09e04280fee813c08501f80beaa04400a003001680800320110070012140bc03c01d80e006002000f807401d09827810a04f017803ee804b81d60ae04281b808e03e01800bc05a0290074d426612d095825e08003f81b80bc05002780f801d5e0a004f825810b0a065d1067823e600b0038010005e02c013c040011f106782bc10a010bc05d82dc16a085ba011e04f02140bc03e010006802d760b705a828410bdc0cf05782b4154085ce6085035019a6a13305f81fc08503f81d80bc04f00fef821739858010a06102f015c0a002000eec035814009e04c821403110028010405202000c804401db00b804c825810bfc0f206c02e013c09604281840bc056028013c07c02000f003b0603c81dc0b8058023810a02e01600a2e883c81700b0048021405c02c0145d004c021403138098042815803e01b00c002800da008e04280437709a84cc17e07f027810a07f02f014009e03e00f80474e02140a204f008df825c11007f03c81780b004e02140fe05e02b014009e03e00f806c02200e9704401780b004281fc0ac05002780f803e01d00d804401d7e0b004041fc0e004281fc0c205e02780f80417e07f03c813c08503081780a004f01f008003c00efe07903b816009e047021407f3c085027804401fc008503081780a0047018008003a01100700323a117071c1f40f2070033c17809c04d02140c205e02800b404001f00e80478010006102f0140092047018008002200cd38085030814408e0118f03f81c00bc05c028013c085030017809e011b002000fa06102f013c04001d008dd008f027810a05e01f008003400e,0x19c8197f194318c518791864182517a5171916f416b8166f162315e4155714cb1481142b137912ef127e124212061186110910be10170f710f350f200efe0e8c0e500e140da10d650d1c0cea0c6b0c560be30b8d0b290aed0a2209a2092f08fd088d085e07aa076b067805b90521047c041903dd0346025201c8017c00e400730000) else (if page < 16 then (0x7903381780850167902f017609e04281fc09e03e01e00e006002c0100074032011fc079033c1740b805a027812008503f813c07c0300100074033f80f205d02e016809e04281fc09e03e01c808003a0190077c03c017008501c8066f010a04e0167e02e810a03d00efe03c017808503800b2e808e845c0f2075833c10a07f01ff802e014009f04281c006c018f207602f01760a004f821406c02e01647013805c01e00b404001d00d0047f41780bb05c82140fe04f01f00f406001d00c004401dfa0bc05d826010a07f02780f806002c00c004401d9cc10a0510278047c81780bb05c828013c08503f813c07803000f8063f016808501efe82e810a07001d00b2000e106b828013e09a042ed02e8136085ba04f021407a01eba04f02140fe03ffc07902f01740b9050027810a07f02780c003f3a085c900ba05b010407f0107e038417808503f00b3f41c00850380180059c0085028813c0238301780bb04280b8059c00b804f026010a07f030013c07c030010007c023c00bb050826010a06001cfe03c81c00ba05c027813009004281fc0c205c02d013c07c030010007e740fc07002e810a07f03000f807803200d4041fc0f2070027810a06102f013c07db00b8050026410b7e07903c010a07f03d017809e03ef805a0214072029fc05d027810a07f03d807bf01c00ba04281fc0f6060fc05d026010a07f03d8063f01740b404281fc0f6034b805a028010a039014807bf01740b404281fc0f804f01e00c0052020b805a02b810a07001c80b80516007002000c205e02e013c040011ba05b02140fe03ff206b02a414009704281c0051f808503f81f40f206102f013c07603500e8047f01f00e005a02b813008503601780b803c017004796039810a07f03701a00bc05a01f009b981ac0cf063821409fe40a9050025c10a07002700a36017a099042fc03801b20d6042ff038010a05f027f5507c03c810a078d8e265035019bc81d40a004b82140e0028ea067832c136085ff06782e015209704280a2020ff05c02a410a0288003fc1e40eb067825c10b7007f02140fc07101680a00237007f82f01700a004281c405a028,0x186b182f1764169915db15921563152714de146b1408138b131a126911c5118610e210b3106a10130fe40fa80f6c0ed50ec00e810e2a0de10da50d590cb50c5f0b7a0aef0a710a3509c40988093208dc0886083007da075006ed067c064005dd054604a2042203d903760347030b02cf0290025e020801cc0176012c00d500710000) else (0xe083c81e00e405d02e016009e04281c40a004f02080f8074030010007402200efc07903841740a004f021407c0300168077f01e00ba04281c409e03a01800b403a0110077e03c81c20ba05002140e003e0180077f81f80f207082e814008501f00c2140fa071037014006002d00e804401dfc0fc079038414008503800ec061e40e105e028010a0308003fc1fa0f204281fa000fc07903841740a004f021407f3e09a82000ff07d828013c08503881b809e03e01e00ec07003000e42814007c03801800b403a0110074001e40cf04281f809dd80bc05d027810a05002780f80780380180074023a70aa8110042813c06002d00e8047ec17409b042f082140ffe40e105e82b410a07001700a3f01e40bd05d02d010a07f01fdc01e40b805002140fe07101600a00317409e04c02140fe04f01e00e006002000e806001d3985f81f80bd05d027c10a07f03e81ec09e03e00c4e617e08f03f019e0ba04f02140fe05102780f804000ebd05d02140fe03f00c5c027810a03601700a003d7a085037014009e03e01c00c005a01db404c02140e00390140062fc03c81d20bc05c0214058028,0xd140c140b8a0af30a760a060989091908d008860815073b06cb068105dd056a053b051904b6045303d50331028b01d8018f013900bc00660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1052 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4981 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank) i else 0x20000000000000000000000000000000000000000000000000005001000000000050100004000002000020000000180024401000120024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4982 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4982 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4982 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4982 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4982 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4982 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4982 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4982 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4982 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4982 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4982 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4982 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4982 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4982 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4982 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4982 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 28, refAt (1024+i.val)<4982 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6MidBank).1,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6RefBank,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2.c6FreshBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1052) : refAt i<4982 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<4982, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1052) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4982, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1052
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8346802360bae008d8193802360842008d818e80236038a01d28025c00ec009706b50025c0cec009703390025c20a40097027d0025c205c009707330025c1b6c009708250025c012c011b063f0046c20640119004b835a8012e0676004b819c8012e1052004b813e8012e0076004b84128012e0602004b80868012e0212004b840b8012e0dfa004b840f8012e0eee004b83218012e0646004b831c8012e09ba004b832a8012e09e6004b82b88012e0e8e004b827c8012e09f6004b82808012e0e66004b83598012e0db6004b82b08012e0abe004b82b78012e0a4e004b820e8012e0846004b82048012e0b62004b828e8012e01ea004b807b8012e1056004b82928012e07fa004b81f18012e065e004b80a48012e0a42004b82ee8012e0e92004b81088012e0a3e004b817d8012e0436004b810c8012e044e004b81288012e04a6004b828a8012e0aee004b81b68012e0476004b811b8012e0a1a004b82878012e0b06004b82c58012e0782004b82828012e0c06004b81528012e0486004b80028012e063a004b81ea8012e009600bb80db816da00770817001dc1bf4007706b5001dc0cec00770339001dc20a40077027d001dc207c00770279001dc1ddc00770643001dc1f440077056f001dc1a14007704e1001dc0bd400770561001dc157c0077003b005dc09ac0177026d005dc025c017703af005dc10740177034f005dc18f4017703f3005dc0f540177049b005dc1204017704f5005dc13b4017704e7005dc192c017704e3005dc166c017704df005dc13440177071b005dc132c017704c3005dc12ec017704b3005dc12ac017704a3005dc127401770495005dc123401770487005dc120c0177047f005dc1a84017700bb005fc2084071100bb840b802ee083a00bb831e802ee09ea00bb8276802ee09ce00bb8325802ee0b3600bb8268802ee099600bb8261802ee0cb600bb83bb802ee0d6a00bb819c802ee0db600bb82b3802ee0ac600bb82fd802ee01a600bb81b6802ee084200bb814d8087a012f0733004bc1b6c012f0561004bc157c012f056f004bc15c4012f05f9004bc18fc012f05f7004bc0b540aed003b840b800ee0dfa003b835a800ee0676003b819c800ee1052003b813e800ee103e003b813c800ee062e003b83bb800ee0c86003b83e8800ee0ae2003b83a3800ee09f2003b8399800ee0db6003b82b0800ee0abe003b82b7800ee105e003b82fc800ee0c7e003b8170800ee1032003b830b800ee011a003b8387800ee0076009781c18025e0cea009781c08025e070e009781be8025e06de0097828e8025e0946009780a48025e0b5a009782558025e0a32009782598025e0a220097825d8025e0986009782658025e09a2009782cd8025e0c96009782738025e0d9e009782768025e09ea0097827e8025e0a06009782838025e0a1a009782898025e0a2a009783018025e0a3e009782908025e0b5e009784118025e012e00bb81ba802ee04e200bb81bc802ee0d8600bb8069802ee058a0384804bc157c012f07d1004bc0d1c012f0481004bc122c012f061b004bc1674012f04d3004bc1334012f04c5004bc12f4012f04b5004bc12b4012f04a5004bc1584012f0371004bc126c012f049f004bc125c012f0491004bc121c012f0483004bc11fc012f036f004bc0e04012f0777004bc1bf4012f0643004bc1b54012f06b5004bc0cec012f0339004bc1acc012f02f5004bc159c012f0563004bc16dc012f01bb004bc06d4012f0071004bc1d4c012f02fb004bc088406a1008d837e802360646008d8399802360db6008d82af802360ade008d8180802360fb6008d8113802360aee008d83a2802360b0202a2801dc205c007706fd001dc1ad40077033b001dc0ce400770829001dc09f40077081f001dc1ddc00770643001dc20c400770149001dc01fc0077055f001dc15bc00770733001dc1b6c0077082f001dc18fc00770561001dc15c4007705f9001dc0b8400770617001dc0ccc00770279001dc0c5c007706b3001dc1c3c00770835001dc20dc0077003b0046c01ec011b01190046c0384011b01b50046c045c011b008d004bc0e3c012f0271004bc0e4c012f06c1004bc034c012f02c501d040236062e008d83e8802360eee008d835a802360676008d819c802360d66008d8342802360ad2008d82b28023600aa008d83ac8023600f2008d806d8023601ba008d83198023602e6008d80ba802360a5a008d805f802360a66008d8184802360ab2008d8187802360366008d829f802360656008d80a8802360b42008d805d8023606220276801dc1ddc007706fd001dc190c0077070f001dc0524007706b5001dc0ce40077007f001dc0be40077061b001dc1674007704d3001dc1334007704c5001dc12f4007704b5001dc12b4007704a5001dc0bd400770567001dc158c00770561001dc157c0077056d001dc16fc0077002d001dc004400770009001dc13640077003b0046c124c011b038b0046c0d24011b049b0046c1204011b049f0046c1264011b048d0046c121c011b04830046c11fc011b07730046c1a5c011b038d0046c0d4c011b07890110400ee0e8e003b802a800ee0076008d80468025e0c66009780d08025e033e009780d38025e0eb2009780728025e01b60097806e8025e0a66009781848025e012e014f82ac8053e031e054e801dc1ad40077033b001dc0ce4007706b3001dc1a14007701bb001dc0704007701bf001dc01cc00770079001dc045c007700dd001dc05cc00770175001dc0bec0077052d001dc14a40077003f001dc1564007700bf001dc14fc0077014f001d402360cd6008d835a802360676008d819c802360d66008d82b7802360d0a008d8270802360ad6008d80d8802360366008d8193802360a7a008d81958023609aa008d832c8023609ae008d826d802360b36008d826f8023609a2008d8271802360996008d8367802360986008d83a8802360976008d804681de609660778841bc1c3c106f0149041bc1ad4106f0339041bc01fc106f0777041bc15c4106d) (ReplayFast.packedGroup 3 0x495001dc123400770487001dc120c0077047f001dc1a8400770639001dc137400770655001dc13cc00770571001dc1d1c007704f9001dc13ec0077051d001dc149c007705b1001dc149400770521001dc147c00770515001dc143400770505001dc15bc00770685001dc1384007704e3001dc137c0077071b001dc14040077050f001dc108c0077026d001dc0f540077069f001dc07540077003b0046c180c1059003b840b800ee0dfa003b835a800ee0676003b819c800ee1052003b813e800ee0096003b804b800ee0846003b8135800ee07e6003b801d80236021a008d808480236062e008d8191802360eee008d8399802360d66008d82b0802360ae2008d820c802360c1e008d814980236057a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6fd001dc1ad40077033b001dc0ce400770829001dc09f40077081f001dc1ddc00770643001dc157c0077004b001dc025c0077034f001dc120400770561001dc0ebc0077049b001dc10740077063d001dc13d4007704ed001dc139c0077064b001dc166c007704d1001dc132c007704c3001dc12ec007704b3001dc12ac007704a3001dc12740077) (ReplayFast.packedGroup 1 0x1dc1ad40077033b001dc0ce400770829001dc09f4007706fd001dc205c007707d1001dc012c00770097001dc0e24007702f5001dc205c0077))))
def a0 : List (Nat × Nat) := [(29,0x1f80f2070828010a030), (75,0x4001fe0f206782ec10a07e), (1051,0xf207802e817009e04281c409e03e01d00c003a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bb005dc1244017704c3005dc121c017704cb005dc120c017704d1005dc11fc0177059b005dc192c017706cb005dc1b64017707e3005dc139c0177070f005dc17e4017704ed005dc0b84017704f5005dc13f401770503005dc141c01770513005dc02ec017f032f005fc180c017f077d005fc02fc01c3024d01ba402fe065e00bf835a802fe067600bf819c802fe0d6600bf817a802fe0ea600bf80da816da017707d1005dc19d4017704a3005dc12ac017704b3005dc12ec017704c3005dc132c017704d1005dc166c017706d9005dc205c01770733005dc1b6c01770389005dc18fc017706b5005dc0cec01770339005dc1a2c07010079835a801e606760079801d801e6046200798119801e6045a0079819c801e605060079840b801e60eee00798399801e60db6007982b0801e60ae20079805d801e60c7e0079804b801e600f200bf83aa802fe0eae00bf805f803860c6e00e18377803860b1600e182cb803860b2a0252805fc205c017f06b5005fc0ce4017f033b005fc00ec017f0283005fc08b4017f0233005fc08c4017f00bb005fc025c017f0079005fc1ccc017f06db005fc18fc017f0623005fc09fc017f027b005fc1ddc017f0569005fc1594017f0561005fc15c4017f081f005fc17e4017f00bf0070c0b8401c300e10086c0cbc021b077d0086c04340287024d00a1c0e3c028700f901e440436065e010d8387804360eaa010d835a804360676010d819c804360d66010d832080436036a010d84198043601f2010d807a804360746010d81ca80436100e010d80cc80436058a010d80d780436032a03a08070c1ad401c3033b0070c08b401c303390070c0a0c01c307330070c1a2c01c3039d0070c03e40805009783998025e0db60097831f8025e0ac2009782b88025e012e00e18169803860c6e058a803cc1ad400f3033b003cc00ec00f30233003cc188c00f3022d003cc0ce400f30283003cc09ec00f30303003cc205c00f307d1003cc15b400f307f3003cc01e401c307f50070c207c01c3030b0070c003c01c306ed0070c0e6401c3068f0070c1bec01c303ff0070c136401c300550070c025401c301670070c066c0d6d007983f9801e60d6a0079819c801e606760079801d801e605060079840b801e60e660079836d801e6045a00798119801e604620079805d801e60c7e00798199801e60c460079813d801e6060600798359801e60ada00798387801e600f200e18376803860ffe00e18347803860c0e04d8803cc00ec00f30817003cc1ad400f3033b003cc08b400f30233003cc08c400f300bb003cc02fc00f307f3003cc188c00f30339003cc0a0c00f3027f003cc09ec00f30303003cc1ddc00f30733003cc1b6c00f30569003cc159400f30561003cc15c400f305f9003cc0b8400f300e1003cc0cbc00f30837003cc1df400f3081d003cc01e4021b024d0086c0d64021b00cd0086c1fdc021b02c501e3401e60e1e0079835a801e606720079803c804360746010d81a980436105a010d806a80436019a010d80d38201a00f306b5003cc0ce400f3070f003cc190400f3006d003cc01ec00f3000f003cc1f4400f30055003cc1d6400f300790086c01ac021b06330086c00f4021b082d01b5403860fe600e1840b803860e6600e1836d803860c7e00e1835a80386067600e1819c803860d1600e183be8038606ca00e1840e80386019a00e183fb80386058a03f6805fc1ad4017f0339005fc0cec017f0283005fc205c017f0733005fc1b6c017f063f005fc08cc017f0623005fc15c4017f0747005fc13e4017f056f005fc1a14017f04e1005fc1584017f056d005fc1c6c017f0149005fc050c017f04df005fc1364017f04e3005fc1bb4017f04e7005fc17e4017f04ed005fc0b84017f04f5005fc1a2c017f04fd005fc1aec017f050d0281402ee0c4600bb835a802ee067200bb819d802ee04f600bb8181802ee0fa200bb82b7802ee0d0a00bb8270802ee05ea00bb82b0802ee0abe00bb8358802ee075e00bb820e802ee069e00bb831e802ee084600bb81d2802ee06da00bb8387802ee093600bb8240802ee09ea00bb8079802ee0da600bb8276802ee09ce00bb8325802ee09c600bb82cd802ee09be00bb8268802ee0e3600bb8265802ee098600bb825d802ee096600bb8255802ee094600bb824e802ee092a00bb8246802ee090e00bb8241802ee08fe00bb834b802ee00f600bb8028802ee00da00bb8046802ee021200bb83b5802ee020200bb807e802ee0f8e00bb81fe802ee001e00bb839d802ee07e600bb8018802ee00d600bb8037802ee00a600bb8027802ee000205c48046c13b4011b04e70046c192c011b059b0046c1344011b04cb0046c130c011b04bb0046c12cc011b04ab0046c128c011b064d0046c1c04011b00710046c015c011b0037031d400ee102e003b83e8800ee0eee003b8399800ee0d6a003b819d800ee0672003b8359800ee0ade003b8342800ee09c2003b836d800ee05ea003b82b0800ee0abe003b837e800ee0c86003b8414800ee062e003b813c800ee04fa003b840f800ee0076008d813a8023604de008d813980236104e008d81ea8023607e6008d81d780236083a008d81a7802360c7a008d81c4802360812008d8007802360936008d82408023609ea008d803f8023609da008d8273802360c96008d8271802360b36008d826f8023609a2008d838d802360996008d8261802360976008d8259802360956008d825180236093a008d824a80236091a008d8243802360906008d823f802360d3e008d808c8023600da008d80da802360096008d808b802360ed6008d807c8023601ee008d83e78023607c6008d83a4802360422008d810c80236044e008d81b68023605fe008d8018801aa0097041d0025c18f4009704f50025c13b4009704e70025c192c0097059b0025c1344009704cb0025c130c009704bb0025c12cc009704ab0025c1984009707770025c1ad4009703390025c033c009700d30025c1e0c009703c10025c1b8c009704210025c0aa40831) (ReplayFast.packedGroup 4 0x3b840b800ee0fa2003b835a800ee0676003b819c800ee0ade003b8342800ee09c2003b817a800ee0ac2003b82af800ee0076004f81818013e04f6004f81418013e045a004f81198013e0462004f83118013e00f2004f84138013e0d62004f81d78013e083a004f81a78013e0c7a004f81c48013e074a004f81b68013e0e1e004f824d8013e0902004f827a8013e0da6004f82768013e09ce004f83258013e09c6004f82cd8013e09be004f82688013e0e36004f82658013e0986004f825d8013e0966004f82558013e0946004f824e8013e092a004f82468013e090e004f82418013e08fe004f834b8013e00f6004f80288013e00da004f80468013e020e004f80848013e0ed6004f80808013e01fa004f83e38013e07fa004f80078013e0e76004f81f98013e0062004f80358013e00de004f80298013e009e00bb80008171200f306b5003cc0cec00f3003b003cc08cc00f30623003cc08c400f3022d003cc0ce400f30283003cc09ec00f30303003cc205c00f307d1003cc1ddc00f30571003cc1d1c00f304f9003cc1ccc00f3061b003cc167400f304d3003cc133400f304c5003cc12f400f304b5003cc12b400f304a5003cc1b6c00f30569003cc159400f30561003cc157c00f30079005dc0e0c01770675005dc0e240177048b005dc0d1c01770371005dc0e1c01770351005dc1474017704a3005dc12040177049b005dc16b4017704ab005dc127c01770519005dc12cc01770497005dc14440177))
def a1 : List (Nat × Nat) := [(29,0x79038410a030), (37,0x17007f02e010a07e01c80d405a011), (70,0x1bb823c09e042817807c02000f807403200e), (75,0x2000ff07902ec10a07e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63900b3c137402cf065500b3c193402cf04e500b3c0bd402cf040f00b3c13c402cf051d00b3c19c402cf04f700b3c16b402cf04ed00b3c13bc02cf04fd00b3c146402cf04e700b3c13a402cf050300b3c144402cf051300b3c192c02cf050700b3c166c02cf04d100b3c132c02cf04c300b3c12ec02cf04b300b3c12ac02cf04a300b3c1dd402cf047f00b3c1a8402cf0763034f405460eee0151837e805460c8601518007805460d6a0151819c8054600fe0151801d805460fa2015182b8805460e8e0151827c80546067601518359805460ade015183428054609c20151836d8054600a20151802080546068201518365805460d5e015182cf805460b360151819e805460da201518339805460d22015182688054609c6015180b2805460996015183318054609be01518261805460e0e0151825d8054609660151832e80546095601518251805460c92015183b28054602e20151817b80546003e015180bd805460962015180c18054604a60151830280546048e04c88020c1ad4008303390020c0cec008302790020c1ddc008306fd0020c190c0083007f0020c0cdc0083003b0020c1acc0083070f0020c1f24008307930020c16fc0083007b0020c05fc008301f70020c053c008301790020c1c0c008307130020c0c74008300710020c1e5c0083004101b54053e0076014f819b8053e0f26014f83bb8053e0dfa014f83218053e0e1e014f82b38053e0ac6014f81cd8053e0f8a014f80388053e05fa014f817d8088200f30561003cc15c400f306fd003cc183c00f30777003cc111400f306b5003cc0ce400f30643003cc01fc00f30439003cc159400f3000f003cc109400f30427003cc10a400f3042d003cc10c400f30435003cc10f400f3043f003cc110400f30443003cc111c00f30449003cc113400f300ef003cc0cec00f306b3003cc11f400f305ab003cc11ec00f30479003cc11dc00f30337003cc00ec00f307d1003cc1ccc00f306db003cc157c00f3056f003cc15b400f30451003cc0a1400f30453003cc0c4c00f3007900a7c02fc029f010300a7c03ec029f00ff00a7c0434029f014300a7c0594029f029f00a7c0524029f034100a7c1b2c029f059f00a7c166c029f06d100a7c17cc029f04d100a7c15dc029f066300a7c0c7c029f028700a7c1324029f02d700a7c088c0539014980b28052606020149835a80526067201498077805260eee0149837e805260c860149803f805260076014983e8805260e660149819d805260d660149836d805260f92014983c9805260e06014980bf805260306014983f4805260c820149817f8052605ee022680a1c1bf40287077700a1c1b6c028703e100a1c0fec0287074900a1c08440287025b0128404360dfa010d801d804360eee010d836d8043607b6010d81fa804360e92010d81088043604b602508070c1ad401c303390070c01fc01c3003b0070c0cec01c306b30070c100401c307030203402fe060200bf835a802fe067200bf8077802fe0eee00bf837e802fe0c8600bf803f802fe007600bf83e8802fe0ae200bf83a3802fe09f200bf8399802fe067600bf8359802fe0ade00bf8342802fe09c200bf836d802fe08ae00bf808b802fe08b600bf808d802fe08ba00bf805d802fe068200bf8357802fe0b3e00bf819e802fe0ce600bf8348802fe09c600bf80b2802fe09be00bf83f4802fe0e0e00bf817f802fe104200bf817b8089a01770777005dc1bf401770643005dc00ec01770733005dc1f2401770793005dc20840177046b005dc179c01770135005dc04dc017705e1005dc176c08bd00798189801e60ac2007982b8801e60dfa00798307801e6065e00798185801e6066e007983bb801e60d6a0079819c801e60ada00798028801e601fe00798082801e60e22007981ca801e60e8a0079815e801e6057e0079836e801e60656007982c480ac200a307770028c1bf400a306430028c003c00a306b50028c0ce400a300ef0028c01fc00a302f90028c00ec00a305710028c1d1c00a304f90028c0cec00a306b30028c15bc00a306850028c138400a301170028c046400a3011b0028c062c00a3004f0028c0d0400a306af0028c167c00a3033d0028c17cc00a306730028c1a4400a304e30028c059400a304df0028c19f400a307070028c05dc00a3002b0028c1b9400a3031d0028c011400a3072f01a94013e0076004f83878013e0f920820801dc1ccc007706b5001dc0cec007706db001dc205c0077003b0027c107c009f02e902f6400ee102e003b835a800ee0676003b801d8013e05de004f84138013a0077003b0028c205c00a307770028c1ad400a3033b0028c0ce400a30051003cc09f400f30283003cc0bcc00f307cd003cc1bf400f30643003cc0c2c0c610051801d80146102e00518399801460d6a0051819d8014606720051836d801460ac2005182b880146009e0051831f8014600a20079813d801e6046600798311801e6017200798058801e60ffe007983f8801e60bf20079834580b8200a308170028c1ccc00a306db0028c013c00a3063f0028c00ec00a307770028c1ad400a303390028c158400a3055f0028c15bc00a305710028c1bf400a306430028c17e400a300b90028c02d400a300ab0028c02c400a302e10028c185c00a306310028c20540fe1004f801d8013e102e004f83bb8013e0d6a004f819d8013e0672004f820e8013e0c7a004f827a8013e09da004f82738013e0c96004f82cd8013e09a2004f82658013e0986004f825d8013e0966004f82558013e0cc2004f80278014604f60051813f8014604660051831180146016a0051805880146100206e28027c18e4009f04dd0027c1954009f04f30027c15c4009f07470027c13e4009f04fb0027c1404009f050b0027c205c009f041d0027c1474009f05270027c16c4009f05250027c1484009f051f0027c145c009f003b0027c1ddc009f06b50027c0ce4009f05610027c1bf4009f06430027c02e4009f00b50027c02c4009f04190027c0f04009f03d50027c0a4c0c19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18f83a38063e09f2018f827d8063e0a02018f835a8063e0676018f819c8063e0d66018f83268063e09ca018f817a8063e0ac2018f82af8063e0f92018f80b38063e0292018f820d8063e0a46018f81d68063e069a018f828e8063e0b5e018f824d8063e0902018f82908063e0a3e018f828a8063e0a1a018f82878063e0a06018f82828063e09fa018f827a8063e09da018f82778063e09ce018f82748063e0c96018f82cd8063e09a2018f82658063e0986018f825d8063e0966018f82558063e0946018f824e8063e092a018f82468063e090e018f82418063e08fe018f83508063e0ec6069e80b3c00ec02cf07c900b3c15c402cf074700b3c13e402cf06b500b3c0cec02cf033900b3c1acc02cf) (ReplayFast.packedGroup 2 0xcfc003c033f06b500cfc0ce4033f00ef00cfc01fc033f003b00cfc0cec033f06b300cfc2084033f05bf00cfc01b4033f017f00cfc19f4033f017700cfc011c033f031d00cfc1e5c0e45018f83bb8063e0dfa018f83218063e066e018f801d8063e0c72018f826e8063e0caa018f82798063e0ae2))))
def a2 : List (Nat × Nat) := [(29,0x1c2085), (32,0xfc07902f414009e04281fc09e03e01c80c003a00c), (39,0x9e042813c07c03801800b403a011), (40,0x3f01e40a004f02140fe03e01c00c005a01d), (60,0x4001f80f207882f014008503f80c005a01d), (93,0x13087be0fe050021409e03e01c00c005a01d), (95,0x4c21da83f81f80f2050027c10a03e01c00c005a01d), (112,0x16007e02e810a05e02780e803a011), (134,0x7702e414009f042818006c02e), (161,0xfc07702e414009f04281f006c02e), (164,0x1fc0a004f82140fa06102780c005a01d), (167,0x4781700a004f02140fe06002780f8060020), (168,0x7e03c81dc0bd050027810a07f01f00c005a01d), (179,0x1e408503f818009e03e01800b403a011), (199,0x3f01e40a004f82140fe04f01f00c005a01d), (207,0x2e802f410a06102e014007c030016807402200e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81c18002e0cea000b82458002e068e000b81b88002e070e000b80418002e0a3a000b82518002e0902000b824d8002e0b5a000b82558002e093e000b828c8002e0966000b824b8002e0a22000b825d8002e0922000b82618002e090e000b82658002e0906000b82688002e08fe000b82cd8002e0c96000b83658002e0fc6000b82738002e0cd2000b83c98002e0d42000b82768002e0cde000b827a8002e09fa000b82818002e0a0e000b82898002e0006000b80bf8002e0ec6000b82e38002e0206000b807d8002e020a000b80ae8002e06ee000b81be8002e06de000b82758002e0446000b81088089a000702f50001c1b2c000706a10001c1f8c000702f90001c15ac0007056d0001c00bc0007002d0001c004c0007000b0001c1364000705c50001c19ac000700030028c135c09a9004183bb801060dfa0041832180106066e0041801d801060fa200418399801060d6a0041819c801060abe004182b7801060ada0041803f8010601de004180078010600f2004180208014602060051807d80146020a005180288027e017e009f804f8052e0682014b83658052e0d5e014b80478052e0b3e014b82cd8052e033e014b83688052e0be6014b82688052e02ca014b82bb8052e0cc6014b814f8052e063e014b81438052e0992014b816b8052e0446029c804fc1bf4013f003b004fc1584013f0571004fc027c029705dd00a5c0f6c0297014901f04027e013e014b80a48067a017f06b5005fc0ce4017f033b005fc09e4017f0105005fc03fc017f0103005fc0c2c017f0777005fc1bf4017f0643005fc0cdc017f003b005fc1584017f0571005fc1f54017f0391005fc201c017f039d005fc0e8c017f039b005fc09ac017f05dd005fc0664017f014b005fc0e4c017f0711005fc0214017f02f7005fc0264017f009d02df401460d6a0051819c8014600820051807f8014601f6005180818014600f20051837e80146066e0051801d801460fa2005183bb801460e660051819d801460db6005182af801460ade005182b680146050a00518028802fe017e015181a0805460d960151835780546011e015182cf805460b36015180a1805460da2015182f98054609a2015180b2805460aee0151833180546053e0151818f80546050e015182648054605ae0151811180a72017f06fd005fc00ec017f0561005fc15c4017f00bf00a8c177402a303db00a8c052407c100bf8086802fe029201428028c1ad400a303390028c041400a300ff0028c040c00a300ef0028c1ddc00a306fd0028c190c00a3007f0028c0cdc00a3003b0028c0cec00a306b30028c158400a305710028c1f5400a303910028c0e5400a3039d0028c0e8c00a3039b0028c177400a3073f0028c098400a3025d0028c097c00a3014b0028c066400a301650028c1c4400a303930028c0e8400a3038d0028c0d4c00a302f70028c071400a3072d0028c07a403c50041803c801060eee0041837e801060c8600418007801060076004180288010602a20041819680106011e004183e480106031e0041802082012011f032d0047c1ad4011f03390047c03bc011f07770047c1bf4011f06430047c01fc011f003b0047c1f44011f05710047c1d1c011f04f90047c1ccc011f033b0047c1acc011f056f0047c1a14011f04e10047c157c011f056d0047c0d04011f06af0047c167c011f033f0047c0cf4011f06c50047c1b44011f05f30047c19cc011f06910047c0a34011f05950047c15dc011f04e30047c0594011f031f0047c137c011f029f0047c1d9c011f029d0047c1c1c011f050d0047c0bfc011f06bb0047c1fa4011f01b902db401460eee00518222801460d6a0051819c801460dfa005183218014600fe0051821c801460aca0051800780146084a00518213801460852005182168014608620051821a80146087a0051821f8014608820051822180146088e0051822480146089a00518077801460676005183598014608fa005182d58014608f60051823c8014608ee0051819b801460db60051822880146050a005182298014606260051805f8014200f30777003cc1bf400f30643003cc003c00f306b5003cc0ce400f300ef003cc0cdc00f3003b003cc1f4400f30733003cc158400f3055f003cc15bc00f3056d003cc15c400f3060f003cc01e4011f01510047c040c011f00fb0047c0414011f008f00d0c027c0343019f00d0c05940343014900d0c0a7c0343034100d0c1b2c0343059f00d0c166c034306d100d0c17cc034304d100d0c15dc0343066300d0c0c7c0343028700d0c1324034302d700d0c088c0539019f837e8067e0eee019f83998067e0db6019f81f08067e080e019f81088067e04a6019f81338089a013f06fd004fc00ec013f0777004fc1ccc013f06db004fc0f6c013f0401004fc0844013f0253004fc099c044d008f835a8023e0672008f80828023e01fe008f80818023e0676008f80848023e04f2008f82b08023e0ae2008f83078023e065e008f81858023e066e008f83bb8023e0db6008f82b68023e0e22008f83ea8023e0722008f84038023e0e8a008f81358023e060e008f815e8023e057e008f81c98023e064e008f81958023e0562008f82c98023e010a008f812a8023e0132008f81828023e013e008e80a8c1ad402a3033900a8c0cec02a3027900a8c03bc02a3077700a8c1bf402a3064300a8c01fc02a3030b00a8c00ec02a307d100a8c15c402a3074700a8c13e402a3073300a8c1acc02a3056f00a8c1a1402a304e100a8c1b6c02a3056900a8c159c02a3055f00a8c0544033f030100cfc063c033f034100cfc1b2c033f06af00cfc167c033f059b00cfc0cf4033f05f300cfc19cc033f069100cfc1344033f057700cfc138c033f016500cfc132c033f066300cfc137c033f04c300cfc1c1c033f04bb00cfc12cc033f04ab00cfc128c033f019f00d0c0bdc0343022700d0c0bfc0343022300d0c1fa4034304c900d0c09dc034300e300d0c07ac034301db00d0c16d40343031100d0c03740343033100d0c0c3c04b1) (ReplayFast.packedGroup 3 0x51f0028c0f8400a305150028c06b400a3050d0028c143c00a300a10028c140c00a305050028c07f400a304fd0028c13d40e390041835a8010606720041803f801060676004183598010601e60041838180106031601168009c0c4c002707f50009c1ad4002703390009c1ddc002706fd0009c190c0027007f0009c00ec0027039b0009c104c002707d30009c03cc002707fd03f04002e0eee000b837e8002e0c86000b819b8002e0076000b83e88002e0ae2000b83a38002e09f2000b83998002e0c36000b82ce8002e09a6000b82668002e098a000b825e8002e096a000b82568002e094a000b835a8002e0676000b819c8002e0d66000b836d8002e05ea000b82b08002e0abe000b80208002e06fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4dd0009c1954002704f30009c15c4002707470009c13e4002704fb0009c1404002706b50009c0cec002706db0009c15a4002705650009c0a14002707f50009c0c4c002707c90009c1e4c0027070f0009c004c00a300410028c106c00a305230028c0f4c00a303a30028c147400a305af0028c093c00a307d30028c148400a303090028c090400a3) (ReplayFast.packedGroup 0 0x9c002c002707770009c1bf4002706430009c0cdc0027003b0009c18e40027))))
def a3 : List (Nat × Nat) := [(1,0x339955022008501800b4040011), (5,0x8003f01e40a004281fc06002d), (9,0x4001f80f205e028013c08503f80f806001d), (32,0x10a07d030817809e03e01c00c003a011), (71,0xfc07903c01de0a0042813805a01d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f3003cc15c400f30747003cc13e400f304fb003cc140400f306b3003cc15a400f30563003cc1e4c00f30079004fc027c0297041b00a5c148c029703d300a5c1474029705af00a5c09c40297026d00a5c1484029707ab00a5c101c0297051f00a5c0efc0297051500a5c08f40297023f00a5c14340297050f00a5c0c9c0297030500a5c16340297050500a5c17d40297079d00a5c057c029701e100a5c1e9c0297020500fa4027e0d6a009f819c8027e0eee009f837e8027e0c86009f803f8027e00f2009f801d8027e066e009f83c98027e0676009f813c8027e0602009f83598027e0e06009f80208027e040a009f80e18027e0ec2009f828e8027e013e014b83dc8052e0296014f81368053e04d6014f81e68053e078a014f83d68053e01a2081080a5c076c029706b500a5c0cec0297033900a5c2034029703c900a5c03440297027103d74027e0eee009f837e8027e0c86009f835a8027e0672009f803f8027e00f2009f801d8027e066e009f83c98027e0082009f819d8027e04f2009f81808027e0ad2009f82b18027e013e014b81368052e04d6014b81e28052e0f5a014b80698052e0762014b81e88052e0552023c804fc0cbc013f06b5004fc0cec013f0339004fc1acc013f0777004fc1bf4013f0643004fc01fc013f0079004fc00ec013f0337004fc1e4c013f0703004fc07c4013f0205004fc05fc013f0041004fc0594013f07c9004fc052c013f03c9004fc027c029f01db00a7c0044029f01f500a7c179c0b7d014b81978052e0d6a014b819d8052e0672014b83598052e0ec2014b828e8052e0076014b819b8052e0f26014b813c8052e062e014b81808052e0eee014b82b48052e0ace014b82b28052e0ac6014b81388052e0f5a014b805f8052e101a014b84018052e03ca014b80fa8052e0442014b81958052e035a014b83c68052e0b42014b812181ea2017f0777005fc1ad4017f0339005fc15a4017f0563005fc0344017f00d9005fc0ed4017f03ef005fc0aa40479009f835a8027e0676009f819c8027e0d66009f83b08027e0076009f819b8027e0f26009f818b8027e0fa2009f83a38027e0d0a009f81e48027e04ee009f80ed8027e0b6a009f81888027e03ca009f80fa8027e0b76009f81988027e0656009f82aa8027e03a2009f80ce8027e039201c6803cc00ec00f30337003cc1e4c00f306b5003cc0ce400f3033b003cc09e400f30317003cc0c0400f30571003cc1d1c00f304f9003cc1acc00f30639003cc137400f30655003cc103c00f304f1003cc0f2c00f3051d003cc13dc00f30271003cc09b400f305ad003cc13f400f303eb003cc1ecc00f30519003cc140c00f30511003cc144c00f30507003cc17d400f301f5003cc080c00f3020b003cc045c00f300d3003cc032400f307ad003cc034400f30411003cc204400f306a303f6401460d6a0051819c801460eee0051837e801460c860051803f8014600160051817c80146066e0051801d801460c720051826e801460caa00518279801460ae2005183a38014609f20051827d801460a020051819d801460d66005183268014609ca0051836d8014605ea005182b0801460abe00518142801460fea00518189801460f92005183c980146007e005180208014608360051829180146075a005181a6801460a3a005182d780146093600518240801460a420051828f801460a2a00518286801460a1e00518281801460a0a0051827e8014609ea005182768014609de005182738014609d200518325801460b360051826880146099600518261801460976005182598014609560051825180146093a0051824a80146091a005182438014609060051823f801460d42005183b1801460ee60051834b80146077e0051813280daa007f003b001fc0cdc007f07f5001fc1e4c007f0777001fc15c4007f0747001fc13e4007f06b5001fc0cec007f0339001fc1acc007f0639001fc1374007f0655001fc15a4007f0565001fc103c007f04f1001fc104c007f03cb001fc1474007f04f7001fc03cc007f024d001fc093c007f05ad001fc13f4007f0117001fc164c007f0519001fc140c007f0203001fc1694007f05b3001fc144c007f0507001fc17d403e90013835a8004e0672001383bb8004e0dfa001383218004e00fe001380058004e0076001382b88004e0e8e0013827c8004e0676001383598004e0ade001383428004e09c2001382b38004e0ac600138009800fe062e003f813c800fe007e005181a0801460d9600518357801460b3e005182cd80146067a00518339801460d22005182688014609c6005180b28014609960051826f801460986005183838014609760051832d80146096600518255801460cae00518251801460cc200518254801460c92005181388014602e200518372801460972005180bd8014601a2005180678014603860051839180146094200518408801460f320220801fc1ad4007f0339001fc0cec007f0279001fc1ddc007f06fd001fc190c007f007f001fc0be4007f0337001fc00ec007f06b3001fc1f24007f0793001fc1c3c007f0051001fc00fc00f303d3003cc0e8c00f30271003cc09b400f307fb003cc101c00f3036b003cc1d6400f30797003cc061400f3031d00bc400fe0d6a003f819c800fe0eee003f837e800fe0c86003f803f800fe00a2003f8387800fe0076003f819b800fe0f26003f83e4800fe0676003f813c800fe05f2003f8359800fe0ace003f82b1800fe02ca003f8381800fe0082003f80c2800fe02fe003f8102800fe005a003f8389800fe00e2003f8039800fe05f6003f801f801e600ae00798110801e60f820079813680d6200a3003b0028c0cdc00a307930028c1ad400a303390028c0cec00a302790028c0c5c00a307770028c1bf400a306430028c1acc00a305670028c158c00a3039b0028c1f1400a3014f0028c0f2c00a302fd0028c1e5c00a3011d0028c07e400a302710028c09b400a302210028c045c00a303eb0028c1ecc00a3057b0028c033c00a307b90028c1a8c0f29) (ReplayFast.packedGroup 3 0x4b3004fc1454013f04ab004fc195c013f04a3004fc1984013f04a9004fc09c4013f026d004fc178c013f04b9004fc1324013f01db004fc027c0297011700a5c034c029700c900a5c0344029707ad00a5c1e44029704c100a5c1c8c029706e300a5c1aac029702cb00a5c08640bc9009f82b68027e0ade009f801d8027e0fa2009f814f8027e063e009f83bb8027e0e66009f835a8027e0676009f819c8027e0d66009f82b48027e0aca009f80908027e03de009f80f28027e0656009f82d08027e0612009f82cb8027e01b6009f817f80a7200f306b5003cc0ce400f3033b003cc09e400f30317003cc1ddc00f306fd003cc190c00f3007f003cc0cdc00f3003b003cc18e400f304dd003cc195400f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5610009c157c0027056f0009c004c00a303010028c014400f30317003cc09e400f30079004fc0d04013f06cb004fc1abc013f059f004fc166c013f033d004fc1b14013f06d1004fc17cc013f0691004fc1344013f0577004fc0594013f04cb004fc198c013f031f004fc0a1c013f04c3004fc197c013f0767004fc12ec013f065b004fc1434013f) (ReplayFast.packedGroup 1 0x9c1ad4002703390009c1ddc002706fd0009c190c0027007f0009c002c0027003b0009c0cec002706b30009c1b6c0027))))
def a4 : List (Nat × Nat) := [(9,0x10007e03c814008503f80f806001d), (31,0x7e03c817808503f818007c03801800b004001d), (95,0x3c41700b404280e4050019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf80098033e0c4600cf81178033e019e0125824980496072e012581cf804960716012581a4804960c92012583da8049606a60125828e80496093601258240804960946012582d680496093e01258255804960a320125824c8049609660125828880496091a0125825d80496090e01258261804960906012582658049608fe01258268804960b36012583258049609ce012582768049609ea0125827e804960a0601258283804960a26012582fa8049603ea012581018049603fa0125808b804960c3e0125806a80496019a08068067c1ad4019f03390067c03bc019f010d0067c0594019f003b0067c15b4019f00cf0092c1b94024b01250095c0504025706ed026c4033e007600cf819b8033e0f2600cf835a8033e067200cf80778033e0c3600cf82ce8033e09a600cf82668033e098a00cf825e8033e096a00cf82568033e067600cf83598033e025600cf80998033e03b600cf80a18033e06ba00cf83918033e01a600cf80678052e094e014b81b48052e1006014b83568052e0332014b83dc8052e041a01e480a1c1ddc028706b500a1c0ce40287056900a1c158c028700d100a1c0354028700cd00a1c1fe4028703b500a1c0f940287002900a1c08fc0287023701eb404ce0d6a0133819c804ce06c20133806880f9a025706b50095c0ce4025700ef0095c0cec025706b30095c15bc025705710095c191c025706890095c0cc4025705a30095c0c3c0257012b0099c076c026700550099c16d4026701ed006e404ae0eee012b835a804ae0676012b819c804ae0d66012b82b4804ae0ac6012b81b0804ae01aa012b81dc804ae047a012b8154804ae064e012b8201804ae0346064e8092c00ec024b06b50092c0cec024b03390092c1acc024b01170092c1b94024b011d0092c080c024b01330092c1d84024b080b028e404360076010d819b804360f26010d82b8804360e8e010d827c804360d6a010d819d804360672010d8359804360c72010d826e804360caa010d81cd80436081e010d8278804360802010d83d98043606c6010d802a804360a3a010d827b804360b5a010d827e804360a32010d8281804360a22010d8289804360a0e010d82fa8043603ea010d8101804360402010d808b804360f7e010d806880436061e010d834480faa0027003b0009c0cdc002707930009c1ad40027033b0009c0ce4002706b30009c003c002707c90009c059c002707030009c1c3c0027017f02df4002e0fa2000b83bb8002e0d6a000b819d8002e0672000b837e8002e0c86000b80058004e0026010d81c38043606ea010d800b804360206010d807d8043606ee010d81be8043604da05fc800bc1f44002f0383000bc1474002f0571000bc1d1c002f04f9000bc19d4002f04a3000bc12ac002f04b3000bc12ec002f04c3000bc132c002f04d1000bc166c002f064b000bc139c002f04ed000bc13d4002f04fd000bc140c002f050d000bc1454002f051f000bc1484002f0525000bc16c4002f05ad000bc1464002f0513000bc1444002f0507000bc19bc002f02f5000bc157c002f0347000bc1204002f048b000bc186c002f059d000bc134c002f04cd000bc1314002f04bd000bc12d4002f04ad000bc1294002f0561000bc0dc4002f049b000bc127c002f0497000bc1244002f0487000bc120c002f047f000bc1b2c002f06a1000bc00ec002f0337000bc1e4c002f0669000bc1f8c002f06b5000bc0ce4002f037f000bc020c002f0375000bc0be4002f033b000bc1acc002f0763000bc00bc002f002d000bc005c021b03170086c09c4021b026d0086c0de4021b037d0086c076c021b06ff0086c080c021b02050086c045c021b01790086c0344021b031d0086c1e5c06a1001783e88005e0cea001782518005e0956001782598005e0976001782618005e0996001782688005e0b36001783658005e07060017828e8005e0b5a0017828c8005e0ae2001783a38005e09f2001783258005e09ce001782768005e09ea0017827e8005e0a06001782898005e0a22001782838005e0bea0017801d8005e066e001783c98005e0c36001782ce8005e09a6001782668005e098a0017825e8005e096a001782578005e06ea001781bf8005e0eee0017835a8005e06760017819c8005e0d66001783428005e05ea001782b48005e0aca001781268005e049e001782e18005e0656001781848005e0b66001782848005e03ea001781028005e0412001782e38005e02f2001780cb8005e02c20017829d8005e02560017829b8005e024a00168009c002c002706fd0009c1ccc002706b50009c0cec002703390009c1b6c0027055f0009c15bc002700130086c040c021b00ff0086c0414021b010d00a1c050c0297014b00a7c09b4029f03c300a7c0f1c029f074900a7c0844029f021b00a7c089c029f022302bb4052e0d6a014b819c8052e01f6014b819d8052e1026014b813880f22028706b500a1c0ce40287010500a1c0cec028707d500a1c09b4071d010d835a804360672010d80828043601fe010d8081804360676010d8083804360eee010d837e804360c86010d819b804360076010d830d804360b3a010d826980436099a010d836d804360ac2010d82b880436050a010d83fa804360f26010d80288043600f2010d804f804360f8e010d83f5804360976010d8195804360efa010d8263804360c1e010d8260804360e7e010d812f8043604c2010d80a1804360c36010d82ce8043609a6010d826680436098a010d83e380436097e010d825c804360fea010d835a804360672010d803f804360076010d819d804360d66010d80b2804360e06010d80f88043603c6010d83cf80436038a010d82fe80f42013f06b5004fc0ce4013f0103004fc1bf4013f0777004fc1b6c013f0561004fc15c4013f076d004fc1e94013f05dd004fc1d24013f0211004fc096c04a10079835a801e6067200798082801e602060079819d801e60faa007981c7801e60bfa03908028c1bf400a3003b0028c158400a305710028c0e6c00a303db0028c17740219) (ReplayFast.packedGroup 3 0x3d003ac036c00eb0309003ac025400eb0093003ac1bec00eb04b1003ac17740be1003d83e8800f60d6a003d819d800f60672003d8359800f601ca003d8090800f601c6003d803a800f6022e003d801e801a2024b06b50092c0ce4024b00ef0092c0cec024b027f0092c0c0c024b003b0092c1f44024b06b30092c0be4024b07e90092c08d4024b007d0092c060c024b00750092c05f4024b02fb0092c0c740e5500cf835a8033e067200cf80778033e067600cf813f8033e04f600cf81818033e066e00cf801d8033e0ae200cf83a38033e09f200cf830d8033e0b3a00cf82698033e099a00cf82628033e097a00cf825a8033e095a00cf82528033e0d6600cf817a8033e0ac200cf82af8033e0f26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b5001ec0ce4007b00ef001ec0c0c007b003b001ec0cec007b06db001ec1584007b0571001ec033c007b06cb001ec1abc007b059b001ec0594007b04d1001ec132c007b0663001ec130c007b04c9001ec12ec007b01db001ec12cc007b065d001ec12ac007b04a3001ec1924007b0171001ec0154007b0125001ec188c007b022f001ec1c8c007b) (ReplayFast.packedGroup 0 0x7b))))
def a5 : List (Nat × Nat) := [(5,0x4001f80f205002140fe030), (9,0x79027810a07f03e813c07c030016808003a011), (11,0xf204281fc0fa03e01800b0038011), (30,0x7e03c81740a104f02140fe07d01f00c005a01d), (40,0x7902e414008503000d805c01e), (60,0x17809e04281fc07e02c), (79,0x7902e81720a004f82140fe03f), (134,0x7e03c81780ba05c027813008503f818009e03e01e00c004001d), (146,0x50827810a06102f017007c02d00f8074034011), (153,0x1740b404c0214074039)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6850009c13840027064d0009c1394002702f50009c15840027055f0009c1e4c00270013003ac106c00eb0523003ac0eb400eb034d003ac0e8c00eb051d003ac16bc00eb049b003ac120400eb0521003ac147c00eb0515003ac143400eb050f003ac140c00eb0505003ac13f400eb04f5003ac13b400eb04ef003ac139c00eb04e9003ac192c00eb04e3003ac166c00eb04df003ac134400eb04cb003ac130c00eb04bb003ac12cc00eb04ab003ac128c00eb049d003ac125400eb048d003ac121c00eb0483003ac11fc00eb00750071c009401c706230071c08bc01c7036b0071c023401c7011d0071c07e401c701170071c184401c700d10071c0fec01c7073b01f84004e00760013819b8004e0f26001380138004e0d6a0013819c8004e01de001381818004e0ae2001383a38004e09f20013830d8004e0b3a001382698004e099a001382628004e097a0013825a8004e095a001382528004e0676001383598004e05ea001382b08004e0abe001380098038e0c4600e381178038e007a00e380b28038e012a00e3808b8038e01be00e383918038e090a00e381aa8038e068a00e381b38038e094600e3824d8038e090200e3828e8038e095600e3824f8038e0b5a00e382598038e092e00e3828c8038e097600e382478038e0a2200e382618038e091200e382658038e090600e382688038e08fe00e382cd8038e0c9600e382738038e0cd200e382768038e0cde00e3827a8038e09fa00e382818038e0a0e00e382898038e06a600e380128038e0dae00e382fa8038e027a00e380fc8187201bf003b006fc0cdc01bf0793006fc1ad401bf0339006fc0cec01bf027f006fc0c0c01bf06b3006fc034401bf00d5006fc033401bf00cf006fc02fc01bf03ed006fc068c01bf0147006fc16dc01bf01c302e34033e0d6a00cf819c8033e067600cf813f8033e04f600cf83bb8033e0d6600cf82b48033e0ac600cf82b78033e0ae200cf83238033e0e7600cf81988033e0b4600cf81db8033e047a00cf81938033e055200cf81fb8033e0346064e804ac00ec012b0337004ac1e4c012b06b5004ac0cec012b0339004ac1acc012b056f004ac1a14012b04e1004ac15ac012b056d004ac062c012b0203004ac05f4012b017b004ac0514012b0141004ac1354012b04d9004ac1964012b06ed004ac136c012b0131004ac137c012b01f5004ac07cc012b04e3004ac0764012b0541033c400f60076003d819b800f60f26003d8181800f60ae2003d83a3800f609f2003d835a800f60676003d819c800f60d66003d831c800f609ba003d832a800f60c9a003d81cd800f6081e003d8278800f606c6003d83e1800f60a3a003d8338800f609ee003d808b800f60b5a003d827e800f6023a003d8101800f60a32003d8281800f6011a003d8288800f60a26003d82f3800f60a0e003d839a800f603ea003d80eb800f603b2003d830c800f6039a063a8013c1ad4004f03390013c03bc004f033b0013c09fc004f027b0013c0c0c004f003b0013c1ddc004f06b30013c15a4004f05630013c009c007b022b001ec08a4007b0623001ec00f4012b0341004ac1b2c012b06af004ac167c012b059b004ac1a44012b04d1004ac0594012b04cb004ac198c012b04c3004ac197c012b04c9004ac12ec012b065b004ac076c012b04b3004ac1974012b04ab004ac195c012b04a3004ac1984012b0723004ac0254019f01170067c0344019f00d50067c0334019f04b90067c1284019f04c10067c191c019f06890067c08fc019f03310067c0c3c019f02370067c16d4019f04b10067c07b4019f0635006f402560d6a0095819d80256067200958359802560ad2009582b3802560236009580f7802560d02009582da802560062009581988025604ae04b8801ec188c007b003b001ec18e4007b04dd001ec1954007b04f3001ec15c4007b0747001ec13e4007b04fb001ec1404007b06b5001ec0cec007b0339001ec1acc007b056f001ec1a14007b04e1001ec1934007b04e5001ec0bd4007b0561001ec157c007b07c9001ec059c007b003d004ac106c012b0523004ac0eb4012b034d004ac1474012b05af004ac126c012b0481004ac1484012b051f004ac1454012b050d004ac143c012b0503004ac1414012b04fd004ac13d4012b04ed004ac13bc012b04e7004ac13a4012b064b004ac138c012b059b004ac137c012b04d1004ac132c012b04c3004ac12ec012b04b3004ac12ac012b04a3004ac1274012b0495004ac1234012b0487004ac120c012b047f004ac206c012b06a103b1400f60076003d8311800f60f92003d819b800f60f26003d8007800f60d6a003d819d800f60672003d8359800f60e06003d8020800f602ca003d80bf800f6040a003d80c1800f60c82003d82e0800f60d02003d82f3800f60086003d83d8807d2004f06b50013c0ce4004f00ef0013c0cec004f027f0013c0c0c004f003b0013c1ddc004f06390013c1374004f06550013c13cc004f05710013c1d1c004f04f90013c13ec004f05010013c15bc004f06850013c1384004f064d0013c1394004f02f50013c15a4004f05630013c1584004f055f0013c00f4004f041b0013c104c004f06910013c148c004f03ad0013c0d34004f03a30013c101c004f051d0013c167c004f05af0013c126c004f04810013c05c4004f03410013c1484004f051f0013c1454004f050d0013c143c004f05030013c1414004f04fd0013c17d4004f04f50013c13b4004f04ef0013c139c004f04e90013c192c004f04e30013c166c004f04df0013c1344004f04cb0013c130c004f065f0013c12ec004f04b30013c1974004f04ab0013c128c004f049d0013c1254004f048d0013c121c004f04830013c11fc004f00750013c188c004f022f0013c0dac004f00250013c1d64004f07510013c0294004f00d50013c0334004f061f0013c0efc004f04c10013c12c4004f0237011f40096004e002580128171200eb003b003ac1ad400eb033b003ac0ce400eb06b3003ac1f2400eb070f003ac1d8c1035) (ReplayFast.packedGroup 3 0x1218117804860c46012180928048605fe0121802b8048600a60121837d804860be6012182bb80486050e0121816b80a7201c706490071c0c0c01c7003b0071c1f4401c706b50071c0ce401c702350071c1c8c01c700750071c034401c700cd0071c12e401c7073b0260401d605f2007580b8801d60076007583bb801d60d6a0075819d801d6067200758359801d60aca007582b1801d6022e00758372801d6023a00758101801d606320075810b801d605ee007582de801d600ae075c8009c009c002706b50009c0ce4002700ef0009c0c0c002703370009c00ec002706390009c1374002706550009c13cc002705710009c1d1c002704f90009c13ec002705010009c0cec002706b30009c15bc0027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13819c8004e01de0013801d8004e0fa2001383998004e0676001382af8004e0ade001382b68004e0026012181a0804860d9601218357804860b3e012182cd804860da2012183488048609a2012181948048602ca0121826580486053e01218261804860cbe0121825d804860cb60121825980486095601218251804860c92012180b88048601c6) (ReplayFast.packedGroup 0 0x1380138004e0d6a))))
def a6 : List (Nat × Nat) := [(9,0x1f80f2050827810a07f01f00c005a01d), (18,0x554027807c01e004), (19,0x1f80f205d028410a07f01f00c005a01d), (30,0x1e40bb050827813008503f81f40c004f01f00f006001d), (58,0x79027812208503f81a80c205c01f00f0070030010007c03a019), (74,0x14104281fc0fa06102e013c07c020), (103,0xfc07902ec16a0a104281fc0fa05c02780d805a028), (111,0xfc07902ec14208503f81f40c205c02780e405a019), (113,0x5d011b08d01e40bb050827813008503f81a80c205c01f00f006001d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b835a804ae0676012b819c804ae0db6012b82b4804ae0aca012b82b0804ae0ae2012b806a804ae019a012b806d804ae0b86012b8366804ae0b16012b8186804ae0422012b82ee804ae0b96012b8128804ae047603b6801ec00ec007b0777001ec1ad4007b033b001ec0ce4007b0569001ec1594007b03cb001ec00fc007b0363001ec0934007b00d5001ec0364007b077d001ec1a8c08210027835a8009e0672002780798009e0676002780058009e04f6002780098009e0fea002783ff8009e0606002783bb8009e0c36002782ce8009e09a6002782668009e098a0027825e8009e096a002782568009e0d66002782b48009e0aca002782b08009e0ae200278013800f6007a012b80b2804ae012a012b808b804ae0242012b8092804ae0c46012b8117804ae0256014381ac8050e0e46014381268050e049e014381228050e094e014383be8050e0b16014381978050e052a014383078050e057a014383498050e054e014381b48050e01ae04a08095c1ad4025703390095c0cec0257000b0095c09ec025707ff0095c09fc025703030095c1ddc025705690095c1594025705610095c15bc025705710095c0354025700db0095c12a4025705c30095c09340257058b0095c1df4025702b30095c0cbc025702950095c02fc025706930095c168c0c8d0125801d80496066e012583c9804960d6a0125819c8049606760125813d804960606012583bb804960d66012583e4804960e1e0125838180496030a012580bf80496031201258102804960e26012580f98049600e601258038804960a8a07168090c1fd4024301ad0090c06ac024301a90090c1f1c024307370090c12ec0243059b0090c130c024304d10265400f60d6a003d819c800f601e6003d801d800f6066e003d819d800f604f6003d83fa800f60f26003d83bb800f60ae2003d83a3800f609f2003d8359800f60c72003d826e800f60caa003d8326800f609ca003d82b4800f60aca003d8207800f609e2003d81e5800f6007a0121828e804860ce20121827b80486049e012182fe80486048a01218117804860b5a012182768048609de0121827e804860612012181ed804860b4a01218311804860a3201218274804860a060121828380486035a01218011804860f9201218289804860e9600a08013c1ad4004f03390013c03cc004f003b0013c0cdc004f033b0013c09ec004f00130013c1fd4004f07930013c0c0c004f07770013c1acc004f00270090c0594024300950090c045c024301210092c08bc024b06230092c1f24024b070f0092c1c0c024b01850092c05fc024b01890092c0814024b07130092c1d64024b00730092c01c4024b04c90092c1c5c024b06630092c174c024b04d10092c06ac024b01a90092c1cdc0b350121835a8048606720121819d8048604f6012183ff8048604fe01218181804860076012183e8804860c36012182ce8048609a60121826680486098a0121825e80486096a0121811a8048605f20121808680486095e01218251804860e4600db830d8036e0b3a00db82698036e099a00db82628036e0cae00db82598036e097e00db825e8036e096a00db82578036e0cc200db835a8036e067200db82b78036e0ae200db80688036e01aa00db806d804860972012182d18191a021b07770086c15a4021b05650086c12a4021b06cd0086c0934021b074103be4036e007600db819b8036e0fea00db83c98036e0eee00db835a8036e067600db819c8036e0d6600db83718036e0d5a00db81938036e0fe200db80d18036e028e00db82e38036e038601b08013c1ad4004f03390013c0cec004f027b0013c004c004f07f50013c09fc004f03030013c00ec004f07770013c15a4004f05650013c0e6c004f03cb0013c1004004f07b30013c0434004f00550013c093c004f022f0013c0c24004f06230013c036c004f070f0013c03940c550013835a8004e06720013819d8004e04fe0013813d8004e06060013801d8004e0d66001380778004e004e0013800980486045601218114804860c460121809080496068201258365804960d5e012582cf804960b36012583488049609a2012580b280496099601258261804960cbe0125825d804960cb60125825980496095601258251804960e4601258092804ae022e012b8068804ae019a012b825c804ae0e7604c08092c15b4024b056f0092c00ec024b07d10092c0a7c024b06910092c1b44024b03150092c1ad4024b03390092c03bc024b07330092c0cec024b06b30092c1b6c024b055f0092c046c024b01ef0092c1fa4024b06810092c0bfc024b00310092c12e4024b06470092c0cc4024b01e70092c078c024b03330092c0764024b019b0092c09a4024b04d90092c1664024b06ed0092c0a74024b05f302bb404860d6a0121819d80486002601218115804860c460121801d804860c720121826e804860caa01218279804860ae2012183a38048609f20121827d804860a020121819c804860d66012182b7804860d0a01218270804860c9a012182728048605ea012182b0804860abe012183e48048602420125820d804960a46012581d680496069a0125828e804960b5e0125824d80496090201258290804960a3e0125828a804960a1a01258287804960a06012582828049609fa0125827a8049609da012582778049609ce01258274804960c9601258271804960b360125826f8049609a2012582658049609860125825d804960966012582558049609460125824e80496092a0125824680496090e012582418049608fe0125840d804960d4207628090c1ad40243033b0090c004c0243022b0090c188c024301670090c00ec024307c90090c0cdc024307930090c08a4024303010090c009c024303150090c0ce4024300ef0090c0c0c024307d10090c1acc024302f50090c0594024307030090c01040243017f0090c0814024301830090c037c024306410090c1a0c024307e90090c0d54024303450090c179c0243001b0090c169c024302ff0090c07d4024300610090c076400bd) (ReplayFast.packedGroup 3 0x3390013c0cec004f000b0013c09ec004f00130013c1fd4004f07930013c09fc004f03030013c1ddc004f06b30013c15a4004f05650013c03cc004f00270020c08ac008302290020c188c0083003d0020c0594008307030020c010401b70189006dc07c401b7012b006dc048401b700db00a1c0d640287024f00a1c17f40287030900a1c0d6c028706c900504036e0eee00db835a8036e067600db819c8036e0d6600db82b48036e0aca00db806a8036e01b6014382548050e049a014381958050e0efa014380f18050e017e014381988191a025707770095c1ad40257033b0095c0ce4025706b30095c15a4025705650095c04ac0287035900a1c1ec40287024d00a1c0cac03c9012b83ff804ae0eee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x418273801060c96004182cd8010609a2004182658010609860041825d801060966004182558010609460041824e80106092a0041824680106090e004182418010608fe004183fa80106074600418012801060cae0041801d80106066e004183c980106080e00418086801060eb2004183e48010603f2071c8013c00ec004f03370013c1ad4004f) (ReplayFast.packedGroup 0 0x41817a801060abe004181a6801060902004182b080106075a0041824d8010609da))))
def a7 : List (Nat × Nat) := [(9,0xfc079028410a07f01f00c005a01d), (19,0x10007e03c810a07f03e80f806001d), (30,0x7e03c817809804281fc0c003e01800b004001d), (32,0x1bb84d426607e033c1780ba04f02140fe07c01f00b004001d), (134,0x11603f019e0bc05d0214058010), (144,0x1780bb04281fc0de02c), (146,0x79028413c08503f81f40dc06102780f803a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76300014009e066e0027835a8009e06760027819c8009e0d660027817a8009e03b6002780fa8009e03f2002780398009e00e20027802d8009e00ba002782e28009e007206788009c1ad4002703390009c0cec0027000b0009c09ec002703030009c0cdc0027003b0009c15c4002707470009c13e40027061b0009c1674002704d30009c1334002704c50009c1acc002700130013c041c004f01090013c040c004f00ff0013c009c019f07ff0067c1fd4019f00790067c1e4c019f022b0067c08a4019f06230067c0104019f07c70067c12ec019f04bf0067c130c019f04c70067c132c019f04c10067c1344019f073b0067c166c019f04b90067c192c019f04e70067c194c019f04ed0067c13d4019f06710067c13f4019f04f10067c140c019f050d0067c1454019f051f0067c1484019f05af0067c0184019f05230067c0594019f07030067c0604019f0183002f401860d6a0061819d8018606b2006182fe80d6a00bf003b002fc192c00bf04e7002fc13b400bf0671002fc13c400bf06b5002fc0ce400bf056b002fc15b400bf0031002fc19f400bf0011002fc136400bf066b002fc135c00bf04d5002fc001c00bf01590024401060d6a0041819c8010601f600418081801060eee0041836d801060ac2004182b8801060eda004183d280106079200418316801060bba0041810880106048600418128801060476058a8013c1ad4004f03390013c0414004f00ff0013c03ec004f01030013c0c0c004f03370013c1ddc004f06db0013c1584004f05710013c009c00830041002fc1a3c00bf03e1002fc101c00bf03fb002fc177400bf0211002fc094400bf0253002fc08ec00bf024702c5401060d6a0041819d80106066e004181818010606720041808180106020a004180138010604560041831180106001e004181148010601fe0041807d801060076004182b6801060082005f81a08017e0d96005f83578017e0b3e005f82cd8017e02ca005f83688017e09a2005f82658017e0cc6005f82618017e0cbe005f82648017e0976005f832d8017e0982005f82598017e0cba005f839d8017e0956005f825c8017e0946005f83918017e0fde005f80188017e0dda005f837b8017e0df2005f83408017e09b2005f80978017e0336012c8020c1ad40083033b0020c0cdc008303030020c0ce4008301030020c0414008300270020c08ac008306230020c003c008302290020c03fc008301070020c00ec008307d10020c1ccc0083061b0020c1674008304d30020c1334008304c50020c12f4008304b50020c12b4008304a50020c1acc008306db0020c0bd4008305610020c157c008307930020c1f2400830041002fc059400bf0703002fc05fc00bf0183002fc16fc00bf069f002fc00ac00bf0683002fc1a0400bf0067002fc0bdc00bf06c9002fc006c00bf047f002fc14ac00bf02ff002fc089400bf0481002fc120c00bf005f0030c0184019f04850067c0d54019f04890067c126c019f048f0067c127c092d0061835a8018606720061819d8018604fe006183bb801860ad2006182b180186000a0061801880186019e006181f280186076a0061811b808fa00bf02ff002fc1ad400bf0339002fc041400bf00fb002fc0bd400bf055f002fc15bc00bf07a5002fc0ea400bf021b002fc169c00bf0577002fc018400bf031f002f401060d6a0041819d80106045600418311801060452004181858010606720041807f8010601f600418081801060076004183bb801060ade004183428010609c2004182b0801060ae200418278801060802004181b18010607b6004181fa801060ce20041839d8010609da004181f58010609ce00418018801060c9600418271801060b360041826f8010609a200418265801060cc60041826180106097600418259801060cba00418255801060946004183ba8010608fe0041840d8010600da00418340801060dc2004182ee801060422004183f7801060c420041811d8162a004f003b0013c1ddc004f061b0013c1674004f04d30013c1334004f04c50013c12f4004f04b50013c12b4004f04a50013c1ad4004f033b0013c0ce4004f06b30013c1584004f055f0013c15c4004f03a30013c1924004f04930013c0e44004f038b0013c0d24004f039b0013c128c004f049b0013c1204004f04ab0013c127c004f04b30013c1264004f04bb0013c1234004f04c30013c121c004f04cb0013c120c004f04d10013c11fc004f059b0013c1b2c004f06d90013c1e4c004f05dd0013c1c44004f020f0013c188c004f07030013c05fc00050013835a8004e06720013819d8004e00160013813d8004e06060013801d8004e0c720013826e8004e0caa001382798004e0ae2001383a38004e09f20013827d8004e0a02001383598004e0c9a001382728004e05ea001382b08004e0abe001380098009e0ffe002783fa8009e004e0041820d801060a46004181d680106069a0041828e801060b5e0041824d80106090200418290801060a3e0041828a801060a1a00418287801060a06004182828010609fa0041827a8010609da004182778010609ce00418274801060c96004182cd8010609a2004182658010609860041825d801060966004182558010609460041824e80106092a0041824680106090e004182418010608fe004180208036e045600db81148036e0c4600db81b58036e0f9200db83508036e0ec606968020c157c0083034d0020c1204008305610020c0eb40083049b0020c13b4008304e70020c192c0083059b0020c1344008304cb0020c130c008304bb0020c12cc008304ab0020c128c0083049d0020c12540083048d0020c121c008304830020c11fc008307f50020c17d4008307770020c1594008305690020c0f4c0083024f0020c0c240083003b0020c0cdc008307930020c1ad40083033b0020c0ce4008306b30020c1934008302f50020c0e8c008300250020c010401b705fd006dc1f1c01b700a1006dc029401b701fd006dc01cc01b70071006dc07cc01b70057006dc15140c75) (ReplayFast.packedGroup 3 0x59d0013c134c004f04cd0013c1314004f04bd0013c12d4004f04ad0013c1294004f05610013c0dc4004f049b0013c127c004f04970013c1244004f04870013c120c004f047f0013c0e1c004f037f0013c0c0c004f06b50013c0cec004f03390013c1acc004f02f50013c15ac004f056d0013c0dbc004f00250013c009c00b7037d002dc00e400b70623002dc08bc00b70351002dc016c00bb0161002ec057400bb04d9002ec19e400bb066b002ec1d6c00bb04d7002ec051409a9005b835a8016e0672005b80788016e0606005b819d8016e0d66005b804a8016e01be0116801cc192c007304e7001cc19bc00730669001cc1b2c0073003b001cc1ad40073033b001cc0ce4007306b3001cc1f240073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b30013c12ec004f04c30013c132c004f04d10013c166c004f06cb0013c0e0c004f051d0013c16b4004f05190013c15c4004f07470013c13e4004f064b0013c139c004f04ed0013c13d4004f04fd0013c140c004f05130013c1444004f05070013c17d4004f003b0013c0cdc004f07930013c157c004f03470013c1204004f048b0013c186c004f) (ReplayFast.packedGroup 0 0x4f07d10013c19d4004f04a30013c12ac004f))))
def a8 : List (Nat × Nat) := [(9,0x4001f80f204281fc06001d), (19,0x1f80f2050827810a07f01f00c005a01c), (28,0x33995504d426604281fc07c030016808002200e), (32,0xf206782e813e09004281fc07e02c), (47,0x67308e046013008502e00f00700350100074032011), (48,0x2f017609804280b8058018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4290013c10b4004f04310013c10d4004f043d0013c10fc004f04410013c110c004f04470013c1124004f044d0013c03bc004f06db0013c115c004f033b0013c1acc004f047d0013c16ac004f047b0013c11e4004f04770013c0a14004f04510013c0c4c004f04530013c02ec004f045d022d4004e00160013835a8004e0676001380098009e004e006383658018e0fea006382cd8018e04ea006382688018e0952006382658018e0cae006382618018e097604b28013c004c004f07770013c1bf4004f06430013c002c004f003b0013c1ad4004f033b0013c0ce4004f06b30013c1b6c004f05690013c1594004f07c90013c1c3c004f00270031c09bc00c701210031c0a1400c7005d0031c018c012b038f004ac1ae4012b0625004ac0934012b05fd004ac0e74012b0309004ac0cac012b06f501c84018e0626006380908018e0eee0063837e8018e0c86006383878018e0076006383e48018e0d6a0063819c8018e00fe0063804a8018e019e006380328018e00c600db82df8036e00f6062a8067c0c4c019f06b50067c0ce4019f07770067c1bf4019f06430067c01fc019f07fd03f0402560e1e0095801d802560f920095819b802560f260095835a8025606720095803f802560eee0095819d802560d66009583d3802560dca009580c28025602fe009580c480256040a009583048025600e600958038802560a8a0716802ec1ad400bb033b002ec09bc00bb003b002ec1ddc00bb0339002ec1acc00bb0569002ec159400bb03cb002ec1a7400bb07cb002ec189400bb024d002ec17f400bb0309002ec0cac00bb06f501ed4009e0eee0027837e8009e0c86002783878009e0076002783e48009e066e002783c98009e00260027835a8009e06720027803f8009e00160027819d8009e0d660027836d8009e004e005d802e802560e26009581c7802560fae009581018025604ea0095808b8025606260284802ec00ec00bb0337002ec1e4c00bb0777002ec1bf400bb0643002ec1c3c00bb0027002ec1f2400bb06b5002ec0ce400bb007f002ec0cec00bb06b3002ec1b6c00bb004f002ec1e9c00bb015f002ec016c00bb059b002ec134400bb04cb002ec198c00bb04c3002ec132400bb04bb002ec03a400bb0751002ec12cc00bb0313002ec195c00bb0285002ec09d40951005b83258016e0e6206788027c1c3c009f003b0027c0cdc009f07930027c1ad4009f03390027c01fc009f07770027c0cec009f06b30027c15a4009f05650027c0614009f01c30027c1d64009f03c90027c1f74009f06b90027c09d4009f024d0027c0cac0c4d0027835a8009e0672002783bb8009e0dfa002783218009e00fe0027801d8009e06760027836d8009e0736002781e58009e08020027813a8009e01d2002783a88009e062602848009c1ad4002703390009c1ddc002706fd0009c190c0027007f0009c00ec002707d10009c15c4002707470009c13e40027033b0009c1acc0027056f0009c1a14002704e10009c1b6c0027056b0009c15b40027000f0009c004c004f03410013c1b2c004f06af0013c167c004f059b0013c0cfc004f033d0013c1b44004f06730013c1344004f04e30013c132c004f06630013c137c004f04c30013c1c1c004f04bb0013c12cc004f065d0013c12ac004f04a30013c1924004f01710013c1d94004f07090013c0bdc004f001f0013c1d7c004f04d50013c12c4004f02890013c1964004f02530013c136c004f02470013c1364004f04c90013c058c004f06050013c060c02f5001383bb8004e0dfa001383218004e001e0013835a8004e06720013803f8004e00160013819b8004e00760013819d8004e0d660013836d8004e0f26001380b38004e0f92001380278004e0e1e001382df8004e06260013803d8004e02fe001380fb8004e050a001380bc8004e0e26001381378004e04e60013818e8004e0eb2001383cb804ca001707d10005c1ddc0017061b0005c1674001704d30005c1334001704c50005c12f4001706b50005c0ce4001706db0005c1584001705710005c002c002700130013c19d4004f04a30013c12ac004f04b30013c12dc004f04bb0013c130c004f04cb0013c1344004f059b0013c1b64004f0027002dc040c00b700fb002dc03fc00b70105002dc0ddc00b7037d002dc0dec00b7036f002dc177400b70211002dc176400b70253002dc08ec00b7024702c54009e0fa20027833a8009e0946002782558009e09660027825d8009e0986002782658009e09a2002782cd8009e0d96002781c18009e0a3a002782d68009e0a32002782b88009e0e8e0027827c8009e0c96002782738009e09da0027827a8009e09fa002782818009e0a26002782888009e0a0e002782fa8009e00760027819b8009e0f260027836c8009e0abe002781a38009e0902002782458009e0c36002782ce8009e09a6002782668009e098a0027825e8009e096a002782568009e094a002782b08009e06e20027824d8009e093e0027824b8009e0922002782438009e09060027823f8009e095e002781c38009e0d6a0027819c8009e06760027813d8009e0eee002783598009e05ea002782b48009e0aca002780138016e06ea005b800b8016e0b86005b81278016e0c46005b80868016e0b66005b81848016e0456005b82fe8016e03ea005b81b78016e06ee005b80fe8016e004a00a08013c1f44004f03830013c1474004f05ad0013c1464004f05710013c1d1c004f04f90013c19d4004f04a30013c12ac004f04b30013c12ec004f04c30013c132c004f04d10013c166c004f064b0013c139c004f04ed0013c13d4004f04fd0013c140c004f05130013c1444004f05070013c1b2c004f055f0013c0d1c004f04810013c122c004f061b0013c1674004f04d30013c1334004f04c50013c12f4004f04b50013c12b4004f04a50013c1584004f03710013c126c004f049f0013c125c004f04910013c121c004f04830013c11fc004f03030013c1ad4004f033b0013c0bd4004f0027002dc08ac00b70623002dc1a840071) (ReplayFast.packedGroup 3 0x56b004ac15bc012b056d004ac1574012b055b004ac1f64012b0585004ac2064012b0583004ac15d4012b024b004ac1624012b0593004ac15cc012b02df004ac0a44012b0331004ac0a5c012b02c1004ac0cbc012b00bf004ac1bac012b0803004ac0b340f2d0063801d8018e0f920063835a8018e06720063803f8018e0676006383598018e0c82006384108018e02fe006383d38018e02f2006380af8018e063a0063802d8018e0f2e006382cd8018e09a2006382658018e09860063825d8018e0cb6006382598018e0972006382558018e01a20063825181c8a004f07770013c1114004f06b50013c0ce4004f06fd0013c190c004f007f0013c10e4004f05650013c003c004f04250013c109c004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c90013c009c012b0279004ac09cc012b0063004ac0bdc012b05e7004ac1b24012b0023004ac04dc012b0227004ac2014012b05dd004ac1eb4012b0253004ac09bc012b0309004ac1bf4012b0561004ac15c4012b05dd004ac1ad4012b033b004ac09cc012b0339004ac09e4012b0777004ac190c012b02f9004ac0cd4012b003b004ac1ccc012b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3010013c1ddc004f06fd0013c190c004f000b0013c0cdc004f003b0013c1ccc004f06b50013c0cec004f03390013c1b6c004f05610013c15c4004f07930013c059c004f) (ReplayFast.packedGroup 0 0x4f030b0013c004c004f))))))
def a9 : List (Nat × Nat) := [(5,0x2000fc07902140fe030), (9,0x100079028013c08503f80f806001d), (19,0x2000f205002140fe04f01f00c005a01d), (39,0xb083f417409e04281fc09e03e016007c03a011), (45,0x6730b002140c205e02d014004001d), (46,0x1fa0bb04281b80c005001f00c005800e), (49,0x5e82d010a06102f013c07c030016807402200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9807f8002602060009819d80026020e000983bb800260dfa000983218002600fe000983e8800260ae2000983a38002609f200098399800260d660009836d8002600a20009800480256013e0095800980256099600958268802560b36009583258025609ce009583298025609da00958337802560b5a0095827a802560a320095827e802560a2200958281802560a0e00958289802560bea009580138025605ee009581138025605fe009581118025609d6009580af802560f4e009580c181fa2004f003b0013c1f24004f000f0013c1ad4004f03390013c01fc004f033b0013c1acc004f06410013c1c34004f013b0013c05fc004f01390013c1e9c004f0547002d4004e0dfa001383bb8004e0db6001382b08004e0ae2001382618004e0cbe0013825d8004e09820013832e8004e0962001383a48004e0bba001381088004e04b602508004c00ec001307c90004c1ad4001303390004c01fc0013033b0004c1acc001303950004c1c3c0013025f0004c0984001306410004c0d4c001303a10004c05fc0013015b00bc4000600160001835a8000606760001801380006000200098365800260fea000982cd8002604ea0009826880026095200098265800260cae0009826180026097604b28000c009c000300130000c1ad4000303390000c1ddc000306fd0000c190c0003007f0000c002c000303370000c00ec0003061b0000c1674000304d30000c1334000304c50000c12f4000304b50000c0cec000306b30000c1e4c000307c90000c0004001303170004c09e4001302750004c09cc001303cb0004c12a4001303c50004c195c001304af0004c12cc001304a30004c12ec001304c30004c131c001304cb0004c02ec001304d10004c045c0013059b0004c062c0013005b0004c057c0f4d0001801d800060eee0001837e800060c86000183e480006004e0001800980006060200018005800060e660001830d800060b3a0001826980006099a0001826280006097a0001825a800060d6a0001819d800060db60001817a800060ac2000182af80006050a000181898000600020009817b800260d4200098364800260046000981138002608fe0009800480256012a00c982fe80326095200c981d380326069600c9825780326093600c9824080326094600c9824e80326090600c9824a80326091a04868004c1bf4001305610004c15c4001305dd0004c1b6c001307770004c094c001306430004c0be40013003b0004c1ccc001306b50004c0cec0013056b0004c15b4001303cb0004c1a74001302430004c0a5c0013058b0004c1e2c001305c901484000606260001801d800060eee0001837e800060c86000183e480006066e000183c9800060d6a0001819c8000600fe0001817c800060676000183598000600ba0001804a80006024200018000800260f4e000980af8002600b6000982cd8002609a2000982658002609860009825d800260966000983e3800260cae00098186800260952000983128002606120009805080026023e0009805180026022e00098032800ba000303130000c00ec000307c90000c0cdc000307930000c1ad4000303390000c01fc000302f90000c15c4000307470000c13e40003033b0000c1acc0003056f0000c1a14000304e10000c0bd40003056b0000c15b40003018b0000c05fc000302050000c0634000301170000c00bc0003002d0000c1824000301f50000c1f9c000300110000c0024000300070000c0004019304d90064c1354019305370064c1964019301230064c136c019304df0064c138c019304e70064c19a40193066f0064c184c019305b90064c1e3c0193054d02d3402560076009583bb802560dfa00958321802560f920095819b802560f2600958180802560d6a0095819c8025600fe0095817c802560e660095819d802560d660095836d802560ad6009582b0802560ada009582b880256012a00c983d38032602be00c9802d803260b3600c9826880326099600c9826180326097600c98259803260cae00c9830080326095200c98366803260b1600c9835c80326061a00c982ee80326042200c9814b80326044e00c982e4803260fb200c982c280a42012b06b5004ac0ce4012b007f004ac1ddc012b033b004ac1acc012b0569004ac1594012b018b004ac070c012b0117004ac03a4012b03c9004ac1f74012b06b9004ac0934012b032b0313401760076005d83e480176066e005d83c9801760eee005d82b8801760e8e005d827c801760c72005d826e801760caa005d82b4801760aca005d82078017609e2005d81e5801760f96005d828e8017609ee005d8126801760346005d82d68017609fa005d819580176055e005d802e802560a3200958281802560d7e00958200802560a26009580ef81422004f00130013c0c04004f06b50013c0ce4004f07770013c1bf4004f06430013c01fc004f02f90013c002c004f003b0013c1f44004f05710013c1d1c004f04f90013c1ccc004f033b0013c1acc004f056f0013c1a14004f04e10013c1b6c004f056b0013c157c004f056d0013c03bc004f000f0013c009c012b0341004ac1b2c012b06af004ac167c012b059b004ac0cf4012b05f3004ac19cc012b04d1004ac15dc012b04e3004ac132c012b04df004ac130c012b065f004ac1c1c012b04bb004ac196c012b04b3004ac12ac012b04a3004ac0254019302790064c09cc019304b90064c02ec019308210064c045c019302f70064c04640193011b0064c089c0193002b0064c0bfc019305390064c1fa4019304d50064c058c019306590064c136c09b100bb835a802ee067200bb82b3802ee0ac600bb8064802ee01a200bb8260802ee0e4600bb810c80882012b0341004ac167c012b06d1004ac1bf4012b0287004ac0b3c012b0301004ac1ddc012b0643004ac0be4012b0335004ac00ec012b0733004ac1ad4012b033b004ac1b6c012b056b004ac15b4012b0285004ac0c4c012b0821004ac0bdc012b0227004ac160c012b02dd004ac0ab4012b0591004ac0a5c051d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6fd0009c0254002707930009c1ad4002703390009c0414002700ff0009c040c0027033b0009c0424002707770009c190c0027007f0009c15c4002707470009c13e40027061b0009c1674002704d30009c1334002704c50009c1acc002706db0009c0a14002700790009c01440027009f0009c004c009307c70024c132c009304bb0024c12fc009304d10024c131c0093059b0024c13040093064b0024c1cfc0093025f0024c0974009302610024c139c009304b90024c0184009304ed0024c00c4009304f50024c19c4009304fd0024c140c0093050d0024c1454009307910024c056c009307430024c06040093004d0024c0124019302fb0064c00140193074901d940256068200958365802560b3e009582cd802560da200958268802560996009583318025609860095825d8025609660095832e8025609560095825181fba001307770004c1bf4001306430004c003c001306b50004c0ce4001300010004c0414001300fb0004c0cec001301070004c01fc0013000b0004c0cdc0013003b0004c1f44001307330004c1b6c0013055f0004c15bc001307930004c1f2400130009004ac0a14012b026f004ac09cc012b07d5004ac1db4012b0809004ac1e94012b0401004ac1324012b03e7004ac1d24012b0211004ac086c012b0663004ac00c4012b0227004ac15dc012b04d1004ac0bfc012b031f004ac166c012b006b004ac060c00b50009801d80026066e000983c9800260d6a0009819c80026020a) (ReplayFast.packedGroup 0 0x27003b0009c0cdc0027))))
def a10 : List (Nat × Nat) := [(0,0x8003c814008503f80f806001d), (4,0x100079028010a07f02780c005a01d), (9,0x10007902f014008503f80fc05801d), (19,0x19cc10a06e030817809e030016807402200e), (46,0x7e83c817808503f818009e03e01800b002200e), (74,0x1e40cf04281fc09c03f), (93,0x2e808d81700a004f8214072035)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe382b88038e098600e3832f8038e013600e3825d8038e0cb600e3831b8038e0dda00e382598038e0b1600e3826c8038e095600e381948038e02c600e382518038a01bf003b006fc0cdc01bf0793006fc186c01bf059d006fc134c01bf04cd006fc131401bf04bd006fc12d401bf04ad006fc129401bf06b5006fc0cec01bf0339006fc1acc01bf02f5006fc158401bf055f006fc045c01bf05bd006fc047401bf0203006fc14bc01bf0057006fc014c01bf0071006fc1d8401bf0481006fc00dc01bf0723006fc121401bf0355006fc128c01bf049b006fc12ac01bf049f006fc12cc01bf0497006fc12ec01bf048f006fc130c01bf0489006fc132c01bf0483006fc134401bf047f006fc166c01bf06d70325400de0d0a0037817a800de0eba00378019800de006e00df82a68037e0b4e00df80a6814fa01b70571006dc1d1c01b704f9006dc1ad401b7033b006dc0ce401b706b3006dc192401b7039f006dc0d4c01b704a3006dc147401b704ab006dc16b401b704b3006dc146401b704bb006dc144401b704c3006dc132c01b704d1006dc166c01b7064b006dc139c01b704ed006dc13d401b704fd006dc140c01b70507006dc144c01b700cf006dc045c01b700d1006dc036401b70393006dc1a6c074100cf82fa8033e0c9600cf82738033e0cde00cf83348033e0d6a00cf819c8033e027e00cf8101818720193000b0064c0004019303030064c00ec019303370064c1e4c019306b50064c0cec0193022b0064c08bc019300490064c0ce40193027f0064c1acc0193056d0064c022c0193009f0064c026c019306d90064c1bb40193059b0064c1364019304d10064c0504019301630064c198c0193017b0064c13240193018503ac4027e0076009f819b8027e0f26009f82b88027e0e8e009f827c8027e0c36009f82ce8027e09a6009f835a8027e0672009f82658027e099e009f82688027e0992009f82cd8027e0eb2009f83258027e027a009f80fc8027e09ce009f83298027e0cd2009f82768027e0cde009f82d68027e09ea009f828c8027e09fa009f82888027e0a06009f82838027e0a26009f82fa8187201370777004dc1ad40137033b004dc0ce401370569004dc158c01370561004dc15c4013704c3004dc197c013704bb004dc196c013704b3004dc12ac013704a3004dc198401370723004dc0334013700d1004dc0354013704c1004dc12e4013704a1004dc1a6c0137023f004dc08e40137077f004dc162c0137029503534022e0076008b819b8022e0f26008b835a8022e0676008b819c8022e0d66008b83a88022e022e008b84078022e0b7a008b82648022e023a008b802b8022e0cc6008b80388022e09a2008b801b8022e0b36008b833c8192a0093003b0024c1ad40093033b0024c0ce4009306b30024c0bd40093039b0024c13c4009303630024c19c4009304ed0024c139c0093064b0024c166c009304d10024c132c009304c30024c12ec009304b30024c12ac009304a30024c1dd40093047f0024c00940093008d0024c0474009301170024c0344009300d90024c0fac0093069b02084004e00760013819b8004e0f260013835a8004e0672001380778004e0676001380008004e04f6001381818004e00160013819a8004e0fa20013817a8004e0ac2001382b78004e0ada001382b88004e001e001380b38004e0012001381148004e00260049817b801260d42004983648012600460049823f801260092008b80288022e0bba008b831b8022e0bfe008b83768022e0b16008b826c8022e05a2008b82c88022e02c6008b815080b7200a302f90028c1ddc00a3061b0028c167400a304d30028c133400a304c50028c12f400a304b50028c12b400a304a50028c1ad400a3033b0028c0ce400a306b30028c1b6c00a305610028c15c400a302510028c094c00a302470028c162c00a305cb0028c08ec00a300510045c132c011704d10045c166c0117064b0045c1dbc011706510045c126c011704830045c127c011704870045c125c0117048d0045c123c011704950045c12240117049d0045c1214011704a70045c1284011700d50045c0014011701170045c04640b810051817c801460d6a0051819d801460672005183598014609860051832f801460976005182608014609660051825580146094600518330801460e460051825080146019a0051800280146022e0051808c81702009303010024c1ccc009306db0024c0bd4009305610024c15c4009300490028c177400a303430028c17fc00a306950028c167c00a307d90028c0cfc00a3057f01124012606020049801d801260f92004980078012605f20049835a801260672004980778012606160049819a801260fa2004983bb80126067600498359801260db6004982b0801260abe004982b7801260ada004982ae801260ab6004981288012604a600498184801260496004982cb801260b260049816e801260642004983d3801260542004980c58012602fe004980c180126030e004982ba801260b9a0049808b801260056004983408012601360049817d80126043a004980218012601160049811b80d5a0027003b0009c1f240027000f0009c0cdc002707930009c1ad4002703390009c03bc002707d10009c1d1c0027033b0009c1acc002706850009c0bd4002706410009c20840027006d0009c05fc002701f70009c1e9c002701790009c1d84002701630009c057c0027005b0009c166c002704d10009c132c002704c30009c12ec002704b30009c12ac002704a30009c1c8c002700470009c0564002701570009c01ac002705370009c14bc00270153029f400260076000983e48002605f2000983c9800260d6a0009819c8002606760009813f800260606000983e8800260d660009811a800260e1e000983208002600f6000980bf8002603ee000980bc800260e260009818e8002600e20009817d81caa0003000b0000c1ad40003033b0000c0ce4000306fd0000c0004001300fb0004c0254001300090009c004c009302750024c09bc0791) (ReplayFast.packedGroup 3 0xf3836c803ce0ede00f38273803ce0ca200f38329803ce0cd200f3824d803ce09da00f38337803ce0b5a00f3824f803ce09ea00f3828c803ce092e00f3827e803ce0a2200f38247803ce0a0600f38283803ce0a1a00f38289803ce0bea00f3828d803ce01e200f38242803ce091200f38241803ce08fe00f3836b803ce027a00f380fc8187201e305150078c17d401e3000b0078c1ddc01e306b50078c0cec01e303390078c1acc01e305690078c158c01e300d10078c035401e300d90078c1e4401e306a50078c1a6c01e306bb0078c0ed401e301470078c08f401e307710078c0c9c0cfd00e3835a8038e067600e380008038e045e00e381158038e067200e3813f8038e001600e382b08038e0ada))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc9801d80326066e00c983c9803260d6a00c9819d80326045600c9811780326009200c9819c8032604fe00c982b8803260e8e00c9827c803260c3600c982ce8032609a600c9826680326098a00c9825e80326096a00c9825680326094a00c9817a803260ac200c9806d80326019200df806f803ce01c600f38265803ce09a200f382cd803ce0c96) (ReplayFast.packedGroup 0 0x326001600c98000803260606))))
def a11 : List (Nat × Nat) := [(0,0x4001e40a004281fc06001d), (4,0x7f03c814209e042818409e03e01800b403a011), (9,0x2000f204281fc09e03e01800b403a011), (27,0x17e08f03c813c08503f81c80bc05a010007c03a01900b804801c00a), (36,0x7e8278130085030017809e03e01e00c004001d), (40,0x2b483c81dc0bb057826011c08502780f8078030017008002200c), (69,0x17409e04c02140fe04f01f00f0070030010007c03a00e), (77,0xc6810007e83c819e0b804c024410a039), (79,0x31a82e813c08503f818409e03e010007c03a00e), (100,0x4001e409104281fc09e03e01e00c003a00e), (103,0xce626a133050410a07f030813c07c00e), (113,0x63408003c817609104281fc0c203e01e00e406001d), (120,0x3a089c04d426612d09582000f206782e012208503f818409e03e01c80c003200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a70021c05e4008701630021c057c0087031d0021c13640087005b0021c1cac0087059b0021c0bec008704d10021c01c4008704cb0021c01ec008701f90021c130c0087002d0021c12ec0087053b0021c12cc008704d50021c195c008706590021c1804008704db0021c162c008704df0021c0c94008704e30021c1e3c008706790021c06a40087054100f94007e0fea001f83878007e0076001f83e48007e066e001f83c98007e0fa2001f83bb8007e0d6a001f819d8007e0672001f83598007e030a001f80bf8007e0312001f81028007e009e001f80398007e00e2001f838c8007e024205d28009c0004002703030009c002c0027003b0009c1ad40027033b0009c0ce4002706b30009c03bc00270013000fc0d04003f06cb000fc1abc003f059f000fc166c003f033d000fc1b14003f04d1000fc132c003f04c3000fc12ec003f065b000fc12cc003f04ab000fc128c003f00df000fc007c0087022b0021c08a4008706230021c1c8c008707070021c010c008b016b0022c1d9c008b050d0022c1454008b002b0022c045c008b00d10022c0364008b04b90022c1a6c0f21002b8311800ae001e002b801d800ae0d6a002b819d800ae0672002b8359800ae0ad6002b82b6800ae0232002b808d800ae0316002b801580116000e0045826a801160cb20045826d8011609b2004580b18011602ee0045802281a02008706230021c1c1c0087000f0021c1ad4008703390021c03bc0087003b0021c0cec008706b30021c15ac0087056d0021c1c24008704d50021c1964008704db0021c1364008701630021c05ec0087018b0021c05fc008701830021c045c0087002b0021c010c0d01001f80798007e05ee001f80098007e01be001f83658007e0b36001f82688007e0996001f82618007e0976001f82598007e0956001f83308007e0946001f81a08007e0b3e001f83688007e0652001f801d8007e0d5e001f835a8007e0672001f80778007e0676001f80008007e04fe001f813d8007e0606001f80058007e0c92001f80b88007e0032001f83118007e0e3e001f81178007e0632001f83918007e003e0075804d801d601aa0075806c801d608160075835681b7a003f0171000fc00ec003f06b5000fc0cec003f0339000fc1acc003f056b000fc15b4003f0117000fc01d4003f018b000fc058c003f0179000fc1364003f0159000fc136c003f0659026a400660d96001982cd8006609a2001982658006609860019825d80066096600198255800660946001983248006605ee0019806f800660cba00198331800660682001982cf800660da20019819e80066007600198357800660fa2001983bb800660db6001982b0800660ae20019800c8007e0e0e001f800f8047e0df6011f82588047e0bba011f81298047e048e011f82cb8047e0c52070a8079c004c01e700df0079c1b2c01e7059b0079c134401e704cb0079c130c01e704bb0079c12cc01e704ab0079c128c01e7065b0079c0d0401e7059f0079c1b1401e7033d0079c00ec01e706af0079c000401e703030079c002c01e706b50079c0cec01e703390079c03cc023f022b008fc08a4023f0623008fc1c8c023f000f008fc1c1c023f0821008fc1c34023f00d1008fc0364023f016b008fc12e4023f0767008fc1a6c023f050d008fc1e440a2900f38009803ce01be00f38365803ce0b3600f38268803ce099600f38261803ce097600f38259803ce095600f38251803ce068200f382cf803ce0da200f38194803ce007600f38357803ce0d6a00f3819c803ce01de00f3819d803ce000200f3813f803ce060600f38005803ce0c9200f38071803ce0c4600f38117803ce0e4600f380798047e0136011f80688047e01b2011f81f48047e0d36040a8079c05c401e706b50079c0cec01e703390079c1acc01e701170079c01d401e7011d0079c080c01e7015f03ae4038e007600e3800781d9201bf0571006fc1d1c01bf04f9006fc15bc01bf0685006fc138401bf04df006fc19b401bf067702714004e0d6a0013819c8004e01de0013819d8004e00020013813f8004e0606001380058004e066e0013801d8004e0d66001382af8004e0f26001380098037e0c4600df81158037e045e00df80248037e019200df817b8037e0bce00df838f8037e01b600df808b8037e01be00e381a48038e06a600e382408038e019a00e3806a8038e0e9e0806806fc1ad401bf033b006fc0ce401bf06b3006fc03bc01bf0001006fc0c0c01bf0013006fc188c01bf000b006fc00ec01bf0337006fc1e4c01bf022b006fc08bc01bf0049006fc032401bf05e7006fc0bdc01bf071f006fc036c01bf0117006fc09fc01bf061b006fc167401bf04d3006fc133401bf04c5006fc12f401bf04b5006fc12b401bf04a5006fc0bd401bf0561006fc009401bf047f006fc037c01c704d10071c166c01c7064b0071c1b6401c7076f0071c194401c702950071c126c01c704830071c127c01c704870071c125c01c7048d0071c123c01c704950071c122401c7049d0071c121401c704a30071c034401c707f70071c12ac01c7069b0071c12cc01c704bf025c4037e0d6a00df819d8037e067200df83598037e01de00df80008037e060600df80098037e0c4600df80058037e007600df819b8037e0f2600df81158037e045e00df80248037e019200df82f38037e05ee00df838f8037e01b600df808b8037e063200df813f8037e0fa200df82b68037e099600df83318037e013600df80718037e099200df83768037e09b200df800a8037e02c600df80bd8037e03060604806dc0c6401b7003b006dc0cdc01b70793006dc1ad401b70339006dc0cec01b70001006dc09ec01b70303006dc002c01b70335006dc15c401b70747006dc13e401b706b3006dc193401b7018b006dc070401b70203006dc171c01b70179006dc1d8401b701f5006dc07cc01b70321006dc057c01b70541006dc0ccc01b70645006dc18ec01b702dd006dc0a5401b704f5006dc0cac01b704fd006dc06cc01b70503006dc1aec0a19) (ReplayFast.packedGroup 3 0x5070022c1a24008b069b0022c1cec008b05130022c0c3c008b04110022c0fd4008b01cb0022c00d4008b06110022c07fc01850043801d8010e066e0043835a8010e06720043819d8010e04f6004383fa8010e0f260043813f8010e0606004383e88010e0eee004383598010e0ad2004382b28010e05f2004383e48010e0e1e0043811a8010e00ba0043802180116071e00458389801160d7200458126801160416004581ce80116065606268021c1fd40087070f0021c01740087003b0021c1f24008702f90021c0cdc008707930021c1ddc008705710021c1d1c008704f90021c1ad40087033b0021c0ce4008706b30021c15bc008706850021c13840087056b0021c15840087056d0021c007c0087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b30022c18e4008b04dd0022c1954008b064d0022c1394008b05690022c1594008b039b0022c103c008b04f10022c0f2c008b03630022c0124008b051d0022c19c4008b04f70022c0934008b02af0022c043c008b00ed0022c03a4008b05ad0022c13b4008b04ef0022c13f4008b05a50022c0fac008b04010022c1464008b04e90022c140c008b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x33b0022c010c008b06230022c08bc008b003b0022c0cdc008b03390022c09ec008b07f50022c1e4c008b027f0022c0c0c008b07770022c15c4008b07470022c13e4008b) (ReplayFast.packedGroup 0 0x22c1ad4008b))))))
def a12 : List (Nat × Nat) := [(9,0x8003c810a07f01f00c005a01d), (12,0x3c817809e042817809c02d010007402200f), (15,0x2c20fd07902f013c08503f818407c02c010007c03a011), (21,0x1a7028209004281840a0030016808003a019), (33,0x3f41e40a104f02140fe03e01800b003a011), (34,0x3f41e40a104f02140fe06001f00c005801d), (109,0x14108003c81a209104281fc0dc06102780f806001d), (111,0x34e83c810a04e), (113,0xd3808503f813806002d00f807402200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb827e8036e019200db81928036e03be06188032c1ad400cb03390032c0cec00cb027b0032c08ac00cb06230032c011400cb02290032c00ec00cb03370032c1fd400cb07930032c0c0c00cb06b30032c017400cb00db0032c045c00cb00ed0032c019401e704b30079c12ac01e700f30087c128c0e450065835a801960672006580748019601da0065801d801960f920065819b801960f2600658181801960ae2006583a38019609f20065830d801960b3a0065826980196099a00658262801960676006583598019609760065825f801960986006582638019609720065826580196099e00658268801960992006582cd801960e760065832580196098200658273801960ca6006583348019609da00658337801960b5a0065827a801960a320065827e801960a2200658281801960a0e00658289801960ec600658308801960b7e006581028019600ca07a68079c00ec01e706b50079c0ce401e7033b0079c09ec01e707f50079c1f2401e703370079c1e4c01e703030079c1ddc01e706b30079c15a401e705650079c195c01e700750079c12a401e7072d0079c1ae401e7024d0079c05fc01e701b50079c0cac01e701790079c189c01e7015b0079c0fb401e7069b020b4036e0d6a00db819d8036e045600db83118036e045200db819c8036e04f600db83fa8036e0ffe00db813f8036e0eee00db836d8036e0ad200db82b28036e0ac200db82ae8036e0ae200db804d8036e0fca00db81ac8036e0e4600db83128036e049a00db81578036e061200db81248036e0b1600db81868036e042200db82ee8036e04a200db83928036e047600db806580d7a013706b5004dc0ce40137033b004dc09fc0137061b004dc1674013704d3004dc1334013704c5004dc0344013700d5004dc036401370075004dc12cc013704bf004dc12e40137069b004dc1aa40fed0075835a801d606720075819d801d604fe0075813d801d60eee00758255801d610020075833081b8a00bb003b002ec188c00bb07c9002ec1ad400bb033b002ec0ce400bb06b3002ec15bc00bb0685002ec138400bb056b002ec15b400bb0119002ec062c00bb002d002ec16fc00bb07a7002ec05e400bb053b002ec004400bb015f002ec135400bb04d9002ec016c00bb0659002ec166c00bb04db002ec134400bb04df002ec132c00bb04e3002ec130c00bb0679002ec12ec00bb0157002ec12cc00bb0723002ec12ac09450045801d80116066e004583fa801160f26004583bb801160ae2004583a38011609f20045831c8011609ba0045832a801160d6a0045819d801160ad2004582b2801160ac2004582078011609e2004581e5801160f960045802e801160a3a0045827b80116049a00458157801160d92004582d68011609fa00458195801160b16004582fe801160a320045835f80116064a004582008011603be06188021c00ec008703370021c1ad4008703390021c0cec008700010021c09ec008700130021c1fd4008707930021c0c0c0087000b0021c1ddc008706b30021c15a4008705650021c0114008700490021c010c00eb0649003ac0e3c00eb04a3003ac1ae400eb024d003ac12ac00eb039d003ac0cac00eb04b3003ac068c00eb01b3003ac12ec00eb01c3003ac130c00eb05c7003ac132c00eb015f003ac134400eb005b02cd4010e0016004380008010e0026004380228010e0d6a0043819d8010e008600758311801d6045e0075819c801d604f6007583fa801d60ffe0075813f801d606060075830d801d60b3a00758269801d6099a00758262801d6097a0075825a801d60d660075817a801d60ac20075803a8026e05ee009b82f38026e0052009b80128026e0e3e009b823f8026e052a009b81458026e01b6009b804d803ce022e00f38074803ce019200f38268803ce0b3600f38325803ce0ede00f38328803ce093600f38241803ce090e00f38246803ce092a00f3824e803ce094600f38255803ce095e00f38259803ce096e00f38254803ce097600f38258803ce098600f382fe803ce099e04c88064c132c019306630064c130c019304c90064c12ec0f8d00c382b88030e0e8e00c3827c8030e0d6a00c3819d8030e067200c383598030e09ce00c382768030e09ea00c3827e8030e0a0600c382868030e0a3600c3835d8030e0cfe00c380d98030e0aa200c382ab81e3a01370777004dc186c0137059d004dc134c013704cd004dc1314013704bd004dc12d4013704ad004dc1294013706b5004dc0cec01370339004dc15840137009b0061c132c018704d10061c166c0187064b0061c1dbc018706510061c126c018704830061c127c018704970061c123c018704890061c1214018700d10061c0354018707f70061c1c9c0187069b0061c12fc097100758005801d600260075835a801d606720075819d801d600020075813d801d60fea00758022801d6009200758021801d60c4600758117801d60606007583bb801d60d66007582b4801d60aca00758064801d601d200758027801d606b2007581b0801d60d7200758312801d6049a00758090801d60bfa00758030801d606ca00758184801d6065606f48027c00ec009f03370027c1e4c009f06b50027c0cec009f03390027c1acc009f056f0027c1a14009f04e10027c15ac009f056d0027c1d6c009f00370027c171c009f01790027c058c009f015f0027c0564009f04d90027c19e4009f04d50027c138c009f06590027c137c09b50037801d800de066e003783c9800de0d6a0037819d800de067200378359800de030a00378102800de00e600378038800de0ec200378297800de00ae00378029800da009305710024c1d1c009304f90024c15bc009306850024c13840093056b0024c15b4009301470024c0514009301410024c1354009304d90024c19640093066b0024c136c009304d70024c137c0093059b0024c138c009304d10024c139c009304cb0024c13b4009304c30024c13d4009304bb0024c13f4009304b30024c140c009306570024c1434009304a90024c1ae40d75) (ReplayFast.packedGroup 4 0x5836d8001605ea000582b4800160ac2000582b8800160026000583ff800160fea000583c98001600860005811580016045200058311800160f92000580228001600ca0005817b800160bce0005835080016003a000583648001600460005800d8001608fe000582ee8001604a20005812980016060a0005806d8001601360005808b8001601da0005807480016019200058268800160b3600058325800160ede00058273800160ca200058329800160cd20005824d800160cde00058241800160b5a0005824f800160b720005824380016092e000582d380016091a000582478001601120005824a8001609120005804380016093a000582428001609460005839280016095e0005818380016000a009180488030e095200c380fd8030e037a00c3835c8030e03ea00c38061807ca013706b5004dc0ce40137033b004dc09fc0137027b004dc1ddc01370569004dc159401370561004dc15c40137009b0065c0d64019707230065c0934019702af0065c1c940197058b0065c032c01e7023b01af4036e007600db83fa8036e0f9200db819b8036e0f2600db819a8036e0ae200db83a38036e09f200db835a8036e067600db819c8036e0d6600db83268036e0ac200db80c58036e040600db83d38036e02f200db83b08036e03ea00db80f98036e064200db80af8036e0a3a00db81998036e0a8200db802d8036e0b5a00db816e8036e0c7600db82cd8036e0a3200db82c98036e09ea00db82688036e0b16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x581818001600160005819b800160076000583bb800160e8e0005830d800160b3a0005826980016099a0005826280016097a0005825a80016095a00058252800160d66) (ReplayFast.packedGroup 0 0x5835a8001606720005819d8001600020005813f8001604f6))))
def a13 : List (Nat × Nat) := [(2,0x4001e408503f80f806001d), (27,0xb083c813c08503f813c07c02000f807403200e), (34,0x1fa0f205e02140fe06001f00c0058011), (36,0x3f41e4085030814409e02c), (39,0xf204f02140fe061028013c07c02000f807403200e), (46,0x50413009004281840bc04f018008003a00e), (58,0xbf00f20508214058028), (100,0xc900bc04280e805c02c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b90008c09d40023024d0008c1424002303810008c0cac002301b30008c082c002307710008c07d4002306110008c0bdc002306150008c077c0023002f01bb400160fa2000580008001607060005828e800160b5a000582b8800160e8e0005827c800160cea00058251800160956000582598001609760005826180016099600058268800160b36000583258001609ce000582768001609ea0005827e800160a0600058286800160a360005828c800160a2600058288800160a0e000583378001600760005819b800160d96000583c9800160cd20005836c800160abe000581a380016090200058245800160c36000582ce8001609a60005826680016098a0005825e80016096a0005825680016094a000582b08001606e20005824d80016093e0005824b80016092200058243800160906000583338001608fe0005825b8001606fe0005835a8001606760005819c800160d660005817a80016000a001181818004604fe001180088006e0c46001b81158006e045e001b81b78006e06a2001b80128006e01e2001b80678006e022e001b80758006e01ce001b81bc8006e06fa001b839d8006e06f6001b801a8006e0c22001b80fc801c2002306cb0008c0bd4002306a1001c400160db200058365800160eee0005835a8001606760005819c800160c860005834c80016010600388000c1ad40003033b0000c0ce4000300010002c0c0c000b027b0002c0014002301030008c03ec002300ff0008c006c002307ff0008c1fd4002300790008c03240023022b0008c08a4002300410008c1344002306230008c01840023059b0008c001c002302f70008c1b240023002f0008c17f40023065702544001e0076000783258001e09ce000782768001e0ce2000782788001e0c46000783e48001e066e000783c98001e0d6a0007819d8001e0672000783598001e0ad6000782b68001e003a000780088001e09b2000783358001e09ae0007826a8001e000e002780ac8009e005a002780bf81d0a003706b5000dc0ce400370005000dc0414003700fb000dc040c0037033b000dc041c00370001000dc09ec00370303000dc002c00370335000dc00ec003707d1000dc1b6c003702f5000dc15bc0037056d000dc0c2c0037001b0013c0d04004f06af0013c0254004f00df0013c167c004f05ff0013c1bb4004f06e70013c0e64004f06fb0013c0f64004f03ff0013c0cf4004f06d10013c1364004f02a10013c08ac004f000d0013c0b44004f02470013c0b74004f06230013c09a4004f032b0013c1c1c004f02ff0013c1af40d6d001b835a8006e0672001b819d8006e0002001b813f8006e000a001b80848006e0896001b807f8006e01f6001b80818006e020e001b81818006e066e001b801d8006e0f26001b80098006e0456001b81148006e0c46001b80078006e00360027800e8009e05ee002783648009e005e002782558009e09460027801381c8a005f07770017c186c005f059d0017c134c005f04cd0017c1314005f04bd0017c1b6c005f05610017c15c4005f04b30017c12dc005f04bb0017c130c005f04c70017c132c005f04cf0017c1304005f04d10017c1324005f059b0017c1b64005f05dd0017c1764005f02530017c08ec005f024702c54009e05ea002783118009e0d420027823f8009e0ac2002782518009e0cc200278013800be09a2002f82cd800be0c96002f83b7800be0ca2002f824d800be0906002f824e800be090e002f824a81232004f06230013c1b24004f02f70013c1594004f000f0013c1094004f04270013c10a4004f003b0013c1f24004f07330013c11ac004f06b50013c0ce4004f033b0013c09ec004f04510013c1ddc004f04450013c1acc004f047d0013c16ac004f047b0013c11e4004f04770013c1b6c004f056b0013c159c004f05610013c15b4004f05710013c132c004f06630013c130c004f065f0013c1324004f065b0013c1304004f073b0013c12e4004f00310013c10ac004f042f0013c10cc004f04370013c10ec004f043f0013c1104004f04430013c111c004f04490013c113c004f04550013c1164004f045d0013c009c005f06370017c1bb4005f02990017c162c005f04d90017c17a4005f02470017c058c005f06e90017c1744005f008502504009e0bce0027809b8009e026a002782f08009e0bb6045e800ec00ec003b0623000ec1f24003b0337000ec1e4c003b06b5000ec0ce4003b00ff000ec040c003b0777000ec0cec003b06b3000ec1b6c003b0561000ec15c4003b002f000ec1c34003b017f000ec0cf4003b07a7000ec167c003b015f000ec0d0c003b005b000ec166c003b04d1000ec132c003b0663000ec130c003b065f000ec12ec003b04c1000ec12cc003b065d000ec12ac003b04b1000ec128c003b05dd000ec0844003b07ef000ec1764003b023b02c54006e0076001b835a8006e0676001b80098006e0456001b83118006e0f92001b80078006e0452001b819c8006e01fe001b807d8006e0206001b80838006e0606001b83e88006e0eee001b836d8006e05ea001b82b08006e0ae2001b82078006e09e2001b81b18006e07b6001b82008006e07ea001b83388006e0e76001b82768006e07d6001b82738006e0062001b83258006e0b36001b82688006e0996001b83318006e0986001b825d8006e0966001b832e8006e0956001b82518006e0eea001b823f8006e0d3e001b80368006e0d02001b80358006e0a92001b83228006e0bba001b81088006e0fde001b82ec8006e0476058a8009c00ec002703370009c1e4c002706b50009c0ce4002701050009c040c002707770009c15c4002707470009c13e4002705610009c0e44002706490009c0e7c0027039b0009c128c0027051d0009c12ac002705ad0009c12cc002705190009c12ec002705110009c130c002704cb0009c13440027059b0009c192c002706d90009c139c002705dd0009c13b4002707110009c13d4002702f70009c083c002704fd0009c188c002705030009c141c002700270009c144c0be9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c30002c132c000b04d10002c166c000b06cb0002c0e0c000b051d0002c16b4000b05190002c15c4000b07470002c13e4000b064b0002c139c000b04ed0002c13d4000b04fd0002c140c000b05130002c1444000b05070002c17d4000b066f0002c00ec000b03370002c1e4c000b06690002c157c000b03470002c1204000b048b0002c186c000b059d0002c134c000b04cd0002c1314000b04bd0002c12d4000b04ad0002c1294000b05610002c0dc4000b049b0002c127c000b04970002c1244000b04870002c120c000b047f0002c12bc000b037f0002c002c000b07770002c1ad4000b033b0002c0ce4000b06b30002c0bd4000b05690002c1594000b00050008c0dd4002300490008c18040023) (ReplayFast.packedGroup 2 0x183e8800060d6a0001819c8000600020005833a800160946000582558001609660005825d800160986000582658001609a2000582cd800160db2000580028002e0206000b807d8002e01fe000b80828002e06ee000b81b78002e0422002e8002c1f44000b00010002c19d4000b04a30002c12ac000b04b30002c12ec000b))))
def a14 : List (Nat × Nat) := [(0,0x10007902140fe030), (3,0x673079027c12008503f813c07e030010007403200e), (9,0xf204f02140fe04f01f80c005a01d), (14,0xf204f824010a07f030813c07e030010007401c00c), (23,0x2fc83c815e08e04280e806c02e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27800a8009e0076002783e48009e066e002780088009e005a002780278009e01560027805a8009e01720027817c8009e004e0035801a800de006e004382598010e0976004382618010e013e004380218012604f200498132801260bfa03b08021c1ddc008706b50021c0cec008706db0021c159c008705630021c0a14008707bb0021c08840087026d0021c15ec008707a301d8400de0d6a0037819d800de0ace003782b1800de09560037832b800de0cc200378254800de094200378316800de048600378132800de0f1a0220801ac0be4006b003b001ac0cdc006b0793001ac1ddc006b061b001ac1674006b04d3001ac1334006b04c5001ac12f4006b04b5001ac12b4006b06b5001ac0cec006b0359001ac1c8c006b0365001ac0d5c006b062d001ac129c006b0725001ac1ae4006b0241001ac1ab4006b0263001ac0dac006b0361001ac0da4006b07a101ae400b60076002d83e4800b60d6a002d819c800b60172002d83c9800b60676002d8085800b6022a002d8359800b6073a002d8389800b6071e002d835c800b6040a002d838180e8a004f003b0013c1f24004f06b50013c0ce4004f00ab0013c02d4004f00b90013c0054004f033b0013c042c004f01150013c159c004f05630013c0e44004f03b30013c013c004f035b0013c0994004f02210013c087c004f057b03d14005600220015801d800560ae2001583a38005609f20015831c8005609ba0015832a800560d6a0015819c8005605ea001582078005609e2001581e5800560a3a001583388005609ee001582d68005609da0015827e800560a3200158273800560a0600158288800560a2600158325800560a0e001582cd8005609a2001582658005609860015825d80056096600158255800560946001583ba8005608fe0015800d8005605f20015805c80056016a001580558005600ea001581ed800560c5a00158121800560f1a00158350800560e920014800dc00ec003704f1000dc19c4003704ed000dc139c0037064b000dc166c003704d1000dc132c003704c3000dc12ec003704b3000dc1ad400370339000dc002c00370075000dc02dc003700a90002400560076001581cd8005609e2001583388005609da00158273800560c96001582cd8005609a20015833180056066e001583c9800560d6a0015819c8005606760015808580056022a0015817c800560156001583e4800560e3a001581ed8005603f200158316800560eb20015812081322002306b50008c0ce40023033b0008c042c002301150008c00ec002307770008c15a4002305630008c02c4002300b30008c02bc002300a70008c188c0023000b0008c09ec0023027f0008c08ac0023022f0008c0044002b0341000ac1b2c002b06af000ac167c002b059b000ac0cf4002b06c5000ac1b44002b04d1000ac0ca4002b04cb000ac130c002b065f000ac12ec002b065b000ac12cc002b065d000ac12ac002b04b1000ac128c002b0661000ac1924002b0723000ac1284002b0171000ac08fc002b0305000ac08dc002b04c1000ac00d4002b0015000dc01c40037073d000dc0bdc00370057000dc014c0037071f000dc1d9c003706fb000dc143400370295035d40056006a0015835a8005606760015819c800560226001580888005602160015808a800560fa2001583a3800560d0a0015803e80056018e00158060800560c1600158062800560a86001582a9800560a6a0015829880056061e001582a7800560d12001580c88005609720015829f800560062001580af8005600ae00688008c1ad4002303390008c02c4002306230008c0cec0023000b0008c08ac0023027f0008c029c002300af0008c02cc002301110008c042c002301150008c0cdc0023003b0008c1f44002306b30008c15b4002307930008c001400230011000ac0bdc002b05e7000ac1c7c002b0319000ac006c002b06ed000ac1364002b00150013c058c004f017b0013c0814004f01830013c1d84004f01f50013c019c004f054b03224006e0bce001b817b8006e0076001b819b8006e0f26001b83bb8006e0c72001b826e8006e0caa001b82798006e0ae2001b83a38006e09f2001b827d8006e0d6a001b819d8006e0672001b836d8006e0ad2001b82b18006e026e001b814a8006e0516001b81ce8006e0d76001b81de8006e07ba001b81288006e0a1a001b811e8006e0b96001b81828006e046e001b82828006e064e001b81fb8006e09fe001b80e78006e0bde001b81038064a002306b50008c0ce4002300b10008c02cc002300a70008c00140023003b0008c0cdc002307930008c0cec002306230008c002c0023022f0008c08ac0023027f0008c042c002301150008c1f44002306b30008c15b400230011000dc0d0c00370695000dc1bb40037059f000dc0c6c003704d9000dc0cfc0037033d000dc050400370163000dc15fc00370579000dc049c0037017b000dc1ca400370185000dc00dc00370073000dc014c0e410011835a800460672001180588004601660011805380046000a0011819d800460c460011800580046045e001181158004602160011808a800460ae2001183a38004609f2001182b5800460ada001180088006e0976001b82618006e0996001b82688006e0b36001b83258006e09ce001b82768006e09ea001b827e8006e0a06001b82868006e0d76001b83a08006e0722001b81ad8006e009e001b80a28006e0282001b826a8006e09b2001b83358135a002306b50008c0ce4002300b10008c02cc002300a70008c00140023033b0008c188c0023000b0008c08bc0023022b0008c042c002301150008c12cc0023065d0008c12ac002304b10008c128c0023020f0008c1924002307230008c1c7c0023031900274002e0eee000b832181bf2000b003b0002c15c4000b07470002c13e4000b06390002c1374000b06550002c103c000b04f10002c0f6c000b040d0002c1474000b04f70002c1d04000b05ad0002c13f4000b03430002c1a54000b05190002c167c000b05110002c141c0b9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2950016c194c005b05ad0016c146c005b022f0016c1ddc005b05610016c0d64005b060d01ab4009e0ad6002782b68009e028a002780a08009e09aa0027826c8009e0cd604d6800fc0004003f0015000fc00ec003f0337000fc1e4c003f0011000fc1ad4003f0339000fc0cec003f010b000fc0454003f061b000fc1674003f04d3000fc1334003f04c5000fc12f4003f06b3000fc02d4003f00ab000fc1f24003f002d000fc009c003f027b000fc01d4003f04b3000fc12dc003f04bb000fc12c4003f04c3000fc132c003f009f000fc1344003f05fd000fc0484003f059b000fc0494003f03d3000fc007c006b05c7001ac057c00b50027835a8009e06760027819c8009e00020027808a8009e0216) (ReplayFast.packedGroup 2 0x16c1ad4005b03390016c0cec005b000b0016c09ec005b07ff0016c188c005b05710016c1d1c005b04f90016c01d4005b04b30016c12ec005b04c30016c132c005b04d10016c166c005b064b0016c139c005b04ed0016c13d4005b04fd0016c140c005b050d0016c1aec005b))))
def a15 : List (Nat × Nat) := [(2,0x3c810a070030013c05c010), (5,0x28010a010), (8,0x1e408503f80c405a01d), (10,0x3c810a07f030013c06201d), (13,0x3c810a06002780c4058010), (15,0x100079027810a07f027807402200e), (19,0x67304281840a204f), (22,0x8003c810a07001600a0030010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x383000fc1474003f05ad000fc15c4003f0747000fc13e4003f0675000fc128c003f04ab000fc12cc003f04bb000fc130c003f04cb000fc1344003f059b000fc192c003f04e7000fc13b4003f04f5000fc13f4003f0503000fc1434003f051b000fc1b64003f0777000fc1ad4003f033b000fc0ce4003f0561000fc0be4003f00b9000fc02d4003f00ab000fc02c4003f0381000fc0dcc003f0725000fc0ddc003f0375000fc183c003f060d000fc09e4003f074500294004600020011835a8004606760011819c800460ac2001182b8800460022001f800f8010e0682004383658010e0fea004382cf8010e0b360043813d8010e0da2004382688010e0dfa004380058010e0996004380558010e09860043825d8010e09660043832e8010e0cae004382588010e0952004382ee8010e04860738800fc0004003f0011000fc1ad4003f0339000fc0cec003f010b000fc0cdc003f003b000fc1ddc003f06db000fc0bd4003f0561000fc1e4c003f0037000fc007c008702f70021c179c0087070f0021c1c7c008706230021c002c0087027b0021c09fc008707ff0021c04d4008702950021c0a2c008700430024c0124009f05f10027c013c00bf00b7002fc1c9c00bf04bb002fc130c00bf04cb002fc134400bf059b002fc192c00bf076f002fc194400bf049b002fc014c00bf0649002fc127400bf0025002fc125400bf047f002fc123400bf048702414014e0eee0053830d8014e0b3a005382698014e099a005382628014e097a0053825a8014e095a0053835a8014e06760053836d8014e0ad2005382b28014e0ac2005382b88014e0946005382538014e095e005382508014e0b86005382e58162a009f03090027c0cdc009f07770027c18e4009f04dd0027c1954009f04f30027c15c4009f07470027c13e4009f04fb0027c1404009f06b50027c0cec009f03390027c1acc009f05690027c1594009f06bb0027c0f34009f050f0027c17f4009f024d0027c090c009f04030027c0cac009f05090027c077c009f01f50027c0824032d0049830d801260b3a0049826980126099a0049826280126097a0049835a801260672004982588012607ba0049825b80126016e00748021c1ad4008703390021c02b40087002901ce400de0d6a0037819d800de006e004383118010e0456000a801bc0054006f003b001bc0cdc006f0793001bc0044006f06b5001bc0cec006f0339001bc0444006f0115001bc1ddc006f0571001bc1d1c006f04f9001bc186c006f059d001bc134c006f04cd001bc1314006f04bd001bc1acc006f06db001bc15a4006f0565001bc1584006f02f9001bc02e4006f00b5001bc02ac006f002d001bc09ec006f027f001bc08a4006f0075001bc1ffc006f0725001bc12cc006f04b7001bc1c8c006f04bb001bc12c4006f04c3001bc131c006f0211001bc1774006f04cb001bc133c006f0251001bc1344006f059b001bc192c006f04e7001bc194c006f0669001bc13b4006f066f001bc16b4006f04f5001bc19c4006f0519001bc13f4006f0511001bc140c006f0507001bc1434006f0513001bc1454006f06bb001bc147c006f0521001bc16bc006f00370021c17f40087024d0021c1ae4008704c90021c0cac008705230021c076c008701650021c1c0c008701f100f2400de0d6a0037819c800de016a0037801d800de066e003783c9800de067600378085800de022a003783bb800de0d66003782b4800de0ac6003781d8800de047a0037811b800de055200378260800de07a200378308800de02b60037810281d0a005b06b50016c0ce4005b00ab0016c02d4005b00b90016c00ec005b061b0016c1674005b04d30016c1334005b04c50016c12f4005b033b0016c159c005b05630016c00dc005b04b10016c0f74005b03b30016c00b4008704b70021c0d6c008704ab0021c0994008706610021c1eec008702210021c1ab40087057b03ca400de0dfa00378180800de0eee00378399800de0db6003782b0800de0ae200378108800de0bba003783a4800de044e00378129800de0f1a00378121800de048e003781d8800de0fb2003782ba81e8a005b02fd0016c1ad4005b03390016c02ac005b00b50016c02e4005b033b0016c044c005b01110016c0454005b061b0016c1674005b04d30016c1334005b04c50016c12f4005b06b30016c15bc005b05710016c12c4005b03dd0016c0f0c005b03b30016c1974005b04b70016c1ae4005b04bb0016c12fc005b04ab0016c0f84005b04c30016c1984005b01650016c1c0c005b04cb0016c1ab4005b01810016c060c005b04d10016c168c005b059b0016c017c005b04b90016c09c4005b026303234007e0002001f800a8007e0022001f83bb8007e0c36001f82ce8007e09a6001f82668007e098a001f825e8007e096a001f82568007e0d6a001f819d8007e0672001f836d8007e0ad2001f82b28007e0ac2001f82b88007e003e002d8311800b60016002d813d800b6045e002d83ff800b6005a0037801a800de006e004383248010e0722004381c78010e094e004382ee8010e0e82004381078010e049a004381278010e073a004382c98010e016e004382c58010e0b9604a0801bc0054006f0011001bc1ad4006f0339001bc0cec006f010b001bc0454006f004f001bc1c8c006f0061001bc128c006f009f001bc12ac006f04c3001bc12ec096500358311800d6063200358013800d60e3e003582cd800d6041e00358268800d6096200358265800d60cba00358261812ea005b00010016c0044005b06b50016c0ce4005b033b0016c007c005b000b0016c09ec005b07ff0016c188c005b00150016c042c005b01150016c1ddc005b05710016c1d1c005b04f90016c1584005b00ad0016c02a4005b00750016c12cc005b04bb0016c130c005b04cb0016c1344005b059b0016c192c005b04e70016c194c005b04ed0016c16b4005b04f50016c13f4005b05030016c1434005b051b0016c1aec005b02950016c009c005b002d001ac013c006b038d001ac1834071d) (ReplayFast.packedGroup 3 0x5110024c12ec009304910024c130c009304870024c132c009304830024c13440093047f0024c166c0093064b0024c1b2c009300270024c139c009307930024c13b4009304f50024c13f4009305030024c141c009305130024c17d40093001f0024c188c0093000b0024c09ec0093022b0024c08bc0093036f0024c0d44009300250024c1d6c009306790024c010c009303750024c170c0093024d0024c093c009305090024c0cac009303090024c04a4009301dd0024c07d40093020900cb4010e0fa20043833a8010e0946004382558010e09660043825d8010e0986004382658010e09a2004382cd8010e0db20043835a8010e0672004380598010e014e004381c08010e0e820376800fc1f44003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ad0000c1294000306b50000c0cec000303390000c1acc000302f50000c15a4000305650000c15840003055f0000c0004002301150008c042c002300110024c0dfc009303830024c19d40093048b0024c0d1c009303710024c1474009304a30024c12040093049b0024c16b4009304ab0024c12bc0093049f0024c1464009304b30024c125c0093) (ReplayFast.packedGroup 1 0x303370000c00ec000307d10000c1ddc000305710000c1d1c000304f90000c186c0003059d0000c134c000304cd0000c1314000304bd0000c12d40003))))
def a16 : List (Nat × Nat) := [(0,0x8003c810a07f), (15,0x2000f204280c4038011), (22,0x3c814009f04281840bc04f01880b003a011), (26,0x33c10a061028813c05c010), (27,0x3c813e08503f813c06201d), (33,0x8501880b4038010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b0015c0ce4005700010015c09f4005702810015c0064005706470015c0bc4005702ed0015c0044005702830015c002c0057007f0015c00ec0057003f0015c1044005700d301f54004e00760013819b8004e0d6a0013819d8004e0672001380008004e04fa001380088004e0fea001383c98004e0506001380058004e00fe001381408004e0eee001382b48004e0ace001382b28004e0ac60013803c8004e0f7a001380228004e07960013801e8004e049a0013817e8004e0f76001383be8004e0442001382bd8004e05e207948008c1ad4002303390008c0cec002300010008c0a0c0023000b0008c01fc002306fd0008c0a040023027d0008c1ddc002307330008c1b6c002305610008c157c0023056f0008c15c40023030b0008c0044002703410009c1b2c002700950009c167c0027059b0009c0cf4002706c50009c1b44002705f30009c1344002705770009c132c0027031f0009c0a1c002704c30009c1d9c002704bb0009c196c0027050d0009c12cc002705150009c12ac002706610009c004c005703010015c0124005702f70015c1bc4005702270015c161c0057002b0027c183c009f02f10027c0064009f004f0028c0a3c00a307910028c191c00a303090028c0aec00a304b90028c1b8c00a300d30363400ae0d96002b82cd800ae09a2002b8265800ae0986002b825d800ae0966002b8255800ae0946002b81a0800ae0b3e002b8368800ae0d6a002b819c800ae0676002b8141800ae0dfa002b82b7800ae0abe002b82f9800ae0aee002b8143800ae0016002b806f800ae0076002b8357800ae067a002b8383800ae01de002b803f800ae05f2002b8140800ae0e66002b8359800ae0ad6002b82b6800ae052e002b8147800ae011e002b8175800ae003a002b83dd800ae0e46002b83fb800ae005601168027c0d04009f059f0027c1b44009f06b50027c0ce4009f033b0027c0a0c009f06fd0027c15bc009f055f0027c17cc009f05770027c0a1c009f03290027c1ccc009f05610027c15c4009f060f0027c0a3c009f02b9015540126002600498008801260d96004982cd8012609a2004982658012609860049825d80126096600498255801260cc200498251801260cba004981a0801260b3e0049819e801260d8a004982b7801260abe0049835a8012606720049819d80126000200498141801260dfa004982f9801260aee0049818f801260ece00498286801260cb60049832f801260da2004981438012600160049806f80126007600498357801260e0e0049804a8012605f2004981408012604fa00498399801260ad6004982b0801260ada004982b8801260c8200498410801260146004980da8012601760049825c801260c8e0049800c80126052e0049835d801260092004f82588013e0bba004f810880a3a009307770024c1ad40093033b0024c0ce4009306b30024c0c34009301a50024c1d34009301b10024c0c9c0dc50019835a800660676001982b7800660ae2001981768006605e205a28009c0044002706cb0009c166c002704d10009c132c002704c30009c12ec002704b30009c12ac002704a30009c037c0027003b0009c1abc002706b50009c0ce40027033b0009c0004002702830009c002c0027007f0009c09f4002706490009c05c4002700190071400460eee00118222800460d6a0011819c80046067600118000800460506001180058004600fe0011821c800460aca0011800780046084a00118213800460852001182168004608620011821a80046087a0011821f8004608820011822180046088e001182248004604fa001180778004608a20011817c800460dfa0011814080046066e0011801d800460e660011836d800460ad6001182b0800460abe001182b7800460ada001182b8800460f26001183e48004608d6001180088004e00260049817b801260bce0049838780126026e0049809a80126004200498364801260de200498113801260092004f82ee8013e0292004f823a8013e0b52004f82398013e08e2004f82378013e08da004f82348013e009e005180848014601f60051807f8014608960051801780146089e005182558014608aa005182518014608b20051822e801460bbe005180288014e05da005381758014e052e0053800e8014e08be005383dd8014e08c2005383918014e08c6005382338014e08ca005380ad8014e07f2005382028014e043600538111815da00a3055f0028c15bc00a303fb0028c101c00a3021b0028c088c0aed004f835a8013e0672004f819d8013e0002004f81418013e0016004f80098013e0d92004f836d8013e0022004f817b8013e0eee004f837e8013e0ac2004f82b88013e0bba004f81298013e0612004f817a8013e0d42004f823f8013e0042004f83878013e0e66004f81138013e0de2004f801d8013e0f92004f80078013e01de004f81858013e00fe004f817c8013e0502004f82b58013e0ada004f82ae8013e031e004f81768013e05d6004f814b8013e003a004f83dd8013e00a2004f81258013e0fb2004f82c48013e0b32004f82ba8013e0f360290800ec00ec003b057b03ca4004e00760013835a8004e06720013819d8004e0002001381418004e0016001383e48004e066e001383c98004e001e0013803f8004e05f2001383208004e00f6001380bf8004e03ee00138009800760092001d800e81c52009303010024c0044009306b50024c0ce40093033b0024c0004009302830024c002c009306fd0024c00ec009307330024c1b6c0093055f0024c15bc009301670024c0f6c009300fb0024c03fc009302110024c1d24009304010024c0fd4009302270024c086c0093022302bb4004e00760013819b8004e0f260013835a8004e06720013819d8004e0002001381418004e0016001381408004e04fa00138009801260f7a07048008c00ec002306b50008c0ce40023033b0008c0004002302830008c002c002307c90008c0cdc002307930008c01fc002301030008c008c002301670008c19040023017f0008c07dc0e29) (ReplayFast.packedGroup 4 0x7b0019001ec00ec007b06b5001ec0ce4007b033b001ec0004007b0283001ec002c007b027d001ec0044007b07f5001ec1f24007b007f001ec0a04007b0571001ec1d1c007b04f9001ec186c007b059d001ec134c007b04cd001ec1314007b04bd001ec12d4007b06b3001ec0bd4007b0561001ec157c007b04a9001ec0e9c007b034b001ec0f3c007b03cd001ec195c007b04af001ec126c007b0481001ec1474007b04b3001ec128c007b05ad001ec12ec007b049d001ec1464007b04c3001ec1254007b0511001ec132c007b048d001ec1344007b0487001ec166c007b0483001ec192c007b047f001ec139c007b0669001ec13b4007b066f001ec13d4007b04fd001ec140c007b0507001ec144c007b0771001ec1d8c007b077303bd400ae0d6a002b819c800ae0676002b8000800ae0506002b8005800ae04fa002b801d800ae0eee002b82b4800ae0aca002b81e5800ae008a002b83be809320033003b000cc0cdc003306b5000cc0cec00330339000cc00040033027d000cc0044003307f5000cc1e4c00330283000cc0a0400330567000cc158c003302f1000cc0064005706470015c00ac007b003d001fc0bf4007f07bb001fc0884007f057b03ca400f60d6a003d819d800f605da003d83ef800f605e2003d8197800f60672003d8141800f60016003d803f800f605f2003d8140800f60d66003d802e800f6022e003d83db800f6017e08028015c1ad40057))
def a17 : List (Nat × Nat) := [(8,0x1e408503f80c005a01d), (9,0x1e409e04281fc06001d), (12,0x7903c410a07f01f00c003a00e), (14,0x7c036412e085), (21,0x7903c010a07f03000f806002c), (30,0x7902b010a07f01f00c003a00e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6710008c18fc002300970008c13b4002308190008c1004002304e70008c192c0023059b0008c1344002304cb0008c130c002304bb0008c12cc002304ab0008c128c0023049d0008c1994002300070008c00440de50009801d800260f92000984108002606260009835a8002606720009832080026036a000980bf800260002000983bb800260ae2000983a38002609f20009819d800260d660009836d800260c9a0009814280026002600098004800be0452002f800b800be104e002f8015800be0c66002f80b4800be02da002f833d800be0c76002f8325800be09ea002f82cd800be09fa002f8268800be0a06002f8265800be0a1a002f8261800be0a2a002f825d800be0966002f8255800be0946002f8330800be0e46002f806c800be01aa002f83c8800be0dc6002f8356800be064e002f80d881aea0057003b0015c1f24005706b50015c0ce40057007f0015c1d1c0057033b0015c1acc005706850015c0bd4005707030015c171c005701790015c106c0057034d0015c0dac005701630015c057c005701590015c055c005705370015c054c0a7d001781898005e0d6a0017819c8005e00fe0017801d8005e0676001783598005e0f26001780258005e06da001783818005e07e60017806c8005e08460017834d810820013003b0004c1f24001308210004c0c4c001306db0004c1ddc001306b50004c0cec001302850004c004c001303390004c1904001301e90004c05fc0013006d0004c01ec001300ef0004c0004001307330004c1acc00130009000bc18fc002f0827000bc025c002f0333000bc0054002f03a3000bc0594002f0681000bc079c002f0331000bc02f4002f064701c9400560d6a0015819c8005600fe001580b7800560eb200e08009c1ad4002703390009c00ec002707c90009c19040027007b0009c20840027007f0009c0be4002700ef0009c0004002707330009c0cec002706b30009c1b6c0027064d0009c15840027056d0009c15c4002703ab0009c13c4002704150009c126c002706710009c18fc002708270009c025c002704ed0009c0ccc002704130009c1004002704e70009c181c0027064b0009c13640027059b0009c1bb4002704d10009c17e4002704cb0009c0b84002704c30009c12ec002704b30009c12ac002704a30009c1274002706650009c001c002702290009c0d8c002700d90009c0334002704110009c0b1407e90011801d8004609e2001183388004609da00118273800460c96001182cd8004609a200118265800460626001183b4800460f1203ba8003c124c000f07590003c05cc000f0175031d400060076000183e8800060eee0001835a8000606760001819c80006066e000180008001e04fa000781408001e0506000780058001e05f2000780038004602160011805a80046015600118058800460e4a001183fa800460cea001183c980046002a0011801b81ef2000f06b50003c0ce4000f033b0003c0004000f02830003c002c000f027d0003c00ec000f07d10003c1ddc000f05710003c1d1c000f04f90003c186c000f059d0003c134c000f04cd0003c1314000f04bd0003c12d4000f04ad0003c1294000f06b30003c0bd4000f05690003c1594000f05610003c157c000f00070008c0dfc002303830008c19d40023048b0008c0d1c002303710008c020c0023051d0008c128c002304810008c126c002305ad0008c12ac0023049f0008c1464002304b30008c125c002305110008c12ec002304910008c130c002304870008c132c002304830008c13440023047f0008c166c0023064b0008c1b2c002300270008c139c002306690008c1a84002304ed0008c19bc002304f50008c13f4002305030008c141c002305130008c0044002700390009c1dc4002703750009c005c0027024d0009c0e1c0027032b0009c0bb40027062701c0400460fa20011833a80046094600118255800460d6a0011819c800460676001180008004605060011837e8004602060011807d8004601fe001180828004606ee00118017800460422036e8003c1ad4000f03390003c0cec000f00010003c0a0c000f000b0003c0be4000f06fd0003c09f4000f003b0003c1ddc000f07330003c1b6c000f02f50003c15ac000f05690003c1594000f05610003c15b4000f05710003c0044000f07f50003c1f24000f00130003c0c04000f00070015c0bdc005706a10015c1b24005700230015c089c0057047f0015c1774005702530015c00640057024d0015c090c0057058b0015c1e2c005705c90015c0a44005702b9014b400660c36001982ce8006609a60019826680066098a0019825e80066096a001982b0800660abe0019825480066074e001981a580066095e0019824d800660902001982518006609060019824e80066090e0019824a81232000f00130003c1ad4000f033b0003c0ce4000f00010003c09f4000f00110003c1fd4000f02830003c002c000f007f0003c0be4000f06fd0003c0a04000f061b0003c1674000f04d30003c1334000f05670003c158c000f00190003c040c000f00fb0003c03fc000f00410003c0324000f07c70003c1344000f04bb0003c166c000f04c70003c001c005704c10015c0184005702190110400660026001981808006600760019835a8006606720019819d800660002001981418006600160019813e800660022001983fa800660f920019803f8006605f20019837e800660502001983bb800660e660019836d800660ad6001982b4800660aca001982b0800660ada001982b8800660032002b814b800ae0056003d801e800fe049a003f8127800fe0656003f83be800fe0612003f82c9800fe05d6003f816d800fe0b16003f8323800fe007e00498022801260092004f82ee8013e0422004f81138013e0b92004f83c580a42009306b50024c0ce40093007f0024c0cec009306b30024c0f74009303d70024c0f7c009306270024c03b4009300d30024c0704022d0045818680116035a00a0801fc00ec007f0337001fc1e4c007f0189001fc07f40e29) (ReplayFast.packedGroup 3 0x2c3001bc1a1c006f05a3012c400be0076002f83e4800be0d6a002f819c800be00fe002f819d800be0d66002f83c9800be002e002f80bc800be063a07968009c1ad4002703390009c01fc0027033b0009c09ec002700110009c00ec002707c90009c0004002706b30009c004c005f08270017c025c005f00150017c0e8c005f01650017c05dc005f06810017c0c74005f00470017c1e5c06a5001381898004e0d6a0013819c8004e00fe0013801d8004e0ace001382b18004e083a0013831e8004e0f26001381d28004e002e0013827a8004e011a001380388004e05f602208008c1bf4002300010008c00ec002307330008c1b6c0023064d0008c1584002303ab0008c13c4002304150008c126c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b0004c01fc001300ef0004c0c2c001300010004c1f44001307330004c0cec001306db0004c15a4001305670004c15840013056f0004c15c4001300090009c09ec002706fd0009c0044002700130017c00bc006f063f001bc209c006f0097001bc17e4006f0277001bc2064006f02e1001bc0c44006f06f3001bc1e14006f058b001bc0b1c006f) (ReplayFast.packedGroup 1 0x13003b0004c1f24001308210004c0c4c001306b50004c0ce4001306410004c06d40013017f0004c01b40013))))
def a18 : List (Nat × Nat) := [(0,0x3c810a07f), (3,0x1bb8d8a21e08f027809e03e01d808003a00e), (4,0x2000f2042813c07c030016807402200e), (8,0x8f04001e40a0042818009e03e01c808003a00e), (10,0x16008f03f017409e042818409e03e00f807402200e), (11,0xb805801fc09804281f80c204f01c80b403a011), (12,0x2b482b010a02c), (21,0x16007e026010a06102f013c03a011), (34,0x9701fc09e03e01800bc05400e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8286800360a1e000d828280036001e000d8084800360ed6000d80808003601fa000d81fe800360e76000d81f9800360062000d800e800360042000d80c2800360302000d80c1800360046000d803b8003600d6000d801980036001a05c48011c01bc004700570011c013400470157031d4008600760021835a8008606760021819c800860d6600218326800860b8e002180bc8008602be002180ab818ea003b056d000ec0504003b0035000ec1bb409b1000f820e8003e0c7a000f827a8003e09da000f82738003e0c96000f82cd8003e09a2000f82658003e0986000f825d8003e0966000f82558003e0cc2000f817a8003e002e000f823f8003e074a000f80128003e0076000f83c98003e082a000f83bb8003e0d6a000f819d8003e0672000f83598003e011a000f808e8003e0376000f808b8003e01b2000f806a8003e0842000f83568003e0dc6000f820c8003e064e000f80a38003e0c0601b08004c1ad4001303390004c03bc0013030b0004c0004001307d10004c1ddc001307330004c0cec001306db0004c0bd40013056f0004c15c40013007f0004c003c00130009000ec0bdc003b05d5000ec1c3c003b06a1000ec0084003b06c9000ec008c003b047f000ec004c003b0017000ec00e4003b0253000ec00dc003b027d000ec0a04003b0283000ec0b8c003b02e5000ec089c003b06f1000ec0104003b05a3000ec0bfc003b001d001ec060c007b0647001ec1fa4007b006b001ec1eec007b0165001ec0dac007b003101f8400260076000983e480026001e0009835a80026067200098077800260002000982b8800260e8e0009827c80026067600098359800260c9a000982b7800260c820009804e8002602fe000980da80026005e00098004800f604fa003d8140800f60506003d8171800f605ce003d8172800f60b46003d8323800f6007a004780208011e0c66004780b48011e02da0047831d8011e09ea0047827e8011e0a06004782868011e0a2a0047835d8011e0f22004783c08011e032a01b08020c00ec008307c90020c1ad4008303390020c01fc0083033b0020c1acc0083002b0020c05e40083031d03dd400f60616003d801d800f60826003d8206800f607d6003d83c0800f60332003d804280262001300010004c1ad4001303390004c00ec001307c90004c19040013017f0004c00bc00130009001ec01fc007b02f9001ec0c2c007b0777001ec1ccc007b033b001ec1b6c007b0827001ec025c007b0037001ec00f4008300410023c011c009302290024c00ac009301690024c19ec0093064b0024c166c009304d10024c132c009306630024c1f3c009304c30024c1324009304bb0024c03dc0093065d0024c12c4009300390024c0b84009302530024c0b2400930211034a4011e00020047804b8011e0eee0047836d8011e0aba004782ad8011e0eae004783aa8011e007e0047801c8011e042a02528020c0004008307330020c1b6c0083063f0020c025c008308190020c0ccc008308270020c00ec008306b50020c0ce4008305610020c15c4008306fd0020c17e4008302e10020c00fc008306f30020c1e140083058b0020c0b64008302c70020c0c7c008307cf0020c13440083059b0020c192c0083067b002d400fe0db6003f8000800fe0e66003f82b0800fe0ae2003f82fc800fe05c2003f804b800fe0eee003f835a800fe0672003f82af800fe0ade003f83ab800fe0eaa003f812a800fe0b1e003f82c5800fe0bd6003f82bb800fe0592003f8317800fe072e003f807a80e52007b0001001ec1ccc007b06db001ec1ad4007b0339001ec00ec007b07c9001ec1904007b017f001ec00bc007b063f001ec0ccc007b030b001ec00dc007b0097001ec209c007b0009001ec01fc007b02f9001ec03bc007b0777001ec0cec007b06b3001ec1584007b056d001ec15c4007b0413001ec1004007b0607001ec03e4007b00f7001ec1364007b039b001ec0f6c007b06ed001ec0844007b05dd0129400be0076002f83e4800be0d6a002f819c800be00fe002f819d800be0d66002f82b7800be0d0a002f8270800be0c9a002f82b5800be0ada002f820a800be083a002f831e800be0f26002f82e3800be02f2002f827a800be02c6002f80af800be09da002f826c800be0c76002f8273800be02aa002f8271800be09aa002f826f800be09b606588004c1ad4001303390004c01fc001300ef0004c0c2c001300010004c1ddc001307330004c0cec001306b30004c1b6c001302f50004c0024005f02f70017c1754005f070f0017c1a84005f06c90017c008c005f047f0017c004c005f00170017c00e4005f02530017c00dc005f02810017c0a0c005f02e30017c0b94005f06f10017c0074005f07bb0017c00ac005f018b0017c070c005f002f008b400de000200378399800de0db60037831f800de012e0036801cc158400730571001cc0ad4007302b702c5400de0ac2003782ae800de0612003782cb8092a002f0561000bc157c002f03af000bc1074002f034f000bc18f4002f049b000bc1204002f04f5000bc120c002f04ed000bc121c002f04e7000bc1234002f064b000bc1254002f059b000bc1274002f04d1000bc128c002f04cb000bc12ac002f04c3000bc12ec09650013801d8004e09e2001383ba8004e0ce2001382518004e09da001382558004e09ce001382598004e0c960013825d8004e0b36001382618004e09a204ca8004c00ec001307c90004c1ad4001303390004c01fc001300010004c0cec001306b30004c1904001308210004c05fc001301b50004c0c4c001300090009c0a0c00270013000bc00bc002f0793000bc005c006f0179001bc0c740f75002f835a800be0672002f819d800be0506002f813e800be0626002f82b7800be0ae2002f8171800be05ce002f8172800be0b46002f8323800be0f6e002f83c0800be0f0e03bc8009c1ad4002703390009c0cec002702830009c09f4002703130009c00ec002704150009c0b9c002702e50009c1034002704110009c035c0f01) (ReplayFast.packedGroup 3 0x550011c13b4004704e70011c192c0047059b0011c1344004704cb0011c130c004704bb0011c12cc004704ab0011c128c0047049d0011c1994004700070011c03940047011d0011c0374004701170011c0c3c004700d10011c1a2407d5000d835a800360676000d8004800360c46000d800580036045e000d8115800360672000d813f800360606000d8077800360002000d801d800360fa2000d831c8003609ba000d832a8003609e6000d82b8800360e8e000d827c8003609f6000d8280800360c9a000d817a80036082a000d829380036083a000d831e800360f26000d800b80036074a000d81b6800360b62000d828e8003609ea000d823f80036004a000d8292800360a42000d828f800360a2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x318265800c60cc600318261800c609920031825d800c6012600318259800c6014200318255800c6014a00318251800c60eb206488011c00ec004706b50011c0cec004703390011c1acc0047064d0011c0bd4004705610011c0eac004704f10011c004c0047039b0011c0d8c004704010011c126c004706710011c11fc004700250011c03e40047) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x31835a800c6067600318005800c6045600318181800c60aba003182ad800c6063200318013800c6003a0031838f800c60b3600318186800c6042600318268800c60262) (ReplayFast.packedGroup 0 0xc60c46))))))
def a19 : List (Nat × Nat) := [(4,0x3c810a04f01800b403a011), (6,0x3f81e408502780c005a01d), (7,0x4d426607f02e013c08503f013c07c03c018008003a019), (9,0x15a410a060), (11,0x2b483f810a07e), (14,0x10a061028813c05c010), (16,0x6ee0b002140c205e028008003a019), (17,0xbc05d02e013c09804281e80c004f01e00c004001d), (23,0x5801fc08503f013c03a011), (24,0x5d02140c205e028813c07c030016807402000e), (27,0x2000ff07902b0156085), (28,0xff07903bc15e085), (31,0x8003fc1e40cf055027810a03f), (32,0x2c00fc05c028010a06102f013c03a011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x63f0014c209c005300970014c00dc005303330014c008c005300330014c00d4005300310014c0bdc0053071f0014c0c640053003d0014c0594005305c70014c07c4005301e50014c06640053019b0014c1364005306ed0014c17e4005302950014c17c40053039d0014c00a407b9003d817b800f60eee003d836d800f60ac2003d82b8800f60746003d8347800f60052003d82fc800f604a603e0801ac0004006b0097001ac1ccc006b06db001ac00fc006b0757001ac0d0c006b0695001ac00e4006b059f001ac0b84006b057d019f400c60c460031835a800c6067600318005800c604560031819c800c601de00318181800c604f60031813f800c6045e00318011800c6006600318359800c60062003580c2800d60316003580f8800d6022e0035801a800f60eb2003d81d1800f606a6003d80b2800f601a2003d80f3800f60726003d81988191a006b06b5001ac0cec006b0339001ac1acc006b0407001ac04cc006b0165001ac191c006b033100f3400ce0076003380b7800ce02d20033833d800ce0c9200338325800ce0946003382cd800ce095600338268800ce096600338265800ce098604ba8018c1ad40063033b0018c188c0063000b0018c08bc0063022b0018c0c0c0063003b0018c1d1c006303390018c1acc006306850018c0bd4006300310019c171c006701790019c0594006701630019c057c006703a30019c106c0067034d0019c0dac0067075b0019c05640067053f0019c054c0a6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd83588003601de000d83e880036103e000d804b800360dce000d837d8003607fe000d802c81fa2001306b50004c0ce4001300ef0004c0c2c001300010004c1ccc0013033b0004c1acc001306db0004c15840013056d0004c15c4001300090006c188c001b000b0006c0c0c001b027b0006c09fc001b02830006c08ac001b022f0006c00340053) (ReplayFast.packedGroup 0 0xd8040800360002))))
def a20 : List (Nat × Nat) := [(4,0x1e408502780c005a01d), (6,0x4702000f207002140c204e02080b403a011), (25,0x9e04281840be04f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1052 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1052 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1052 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1052 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1052 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1052 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1052 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1052 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1052 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1052 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1052 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1052 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1052 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1052 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1052 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1052 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1052 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1052 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1052 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1052 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1052 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1052 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1052 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1052 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1052 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1052 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1052 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1052 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1052 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1052 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1052 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1052 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1052 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1052 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1052 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1052 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1052 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1052 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1052 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1052 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1052 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1052 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1052 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1052 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1052 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1052 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1052 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1052 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1052 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1052 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1052 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1052 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1052 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1052 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1052 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1052 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1052 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1052 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1052 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1052 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1052 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1052 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1052 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1052 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1052 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1052 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1052 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1052 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1052 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1052 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1052 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1052 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1052 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1052 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 47, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1052 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4783) : outRef i%2≠0 → outRef i/2<1052 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4783 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4783 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4783 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4783 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4783 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4783 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4783 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4783 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4783 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4783 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4783 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4783 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4783 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4783 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4783 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4783 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 28, newAt (1024+i.val)<4783 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1052) : newAt i<4783 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
