import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x25a8354204834f22cc35020409410d4481122c513044710fe42c077e084c2160854214446c76d07841e420b082920a015f1db0162058478f1e207871dd434e144c34917a834b144434c42b421107741bb06dc44c111415205541d40560230089c12e06ac1ef07b41a5066c17e05d0171 else (if page < 2 then 0x45f8b0c0d683552c28b090d5cb43451821a087c23c2b9cb320738b2d2c9cb252c88b212c8014c052cadf2b74adc450d0b41b6c9621ba8a261baca981bb0aa81bb49612894a97251c6c928489432a1094528448b717ac8b52a085ee22d89b7207c81626d8a10145c815450443a1074421 else 0x4534a212874a1c2850a162860a172864cb24754bd226ed1d94739177453113c44950bd4260bc525709572568959252c9522ec0cae25408ba2300b5222e48bf22f8b50331514b44ec820206081c2c58817206c81a2c50cab1e0518241cc6e51b8c6e22e84ba42e985f52d345f0147c51b)) else (if page < 5 then (if page < 4 then 0x2090f2e3c9cf262028dd73c247821e0c7843c3cf053bf076f3bece4b3930ed11adc6b81b0c6b917745e436f850714343430d0822238c0e2e0798e130594dc92ad8ab72aecab82af0abe2af51e8479d1e5474517a45bd166453d0c02a90aa12a811e6479114e449ca922a2ca8a2a311e3 else 0x2efcb402cf0b382c18aff2bf4fa33b80acc2b0cacf2b24ad12b28acd2b48ac62b2cace2b40f4c3b50f6c3d28f7f3d2cf403df4ec83cf8f6629eca7e3c78f1c3da8ea23c74f63281ca0b2824f1226ac9af3948f1a3938f3a3940f183d24e513c64f3724fc93a24d88af22b0e1e2088823) else (if page < 6 then 0x3e74f9f3e80d6c35acd68359cd664180d5a3565027415502b3524d473520f853e19053350cd4140590174128d2a34a0d293dc8f734118d063414d023410d033d0cfde3d18fdd3d14fdc4138cc23c80f223f01040329cc79404cfe93b34ed03f64ea73ef4e5a2e4cbb42ef4e453ea0bb5 else 0x1b006891a00674196c64f190c627186860a15384e711d43330c5428d03e80e42ac91e93f7cb993f0cb1e3e84ada3e54ab135c8d6f357cd4e3518d2f349cd093358cc1310cc373068aae2a70a8d28b4a1a26f0965254c8c120d07971df46d817d835d09082060628f973e6cf9c3e78f9a))) else (if page < 10 then (if page < 8 then 0x2fe8b882e00b782e58b702d6cab02964a4f28c49ef27a0a0527809cd271c9c126549aa26009712488915243493d24108f02398898224888d22188ad21f887421a886221287fa1fcc7ee1f9880b1f847d91f407c91efc79c1d7c7531da07431ce872f1c947161c246fc1aac6a41a74694 else (if page < 9 then 0x2a0535048f134f4d38a0f48e934c48e534b4d289b448b534848b13474d1894048a934448a53434d088b04d012224cfd33e2039218485d2164cec6f2483d20e4ce13371b1520b4cd1333179d2054cc132f144132d4cad1f206591ee04791ed0060580345ccea3390d56326cd1f3234bf1 else 0x4e2cd454a78d0a4a693864e14d084a393824a35381330d2894a2137e4df4ca84a1937b4de8c844a0d3784a09377320527649d5372307526f4dbd26e300526c49ad36b4da8bd34991368498d3672e612614d952604d913632d052594d852584d8135f2c1d3584d5d3564d512454d4d352)) else (if page < 12 then (if page < 11 then 0x3e94d9435f0fbf3ed0e66398ce623984e6437c8da9361496e343083320c4cc61e58af71e50af632b077c3220c863330cb61bc475632b474c1500c072fa43633098c0a2fa0bd62f5020506241882c48ade3294b5400580d12f80b4f2d247001bd06f301e001d10601bd04fcd6e4e30d5e else 0x30a9d40ecbad40f0ba240dd1ea2e94d9540e4a8e32d08b840e0d4d3ff0b9f26e92ac4aad2a74a7d29b0014ffd0040c0e4130ffb401ceac47b135d4d6d35a3cd4f343cccfce413cf133c58fb33c510413c08eef410903340c4e7039ace6a39a4fda3f54b182c6cddc376cfbe3764fa6) else (if page < 13 then 0x1a3468e3994e6e1afce28178cd6208e078c399ccfa364c20f2ec4e721b2094e1b086d23fb4e6d26a4e6c24c4d7e22f476b3bb8bb20438e4835e8e4935dcc730860e4f0434f8e3d686d93a00eec35f4f8835e00d035ecee403ac07202789391e006e41b9810f2bd103039bc1d5341cd65 else 0x138d19885f71970aba2ea0cfb32ccff117e881e17ecbd017e45f81dfc1df18f466132c0aa3))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x2f24ba62e90aa6255400e2c5ca17257900a10953a44e90e881d8471033ac21a4e906e627293a44e90b423a253a4209495708706e50018ba022c13a41b906b414606ad2854e771d98e85359c76531e50720670e782b0810c252093c2b200011af0e7a39d4b1407c4d761ab87791abc213 else (if page < 2 then 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e90e871df53a42e853a44e913a41dc13a44e908071d8d3a43a288a92f493a428206390d7ce7b342c21b4e913a41428aa34e908b13968a462a081df1acd3a44e913a43444d31 else 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4)) else (if page < 5 then (if page < 4 then 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4 else 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4) else (if page < 6 then 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a434553a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4 else 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4))) else (if page < 10 then (if page < 8 then 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4 else (if page < 9 then 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4 else 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4)) else (if page < 12 then (if page < 11 then 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4 else 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4) else (if page < 13 then 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4 else 0x4e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a44e913a4))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x3b01b80d4067c4082031008f102080c405304062029008f102080c405b0406202d008c101880b4053c4082031017c101880bc0230406202f014c101880bc05b2f096cbc2532f08fcbc2232e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801d2d094cb015806c01e00c005a02a0124b015806c01800b40540240064b015806c01e00c005a02a0066b01d80bc057ac05e02d015f602f01680ae500a801c00c00520260120022500a803400e00600290130092500a803400e00600290130022500a803400e00600290120023380dc05e027ce02f014809f701780a404fa80b4052025c20410108047081040420198202100c80470810404201d8202100e80460808403a0198202100f80463e1118f02780bc03e010007c03400e8e02700b803c010007403400cb603b00d802ed807403600bae03700f805f700f806402f1002800c004001100700300111004801400600110070030011100480140060020008803801910048014006002000880380113c05e01f007de01f008803e7804401e0079e011007802e680b402200db403a011006cd01680340170a045012805401a007003001724052019004c9014804401348064022009,0xeea0ebd0e8f0e610e330e050dd70da90d7b0d4d0d1f0cf10cdb0cc50caf0c990c350bd10b6d0b090aa50a8f0a2b09c709630935090708da0876081207ae074a071c06ee06c1069406660638060a05dc05ae05800552053c04d804740446041803ea03bd035902f50291022d01ff01d201a401760148011b00ed0089005b002d0000) else (if page < 2 then (0xa98517881840a2049c205102780468813c092011e205102781270814409e049a204f02680470814409e04da784be9c06e02f014009e04a023003a9c0ce03701780a004f025003b3c09e047007e7813c096047cb035816c0979604f025802f2c0d604f025e581ac09a04bcb02d81340979604f026812f5813c09a04bb604f026812f1c09e047003e7027811c00f8e057024811f1c09e049023e7027812408f41097d0422340040010407c03c01c00c00418208102080c704082031010e08204082039c102080e40438208102080f70408203d010e0820408203fc102080fc0438204101f80c70408203f01ce0810407e03dfe04101f80be080fc05e01ffe04101f80de080fc06e02ffe04101f80ee080fc07602f8203f01d80dfe810407a02d8203d0168076080f406a02dfa04101e80ee080f407601d8203d01d80b6080f40760359d02e80f403e01e00ec06402af204101c80a7c8104072035f204101c80de080e406e0198203901b80a66e12f9b02d80ec03e01c00dc04c0169a02d007803801a80c80480149a02d00e803c01c00d4064014,0xc980c820c540c260bf80bca0b9c0b6e0b400b2a0ac60a620a330a0409d509a609770948091908ea08bc088e085f0831080207d307a5078f0779071506e606b706880659062a05fb05cc059d056e053f051004e204b404860458042a03fc03ce03a003720344031602e802ba028c022801fa01cc019e01700142012c00c800640000) else (0xbc84bef00f804001e40ec07403400e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3b819c0ae037fe07702b80dff81dc0ce037f207703380dff81e40ee037fe07903b819eea163ba03d00f807803a81c80c8054fa07903a80d6e2167b88586e2141b884bee212db884a6e2111b8842ee00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3881bc09e02ffe07103780bff81c40de04ffe071037819f881bc0d602fe206d02680b7e81c40da02dfa0710368137681ac09a02dfa06d03580b7881b40d602de206d0358137e81c40da06bb584bed612db503a80f406e03601ac09402ae206902480a7c81c40d2029f207103481274819c092029f206903380a7881a40ce029e20690338127c81c40d2067b303980ec06e034019c08c026b18516c6103b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f02b813ff817c0b604ffe06102f813fe81840ba01dfa06102e8136e816c09a01df206102c806708164092019,0xd240d0e0caa0c460be20bb40b860b580b2a0afc0ace0ab80a540a260a1009fa09e409ce09b809a2098c0976091208ae084a07e607820754072606f806ca069c066e0640061205e405b60588055a052c05160500049c046e0440041203e403b60388035a032c02c802b2029c023801d401700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x7502e815c0ab0510228055d60bb05782afac15e0ad055dd82bc15a0abe805c02c01520a604400a3a41520a7044f482e41520a7b605702a014e0a2043009b9816c0a8053828810c026e605b02b814e0a2043009b9c16e0af053f382bc1520a7b905a82a414bc80ac05402941440840125a82b41520a5c10508274123820a104f82470417e0a104fdf028013e09a04b023803dbc0a004f826812c08e00f6f02f814009f04d025803dbc0be04f826812c08e00f5e028013a09a04a0230039b80bc050027413409400e6c02e014009904b0250111700a004c825812808800c6c02e014009904b0250031a00b0050024411c08c0086802c014009104702200219c0ae048023c1140860076782bc12208faf04f824411f5809c04802341140840066682b412208dc80540240112086042002324152091044c081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207f0388106fe17dbf85e6fe171bf8586fe141bf84eefe137bf84befe111bf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be84befa129be03f010007d03d01b00b803cfe07b03580efe81ec0d603bfe07d03d80eef2171,0xe3f0de90dba0d8b0d5c0d060cd70ca80c520bfc0ba60b770b480b190ac30a940a650a360a0709b1095b090508af0859080307ad0757070106ab065505ff05d005a1054b051c04c6049704680439040a03db03ac037d034e03380322030c02f602e002ca02b4029e0288022401c0015c01460130011a010400a00072004400160000) else (0xdf068833c09fd80dc068033419408c02675833c19604bcf066832c097d00d8068032418c08802473832418e047cf064831c08fce0cf064831e000c105f02f01700b00504041820b1020e082c4142041808304172041c105c82c40830106082f4083820bd05881070417a0b9020c041820bf020e082fc142041c105f82c4083820bf05c81070417e0bd020ff830417e0afc105f82bc13ffe0c105f82df0417e0b7057ff830417e0bbc105f82ec15ffa0c105e82b7f41820bd05de082f417609dc105e82ec15b820bd05d82d6f81780bb05902a813403afa05f02f01760b204d00ebe41820b9054e082e416a0a9f906082e416f820b905b8267041720b7054e082e416e0b5be05c02dc1640a604b00dbd817c0b805b82c812c036f605f02dc1640a604b00dbdc1720b7053de02e016a0b20520250069e80bc05c02d416409401a788304162091f106082c4153820b10548247c41820b1056e082c415a091c105882b4153e20c105882bf041620af048e082c415e0a9c105882bc15bdc0be05802bc1540a60177702f81600af055023805ddc0be05802bc14c08e0177602f01600ad0550290059d80bc05802b415408c0165e82b415608dea05702b01560a204500aba81740ac055828811402a,0xe5c0e2d0dd70da80d790d230cf40cc50c960c3f0c0f0be00bb00b810b510b220af30ac30a940a650a360a0709d809a9097a094b091c08ed08be088f08600831080207ac0756072706f806c9069a066b063c05e60590053a050b04b5045f0430040103d203a303740345031602e702b80289023301dd0187013100db00ac00560000)) else (if page < 6 then (0x4041fe0f1060c041fe0f9060c041fe0fd060c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fd0107f83ec1ef0007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83ec1da0ddfd07d83d41db0107e83ec1bbfc0fc07d83c81b40ba03d7e03ec1e40ea06d02e80f5fc0fb07903a81b40ba03d7f83ec1d60bbff07e83ec177fe0fd07d83ae000f907b03d01d00b803c4001f20f60740360170078f907a83a41b3f20f70748367e41ee0f5074ff03e01ee0f206b02d80edf00f707903981ac0b603b7f03dc1e40e606b02d80edfe0f707382dffc1f20f705bff83e41ee0e78003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c3c41da0cd056fe83c41da0cdfd07683ac15bfa0ed0758337c41da0eb056f883b41d60cdfd07883b41d7f40ee07603ac1940aa0357883a41920a9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cd0007083701b00d00500182020e106e8367fc1c20df067fe837419a09dfd070837413bfa0e106e8337e41b20c904cfc83841b20c9f1068833c123dc0d0067832818c08e02767832c11e04fdf067832c09f9e0cb063823f7c19e0cb063e8833c11e04f,0xf7b0f4b0f1b0eeb0e940e3d0de60d8f0d390d090cb20c5b0c2c0bfd0bcd0b770b210acb0a9c0a6d0a3e09e7099009610932090308ad0857080107d207a30774071d06c60670061905c2059305640535050604d704a80479042303f403c503960367031102ba028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0xe504f024c03d3c093032807b8013c093030007a7812605500f5d027812603a00f5b027812603600f5a027812603400f56027812602c00f54027812602800f4f024c04601e9e04e024c03c01cf004c024c0e00189e04c024c03c018fc04982400f80109304801940213c0930480078021f809303e0017c0126070002e5831c18204b02381078c1c0e7833b9e04ee5832b9604ae3831b8e046e0830382040808207fc0fffa07dfb03dfc81e7dc0efea075f1038f681b7a40d3be05fdd02eec8166fc07f7a03dbb01ddc80e6dc06f6a035b1018d780beb405b5602ba7013d280967c03f3a01d91008c7803e3401b120098083c41c20c18083e41e20c18083f41e20c18083f41f20c18083fc1c20c1,0x8680839080a07ce079f0763072706eb06af06730644060805cc05900554052504e904ba048b0442042c0416040003ea03d403be03a80392037c03660351033c0327031202fd02e802d302be02a90294027f026a02550240022b0216020101ec01d701c201ad01980183016e01590144012f011a010500f000c00090006000300000)))) else (if page < 10 then (if page < 8 then (0xe50498157f019c09303e013b3812607302778033812607002772833812604ece049819409d9c09302a813b941800930207802e812607001d5d024c0ca03ace05d024c09c03ab604981cc06de00b604981c006dca0b604980dad812606501b5b024c0aa036ce05b024c09c036ba05b024c074036b404981cc069ca0b404980d2d012605501a5b02d012603601a7e02b812607c01757024c0e602ef0057024c0e002ee5057024c05d5c09303280bab81260550176702b812604e0177e02b012607c0167c02b012607801656024c0e602cf0056024c0e002ce5056024c0595809303280b38015809303000b2b01260550166702b012604e0165b02b01260360167e02a012607c0147c02a012607801454024c0e6028f0054024c0e0028e5054024c0515009303280a38015009303000a2a01260550146702a012604e0145d02a012603a0145602a012602c0147e024c0f8023f004981c0047ca093011c981540479c093027008ee812603a011db024c06c023ae04980b804758093016008ea0126028011fe027812607c00f7c027812607800f4f024c0e601ef004f024c0e001e,0xcf80cd60c9a0c6b0c2f0c000bd10ba20b730b370b080acc0a9d0a610a320a0309d40998095c092d08fe08cf08930857082807ec07bd078e075f072306e706ab067c0640061105e205a60577053b04ff04c304870458041c03ed03be03820353031702db029f02700241021f01fd01ce019f01700141011200e300a7006b003c0000) else (if page < 9 then (0x23a05d00eb1b188f1a187c46f8d0c438c8c3f1b02d806d888c1a235c4460fc4060b11ae20306e1e305c680b401a60e2fc88bf0717ef0617dc45f830bf3828bef1702b805d7e8bca22dbf45e7bf05e3116df82f2df62f1c580ac0165e62e9de42e788a6f21746f1173e2805400a2e916f4447740b76223b9c5b9111dce2ddc440a20115bc2d3887edd169443f6e8b4f6e0b4b0f027803d698b2221db4c593b4859187013801cb2457d10cd922bfd902bec3009800c57e2b5d6a2abd562a0882e0a045002aa014ac40f03021800d4a840b020210009740b404e00e806801cfc04981f00e7f00f004981e00e1e009303981c3f01ca09303e7e024c0f8065e504981cfc0126070032fe024c0f8055,0x862083e0826080107e907d107ad07880770074b0733071b06f706d206ba0695067d06650641061c060405df05c705af058b0573054e0536051e04fa04d504b0048b0473044f042a040503ed03d503b1038c0374035c0338031302fb02e302bf02a7028f026a0246022101fd01e501c101780149010d00de00af0080005e002f0000) else (0x3bf1dae7807c01e3b51d544e73903c80e5d58e82271eac743ea87419c01e0070e8472d135f42397f4039589afa01cb66a07501ab971c644cfcb0e2e267e58719e547179981cc066e30703132f18382f16381cc80e40327043778987821bc7811bb44c3c08ddf3003800c1bc0db625bddc6d912deec36ccb40da02d6da362895f6d1b1f6c1b0c4af2b03580adb18d62255d886af12aec4358ec2357ca80d402a6b034d893f581a77571a6449fab8d3727033809da70d0e24dd38689d34685126e9a343e98342c980cc02668833989274419d74319c4493a18ce7a10ce3240320091978c97970c93968c8f928c6f920c6623bc90635c8c633,0x7ba07a2077e07590735071006f806e006bc0697067f065a0642061e05f905d405bc05a40580055b0543052b050704e204ca04a5048d04690444041f040703e303be03a60381035d0338031302fb02e302bf029a0282025d0245022101fc01e401bf01a7018f016b0146012e010900f100d900b5009d0085006d0055003000180000))) else (if page < 12 then (if page < 11 then (0x3641920c7e606b03381900c70437203501980c804272832734193660939b049cb824e541274609393045c9821e4c10bcc067dc0e7ec0d602bda06b015fb03681afb819c04fbc0ce047d2067013e9033811fb81a40cf9404bb40cba40cbd606be7033d880e406a0330190045cc047ac0cf94047ec0b601bee05f02bf502ad480e405a02b0150025cc0b7cc0afcc0ab6c0ab5c0abb409a00dd2049004d902480274816409344092047e5032e681368806402a0130090004aa005ca055ca04daa04dac0473808e5011ca0059002c9804e3005c60079f81fc07ef2477f9f01f807c,0x6fa06d8068f0653063e0629061405ff05ea05d505c005ab05960581056d05590538051704f604d504b4049304720451043d04290415040003eb03a1038d0379036503440323030f02c502b1029d0289027502610240021f01fe01dd01bc01a70192014801340120010c00f800e500d200bf00ac009b008600730060003c00240000) else (0x9702b80e406e03200f807603701800bc0440120070012fc0fe04001fc0f407602780fb6203978e067027f1907903a81cdc702b813ee70397941c0e5816c09f5f0a56086d38673072df01f808003e81e80e205b02680f2560e3833c0cf7007802000fa071037014008202dd34671072f2d07903a80fe07d03df16338895c1c80d4930490071028813ef80fc04001f40f4079036010406be4c4ffdfc4fbdac4f3d5c4e7d0c4e30201100480140060026c23388352c60cb06381c80c8054025811c04401200249c2480e3815f9783c81d5f80f807a83c81c80d4fe07c03dc1e40e606b7d02f81760b2055026b9c1c6ce865fce465dce065bfb07582afbc1d60abed07582afb41d60cbfb07683af9c18e0a7f7073829fdc1ce0c7e9073829fdc1d20e7e5052f903a81cc0e405175839fac1cbce0e5f3049ed824f5c127aa093ed06e8337b41a20cdda067033019608a02575036819c0cb045012ba4192089d90648227a41b20c9c90638227a41920c7,0xb6c0aba0a560a3e0a1b09e909c609ae099809750950092b08ba0889081807f307a70768072a06b906a1068906710659064105f705d20547051604f104a8045f0416040003e803d003b80396037403520330030e02ec02ca02a802860264024f021301fe01e901d401bf01aa01950180015e013c00f300aa00880066004400220000)) else (if page < 13 then (0x17c0b804f024c0fe077033807af817809e04981fc0f606b00f4001e20ee073839019e0c9058024f6383901279c09e049807a000f1072033c17c0b0057824c11db10b2209c0498073f812607eaac52b049813c05e00faac52b135099812603b01780ac04fe20ef072033c127f20f107703ac1c80d006082c0126070e605702a014e0a20436ee3619558a5611e049817807c02000f806401d3509980e206f027eee362824f8c12e03701ac05e02d00fcd4266037813c05f9e0be050027c12601eddc6c3049817c09e01fe3839c19fc58ce2265072024ff01c80bc05a8290126034fe07d83c41da0e9072024fb81d60d005b02c015e0aa052828012208e0177883901a80d106782127008003b81d00b0036813405bcb41e40ea011ff83c81de0e4067828a6a13301fc0de04fb9c005df067823ffc1c80e106e035019e0c105002130415a0a004e824c123c80d406802c015a0a004c824411c0848003901c20de06a034019e0a004e82641080609702b80dc06b02080f805e02d00777033c1820be05782a81235f000b0007f83f41d60de06782fa000f107703a01a00b0ae04001b808203e01e00dc06002f01500a4041ec0be05c02dc164096f2077839019e0af0517203841a80d10678212000fd07d03d01d80bce406a034419e09104272c1b404e002c001c80e106f03701a80cf0500212000e106f03601a00a0e0626707903681ac0d40390017681ac09e00f0017681ac0ae0170017b81ce0c105f02bc15208e0174d80ec03e01c00dc064026b002000c205e02c01400416004001840bc05c02800834d19c400b9c0ae047e0a0e4d3a1c0072824e20050018008002200e0067803940e13f03e81dc0e106f030417c07e,0x137d131a12b71246122111f211811142112010d4106110250fa80f5f0ec50e870e620e0b0dcd0d840d380d150cd60c800c2a0b930b4a0ae50ab30a6a0a2c0a1409f20982093908bc082407b3075d074506ee06a4060d05c4057b053204e8049f046f03fe03b4034e031202d60273021c01c5016e01490128011000de008700650000) else (0x4f827012603ec1dc0eb072033c1820be05e82ec16e0b205782a813c096049824011408404001e80dc067027810407803601800b804001ea104f024c08201e8003fc1d60be05b82c014e09e04982000f206702680f006002e010007bfc1d60be05e027812603a00f4f827813804001dc0e7072033c16009304081c0083bc0d8a093030817c09f3804001dc0eb072033c19a0b004981c2480e3833c0cfc643800f2067dc025c110073830417c0b004f024c100071037010407c02000f55629588b825c0ae04981b809e03e01800aae014009704402000e606082f81700b004f024c0fe04101f008003d26092019e071028dc025c11007703ac1820be058027812608003881b80ce04101f008003d7009704401dc0eb06082f816009e04982000e206e034819c07c030010007aab14ac45c12e057024c0dc04f01f00c004d10077030417c0b005782a813c09302800c004001e0067703ac17c0b004f024c0e2041018807a000b004f024c10207f020807bf81bc0cfbc0d8a17e067824c10007f03b01b80ce03e,0xc270a700a34094e08eb084507f9077a07490717064b05be04e504a703c102ce0241018f011200ae008d0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<853 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5005 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank) i else 0x1001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000800481000008002688484004049041104004080000080021041400140000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5006 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5006 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5006 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5006 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5006 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5006 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5006 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5006 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5006 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5006 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5006 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5006 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5006 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 21, refAt (832+i.val)<5006 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<853) : refAt i<5006 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5006, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<853) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5006, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<853
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4390356c110c0d5b044b0356c11540d5b04610356c11b40d5b04790356c120c0d5b048b0356c16ec0d5b04930356c127c0d5b04a90356c12dc0d5b06610356c13340d5b04db0356c13840d5b04ef0356c13b40d5b04e50356c19dc0d5b06790356c12e40d5b04ad0356c128c0d5b04990356c1a6c0d5b05bf0356c0d540d5b06710356c19140d5b06990356c0d2c0d5b04a50356c0c840d5b02670356c085c0d5b02130356c19fc0d5b03810356c0dbc0d5b01970356c1a440d5b01210356c06940299068d82cf81a360ce2068d835481a360682068d835581a360b5e068d82cb81a360b32068d833b81a360ada068d81bf81a360c52068d81be81a3609aa068d82c981a3606f2068d825881a3606da068d821e81a360866068d82b481a360ace068d82ca81a360c32068d820981a36082a068d82f681a36084a068d821681a360872068d822181a360896068d822a81a3608c2068d823681a3608f2068d824181a360916068d82dd81a360926068d824f81a360952068d825b81a360cc2068d826681a3609b6068d834c81a360696068d831a81a3606c2068d812281a3605c6068d818f81a360706068d827c81a360ba6068d827a81a3609c2068d827781a3609da068d827281a360cf2068d825c81a36095a068d825181a360932068d826e81a360d36068d82df81a3606aa068d832281a36094a068d827481a3609e6068d827d81a360baa068d810681a360502068d834681ab604d206ad818281ab6060606ad833f81ab6070206ad827e81ab6032e06ad834881ab60d0e06ad808e81ab6034a014c8346c1aa40d1b05990346c0e0c0d1b04f90346c174c0d1b04f50346c0dfc0d1b037d0346c13540d1b05930346c0de40d1b04b10346c15b40d1b036d0346c10f40d1b04330346c15a40d1b05670346c165c0d1b05950346c18640d1b04130346c10540d1b05ed0346c10940d1b042d0346c10e40d1b04430346c112c0d1b04550346c11840d1b046d0346c11e40d1b04830346c122c0d1b05bb0346c124c0d1b049f0346c12a40d1b04b70346c19840d1b04cd0346c136c0d1b04e10346c13bc0d1b04ed0346c13940d1b06770346c19e40d1b04b90346c12b40d1b04a30346c12640d1b059f0346c13740d1b069b0346c16fc0d1b03550346c19140d1b06a70346c1a640d1b034b0346c13a40d1b04f70346c09bc0d1b03270346c0aec0d1b06870346c031c0d1b00cb0346c03240d1b01610346c19dc0d1b056d0346c0db40d1b043d0346c10cc0d1b05690346c159c0d1b05970346c16540d1b06190346c104c0d1b04150346c17b40d1b04250346c10b40d1b04390346c110c0d1b044b0346c11540d1b04610346c11b40d1b04790346c120c0d1b048b0346c16ec0d1b04930346c164c0d1b03790346c12c40d1b037f0346c19e40d1b04b90346c12b40d1b04a50346c128c0d1b04990346c1a440d1b03390346c16640d1b03830346c13e40d1b05d30346c13d40d1b04ed0346c0df40d1b04d50346c127c0d1b04a90346c12dc0d1b06610346c13340d1b04db0346c13940d1b059f0346c13740d1b06990346c0d2c0d1b068d00a640aee057604f08355c16640d5703830355c13e40d5705d30355c13d40d57037f0355c0df40d5704d50355c164c0d5703790355c12c40d57056d0355c0db40d57043d0355c10cc0d5705690355c159c0d5705970355c16540d5706190355c104c0d5704150355c17b40d5704250355c10b40d5704390355c110c0d57044b0355c11540d5704610355c11b40d5704790355c120c0d57048b0355c16ec0d5704930355c127c0d5704a90355c12dc0d5706610355c13340d5704db0355c13840d5704ef0355c13b40d5704e50355c19dc0d5706790355c12e40d5704ad0355c128c0d5704990355c13740d57069b0355c16fc0d5703550355c19c40d5706450355c1a640d57034b0355c09940d5702610355c098c0d57067f0355c065c0d5701990355c066c0d5701a10355c06940d25024582cc8091607060245827c809160ba60245827a8091606fe024581be8091609aa024582c98091606f202458258809160ada024581b680916087a02458219809160ad2024582b3809160b2e024582ca809160c320245820980916082a024582f680916084a02458216809160872024582218091608960245822a8091608c2024582368091608f202458241809160916024582dd8091609260245824f8091609520245825b809160cc2024582668091609b6024582708091609de024582768091609ca0245833b809160cf20245825c80916095a024582518091609320245826e809160d36024582df8091606aa02458338809160c8a0245834c809160696024582ba809160ae602458194809160b820245811f8091606820245813280916048a06ab813081aae04c606ab81b581aae0cfe06ab834281aae006206ab80cb81aae033206ab80cd81aae034206ab80d281a4a0d5305990354c0e0c0d5304f90354c174c0d5304f50354c0dfc0d53037d0354c13540d5305930354c0de40d5304b10354c15b40d53036d0354c10f40d5304330354c15a40d5305670354c165c0d5305950354c18640d5304130354c10540d5305ed0354c10940d53042d0354c10e40d5304430354c112c0d5304550354c11840d53046d0354c11e40d5304830354c122c0d5305bb0354c124c0d53049f0354c12a40d5304b70354c19840d5304cd0354c136c0d5304e10354c13bc0d5304ed0354c13940d5306770354c19e40d5304b90354c12b40d5304a30354c12640d53059f0354c13740d53069b0354c16fc0d5303550354c19140d5306990354c0d2c0d5304970354c16f40d53048d0354c121c0d53047d0354c11c40d5304670354c12940d5304e90354c13cc0d5304fb0354c13fc0d5305d70354c13dc0d5305750354c15cc0d5305710354c15ac0d5300b10354c02d40d5300b70354c02e40d5300a70354c02ac0d5300af0354c0ddc0d5303750354c11740d5301fd0354c18a40d5305c10354c08fc0d5306350354c0d040d51) (ReplayFast.packedGroup 4 0x9582cf802560ce200958354802560cee009582cc802560ada009581bf802560c52009581be8025609aa009582c98025606f2009582588025606da0095821e802560866009582b4802560ace009582cb802560b2a0095830c8025608260095820a802560bda0095821280256085a0095821c802560886009582258025608aa009582308025608da0095823c80256090600958245802560b760095824980256093e0095825480256096e0095833080256099a0095826d802560d32009581a5802560c6a009581b080256048a009581bb80256063e009581c18025609f2009582e98025609ea009582768025609ca0095826e802560d4e0095833c802560972009582568025609460095824b802560b7a0095824680256090e0095823e8025608e2009582328025608b20095822780256088a0095821d802560862009582b9802560ade009581a08025605c6009582d7802560d560095835680256041e009583468025606320095804c80256012e0095804a8078e085601e381b88078e041201e381b98078e03a201e380f1807be05ca01ef80f781abe0462026e8356c16640d5b03830356c13e40d5b05d30356c13d40d5b037f0356c0df40d5b04d50356c164c0d5b03790356c12c40d5b056d0356c0db40d5b043d0356c10cc0d5b05690356c159c0d5b05970356c16540d5b06190356c104c0d5b04150356c17b40d5b04250356c10b40d5b))
def a0 : List (Nat × Nat) := [(74,0x7f03ec1d60be05782a813c093040010404001e), (290,0x3f81cc0be05d82a813c09302080f803c011), (349,0x9c02000ee0760340160070), (852,0x7582f813c09303f810407e01e), (853,0x7f039817c0bd04f024c10007a02080f804001e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d004ac11e4012b0483004ac122c012b05bb004ac124c012b049f004ac12a4012b04b7004ac1984012b04cd004ac136c012b0699004ac0d2c012b0635004ac0d84012b031f004ac19c4012b06a9004ac19e4012b04b9004ac12b4012b04a3004ac1264012b0383004ac13e4012b05d3004ac13d4012b04ed004ac1394012b059f004ac1374012b069b004ac16fc012b0355004ac1a9c012b0497004ac16f4012b048d004ac121c012b047d004ac11c4012b0465004ac1164012b044f004ac1114012b043b004ac10c4012b0609004ac134c012b0573004ac15c4012b056f004ac0324012b020d004ac025403c7064100f1c0a0403c7003900f1c00d403c7003100f1c132c03c7036700f1c10ac03c7063900f1c099403c7026900f1c074403c7029b00e5403260b3200c981c18032609f200c982e98032609ea00c981bf8032606fa00c9826a803260b2600c981bc80326096200c982b68032606da00c9821e80326086600c982b4803260ace00c982cb803260b2a00c9830c80326082600c9820a803260bda00c9821280326085a00c9821c80326088600c982258032608aa00c982308032608da00c9823c80326090600c98245803260b7600c9824980326093e00c9825480326096e00c9833080326099a00c9826d8032609c200c982778032609da00c98272803260cee00c9833c80326097200c9825680326094600c9824c803260d3600c982df8032606aa00c98322803260d3200c981a580326094a00c983048032609a200c981908032604ce00c9810b80326042600c9833f80326070200c981b7803260d0200c9834880326024200c980d280532012b00950064c167c019306710064c1aa4019306770064c16640193056d0064c0dfc019306290064c0df4019304d50064c164c019303790064c12c40193036d0064c10f4019304330064c15a4019305670064c165c019305950064c1864019304130064c1054019305ed0064c10940193042d0064c10e4019304430064c112c019304550064c11840193046d0064c11e4019304830064c122c019305bb0064c124c0193049f0064c12a4019304b70064c1984019304cd0064c136c019306990064c0d2c019306350064c0d84019302450064c0ddc0193031f0064c0e0c019304f90064c174c019304f50064c1384019304ef0064c13b4019304e50064c19e4019304b90064c12b4019304a30064c1264019304dd0064c1a6c019305bf0064c0d54019306450064c152c019304e90064c13cc019304fb0064c13fc019305d70064c083c0193020d0064c0a24019302810064c0aa4019301e30064c07bc019305010064c032403e701f30158c060c056305990158c0e0c056304f90158c174c056304f50158c13b40563037f0158c0df4056304d50158c164c056303790158c12c40563056d0158c0db40563043d0158c10cc056305690158c159c056305970158c1654056306190158c104c056304150158c17b4056304250158c10b4056304390158c110c0563044b0158c1154056304610158c11b4056304790158c120c0563048b0158c16ec056304930158c127c056304a90158c12dc056306610158c1334056304db0158c13940563059f0158c1374056306710158c19fc056304e10158c13a4056304f30158c13ec056304ff0158c175c056305010158c0cdc056306a90158c13bc056306770158c19e4056304b90158c12b4056304a30158c12640563069b0158c16fc056303550158c1914056306a70158c1a640563034b0158c1294056304f70158c1aac0563026f0158c065c056301990158c066c056301a50158c06a40563068f0158c0624056304f10158c0c24056302ad0158c0dec05630107024d407ce0b3201f381bf807ce06fa01f3826a807ce0b2601f381bc807ce096201f382b6807ce06da01f3821e807ce086601f382b4807ce0ace01f382cb807ce0b2a01f3830c807ce082601f3820a807ce0bda01f38212807ce085a01f3821c807ce088601f38225807ce08aa01f38230807ce08da01f3823c807ce090601f38245807ce0b7601f38249807ce093e01f38254807ce096e01f38330807ce099a01f3826d807ce0cee01f3834c807ce069601f381c1807ce09f201f382e9807ce09c201f38274807ce09ee01f38193807ce04d201f38063807ce00f201f3803e807ce06de01f38278807ce03e602b88064c1aa4019305990064c0e0c019304f90064c174c019304f50064c0dfc0193037d0064c1354019305930064c0de4019304b10064c15b40193036d0064c10f4019304330064c15a4019305670064c165c019305950064c1864019304130064c1054019305ed0064c10940193042d0064c10e4019304430064c112c019304550064c11840193046d0064c11e4019304830064c122c019305bb0064c124c0193049f0064c12a4019304b70064c1984019304cd0064c136c019304e10064c13bc019304ed0064c1394019306770064c19e4019304b90064c12b4019304a30064c12640193059f0064c13740193069b0064c16fc019303550064c1914019306990064c0d2c019304e90064c13dc019306090064c1344019300c90158c032c056301610158c06840563068f0158c1a04056304f10158c05b40563066901c2407be066e01ef833b807be0b3201ef82b6807be06fe01ef8314807be06fa01ef826a807be0b2601ef81bc807be096201ef81b6807be087a01ef8219807be0ad201ef82b3807be0b2e01ef82ca807be0c3201ef8209807be082a01ef82f6807be084a01ef8216807be087201ef8221807be089601ef822a807be08c201ef8236807be08f201ef8241807be091601ef82dd807be092601ef824f807be095201ef825b807be0cc201ef8266807be09b601ef834c807be069601ef831a807be06c201ef833c807be097201ef8256807be094601ef824c807be094a01ef8155807be056201ef8159807be070201ef824d807be06e201ef8348807be0d0e01ef8006807be0d1201ef80ac8053a03c7009b00f1c025c03c7038700f1c0acc06e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f3826a807ce0b2601f381bc807ce096201f382b6807ce06da01f3821e807ce086601f382b4807ce0ace01f382cb807ce0b2a01f3830c807ce082601f3820a807ce0bda01f38212807ce085a01f3821c807ce088601f38225807ce08aa01f38230807ce08da01f3823c807ce090601f38245807ce0b7601f38249807ce093e01f38254807ce096e01f38330807ce099a01f3826d807ce0cee01f3834c807ce069601f380b9807ce02da01f3833f807ce06ea01f3811b80e1203df059300f7c159c03df04f100f7c1934057501e382cc8078e06fe01e381be8078e09aa01e382c98078e06f201e382588078e0ada01e381b68078e087a01e382198078e0ad201e382b38078e0b2e01e382ca8078e0c3201e382098078e082a01e382f68078e084a01e382168078e087201e382218078e089601e3822a8078e08c201e382368078e08f201e382418078e091601e382dd8078e092601e3824f8078e095201e3825b8078e0cc201e382668078e09b601e3833b8078e0d3201e381a58078e070601e3827c8078e0ba601e382708078e09d201e3827b8078e068e01e380d58078e0d0a01e3810b813c2012b0677004ac1664012b056d004ac0dfc012b0629004ac0df4012b04d5004ac164c012b0379004ac12c4012b036d004ac10f4012b0433004ac15a4012b0567004ac165c012b0595004ac1864012b0413004ac1054012b05ed004ac1094012b042d004ac10e4012b0443004ac112c012b0455004ac1184012b) (ReplayFast.packedGroup 0 0x7ce0b3201f381bf807ce06fa))))
def a1 : List (Nat × Nat) := [(74,0x1fc0eb05f02bc15409e049820008201e), (100,0x2f81620af04f024c10007f033810407c01e), (241,0x2bc13c09304081fc08201e), (247,0x27008003b81d80e406782c0126070), (249,0x2f813c09303f81dc0ce01e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f5002cc13bc00b30609002cc134400b30575002cc15c400b3056f002cc150c00b30549002cc1a0c00b301f3002cc139c00b30681002cc066c00b3019d002cc067c00b301a5002cc08e400b3006f002cc0c6c00b305b5002cc16cc00b30059003ac032400eb01fd003ac07ec00eb0377003ac0dc400eb0097003ac01d400ff0095003fc13c400ff01ef003fc193400ff0669003fc0c1400ff0265003fc170c00ff0501003fc171400ff062b003fc060c00ff0375003fc024c00ff007f00fac089406e50095819c802560d22009580a780256029a009580a080256023e0095824d802560aee048e803ac0c7c00eb0599003ac0dfc00eb037d003ac135400eb0593003ac0de400eb04b1003ac15b400eb036d003ac10f400eb0433003ac15a400eb0567003ac165c00eb0595003ac186400eb0413003ac105400eb05ed003ac109400eb042d003ac10e400eb0443003ac112c00eb0455003ac118400eb046d003ac11e400eb0483003ac122c00eb05bb003ac124c00eb049f003ac12a400eb04b7003ac198400eb04cd003ac136c00eb0677003ac1a6400eb0349003ac1a9c00eb0383003ac13e400eb05d3003ac138400eb04e9003ac13dc00eb0073003ac01d4012b0687004ac0dbc012b0361004ac13c4012b028d004ac070c012b02bd004ac082c012b01f500e3401660cee005982b68016606da0059821e801660866005982b4801660ace005982cb801660b2a0059830c8016608260059820a801660bda0059821280166085a0059821c801660886005982258016608aa005982308016608da0059823c80166090600598245801660b76005982c98016606f2005982588016606fe0059833c801660972005982568016609460059824c801660d36005982df8016606aa0059824b801660b7a0059824680166090e0059823e8016608e2005982328016608b20059822780166088a0059821d80166085e005982138016608420059820f8016608ce0059822e801660cde005980208016200df03450037c1a0c00df01f30037c0dfc00df06090037c134400df05930037c0de400df04b10037c15b400df036d0037c10f400df04330037c15a400df05670037c165c00df05950037c186400df04130037c105400df05ed0037c109400df042d0037c10e400df04430037c112c00df04550037c118400df046d0037c11e400df04830037c122c00df05bb0037c124c00df049f0037c12a400df04b70037c19dc00df06810037c066c00df019d0037c069400df02390037c068400df01990037c19e400df04b90037c12b400df04a30037c126400df069b0037c16fc00df03550037c166400df03830037c13e400df05d30037c13d400df037d0037c135400df06610037c133400df04db0037c138400df04ef0037c150c00df04e70037c152400df06990037c0d2400df034b0037c125c00df05bd0037c123400df04870037c11f400df04710037c119400df04590037c113c00df04450037c10ec00df042f0037c109c00df04210037c107c00df04670037c13a400df04f70037c025400df045d0037c0a6c00df036f0037c010400df068b0037c0c8400df00c30037c01c400df006f0154c01ac055306930154c13c4055303610154c0dc4055302650154c19340553066b0154c0abc055302070154c0af4055301bd0154c0a9c0af5004182ba801060ae20041818c80106008202a9811780dd20537045d014dc01b40537003f0345408e60b32023981c1808e609f2023982e9808e609ea023981bf808e606fa0239826a808e60b26023981bc808e60962023982b6808e606da0239821e808e60866023982b4808e60ace023982cb808e60b2a0239830c808e608260239820a808e60bda02398212808e6085a0239821c808e6088602398225808e608aa02398230808e608da0239823c808e6090602398245808e60b7602398249808e6093e02398254808e6096e02398330808e6099a0239826d808e609c202398277808e60a8602398273808e60a920239833b808e60d32023981a4808e60696023982ba808e60ae202398130808e6048a0239814d808e6012a0239811c80aa606ea02a9811980aa6046e02a9833380aa60b86022a811cc159c04730597011cc165404730619011cc104c04730415011cc19dc0473056d011cc0db40473043d011cc10cc04730569011cc17b404730425011cc10b404730439011cc110c0473044b011cc115404730461011cc11b404730479011cc120c0473048b011cc16ec04730593011cc0de4047304b1011cc0dfc04730679011cc12e4047304ad011cc128c04730499011cc1a6c047305bf011cc0d5404730497011cc16f40473048d011cc121c0473047d011cc11c404730465011cc11640473044f011cc11140473043b011cc10bc04730427011cc10840473041f011cc119c0473045d011cc19bc04730327011cc16640473037d011cc135404730493011cc127c047304a9011cc12dc04730661011cc1334047304db011cc1a6404730349011cc0d2c04730383011cc142c04730041011cc17fc04730613011cc01b40473007f011cc0dbc0473023901b940a6e0b32029b81bf80a6e06fa029b826a80a6e0b26029b81bc80a6e0962029b82b680a6e06da029b821e80a6e0866029b82b480a6e0ace029b82cb80a6e0b2a029b830c80a6e0826029b820a80a6e0bda029b821280a6e085a029b821c80a6e0886029b822580a6e08aa029b823080a6e08da029b823c80a6e0906029b824580a6e0b76029b824980a6e093e029b825480a6e096e029b833080a6e099a029b826d80a6e0cee029b834c80a6e0696029b81a480a6e04d2029b813380a6e0706029b827c80a6e0ba6029b827a80a6e09c2029b827780a6e0a86029b827380a6e0cf2029b825c80a6e095a029b825180a6e0932029b825280a6e09d2029b827b80a6e0b6a029b82d980a6e03de029b819c80a6e0d22029b834380a6e029a029b809080a6e023a029b81b780a6e047603848122c15d4048b05730122c0ddc048b023f0122c16dc0479) (ReplayFast.packedGroup 4 0x6f8216801be0872006f8221801be0896006f822a801be08c2006f8236801be08f2006f8241801be0916006f82dd801be0926006f824f801be0952006f825b801be0cc2006f8266801be09b6006f8270801be09d2006f827b801be09e2006f8326801be0c52006f818f801be09ea006f8277801be09da006f8272801be00b2006f826e801be0cae006f82df801be06aa006f8322801be0b3e006f8273801be068a006f834c801be0692006f81a5801be0cf2006f825c801be095a006f8251801be0932006f80f7801be057a006f8132801be0612006f8152801be0b4e006f8151801be0cfa006f81bd801be06de006f8105801be091e006f8085801be061e006f80e1801be01ea006f80ca801be06c2006f80cc801be00f2006f801c801be00060016802cc0d1400b30599002cc0dfc00b3037d002cc135400b30593002cc0de400b304b1002cc15b400b3036d002cc10f400b30433002cc15a400b30567002cc165c00b30595002cc186400b30413002cc105400b305ed002cc109400b3042d002cc10e400b30443002cc112c00b30455002cc118400b3046d002cc11e400b30483002cc122c00b305bb002cc124c00b3049f002cc12a400b304b7002cc198400b304cd002cc136c00b30677002cc1a6400b30349002cc0d2c00b30679002cc12e400b304ad002cc128c00b30499002cc129400b30383002cc13e400b304e1002cc13a400b304f3002cc13ec00b304ff002cc175c00b305d3002cc13dc00b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6f81be801be09aa006f81bc801be0962006f82b6801be06da006f821e801be0866006f82b4801be0b2e006f82ca801be0c32006f8209801be082a006f82f6801be084a) (ReplayFast.packedGroup 0 0x6f81bf801be0cee006f82c9801be0ace006f82cc801be0706006f827c801be0ba6))))
def a2 : List (Nat × Nat) := [(32,0x5f02e013c09303380bc04e01e), (44,0x5f027812608003f819c07c01e), (55,0x3b017c0b0057827812608003f81c007c01e), (74,0x4982480b8033c100071037019c06002d), (290,0x3ac17c0bc04f024c07401e), (333,0x2ab14ac45c12e057024c0dc067027810407c029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f82cb801be0b2a006f830c801be0826006f820a801be0bda006f8212801be085a006f821c801be0886006f8225801be08aa006f8230801be08da006f823c801be0906006f8245801be0b76006f8249801be093e006f8254801be096e006f833b801be0b32006f81c1801be09f2006f82e9801be09ea006f8276801be06fa006f826a801be0cc2006f8266801be09b6006f8272801be00b2006f826e801be0cae006f82df801be06aa006f8270801be09de006f8322801be0b3e006f803f801be00f2006f80d2801be0336006f80cc801be09ce006f834c801be0692006f8353801be0696006f833c801be0972006f8256801be0946006f824c801be094a006f80378024e0672009383488024e0d2e009380618024e029e009380a68024e026a009380998024e026e0093824d8024e070e009381b88024e0aee009381248024e091e009380938024e0256009381c28024e06de009381818024e0476026e803fc166400ff0383003fc13e400ff05d3003fc13d400ff037f003fc0df400ff04d5003fc164c00ff0379003fc12c400ff056d003fc0db400ff043d003fc10cc00ff0569003fc159c00ff0597003fc165400ff0619003fc104c00ff0415003fc17b400ff0425003fc10b400ff0439003fc110c00ff044b003fc115400ff0461003fc11b400ff0479003fc120c00ff048b003fc16ec00ff0493003fc127c00ff04a9003fc12dc00ff0661003fc133400ff04db003fc138400ff04ef003fc139c00ff0677003fc1a6400ff034b003fc061c00ff05e1003fc19f400ff0377003fc091c070d007981a2801e60b2e007982ca801e6032e007980ca801e60a7a00798086801e6097600798261801e6099204c08037c166400df056d0037c19dc00df037f0037c18a400df03830037c13e400df05d30037c13d400df037d0037c135400df05930037c0de400df04b10037c0db400df043d0037c10cc00df05690037c159c00df05970037c165400df06190037c104c00df04150037c17b400df04250037c10b400df04390037c110c00df044b0037c115400df04610037c11b400df04790037c120c00df048b0037c16ec00df04930037c127c00df04a90037c12dc00df06610037c133400df04db0037c138400df04ef0037c13b400df04e50037c016400df04dd0037c195c00df05bf0037c0d5400df06450037c167c00df04e70037c0d1400df04e90037c13dc00df06090037c134400df04f10037c01bc00f30079003fc01fc0127067d0049c065c012701950049c14f40127010d0049c12ec012704c30049c13240981007f81bf801fe0cee007f82c9801fe0ace007f8326801fe0b32007f81c1801fe09f2007f82e9801fe09ea007f8276801fe06fa007f826a801fe06f2007f8258801fe0ada007f81b6801fe087a007f8219801fe0ad2007f82cb801fe0b2a007f830c801fe0826007f820a801fe0bda007f8212801fe085a007f821c801fe0886007f8225801fe08aa007f8230801fe08da007f823c801fe0906007f8245801fe0b76007f8249801fe093e007f8254801fe096e007f8330801fe099a007f826d801fe09ca007f802c801fe09ba007f832b801fe0b7e007f81aa801fe0b3e007f81a2801fe0d32007f81a4801fe0696007f8270801fe09d2007f8279801fe09f6007f827f801fe0bae007f82ea801fe0aea007f82b8801fe04ca007f8130801fe0c5e007f833d801fe0542007f82d2801fe0af6007f827e801fe0c56007f815a801fe06ea007f8280801fe02de007f82f0817f200f3006f003cc0dfc00f30677003cc164c00f30567003cc166400f30383003cc13e400f305d3003cc0df400f304d5003cc0de400f304b1003cc15b400f3036d003cc10f400f30433003cc15a400f30597003cc165400f30619003cc104c00f30415003cc17b400f30425003cc10b400f30439003cc110c00f3044b003cc115400f30461003cc11b400f30479003cc120c00f3048b003cc16ec00f30493003cc127c00f304a9003cc12dc00f30661003cc133400f304db003cc138400f304e9003cc13dc00f304f1003cc193400f30629003cc13d400f304ed003cc139400f30059003cc137400f30699003cc0d2400f306a7003cc0d2c00f304f3003cc13ec00f305d5003cc068400f301a9003cc01fc00f3032b003cc099400f3062f003cc19ec00f30675003cc0a9400f302a1003cc15ec00f301c3003cc190400f3036f003cc13f400f30591003cc0d8400f30091003cc187c00f3037b003cc00e400f300790063401fe066e007f81bf801fe0cee007f82c9801fe0ace007f8326801fe0b32007f82b6801fe0c52007f818f801fe0706007f827c801fe0ba6007f827a801fe06fa007f826a801fe06f2007f8258801fe06da007f821e801fe0866007f82b4801fe0b2e007f82ca801fe0c32007f8209801fe082a007f82f6801fe084a007f8216801fe0872007f8221801fe0896007f822a801fe08c2007f8236801fe08f2007f8241801fe0916007f82dd801fe0926007f824f801fe0952007f825b801fe0cc2007f8266801fe09b6007f8270801fe09de007f82cf801fe09ce007f81a2801fe0aea007f82b9801fe0ad6007f833e801fe00ea007f8317801fe0cf6007f8328801fe0b4e007f82bd801fe041e007f815b801fe0636007f8100801fe0652023c803ac166400eb037f003ac0df400eb04d5003ac164c00eb0379003ac12c400eb056d003ac0db400eb043d003ac10cc00eb0569003ac159c00eb0597003ac165400eb0619003ac104c00eb0415003ac17b400eb0425003ac10b400eb0439003ac110c00eb044b003ac115400eb0461003ac11b400eb0479003ac120c00eb048b003ac16ec00eb0493003ac127c00eb04a9003ac12dc00eb0661003ac133400eb04db003ac19dc00eb0699003ac0d2400eb034b003ac0e0c00eb04f9003ac138400eb04e9003ac13cc00eb04fb003ac13fc00eb05d7003ac175400eb0575003ac15bc00eb0269003ac0c1400eb0307003ac140400eb05c5003ac13f400eb05db003ac089406e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4610037c11b400df04790037c120c00df048b0037c16ec00df04930037c127c00df04a90037c12dc00df06770037c166400df03830037c13e400df05d30037c13d400df04ed0037c0df400df04d50037c198400df04cd0037c136c00df04e50037c016400df04dd0037c195c00df05bf0037c0d5400df04e10037c13bc00df06450037c167c00df007f0037c01e400df01a50037c139c00df06990037c0d2c00df06790037c12e400df04ad0037c128c00df04990037c129400df006f0049c0c84012702110049c085c012703710049c0e04012701370049c1a44029d006f81bf801be0c12006f8268801be0b26006f81bc801be0962006f82b6801be06da006f821e801be0866006f82b4801be0ace) (ReplayFast.packedGroup 2 0xdf037f0037c182400df04d10037c164c00df03790037c12c400df056d0037c0db400df043d0037c10cc00df05690037c159c00df05970037c165400df06190037c104c00df04150037c17b400df04250037c10b400df04390037c110c00df044b0037c115400df))))
def a3 : List (Nat × Nat) := [(55,0x5f02bc13c09304001fc07c01e), (58,0x2f810107882f013c09304001e80d801e), (60,0xde06c50bf024c10007f03d01b809e03e), (63,0x3a817c09e04981fc0f601e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4150055c17b4015704250055c10b4015704390055c110c0157044b0055c1154015704610055c11b4015704790055c120c0157048b0055c16ec015704930055c127c015704a90055c12dc015706610055c1334015704db0055c19dc015706990055c0d24015706a70055c0d2c015705750055c15cc0157056f0055c0dcc0157006f0055c0904015703170055c08f4015701e50055c0b6c015702130055c079c0157026f0055c0894015702fd02e24029e06e200a7818f8029e0cee00a782cc8029e070600a7827c8029e0ba600a7827a8029e09da00a781bf8029e06fa00a7826a8029e0b2600a781bc8029e096200a782b68029e06da00a7821e8029e086600a782b48029e0ace00a782cb8029e0b2a00a7830c8029e082600a7820a8029e0bda00a782128029e085a00a7821c8029e088600a782258029e08aa00a782308029e08da00a7823c8029e090600a782458029e0b7600a782498029e093e00a782548029e096e00a783308029e099a00a7826d8029e09ca00a782a18029e09ba00a7832b8029e0b7e00a781aa8029e09c200a782748029e09e600a7827d8029e09fe00a782818029e0bb200a7802c8029e0a0a00a783238029e0d3200a781a48029e069600a782eb8029e0baa00a7803f8029e041600a780e18029e0c8200a781b08029e05e600a781788029e060200a7817f8029e05f600a7817e8029e068200a781bd8029e070200a782808029e09fa00a7807d8029e026e00a782f28029e031e05da803fc0dc400ff0599003fc0dfc00ff037d003fc135400ff0593003fc0de400ff04b1003fc15b400ff036d003fc10f400ff0433003fc15a400ff0567003fc165c00ff0595003fc186400ff0413003fc105400ff05ed003fc109400ff042d003fc10e400ff0443003fc112c00ff0455003fc118400ff046d003fc11e400ff0483003fc122c00ff05bb003fc124c00ff049f003fc12a400ff04b7003fc198400ff04cd003fc136c00ff0677003fc1a6400ff034b003fc0d2400ff00b5003fc02c400ff0679003fc12e400ff04ad003fc128c00ff0499003fc129400ff0217003fc084c00ff0381003fc0dbc00ff0691003fc04dc00ff003b003fc053c00ff015d002a401d60aea007582b8801d606ea007580f5801d6058e022a8037c0dcc00df05990037c0dfc00df037d0037c135400df05930037c0de400df04b10037c15b400df036d0037c10f400df04330037c15a400df05670037c165c00df05950037c186400df04130037c105400df05ed0037c109400df042d0037c10e400df04430037c112c00df04550037c118400df046d0037c11e400df04830037c122c00df05bb0037c124c00df049f0037c12a400df04b70037c198400df04cd0037c136c00df06770037c1a6400df034b0037c15d400df05730037c0ddc00df02410037c08f400df02db0329401660b32005981bf8016606fa0059826a801660b26005981bc801660962005982b68016606da0059821e801660866005982b4801660ace005982cb801660b2a0059830c8016608260059820a801660bda0059821280166085a0059821c801660886005982258016608aa005982308016608da0059823c80166090600598245801660b760059824980166093e0059825480166096e0059833080166099a0059826d801660cee0059834c801660692005981a5801660cf20059825c80166095a0059825180166092e005982de80166091a005982438016608fa005982388016608ce00598239801660932005982528016607060059827c801660ba60059827a8016609c2005982778016609da00598272801660aea005982b88016600b2006f8058801be016a006f8053801be0156006f8057801be0d52006f81bb801be06ea006f822e801be0b42006f8273801be03d6006f8115801be0c52006f832b801be045e006f82d2801be0b7e006f8133801be04d2006f8119801be0462006f81aa801be0416006f8107801be06de006f8234801be0c8a006f8140801be0636006f80fc801be0c5e006f81b8801be0702006f809b801be0076006f8348801be029e006f80ae8015200b30599002cc0dfc00b3037d002cc135400b30593002cc0de400b304b1002cc15b400b3036d002cc10f400b30433002cc15a400b30567002cc165c00b30595002cc186400b30413002cc105400b305ed002cc109400b3042d002cc10e400b30443002cc112c00b30455002cc118400b3046d002cc11e400b30483002cc122c00b305bb002cc124c00b3049f002cc12a400b304b7002cc198400b304cd002cc136c00b30677002cc1a6400b30349002cc0d2c00b30679002cc12e400b304ad002cc128c00b30497002cc16f400b3048d002cc121c00b3047d002cc11c400b30465002cc116400b3044f002cc111400b3043b002cc10bc00b30427002cc108400b3041f002cc119c00b30499002cc129400b30383002cc13e400b305d3002cc138400b304e9002cc13dc00b304f5002cc13bc00b304ed002cc139400b30609002cc134400b300590037c137400df059f0037c195c00df04e70037c16fc00df03550037c191400df007f0037c01e400df019b0037c069400df01a90037c01bc00eb045d003ac19bc00eb0637003ac0dc400eb0093003ac13c400eb064d003ac19ac00eb021d003ac030c00eb0695003ac01b400eb036f003ac0a9400eb062f003ac0af400eb0265003ac0cdc00e900c382cc8030e06fe00c381be8030e09aa00c382c98030e06f200c382588030e0ada00c381b68030e087a00c382198030e0ad200c382b38030e0b2e00c382ca8030e0c3200c382098030e082a00c382f68030e084a00c382168030e087200c382218030e089600c3822a8030e08c200c382368030e08f200c382418030e091600c382dd8030e092600c3824f8030e095200c3825b8030e0cc200c382668030e09b600c3833b8030e0d3200c381a58030e0aea00c382b98030e063600c380278030e06ee00c38121808fa0127045d0049c0ce4012706910049c01c40127014f0049c157c0d29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf820a802be0bda00af8212802be085a00af821c802be088600af8225802be08aa00af8230802be08da00af823c802be090600af8245802be0b7600af8249802be093e00af8254802be096e00af8330802be099a00af826d802be09c200af8274802be09e600af827d802be09fe00af82eb802be0a0200af833b802be0c8e00af834c802be069200af833c802be097200af8256802be094600af824c802be094a00af81a0802be05de00af82ed802be0c5e00af80c7802be070200af834881792015703770055c16640157037f0055c0df4015704d50055c164c015703790055c12c40157056d0055c0db40157043d0055c10cc015705690055c159c015705970055c1654015706190055c104c0157) (ReplayFast.packedGroup 2 0x64c0d240193034b0064c15d4019305730064c0bd401930265011e402be0b3200af81c1802be09f200af81bf802be06fa00af826a802be0b2600af81bc802be096200af82b6802be06da00af821e802be086600af82b4802be0ace00af82cb802be0b2a00af830c802be0826))))
def a4 : List (Nat × Nat) := [(44,0x17c09e04982000fe01e), (55,0x7f82f814809e04980e806801e), (58,0x7f839c17c0af04f024c06c01e), (63,0x5882bc15809e04982000dc06b01f80d405401e), (73,0x556295893049022e0b804b819e0ae04982000e206e035813c08203e), (83,0x1ec0be05782b014c09e04982000dc06b01f80d405401e), (85,0xff05f02bc15809e04980e806801e), (87,0x7f83f01f60f7074034016009e04982000f206e03600d405a01e), (97,0x5f02b413c09303580bc05601e), (100,0x3820ff07d03b81bc0be05d824c0fc03a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770057c083c015f01ef0057c028c015f03190057c0ce4015f06910057c0dd4015f02c50057c13f4015f06a50057c0474015f049b0057c0534015f05770057c0594015f048f0057c0334023500a782cc8029e0ada00a783238029e0cba00a783318029e08ba00a782788029e05fe00a7810b8029e0cea00a780f78029e0c8200a782d780bd200af0677002bc166400af056d002bc0dfc00af0383002bc13e400af037d002bc135400af0593002bc0de400af04b1002bc0db400af043d002bc10cc00af0569002bc159c00af0597002bc165400af0619002bc104c00af0415002bc17b400af0425002bc10b400af0439002bc110c00af044b002bc115400af0461002bc11b400af0479002bc120c00af048b002bc16ec00af0493002bc127c00af04a9002bc12dc00af0661002bc133400af04db002bc138400af04e9002bc13cc00af04fb002bc13fc00af0503002bc176400af0059002bc141400af0647002bc1a6400af034b002bc19e400af04b9002bc12b400af04a3002bc125c00af05bd002bc123400af0487002bc11f400af0471002bc119c00af05d3002bc13dc00af04f5002bc13bc00af04ed002bc139400af0543002bc137400af0657002bc16fc00af0355002bc015c014f065d0053c198c014f045d0053c13c4014f02ff0053c1934014f02170053c19d4014f062f0053c1904014f05a501794015e0cee005782cc8015e07060057827c8015e0ba60057827a8015e09da005781bf8015e06fa0057826a8015e0b26005781bc8015e0962005782b68015e06da0057821e8015e0866005782b48015e0ace005782cb8015e0b2a0057830c8015e08260057820a8015e0bda005782128015e085a0057821c8015e0886005782258015e08aa005782308015e08da0057823c8015e0906005782458015e0b76005782498015e093e005782548015e096e005783308015e099a0057826d8015e09ca005782a18015e09ba0057832b8015e0b7e005781aa8015e0d32005781a58015e06920057805a8015e09c2005782748015e09e60057827d8015e09fe005782818015e0bb20057802c8015e0a0a005783238015e0cf20057825c8015e095a005782518015e092e005782de8015e091a005782438015e08fa005782388015e08ca0057822c8015e089e005782228015e0876005782178015e084e005782108015e083e005782338015e08e6005782eb8015e0baa005782ba8015e0ae6005782b88015e00ae00a7822e8029e014a00a783378029e015200a781bb8029e06ea00a781638029e0c5600a781158029e014e00af8133802be04c200af8134802be046e00af8118802be063200af82d3802be068200af816d802be047e00af8179802be09fa00af8234802be0a0200af818d802be04fe00af802f802be0c5e00af80c6802be070200af80998176a00af0599002bc0e0c00af04f9002bc174c00af04f5002bc13b400af037f002bc0df400af04d5002bc164c00af0379002bc12c400af056d002bc0db400af043d002bc10cc00af0569002bc159c00af0597002bc165400af0619002bc104c00af0415002bc17b400af0425002bc10b400af0439002bc110c00af044b002bc115400af0461002bc11b400af0479002bc120c00af048b002bc16ec00af0493002bc127c00af04a9002bc12dc00af0661002bc133400af04db002bc139400af0543002bc137400af0677002bc138400af04e9002bc13cc00af04fb002bc13fc00af0503002bc176400af0059002bc141400af0647002bc1a6400af0349002bc0d2c00af0575002bc15cc00af031f002bc01d400af00a3002bc0ddc00af007f002bc015c015f031b0057c08fc015f02650057c098c015f020d0057c083c015f06410057c16ac05e5007f82ba801fe0ae6007f80fc801fe0486023e802bc166400af037f002bc0df400af04d5002bc164c00af0379002bc12c400af056d002bc0db400af043d002bc10cc00af0569002bc159c00af0597002bc165400af0619002bc104c00af0415002bc17b400af0425002bc10b400af0439002bc110c00af044b002bc115400af0461002bc11b400af0479002bc120c00af048b002bc16ec00af0493002bc127c00af04a9002bc12dc00af0661002bc133400af04db002bc19dc00af0699002bc0d2400af0383002bc13e400af04e1002bc13a400af04f3002bc13ec00af04ff002bc140c00af05d9002bc016400af0505002bc174c00af04f5002bc13b400af04e5002bc150c00af04dd002bc01d400af00a3002bc0ddc00af0657002bc16fc00af0355002bc152c00af034b002bc02d400af00b3002bc02c400af0647002bc19e400af04b9002bc12b400af04a3002bc126400af04a5002bc175c00af0371002bc02ac00af007f002bc0c6400af01e9002bc16ac00af036f002bc00ec00af00a7002bc0d0400af02db002bc140400af0139002bc015400af00570057c04bc015f00470057c0124015f012d0057c14ac015f00d90057c123c015f0577024d4029e069200a781a58029e0aea00a782b98029e05ee00a78132808f200ff0599003fc0e0c00ff04f9003fc0dfc00ff037d003fc135400ff0593003fc0de400ff04b1003fc15b400ff036d003fc10f400ff0433003fc15a400ff0567003fc165c00ff0595003fc186400ff0413003fc105400ff05ed003fc109400ff042d003fc10e400ff0443003fc112c00ff0455003fc118400ff046d003fc11e400ff0483003fc122c00ff05bb003fc124c00ff049f003fc12a400ff04b7003fc198400ff04cd003fc136c00ff04e1003fc13a400ff04f3003fc13ec00ff04ff003fc140c00ff05d9003fc016400ff0505003fc19dc00ff0699003fc0d2400ff05d3003fc13d400ff04ed003fc139400ff0543003fc137400ff0075003fc028c00ff00ab003fc01fc014f03710053c0ddc014f031f0053c195c014f05bf0053c0d54014f06470053c175c014f05d50053c029c015f020b0057c1694015f02c30057c1904015f02810057c13f4015f00c90057c0b6c015f00af007ac04e40a01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4430057c112c015f04550057c1184015f046d0057c11e4015f04830057c122c015f05bb0057c124c015f049f0057c12a4015f04b70057c1984015f04cd0057c136c015f04e50057c1384015f04ef0057c13a4015f04f70057c19dc015f06790057c12e4015f04ad0057c128c015f04970057c16f4015f048d0057c121c015f047d0057c11c4015f04670057c1a64015f034b0057c0164015f04f30057c13ec015f04ff0057c140c015f05d90057c1414015f00570057c139c015f04990057c167c015f04dd0057c1a6c015f05bf0057c0d54015f00a70057c0d24015f00b70057c02d4015f00b10057c191c015f04a50057c1754015f02f30057c0bd4015f033d0057c0b74015f05b70057c16bc015f) (ReplayFast.packedGroup 2 0x15f031f0057c0dfc015f05990057c0e0c015f04f90057c174c015f04f50057c13b4015f037d0057c1354015f05930057c0de4015f04b10057c15b4015f036d0057c10f4015f04330057c15a4015f05670057c165c015f05950057c1864015f04130057c1054015f05ed0057c1094015f042d0057c10e4015f))))
def a5 : List (Nat × Nat) := [(43,0x2f813c09304001ac07e01e), (63,0x30417c0bb05782b412603a), (83,0x4e026a13308b81fe0eb072033c1820be04981f80de04f), (87,0x2000de05f02c015e09e049820007e01e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x383002bc13e400af037d002bc135400af0593002bc0de400af04b1002bc0db400af043d002bc10cc00af0569002bc159c00af0597002bc165400af0619002bc104c00af0415002bc17b400af0425002bc10b400af0439002bc110c00af044b002bc115400af0461002bc11b400af0479002bc120c00af048b002bc16ec00af0493002bc127c00af04a9002bc12dc00af0661002bc133400af04db002bc138400af04e9002bc13cc00af04fb002bc13fc00af0503002bc176400af0059002bc141400af0647002bc1a6400af0349002bc0d2c00af0679002bc12e400af04ad002bc128c00af0497002bc16f400af048d002bc121c00af047d002bc11c400af0465002bc116400af044f002bc111400af043b002bc10bc00af0427002bc108400af041f002bc119c00af0499002bc129400af05d3002bc13dc00af04f5002bc13bc00af04ed002bc139400af0575002bc15cc00af00b5002bc02dc00af0057002fc139c00bf059f002fc137400bf069b002fc16fc00bf0355002fc029c00bf00b3002fc028c00bf045d002fc029400bf066f002fc0ddc00bf06a3002fc0b7400bf0261002fc098c00bf0243002fc170400bf0041002fc0dc400bf031b002fc16cc00bf005f0057c07bc015f015f004a4028e0b3200a381c18028e09f200a381bf8028e06fa00a3826a8028e0b2600a381bc8028e096200a382b68028e06da00a3821e8028e086600a382b48028e0ace00a382cb8028e0b2a00a3830c8028e082600a3820a8028e0bda00a382128028e085a00a3821c8028e088600a382258028e08aa00a382308028e08da00a3823c8028e090600a382458028e0b7600a382498028e093e00a382548028e096e00a383308028e099a00a3826d8028e09c200a382748028e09e600a3827d8028e09fe00a382818028e0bb200a3802c8028e0a0a00a3833b8028e0d3200a381a58028e069200a3805a8028e016e00a382e98028e09ea00a382768028e09ca00a382778028e00ae00a382738028e0b3e00a3826e8028e09ee00a3833c8028e097200a382568028e094600a3824b8028e0b7a00a382468028e090e00a3823e8028e08e200a382338028e093200a3834d8028e0b7e00a381aa8028e014e00a380598028e014600ae8059c19dc0167056d0059c0db40167043d0059c10cc016705690059c159c016705970059c1654016706190059c104c016704150059c17b4016704250059c10b4016704390059c110c0167044b0059c1154016704610059c11b4016704790059c120c0167048b0059c16ec016705930059c0de4016704b10059c0dfc016706790059c12e4016704ad0059c128c016704990059c1a6c016705bf0059c0d54016705990059c0df4016704d50059c124c0167049f0059c12a4016704b70059c1984016704cd0059c136c016706990059c0d24016706a70059c0d2c016704970059c16f40167048d0059c121c0167047d0059c11c4016704650059c11640167044f0059c11140167043b0059c10c4016704a50059c0e0c016704f90059c1384016704e90059c13cc016704fb0059c13fc016705d70059c1754016706090059c1344016705730059c15bc016703010059c0bfc016702650059c0bec016702fd0059c0dec016703810059c1404016704fd0059c1a7c016706910059c04740167014d0059c058c016701150059c0cc4016701090059c0744085500a381bf8028e0b3200a381c18028e09f200a382e98028e09ea00a382768028e06fa00a3826a8028e0b2600a381bc8028e096200a382b68028e06da00a3821e8028e086600a382b48028e0ace00a382cb8028e0b2a00a3830c8028e082600a3820a8028e0bda00a382128028e085a00a3821c8028e088600a382258028e08aa00a382308028e08da00a3823c8028e090600a382458028e0b7600a382498028e093e00a382548028e096e00a383308028e099a00a3826d8028e09ca00a382708028e09de00a382748028e09ee00a3833b8028e0cf200a3825c8028e095a00a382518028e092e00a382de8028e091a00a382438028e08fa00a382388028e08ce00a3834c8028e069600a3802c8028e09e600a3827d8028e09fe00a382818028e0bb200a382828028e00ae00a382738028e093200a382cf8028e09ba00a3834d8028e0b7e00a381aa8028e014e00a381a48028e016a00a380598028e0d4e00a382528028e0aea00a382b88028e0ade00a381318028e04ce00a381088028e042e00a3810a8028e042600a381228028e06e200a381c08028e06c200a381b78028e014600c9804a80326024200c981ba8032602b600c9811780326063200c9802280326061600c9800080326039a03668057c0c7c015f037f0057c1664015f03830057c13e4015f05d30057c13d4015f04ed0057c0df4015f04d50057c164c015f03790057c12c4015f056d0057c0db4015f043d0057c10cc015f05690057c159c015f05970057c1654015f06190057c104c015f04150057c17b4015f04250057c10b4015f04390057c110c015f044b0057c1154015f04610057c11b4015f04790057c120c015f048b0057c16ec015f04930057c127c015f04a90057c12dc015f06610057c1334015f04db0057c1394015f04e10057c13bc015f04e90057c13dc015f06770057c19e4015f04b90057c12b4015f04a30057c125c015f05bd0057c1234015f04870057c11f4015f04710057c119c015f06990057c0d2c015f00590057c13cc015f04fb0057c13fc015f05030057c1764015f05050057c015c015f04e70057c1264015f059f0057c1374015f069b0057c16fc015f03550057c029c015f03490057c02dc015f00b50057c191c015f06a70057c1294015f05d50057c15c4015f056f0057c02bc019303330064c1904019302990064c19d40193020b0064c08340193037b0064c0e04019305b70064c07f4019301fb0064c1a44019302f70064c0ddc019303710064c028c019300950064c0dd4019301630064c08a4019302c50064c1844019304fd0064c0cbc019301030064c072c06cd) (ReplayFast.packedGroup 4 0x46d0051c11e4014704830051c122c014705bb0051c124c0147049f0051c12a4014704b70051c1984014704cd0051c136c014706770051c1a64014703490051c01c4014700570051c0e0c014704f90051c1384014704e90051c13cc014704fb0051c13fc014705030051c1764014700590051c14140147034b0051c1194014704590051c113c014704450051c10ec0147042f0051c109c014704210051c107c014704990051c174c014704f50051c13bc014704ed0051c13940147059f0051c13740147069b0051c16fc014703550051c017c0147015f0051c1a540147068b0051c19b4014700410051c09840d45005f833b8017e0ada005f81b68017e087a005f82198017e0ad2005f82b38017e0b2e005f82ca8017e0c32005f82098017e082a005f82f68017e084a005f82168017e0872005f82218017e0896005f822a8017e08c2005f82368017e08f2005f82418017e0916005f82dd8017e0926005f82c98017e06f2005f82588017e06fe005f833c8017e0972005f82568017e094a005f82518017e0932005f83488017e0672005f82cc8017e06fa005f826a8017e093e005f82548017e096e005f83308017e099a005f826d8017e0d32005f81a48017e0d4e005f81a58017e029a005f80a78017e012a005f808f8017e0242005f808e8017e06e2005f82478017e06de005f81c28017e0aee005f811d8017e0936005f81378017e027a005f812480e1a00af0677002bc166400af056d002bc0dfc00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5970051c1654014706190051c104c014704150051c17b4014704250051c10b4014704390051c110c0147044b0051c1154014705930051c0de4014704b10051c0dfc014706790051c12e4014704ad0051c128c014704970051c16f40147048d0051c121c0147047d0051c11c4014704670051c1174014705990051c0df4014704d50051c11840147) (ReplayFast.packedGroup 0 0x147056d0051c0db40147043d0051c10cc014705690051c159c0147))))
def a6 : List (Nat × Nat) := [(43,0x17c09e049820007e01e), (47,0xb8040017c0b004f024c100071037019c06001e), (81,0x4001d60be05802b813c09304001c40dc01e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4330037c15a400df05670037c165c00df05950037c186400df04130037c105400df05ed0037c109400df042d0037c10e400df04430037c112c00df04550037c118400df046d0037c11e400df04830037c122c00df05bb0037c124c00df049f0037c12a400df04b70037c198400df04cd0037c136c00df06770037c1a6400df034b0037c19e400df04b90037c12b400df04a30037c126400df04a50037c086400df021d0037c0dbc00df03810037c048400df069100a6401b60cae006d834d8137200d7056d0035c0db400d7043d0035c10cc00d705690035c159c00d705970035c165400d706190035c104c00d704150035c17b400d704250035c10b400d704390035c110c00d7044b0035c115400d705930035c0de400d704b10035c0dfc00d706790035c12e400d704ad0035c128c00d704970035c16f400d7048d0035c121c00d7047d0035c11c400d704670035c117400d706770035c166400d703830035c13e400d7037d0035c135400d704610035c11b400d704790035c120c00d7048b0035c16ec00d704930035c127c00d704a90035c12dc00d706610035c133400d704db0035c138400d704e90035c13cc00d704fb0035c13fc00d705030035c176400d700590035c141400d706470035c1a6400d703490035c174c00d704f70035c028c00d704f10035c07bc00d7064d0035c18bc00d7006f0035c01b400d7006b0053c0dbc014f03710053c0a94014f02af02fb401be0cee006f82cc801be0ada006f81bf801be0706006f827c801be06fa006f826a801be0b26006f81bc801be0962006f81b6801be087a006f8219801be0ad2006f82b3801be0b2e006f82ca801be0c32006f8209801be082a006f82f6801be084a006f8216801be0872006f8221801be0896006f822a801be08c2006f8236801be08f2006f8241801be0916006f82dd801be0926006f824f801be0952006f825b801be0cc2006f8266801be09b6006f8270801be09d2006f8279801be09f6006f827f801be0a06006f82ec801be00b2006f8282801be0c8e006f82e9801be09ee006f8051801be09e2006f8326801be0c5e006f80f7801be00ae006f834c801be0692006f81a5801be0cf2006f825c801be095a006f8251801be092e006f82de801be091a006f8243801be08fa006f8238801be08ca006f822c801be089e006f8222801be0876006f8217801be084e006f8210801be083e006f8214801be08ce006f82eb801be0baa006f827a801be09da006f8272801be0aea006f82b8801be00de00a782cf8029e0d3a00a783348029e0b5e00a782d88029e055e00a781558029e09ba00a782bd8029e09fa00a7817b8029e05ea00a781b88029e0a0200a781538029e0b0200a7819e8029e059600a783208029e053200a780508029e06de00a783338029e064a00a781178029e046a00a781458029e06f600a7814d8029e012200a782118029e019600a7801b8031a00df037f0037c166400df03830037c13e400df05d30037c0df400df04d50037c164c00df03790037c12c400df056d0037c0db400df043d0037c10cc00df05690037c159c00df05970037c165400df06190037c104c00df04150037c17b400df04250037c10b400df04390037c110c00df044b0037c115400df04610037c11b400df04790037c120c00df048b0037c16ec00df04930037c127c00df04a90037c12dc00df06610037c133400df04db0037c138400df04e90037c13dc00df06770037c13cc00df04fb0037c13fc00df05030037c176400df00590037c141400df06470037c028c00df01ef0037c0cdc00df04f10037c193400df062f0037c19e400df04b90037c12b400df04a30037c125c00df05bd0037c123400df04870037c11f400df04710037c119c00df045d0037c015c00df06990037c0d2400df05d70037c175400df04f50037c13bc00df05a10037c139c00df06570037c19ec00df02a10037c169400df05bf0037c15ec00df04fd0037c0bdc00df03550037c0ad400df02b70037c0d0400df02e10037c029400df05010037c0dc400df03290037c01a400df018d0037c028400df004d0037c015400df05db0037c0c5c00dd00a382b68028e06da00a3821e8028e086600a382b48028e0ace00a382cb8028e0b2a00a3830c8028e082600a3820a8028e0bda00a382128028e085a00a3821c8028e088600a382258028e08aa00a382c98028e06f200a382588028e06fe00a3833c8028e097200a382568028e094600a3824b8028e0b7a00a382468028e090e00a3823e8028e08e200a382338028e08ba00a3802b8028e0b3200a381be8028e09aa00a382308028e08da00a3823c8028e090600a382458028e0b7600a382498028e093e00a382548028e096e00a383308028e099a00a3826d8028e0cee00a3834c8028e069200a383538028e069600a3824c8028e094a00a381c18028e09f200a382e98028e09ea00a382708028e09de00a3819c8028e0d2200a380388028e014600a782d08029e09ce00a7832b8029e0b7e00a781aa8029e014a00a780af8029e029a00a780a78029e026600a7809b8029e026a00a781c38029e06e200a7824d8029e049200a782bb8029e04de00a782478029e024e00a780958029e070a00a7811d80dba014b05670052c165c014b05950052c1864014b04130052c1054014b056d0052c0db4014b043d0052c10cc014b05690052c17b4014b04250052c10b4014b04390052c110c014b044b0052c1154014b05930052c0de4014b04b10052c0dfc014b06790052c12e4014b04ad0052c128c014b04970052c16f4014b048d0052c121c014b047d0052c11c4014b04670052c1174014b04650052c1164014b044f0052c1114014b043b0052c10bc014b04270052c1084014b041f0052c19bc014b05990052c0df4014b04d50052c1184014b046d0052c11e4014b04830052c122c014b05bb0052c124c014b049f0052c12a4014b04b70052c1984014b04cd0052c136c014b06770052c1a64014b03490052c1a54014b06370052c030c06e1) (ReplayFast.packedGroup 4 0x382548000e096e000383308000e099a0003826d8000e0cee0003834c8000e0692000381a58000e07060003827c8000e0ba60003827a8000e09da000382728000e09c2000382778000e0cf20003825c8000e095a000382518000e092e000382de8000e091a000382438000e08fa000382388000e08ce0003822e8000e0932000380368000e0b7e000381aa8000e0cba000380358000e04ce000381318000e0642000382328000e08b2000382278000e088a0003821d8000e085e000382138000e08420003820f8000e0cde0003802b8000e09d2000382798000e09f60003827f8000e0a06000382ec8000e00b2000382828000e0c8e000383538000e0852000382528000e09ee000382fb8000e09ba000381228000e0082000383458000e00c6000380338000e00d2000380af8000e00de000381b88000e012a0003804b8000e0096000382788000e0c9a000381108000e0446000381b78000e06c2000380518000e0582000380538000e066a00028053c03e4014f00f30053c123c014f0577024d4000e04ce000381908000e014e000382bb8000e091e00038001802be008a00af805f8005a014f05930053c15c4014f056f0053c159c014f057b0053c126c014f05850053c1624014f000d0053c073c014f00190053c00d4084500a3819b8028e055a00a380288028e001a049a8037c0c8400df05990037c0dfc00df037d0037c135400df05930037c0de400df04b10037c15b400df036d0037c10f400df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x381bf8000e06fa0003826a8000e0b26000381bc8000e0962000382b68000e06da0003821e8000e0866000382b48000e0ace000382cb8000e0b2a0003830c8000e08260003820a8000e0bda000382128000e085a0003821c8000e0886000382258000e08aa000382308000e08da0003823c8000e0906000382458000e0b76000382498000e093e) (ReplayFast.packedGroup 0 0xe0b32))))
def a7 : List (Nat × Nat) := [(1,0x80039817c0ae04f024c10001e), (53,0x10005f02c015c09e04982000dc01e), (54,0x133092038e0cf), (82,0x4b817c0ae04f024c0dc06b02780f806001e), (83,0x24c124014409e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5690020c159c008305970020c1654008306190020c104c008304150020c17b4008304250020c10b4008304390020c110c0083044b0020c1154008304610020c11b4008304790020c120c0083048b0020c16ec008304930020c127c008304a90020c12dc008306610020c1334008304db0020c1394008304e10020c13bc008306770020c19e4008304b90020c12b4008304a30020c12640083006d0020c16fc008303550020c198c008300030020c13a4008304f30020c13ec008304ff0020c140c008305d90020c0164008305050020c1a640083034b0020c1294008300950020c0474008303710020c0e14008302110020c0bf400bd0003802b8000e0b32000381c18000e09f2000381bf8000e06fa0003826a8000e0b26000381bc8000e0962000382b68000e06da0003821e8000e0866000382b48000e0ace000382cb8000e0b2a0003830c8000e08260003820a8000e0bda000382128000e085a0003821c8000e0886000382258000e08aa000382308000e08da0003823c8000e0906000382458000e0b76000382498000e093e000382548000e096e000383308000e099a0003826d8000e09c2000382748000e09e60003827d8000e09fe000382818000e0bb20003802c8000e0a0a000382e98000e09ea000382768000e09ca0003833b8000e0cf20003825c8000e095a000382518000e0932000380368000e0b7e000381aa8000e0d32000381a48000e06960003824b8000e0b7a000382468000e090e0003823e8000e08e2000382328000e08b2000382278000e088a0003821d8000e085e000382138000e08420003820f8000e08ce000382528000e0baa000382778000e08ba0003832e8000e00060041817f8010604d20041817e8010607020041827e801060d22004180388010600d600418273801060b3e0041826e80106008200a3808e8028e0d1600a380af8053200d7056d0035c0db400d7043d0035c10cc00d705690035c159c00d705970035c165400d706190035c104c00d704150035c17b400d704250035c10b400d704390035c110c00d7044b0035c115400d705930035c0de400d704b10035c0dfc00d706790035c12e400d704ad0035c128c00d704970035c16f400d7048d0035c121c00d7047d0035c11c400d704670035c117400d705990035c0df400d704d50035c118400d7046d0035c11e400d704830035c122c00d705bb0035c124c00d7049f0035c12a400d704b70035c198400d704cd0035c136c00d706770035c1a6400d703490035c0d2c00d703830035c13e400d704e10035c13a400d704f30035c13ec00d704ff0035c140c00d705d90035c016400d705050035c000c00d702ff0035c0e0400d700710035c129400d704990035c1a4400d705d70035c0bec00d705010035c174c00d704f50035c13b400d704e50035c13bc00d7006d0035c16fc00d703550035c197400d700570035c029400d701330035c057c029d000382cc8000e07060003827c8000e0ba60003827a8000e09da000381bf8000e06fa0003826a8000e0b26000381bc8000e0962000382b68000e06da0003821e8000e0866000382b48000e0ace000382cb8000e0b2a0003830c8000e08260003820a8000e0bda000382128000e085a0003821c8000e0886000382258000e08aa000382308000e08da0003823c8000e0906000382458000e0b76000382498000e093e000382548000e096e000383308000e099a0003826d8000e09ca000382708000e09de0003833c8000e0972000382568000e09460003824b8000e0b7a000382468000e090e0003823e8000e08e2000382338000e08ba0003833b8000e0932000380368000e0b7e000381aa8000e0cba0003802b8000e0d32000381a58000e094a000380358000e0642000380018028e0b3e00a382738028e014a00a380318028e02be00a38051802be06e200af810c802be043600af810e802be06de00af81b0802be070200af8053802be029a00af80a7802be025600af809a802be091e00af82bb8126a014705990051c0dfc0147037d0051c1354014705930051c0de4014704b10051c15b40147036d0051c10f4014704330051c15a4014705670051c165c014705950051c1864014704130051c1054014705ed0051c10940147042d0051c10e4014704430051c112c014704550051c11840147046d0051c11e4014704830051c122c014705bb0051c124c0147049f0051c12a4014704b70051c1984014704cd0051c136c014706770051c1a64014703490051c0d2c014702670051c098c014703210051c0e0c014704f90051c174c014704f50051c13b4014704e50051c1384014704ef0051c19e4014704b90051c12b4014704a30051c12640147006d0051c16fc014703550051c1974014704970051c16f40147048d0051c121c0147047d0051c11c4014704650051c11640147044f0051c11140147043b0051c10bc014704270051c10840147041f0051c19bc014704a50051c01bc014703610051c088c014703810051c1a440147013700a7401be0b32006f81c1801be09f2006f82e9801be09ea006f8276801be06fe006f81be801be09aa006f82c9801be06f2006f8258801be0ada006f81b6801be087a006f8219801be0ad2006f82b3801be0b2e006f82ca801be0c32006f8209801be082a006f82f6801be084a006f8216801be0872006f8221801be0896006f822a801be08c2006f8236801be08f2006f8241801be0916006f82dd801be0926006f824f801be0952006f825b801be0cc2006f8266801be09b6006f8272801be0cee006f833c801be0972006f8256801be0946006f824c801be00da006f82df801be06aa006f834c801be0692006f8353801be092e006f82de801be091a006f8243801be08fa006f8238801be08ca006f822c801be089e006f8222801be0876006f8218801be094a006f82b8801be0ade006f8188801be014e006f8005801be0032006f800d801be006a006f8185801be039a03668005c15cc0017056f0005c0c340017000b0037c074c0855) (ReplayFast.packedGroup 3 0x418281801060bb20041802c801060a0a004182e98010609ea004182768010609ca0041833b801060cf20041825c80106095a0041825180106093200418036801060b7e004181aa801060d32004181a4801060d4e004181a580106094a004182778010607020041833180106029a004180a7801060082005f826e8017e0b3e005f82738017e0266005f809b8017e026a005f81c38017e06e2005f824d8017e0492005f817d8017e0422005f82bb8017e04de005f82478017e0256005f80938017e06de005f811d80e12008305990020c0e0c008304f90020c174c008304f50020c13b40083037f0020c0df4008304d50020c164c008303790020c12c40083056d0020c0db40083043d0020c10cc0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4182b4801060ace004182cb801060b2a0041830c8010608260041820a801060bda0041821280106085a0041821c801060886004182258010608aa004182308010608da0041823c80106090600418245801060b760041824980106093e0041825480106096e0041833080106099a0041826d8010609c2004182748010609e60041827d8010609fe) (ReplayFast.packedGroup 1 0x418001801060b32004181c18010609f2004181bf8010606fa0041826a801060b26004181bc801060962004182b68010606da0041821e801060866))))
def a8 : List (Nat × Nat) := [(1,0x17c0ae04f024c10001e), (5,0x8701780a004980b402200d), (32,0x17007802f813c093040014006001e), (55,0x2200bc05c0278126030016807802200e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f90006c174c001b04f50006c13b4001b037f0006c0df4001b04d50006c164c001b03790006c12c4001b056d0006c0db4001b043d0006c10cc001b05690006c159c001b05970006c1654001b06190006c104c001b04150006c17b4001b04250006c10b4001b04390006c110c001b044b0006c1154001b04610006c11b4001b04790006c120c001b048b0006c16ec001b04930006c127c001b04a90006c12dc001b06610006c1334001b04db0006c1394001b06770006c19e4001b04b90006c12b4001b04a30006c1264001b006d0006c16fc001b03550006c1a64001b03490006c0d2c001b04970006c16f4001b048d0006c121c001b047d0006c11c4001b04650006c1164001b044f0006c1114001b043b0006c10bc001b04270006c1084001b041f0006c15ac001b02630006c099c001b02110006c0854001b03710006c0d84001b006f0006c003c001b00110006c106c001b04170006c10740831000782cc8001e07060007827c8001e0ba60007827a8001e09da000781bf8001e06fa0007826a8001e0b26000781bc8001e0962000782b68001e06da0007821e8001e0866000782b48001e0ace000782cb8001e0b2a0007830c8001e08260007820a8001e0bda000782128001e085a0007821c8001e0886000782258001e08aa000782308001e08da0007823c8001e0906000782458001e0b76000782498001e093e000782548001e096e000783308001e099a0007826d8001e09ca0007826e8001e0bee000780c78001e02ba000782708001e09d20007827b8001e0cee0007802c8001e09e60007827d8001e09fe000782818001e0bb2000782828001e00060007802f8001e0702000783238001e0d32000781a48001e0d4e000781a58001e0cf20007825c8001e095a000782518001e0932000782528001e0bae000783048001e09a6000780048001e067a0007800380036066a000d808e80036023e000d809080036070a000d82478003606de000d82bb800360476000d824d8003604de000d819580036001a0025817a800960c62002581a0800960a020025809e8009603120025819880096020e0025831f8132a001b00030006c0c7c001b06770006c1664001b056d0006c0dfc001b03830006c13e4001b037d0006c1354001b05930006c0de4001b04b10006c0db4001b043d0006c10cc001b05690006c159c001b05970006c1654001b06190006c104c001b04150006c17b4001b04250006c10b4001b04390006c110c001b044b0006c1154001b04610006c11b4001b04790006c120c001b048b0006c16ec001b04930006c127c001b04a90006c12dc001b06610006c1334001b04db0006c1384001b04e90006c13cc001b04fb0006c13fc001b05030006c1764001b00590006c1414001b06470006c174c001b04f50006c13b4001b04e50006c19e4001b04b90006c12b4001b04a30006c1264001b006d0006c16fc001b03550006c1a64001b03490006c1a9c001b04f70006c1904001b027f0006c0834001b031b0006c07ec001b03710006c192c001b00510006c0c34001b000d0012c072406c10009818f8002605ee00098179800260b6e0009832080832000f05990003c0e0c000f04f90003c174c000f04f50003c13b4000f037f0003c0df4000f04d50003c164c000f03790003c12c4000f056d0003c0db4000f043d0003c10cc000f05690003c159c000f05970003c1654000f06190003c104c000f04150003c17b4000f04250003c10b4000f04390003c110c000f044b0003c1154000f04610003c11b4000f04790003c120c000f048b0003c16ec000f04930003c127c000f04a90003c12dc000f06610003c1334000f04db0003c1394000f04dd0003c17dc000f01650003c055c000f04e10003c13bc000f06770003c19e4000f04b90003c12b4000f04a30003c1264000f006d0003c16fc000f03550003c13a4000f04f70003c0164000f04f30003c13ec000f04ff0003c140c000f05d90003c1414000f00030003c017c000f03810003c198c000f031f0003c191c000f04970003c16f4000f048d0003c121c000f047d0003c11c4000f04650003c1164000f044f0003c1114000f043b0003c10bc000f04270003c1084000f041f0003c1294000f06090003c1344000f056b0003c01ac000f06410003c082c000f020d0003c0c64000f031b0003c07f4000f01fb0003c046c000f03770003c0dc4000f00d30003c182c000f00e70003c03a4000f00cd0003c105c000f04bb0003c123c000f04190003c1304000f05770003c1074000f04c90003c126c000f041b0003c130c000f00090003c0094000d006b82cc801ae0706006b827c801ae0ba6006b827a801ae09da006b81bf801ae06fa006b826a801ae0b26006b81bc801ae0962006b82b6801ae06da006b821e801ae0866006b82b4801ae0ace006b82cb801ae0b2a006b830c801ae0826006b820a801ae0bda006b8212801ae085a006b821c801ae0886006b8225801ae08aa006b8230801ae08da006b823c801ae0906006b8245801ae0b76006b8249801ae093e006b8254801ae096e006b8330801ae099a006b826d801ae09ca006b826e801ae0bee006b80c7801ae02ca006b8270801ae09de006b833b801ae0cf2006b825c801ae095a006b8251801ae0932006b8036801ae0b7e006b81aa801ae09d2006b827b801ae00b2006b8279801ae09f6006b827f801ae0a06006b82ec801ae0a0a006b8001801ae00be006b81c0801ae0cc6006b818f801ae0c8e006b834c801ae0692006b8252801ae0bae006b8304801ae09a2006b817a801ae0c62006b81a0801ae05ba006b82db801ae0a02006b81bb801ae041e006b804d801ae0632006b808d801ae0c16006b8066801ae0976006b8247801ae0982006b82bb801ae0992006b824d801ae0bd204c2802fc166400bf056d002fc191c00bf0699002fc0d2c00bf0593002fc159c00bf0339002fc0bfc00bf064d002fc085c00bf0675002fc18bc00bf01ef002fc190400bf02f3002fc0bd400bf05a5002fc16bc0bed) (ReplayFast.packedGroup 3 0x4790008c120c0023048b0008c16ec002304930008c127c002304a90008c12dc002306610008c1334002304db0008c1394002306770008c19e4002304b90008c12b4002304a30008c12640023006d0008c16fc002303550008c1a64002303490008c1a9c002304970008c16f40023048d0008c121c0023047d0008c11c4002304650008c11640023044f0008c11140023043b0008c10bc002304270008c10840023041f0008c10c4002306090008c134c002303110008c002c0023000f0008c0064002300390008c00d4002300310008c132c002303670008c10ac002306270008c0a640c71000f82b58003e0ad2000f80078004600220025820d80096082e0025820e81062001b05990006c0e0c001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5990008c0e0c002304f90008c174c002304f50008c13b40023037f0008c0df4002304d50008c164c002303790008c12c40023056d0008c0db40023043d0008c10cc002305690008c159c002305970008c1654002306190008c104c002304150008c17b4002304250008c10b4002304390008c110c0023044b0008c1154002304610008c11b40023) (ReplayFast.packedGroup 0 0x23))))
def a9 : List (Nat × Nat) := [(3,0x2e210007302f816009e049820006001e), (4,0x2000ff07b03b81d60cf05f02c015e07e), (6,0x4401620af04f024c06001e), (7,0xaac52b049813c02200f), (8,0x4402000ff05e027812605001800b403c011), (47,0xe3227007f83c41c80cf05f02bc12607e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82198003e0ad2000f82b38003e0b2e000f82ca8003e0c32000f82098003e082a000f82f68003e084a000f82168003e0872000f82218003e0896000f822a8003e08c2000f82368003e08f2000f82418003e0916000f82dd8003e0926000f824f8003e0952000f825b8003e0cc2000f82668003e09b6000f82728003e0cee000f833c8003e0972000f82568003e0946000f824c8003e00da000f82df8003e06aa000f834c8003e0692000f83538003e092e000f82de8003e091a000f82438003e08fa000f82388003e08ca000f822c8003e089e000f82228003e0876000f82178003e084e000f82108003e083e000f82b88003e0ade000f81888003e001e0025800c80096002e002580638009606160025804580096039a0366800cc16640033037f000cc0df4003304d5000cc164c00330379000cc12c40033056d000cc0db40033043d000cc10cc00330569000cc159c00330597000cc165400330619000cc104c00330415000cc17b400330425000cc10b400330439000cc110c0033044b000cc115400330461000cc11b400330479000cc120c0033048b000cc16ec00330493000cc127c003304a9000cc12dc00330661000cc1334003304db000cc19dc00330699000cc0d24003306a7000cc19e4003304b9000cc12b4003304a3000cc125c003305bd000cc123400330487000cc11f400330471000cc119400330459000cc113c00330445000cc10ec00330431000cc1824003304d3000cc00e400330035000cc00c4003304cb000cc0d9c0033042b000cc189c00330299031c4004606fe001181be8004609aa001182c98004606f200118258800460ada001181b680046087a00118219800460ad2001182b3800460b2e001182ca800460c320011820980046082a001182f680046084a00118216800460872001182218004608960011822a8004608c2001182368004608f200118241800460916001182dd8004609260011824f8004609520011825b800460cc2001182668004609b6001182cc8004607060011827c800460ba6001182708004609d20011827b800460cee0011802c8004609e60011827d8004609fe00118281800460bb2001182828004600060011802f800460082001180ac80046001a00118003800460b3e001180b08004600ae001183238004609ea001182768004609ca0011833c800460972001182568004609460011824c8004600da001182df8004606aa0011834c800460692001183538004606960011824b800460b7a0011824680046090e0011823e8004608e2001182328004608b20011822780046088a0011821d80046085e001182138004608420011820f800460862001183048004609a60011813780046064e001180088006606e20019800c8009606c2002580078009600d6002581bb80096005e00258012801fe05ea007f801c801fe053204ca8035c0ca400fd002f81a0800be0ace002f82cb800be0b2a002f830c800be0826002f820a800be0866002f82b6800be06da002f821e800be0b26002f81bc800be0962002f81bf800be0cf2002f825c800be095a002f8251800be092e002f82de800be091a002f8243800be08fa002f8238800be08ca002f822c800be089e002f8222800be0876002f8217800be084e002f8210800be083e002f82cc800be0706002f827c800be0ba6002f827a800be09da002f81be800be09aa002f82b4800be0bda002f8212800be085a002f821c800be0886002f8225800be08aa002f8230800be08da002f823c800be0906002f8245800be0b76002f8249800be093e002f8254800be096e002f8330800be099a002f826d800be09ca002f833b800be0932002f8036800be0b7e002f81aa800be001e002f834c800be0692002f8353800be0696002f8218800be0c12002f8269800be06ee002f8170800be004a002f801c800be0062002f8265800be0856002f814a818fa004b05730012c15bc004b06050012c031c004b030d0012c0264004b01d302154006600060019802b800660cee001982cc800660ada001981bf8006607060019827c8006606fa0019826a800660b26001981bc800660962001981b680066087a00198219800660ad2001982b3800660b2e001982ca800660c320019820980066082a001982f680066084a00198216800660872001982218006608960019822a8006608c2001982368006608f200198241800660916001982dd8006609260019824f8006609520019825b800660cc2001982668006609b6001982708006609d2001982798006609f60019827f800660a06001982ec8006600b200198282800660c8e0019834c800660692001983538006606960019833c800660972001982568006609460019824b800660b7a0019824680066090e0019823e8006608e2001982328006608b20019822780066088a0019821d80066085e00198214800660c46001980e1800660c6a0019831e800660c76001980fc8006606d6001982118006606ee0019804c80066005e00c68008c1664002303830008c13e4002305d30008c13d40023037f0008c0df4002304d50008c164c002303790008c12c40023056d0008c0db40023043d0008c10cc002305690008c159c002305970008c1654002306190008c104c002304150008c17b4002304250008c10b4002304390008c110c0023044b0008c1154002304610008c11b4002304790008c120c0023048b0008c16ec002304930008c127c002304a90008c12dc002306610008c1334002304db0008c1384002304ef0008c13a4002304f70008c19dc002300590008c13cc002304fb0008c13fc002305030008c1764002305050008c000c0023005f0008c0104002301590008c0034002300070008c167c002304e70008c0574002303810008c0c7c002306470008c1a64002303490008c1a9c0023034b0008c15ac0023031d0008c04dc00230011000cc0d8400330623000cc070c00330635000cc072400330615000cc0c6c00330201000cc0c340033036f000cc014c00330329000cc00ec0155) (ReplayFast.packedGroup 3 0x4db0003c1664000f03830003c13e4000f05d30003c1384000f04e90003c13dc000f06770003c0164000f04f30003c13ec000f04ff0003c140c000f05d90003c1414000f005f0003c0104000f01590003c0034000f01610003c0574000f03810003c015c000f06470003c1a64000f03490003c1a9c000f034b0003c13d4000f04ef0003c001c001f059f0007c01d4001f04e70007c0044001f032b0007c0984001f000f0012c0d84004b06230012c070c004b06350012c0724004b031b0012c0c34004b02050012c0dc4004b013700284003e0b32000f81c18003e09f2000f82e98003e09ea000f82768003e06fe000f81be8003e09aa000f82c98003e06f2000f82588003e0ada000f81b68003e087a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3790003c12c4000f056d0003c0db4000f043d0003c10cc000f05690003c159c000f05970003c1654000f06190003c104c000f04150003c17b4000f04250003c10b4000f04390003c110c000f044b0003c1154000f04610003c11b4000f04790003c120c000f048b0003c16ec000f04930003c127c000f04a90003c12dc000f06610003c1334000f) (ReplayFast.packedGroup 0 0x3c000c000f037f0003c0df4000f04d50003c164c000f))))
def a10 : List (Nat × Nat) := [(3,0x8002f813c093040014006001e), (12,0x4001fe09e049808403c011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4130006c1054001b05ed0006c1094001b042d0006c10e4001b04430006c112c001b04550006c1184001b046d0006c11e4001b04830006c122c001b05bb0006c124c001b049f0006c12a4001b04b70006c1984001b04cd0006c136c001b06770006c1a64001b03490006c1a9c001b034b0006c0e0c001b04f90006c1384001b04e90006c13cc001b04fb0006c13fc001b05030006c1764001b06090006c134c001b01ab0006c06dc001b01b30006c06bc001b05050006c132c001b03850006c0e1c001b06270006c18fc001b02990006c1874001b02930006c0a3c0af5000780018001e068e000782cc8001e06fe000781be8001e09aa000782c98001e06f2000782588001e0ada000781b68001e087a000782198001e0ad2000782b38001e0b2e000782ca8001e0c32000782098001e082a000782f68001e084a000782168001e0872000782218001e08960007822a8001e08c2000782368001e08f2000782418001e0916000782dd8001e09260007824f8001e09520007825b8001e0cc2000782668001e09b60007833b8001e0d32000781a48001e0d4e000781a58001e07060007827c8001e09c2000782748001e09e60007827d8001e09fe000782818001e0bb2000782e98001e09ee000783048001e09a6000780f18001e0a0a0007802f8001e0702000780db8001e0366000780d78001e0996000781c28001e070e000783138001e0c7e0007814c8001e0c3a000781498001e051e057a8001c15b40007036d0001c10f4000704330001c15a4000705670001c165c000705950001c1864000704130001c1054000705ed0001c10940007042d0001c10e4000704430001c112c000704550001c11840007046d0001c11e4000704830001c122c000705bb0001c164c000703790001c12c40007037f0001c19e4000704b90001c12b4000704a30001c1264000704930001c1294000706770001c1664000703830001c13e40007037d0001c13540007049f0001c12a4000704b70001c1984000704cd0001c136c000704e10001c13a4000704f30001c13ec000704ff0001c140c000705d90001c174c000704f70001c0164000705050001c000c000f005f0003c0e04000f000d0003c1a44000d000d81bf8003606fa000d826a800360b26000d81bc800360962000d82b68003606da000d821e800360866000d82b4800360ace000d82cb800360b2a000d830c800360826000d820a800360bda000d821280036085a000d821c800360886000d82258003608aa000d82308003608da000d823c800360906000d8245800360b76000d824980036093e000d825480036096e000d833080036099a000d826d800360b32000d81c18003609f2000d82e98003609c2000d82748003609ee000d833b8003600b2000d82798003609f6000d827f800360a06000d82ec800360a0a000d80018003600be000d81c080036063e000d8323800360d32000d81a4800360696000d8190800360d0e000d803d8003600fa000d82d08003606de000d81b080036038606148003c0dfc000f037d0003c1354000f05930003c0de4000f04b10003c15b4000f036d0003c10f4000f04330003c15a4000f05670003c165c000f05950003c1864000f04130003c1054000f05ed0003c1094000f042d0003c10e4000f04430003c112c000f04550003c1184000f046d0003c11e4000f04830003c122c000f05bb0003c124c000f049f0003c12a4000f04b70003c1984000f04cd0003c136c000f05990003c0e0c000f04f90003c174c000f04e10003c13a4000f04f70003c19dc000f00590003c13cc000f04fb0003c13fc000f05030003c1764000f05050003c000c000f005f0003c13d4000f04ed0003c1394000f06790003c12e4000f04ad0003c128c000f04990003c01b4000f05bf0003c0d54000f06990003c0d24000f06a70003c0d2c000f04970003c16f4000f048d0003c121c000f047d0003c11c4000f04650003c1164000f044f0003c1114000f043b0003c10c4000f05d70003c1754000f06090003c1344000f05730003c15bc000f00410003c0564000f015b0003c0574000f01630003c0034000f00070007c0c04001f02650007c0bec001f02fd0007c0dec001f05010007c13f4001f069f0007c003c002300390008c183c002303310008c0424002301d102154003e06fe000f81be8003e09aa000f82c98003e06f2000f82588003e0ada000f81b68003e087a000f82198003e0ad2000f82b38003e0b2e000f82ca8003e0c32000f82098003e082a000f82f68003e084a000f82168003e0872000f82218003e0896000f822a8003e08c2000f82368003e08f2000f82418003e0916000f82dd8003e0926000f824f8003e0952000f825b8003e0cc2000f82668003e09b6000f82cc8003e0706000f827c8003e0ba6000f82708003e09d2000f827b8003e0cee000f802c8003e09e6000f827d8003e09fe000f82818003e0bb2000f82828003e0006000f802f8003e0702000f818f8003e0c8e000f834c8003e0692000f83538003e0696000f81b08003e0c46000f80e18003e0c6a000f80e48003e038e000f81058003e0636000f81868003e0616000f818c8003e001e001182fb80046048a001180fd8004606e20011809f80046012e00508007c0dfc001f037d0007c1354001f05930007c0de4001f04b10007c15b4001f036d0007c10f4001f04330007c15a4001f05670007c165c001f05950007c1864001f04130007c1054001f05ed0007c1094001f042d0007c10e4001f04430007c112c001f04550007c1184001f046d0007c11e4001f04830007c122c001f05bb0007c124c001f049f0007c12a4001f04b70007c1984001f04cd0007c136c001f05990007c0e0c001f04f90007c174c001f04e10007c13a4001f04f70007c19dc001f00590007c13cc001f04fb0007c13fc001f05030007c1764001f05050007c000c001f005f0007c0e04001f031f0007c191c001f06990007c0d24001f034b0007c01d4001f06150007c0234001f036f0007c04a40089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x25826a800960b26002581bc800960962002582b68009606da0025821e800960866002582b4800960ace002582cb800960b2a0025830c8009608260025820a800960bda0025821280096085a0025821c800960886002582258009608aa002582308009608da0025823c80096090600258245800960b760025824980096093e0025825480096096e0025833080096099a0025826d8009609c2002582748009609ee0025800180096001a00258278800960cd60025832680096068e0025834c80096069200258353800960696002582798009609f60025827f800960bae002582ea800960c120025826980096070a00258012800be0a02002f80d8800be0996002f814c800be0c3a002f8179800be051e002f8168800be0586002f82bd800be0582002f8156817da004b03450012c13c4004b066b0012c164c004b05670012c1934004b03470012c1664004b056d0012c0094005f05a10017c0a84005f06a10017c0b0c005f02c10017c099c005f02f70017c0b9c05ad002581a2800960cd20025816c800960556002581318009605ee0025831280096059e02c08008c0d14002305990008c15b4002302f30008c18c4002302c302d04003e0b26000f82b38003e0c7e000f814c8003e0c3a000f81498003e051e057a8006c0d1c001b05990006c0dfc001b037d0006c1354001b05930006c0de4001b04b10006c15b4001b036d0006c10f4001b04330006c15a4001b05670006c165c001b05950006c1864001b) (ReplayFast.packedGroup 0 0x2581a28009606fe0025833b800960b32002581c18009609f2002582e98009606fa))))
def a11 : List (Nat × Nat) := [(1,0xbe04f024c10001e), (3,0xbe057827812601e), (6,0x9e04982040e201e), (7,0x4001fe0fd07c83901c20d00678304140093), (8,0x2000ff07e83e41dc0e406f033c17c093), (18,0x1fe0be04f024c0f001e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25826a800960b26002581bc800960962002582b68009606da0025821e800960866002582b4800960ace002582cb800960b2a0025830c8009608260025820a800960bda0025821280096085a0025821c800960886002582258009608aa002582308009608da0025823c80096090600258245800960b760025824980096093e0025825480096096e0025833080096099a0025826d800960cee0025834c800960696002581a48009600060025812c8009604ae002582ba800960ade0025811280dca001b037f0006c19dc001b066b0006c1664001b037d0006c1354001b05930006c0de4001b04b10006c15b4001b036d0006c10f4001b04330006c15a4001b05670006c165c001b05950006c1864001b04130006c1054001b05ed0006c1094001b042d0006c10e4001b04430006c112c001b04550006c1184001b046d0006c11e4001b04830006c122c001b05bb0006c124c001b049f0006c12a4001b04b70006c1984001b04cd0006c136c001b06990006c0d2c001b03490006c000c001b025f0006c096c001b064d0006c18bc001b03350006c0e0c001b04f90006c174c001b04e10006c13a4001b04f70006c0ce4001b02bb0006c001c001b02590006c095c001b032d0006c13d4001b04ed0006c1394001b06790006c12e4001b04ad0006c128c001b04990006c01b4001b05bf0006c0d54001b06a70006c125c001b05bd0006c1234001b04870006c11f4001b04710006c1194001b04590006c113c001b04450006c10ec001b042f0006c10a4001b04f30006c13ec001b04ff0006c175c001b05d50006c13bc001b06090006c1344001b05750006c15c4001b056f0006c167c001b06690006c1a74001b02ab0006c16bc001b02af0006c1374001b04fd0006c15ec001b05010006c1714001b03710006c0a9c001b05850006c1624001b00a10006c0dbc001b01cf0006c0244001b04230006c0034004b06710012c1914004b016d0012c1a04004b01a70012c05f4004b01670012c089406e5000d82cc8003606fe000d81be8003609aa000d82c98003606f2000d8258800360ada000d81b680036087a000d8219800360ad2000d82b3800360b2e000d82ca800360c32000d820980036082a000d82f680036084a000d8216800360872000d8221800360896000d822a8003608c2000d82368003608f2000d8241800360916000d82dd800360926000d824f800360952000d825b800360cc2000d82668003609b6000d833b800360d32000d81a48003600e6000d81c18003609f2000d82708003609d2000d82798003609f6000d82ea8003609fa000d82e98003609ea000d82768003609ca000d826e80036000e000d81a5800360006000d812f80036065a000d833c800360972000d8256800360946000d824c8003600da000d82df8003606aa000d824b800360b7a000d824680036090e000d823e8003608e2000d82338003609de000d83048003609a6000d81a280036049a000d812a8003604a2000d81bb8003608ba000d81ba800360096000d832e8003602e2000d8316800360596000d801b8003605f2000d814c8132a000f05990003c0dfc000f037d0003c1354000f05930003c0de4000f04b10003c15b4000f036d0003c10f4000f04330003c15a4000f05670003c165c000f05950003c1864000f04130003c1054000f05ed0003c1094000f042d0003c10e4000f04430003c112c000f04550003c1184000f046d0003c11e4000f04830003c122c000f05bb0003c124c000f049f0003c12a4000f04b70003c1984000f04cd0003c136c000f06770003c1a64000f034b0003c0d24000f00030003c097c000f025b0003c0e0c000f04f90003c1384000f04e90003c13cc000f04fb0003c13fc000f05d70003c1754000f05d30003c13dc000f000d0003c13c4000f064d0003c19ac000f02bb0003c1a84000f05f70003c19a4000f02ab0003c13f4000f01ad02804000e0b32000381c18000e09f2000382e98000e09ea000382768000e06fe000381be8000e09aa000382c98000e06f2000382588000e0ada000381b68000e087a000382198000e0ad2000382b38000e0b2e000382ca8000e0c32000382098000e082a000382f68000e084a000382168000e0872000382218000e08960003822a8000e08c2000382368000e08f2000382418000e0916000382dd8000e09260003824f8000e09520003825b8000e0cc2000382668000e09b6000382728000e0cee0003833c8000e0972000382568000e09460003824c8000e00da000382df8000e06aa0003834c8000e0692000381a58000e092e000382de8000e091a000382438000e08fa000382388000e08ca0003822c8000e089e000382228000e0876000382178000e084e000382108000e083e000382338000e09c2000382748000e09ee000382778000e0006000781a38001e0172000780628001e000e0025822e800960cde0025832e80096001a0025827880096004a002f8338800be0d0a002f8131800be04ce002f810e800be0446002f81b8800be06c2002f8037800be00c6002f834a800be014a002f8025800be048a04e68012c0dfc004b06770012c1664004b03830012c13e4004b05d30012c0df4004b04d50012c164c004b03790012c12c4004b056d0012c0db4004b043d0012c10cc004b05690012c159c004b05970012c1654004b06190012c104c004b04150012c17b4004b04250012c10b4004b04390012c110c004b044b0012c1154004b04610012c11b4004b04790012c120c004b048b0012c16ec004b04930012c127c004b04a90012c12dc004b06610012c1334004b04db0012c1384004b04e90012c13dc004b00030012c0034004b04f10012c19ac004b064d0012c0d1c004b06990012c0d24004b06a70012c0d2c004b04f30012c13ec004b04ff0012c140c004b05d90012c1824004b04d30012c0d14004b00250017c06d4005f01ad0017c132c005f03870017c18fc005f02990017c1804005f02930017c18c4005f02e90017c15ec005f05a10017c0a8c0581) (ReplayFast.packedGroup 3 0xd80018003604be000d812d800360cf2000d825c80036095a000d8251800360932000d81c18003609f2000d82708003609d2000d82798003609f6000d827f800360a06000d82ec800360bae000d82ea800360ba6000d827b8003609ea000d8277800360672000d8326800360cd6000d8317800360576000d819a80036066e000d8006800d60b4200358273800d6054200358151800d6054a0035827e800d60af600358247800d606de0035815b800d6056a00358048800d606e200358280800d60b8a00358039800d6004a0035801d800d602ce00358017800d60bb6003582f0800d6030a00358282800d6049a03768017c062c005f01910017c010c005f052900bc400960b32002581bf8009606fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8219800360ad2000d82b3800360b2e000d82ca800360c32000d820980036082a000d82f680036084a000d8216800360872000d8221800360896000d822a8003608c2000d82368003608f2000d8241800360916000d82dd800360926000d824f800360952000d825b800360cc2000d82668003609b6000d833b800360d32000d81a5800360692) (ReplayFast.packedGroup 1 0x36000e000d82cc8003606fe000d81be8003609aa000d82c98003606f2000d8258800360ada000d81b680036087a))))
def a12 : List (Nat × Nat) := [(1,0x5f027812601e), (3,0x4f024c10201e), (6,0x78827812601e), (18,0xf404f024c06801e), (23,0xbe83e015008003c81d00d004901c00c0052024)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bf001cc0d5400730663001cc001c00730699001cc0d2c00730349001cc000c0073025b001cc095c0073032d001cc1a9c00730497001cc16f40073048d001cc121c0073047d001cc11c400730467001cc1824007304d1001cc17dc007304dd001cc047400730035001cc19c40073016d001cc1a04007301a5001cc05540073014d001cc0cdc00730071001cc01dc0073007d001cc117400730371001cc0d8400730629001cc093c007301fb001cc188c007301c3001cc193c04110035833b800d60ada003581b6800d6087a00358219800d60ad2003582b3800d60b2e003582ca800d60c3200358209800d6082a003582f6800d6084a00358216800d6087200358221800d608960035822a800d608c200358236800d608f200358241800d60916003582dd800d60926003582c9800d606f200358258800d606fe0035833c800d6097200358256800d6094a00358251800d6093200358006800d6070200358348800d60b32003581c1800d609f2003582e9800d609ea00358276800d606fa0035826a800d6093e00358254800d6096e00358330800d6099a0035826d800d609ca00358270800d609de00358036800d60b7e003581aa800d60cc600358003800d6000600358196800d60d32003581a4800d606960035824b800d60b7a00358246800d6090e0035823e800d608e200358232800d608b200358227800d6088a0035821d800d6085e00358213800d608420035820f800d608ce00358285800d6049a0035812a800d604a2003581bb800d608ba003581ba800d60cde00358038800d60bfe003580af80532004b033f0012c1664004b03830012c13e4004b05d30012c13d4004b04ed0012c0dfc004b037d0012c1354004b05930012c0de4004b04b10012c15b4004b036d0012c10f4004b04330012c15a4004b05670012c165c004b05950012c1864004b04130012c1054004b05ed0012c1094004b042d0012c10e4004b04430012c112c004b04550012c1184004b046d0012c11e4004b04830012c122c004b05bb0012c124c004b049f0012c12a4004b04b70012c1984004b04cd0012c136c004b04e50012c1384004b04ef0012c19dc004b06790012c12e4004b04ad0012c128c004b04990012c01b4004b05bf0012c0d54004b000d0012c0e04004b06630012c001c004b00030012c0cb4004b06990012c0d24004b034b0012c125c004b05bd0012c1234004b04870012c11f4004b04710012c1194004b04590012c113c004b04450012c10ec004b042f0012c109c004b04210012c107c004b04670012c1294004b04e90012c13cc004b04fb0012c13fc004b05030012c1764004b06090012c1344004b050b0012c0d0c004b05c50012c0094006b008f001ac059c006b0035001cc04f400730133001cc126c007304e7001cc15dc0073059f001cc123c007304dd001cc047c007300390020c14140083024d0020c0954008302510020c0ddc0083045d0020c0dd40083066f0020c01c4008301710020c17fc0083017f00be400e6067e003980b6800e60d02003980d3805f2006b033f001ac0dfc006b0593001ac1664006b0343001ac1714006b0025001ac0e0c006b04f9001ac174c006b04f5001ac13b4006b037d001ac1354006b0379001ac12c4006b056d001ac0db4006b043d001ac10cc006b0569001ac159c006b0597001ac1654006b0619001ac104c006b0415001ac17b4006b0425001ac10b4006b0439001ac110c006b044b001ac1154006b0461001ac11b4006b0479001ac120c006b048b001ac16ec006b0493001ac127c006b04a9001ac12dc006b0661001ac1334006b04db001ac1394006b04e1001ac13bc006b0677001ac19e4006b04b9001ac12b4006b04a3001ac1264006b006d001ac16fc006b0355001ac0034006b0381001ac198c006b0007001ac000c006b032d001ac1a64006b0349001ac0d2c006b0497001ac16f4006b048d001ac121c006b047d001ac11c4006b0465001ac1164006b044f001ac1114006b043b001ac10bc006b0427001ac1084006b041f001ac119c006b04a5001ac13a4006b04f3001ac13ec006b04ff001ac140c006b05d9001ac1824006b04d1001ac00e4006b04dd001ac167c006b04e7001ac00d4008305db0020c06340083018f0020c06a4008300930020c01e4008302550282400e6067e003981bf800e60b26003982cc800e60686003982e2800e6004a003980b3800e606fa0039826a800e606f200398258800e60ada003981b6800e6087a00398219800e60ad2003982b3800e60b2e003982ca800e60c3200398209800e6082a003982f6800e6084a00398216800e6087200398221800e608960039822a800e608c200398236800e608f200398241800e60916003982dd800e609260039824f800e609520039825b800e60cc200398266800e609b60039833b800e60d32003981a4800e6011e0039833c800e6097200398256800e6094a00398251800e6093200398006800e6070200398348800e607060039827c800e60ba60039827a800e609da00398272800e609c200398277800e600da003982df800e606aa00398331800e6000e00398001800e6069600398274800e609e60039827d800e609fe00398281800e60bb20039808e800e602aa003980c0800e602fa003980b6800e602e200398282800e604a20374801ac000c006b0599001ac0dfc006b037d001ac1354006b0593001ac0de4006b04b1001ac15b4006b036d001ac10f4006b0433001ac15a4006b0567001ac165c006b0595001ac1864006b0413001ac1054006b05ed001ac1094006b042d001ac10e4006b0443001ac112c006b0455001ac1184006b046d001ac11e4006b0483001ac122c006b05bb001ac124c006b049f001ac12a4006b04b7001ac1984006b04cd001ac136c006b0677001ac1a64006b034b001ac0e0c006b04f9001ac1384006b04e9001ac13cc006b04fb001ac13fc006b0503001ac1764006b05d3001ac13d4006b04ef001ac139c006b05e1001ac0614006b0505001ac093406ed) (ReplayFast.packedGroup 4 0x25830c8009608260025820a800960bda0025821280096085a0025821c800960886002582258009608aa002582308009608da0025823c80096090600258245800960b760025824980096093e0025825480096096e0025833080096099a0025826d8009609c200258277800960072002582cf8009609ce0025801280106070e0041819f801060cee0041833c8010609720041825680106094a0041825180106093200418006801060702004183488010609da004182728010600da004182df8010606aa0041833180106000e0041834c801060696004181a48010600060041812f8010604ae0041819680106049e004181258010606ea004181bb80106011a004180b780106030e004180cb8010605be004180d280106034e004180aa8010602fa0041819b8010606760624801cc19dc0073056d001cc0db40073043d001cc10cc00730569001cc159c00730597001cc165400730619001cc104c00730415001cc17b400730425001cc10b400730439001cc110c0073044b001cc115400730461001cc11b400730479001cc120c0073048b001cc16ec00730493001cc164c00730379001cc12c40073037f001cc19e4007304b9001cc12b4007304a5001cc128c00730499001cc003400730381001cc1a4400730599001cc0e0c007304f9001cc174c007304f5001cc13b40073037d001cc13540073049f001cc12a4007304b7001cc1984007304cd001cc136c007304e5001cc1384007304ef001cc01b40073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2582e98009609ea002581bf8009606fa0025826a800960b26002581bc800960962002582b68009606da0025821e800960866002582b4800960ace002582cb800960b2a) (ReplayFast.packedGroup 0 0x258338800960b32002581c18009609f2))))
def a13 : List (Nat × Nat) := [(18,0x3f815e09e04981e40d001e), (26,0xff04f024c0d001e), (28,0xe604f024c0f201e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19825680066094a001982518006609320019800680066070200198348800660b32001981c18006609f2001982e98006609ea001982768006606fa0019826a80066093e0019825480066096e0019833080066099a0019826d8006609ca001982708006609de00198036800660b7e001981aa800660cc600198003800660d32001981a5800660692001980018006604b60019812c80066065a0019824b800660b7a0019824680066090e0019823e8006608e2001982328006608b20019822780066088a0019821d80066085e001982138006608420019820f8006608ce0019828580066049a0019812a8006604a20019801a8006606ee0019822e8006606ea0019819a800660cde00198038800660bfe001980318006602be001980a7800660032001b82738006e0b3e001b826e8006e0242001b808f8006e0aae001b81b78006e091e001b80f68006e0aee001b80fb8006e0936001b81858006e0372001b82968006e00360360800cc003400330381000cc001c00330599000cc0e0c003304f9000cc174c003304f5000cc13b40033037f000cc0df4003304d5000cc164c00330379000cc12c40033056d000cc0db40033043d000cc10cc00330569000cc159c00330597000cc165400330619000cc104c00330415000cc17b400330425000cc10b400330439000cc110c0033044b000cc115400330461000cc11b400330479000cc120c0033048b000cc16ec00330493000cc127c003304a9000cc12dc00330661000cc1334003304db000cc1394003304e1000cc13bc00330677000cc19e4003304b9000cc12b4003304a3000cc12640033006d000cc16fc00330355000cc198c00330699000cc0d2400330497000cc16f40033048d000cc121c0033047d000cc11c400330467000cc000c0033034b000cc09540033045d000cc01c4003304a5000cc1a4400330465000cc11640033044f000cc11140033043b000cc10bc00330427000cc10840033041f000cc19bc0033024d000cc0ddc0033050b000cc0cb400330251000cc0dd4003305ff000cc057c0033014f000cc0cdc00330063000cc00d40033025f000cc096c00330257000cc15ac0033054b000cc013c00330137000cc04d4003301ff000cc0dc40033049b000cc081c00330577000cc0c34003301bd000cc123c00330361000cc14ac00330019000e400960cee002582b68009606da0025821e800960866002582b4800960ace002582cb800960b2a0025830c8009608260025820a800960bda0025821280096085a0025821c800960886002582258009608aa002582308009608da0025823c80096090600258245800960b7600258249800960b26002581bc800960962002581bf800960cf20025825c80096095a002582528009609460025824c80096001a002581c0800960d22002582cc8009607060025827c800960ba60025827a8009609da002581be8009609aa0025824f8009609520025825b800960cc2002582668009609b6002582728009609c2002582778009600da002582df8009606aa0025833180096000e0025800180096065a0025834c800960692002581a580096092e002582de80096091a002582438009608fa002582388009608ca0025822c80096089e002582228009608760025821780096084e0025821080096083e00258233800960072002582cf8009609ce002580128010e049a0043812a8010e006a004381bb8010e08ba004380938010e009e004380388010e091e0043834a8010e0aee004380af8010e09360043809a8053a004b05990012c0e0c004b04f90012c174c004b04f50012c0dfc004b037d0012c1354004b05930012c0de4004b04b10012c15b4004b036d0012c10f4004b04330012c15a4004b05670012c165c004b05950012c1864004b04130012c1054004b05ed0012c1094004b042d0012c10e4004b04430012c112c004b04550012c1184004b046d0012c11e4004b04830012c122c004b05bb0012c124c004b049f0012c12a4004b04b70012c1984004b04cd0012c136c004b04e10012c13bc004b00390012c167c004b04e70012c1524004b033f0012c19dc004b06790012c12e4004b04ad0012c1294004b04a30012c1264004b000d0012c0e04004b06910012c13b4004b04e50012c01b4004b05bf0012c0d54004b06630012c001c004b00030012c0cb4004b06990012c0d24004b034b0012c125c004b05bd0012c1234004b04870012c11f4004b04710012c1194004b04590012c113c004b04450012c10ec004b042f0012c109c004b04210012c107c004b04670012c1824004b04d10012c19c4004b00250021c0cd4008701290021c049c0087036f0021c123c008705770021c09c40087049b0021c04d4008700410021c18a40087024f0021c07a4008703750021c0a7c0087016f01664010608ba0041803880106029e004180af80106034a0041834a801060ac200788012c19c4004b05990012c0e0c004b04f90012c174c004b04f50012c0dfc004b037d0012c1354004b05930012c0de4004b04b10012c15b4004b036d0012c10f4004b04330012c15a4004b05670012c165c004b05950012c1864004b04130012c1054004b05ed0012c1094004b042d0012c10e4004b04430012c112c004b04550012c1184004b046d0012c11e4004b04830012c122c004b05bb0012c124c004b049f0012c12a4004b04b70012c1984004b04cd0012c136c004b04e10012c13bc004b00390012c167c004b04e70012c19dc004b06790012c12e4004b04ad0012c1294004b04a30012c1264004b000d0012c0e04004b06910012c13b4004b04e50012c01b4004b05bf0012c0d54004b06630012c001c004b00030012c0cb4004b06990012c0d24004b04970012c16f4004b048d0012c121c004b047d0012c11c4004b04650012c1164004b044f0012c1114004b043b0012c10bc004b04270012c1084004b041f0012c119c004b06090012c1344004b00250020c1174008300710020c05340083015f0020c0694008306950020c158400f1) (ReplayFast.packedGroup 4 0x1d81c18007609f2001d82e98007609ea001d82768007609ca001d82708007609de001d833c800760972001d8256800760946001d824b800760b7a001d824680076090e001d823e8007608e2001d82338007608ca001d822c80076089e001d8222800760876001d821780076084e001d821080076083e001d81a4800760932001d8036800760b7e001d81aa80076065a001d800380076001a001d81c080076094a001d8348800760032001d8338800760036001d81258007606ee001d83318007604be001d812b8007609ce001d80c38007600f2001d816f800760346001d80d280076029a001d80a780076066e001d809980076026a001d81c3800760936001d8176800760aee001d8198800760526001d814b80076091e001d81bd8007606d6001d82938007600660110800dc198c0037045d000dc01c40037001b000ec1374003b059f000ec139c003b0041000ec1574003b055f000ec01e4003b019b034a4006e08ba001b83378006e0036001d80a68007602be001d80d28007600b6001d82ad81a0200370557000dc154c0037068b000dc066c0d010019833b800660ada001981b680066087a00198219800660ad2001982b3800660b2e001982ca800660c320019820980066082a001982f680066084a00198216800660872001982218006608960019822a8006608c2001982368006608f200198241800660916001982dd800660926001982c98006606f2001982588006606fe0019833c800660972))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d82b4800760ace001d82cb800760b2a001d830c800760826001d820a800760bda001d821280076085a001d821c800760886001d82258007608aa001d82308007608da001d823c800760906001d8245800760b76001d824980076093e001d825480076096e001d833080076099a001d826d800760cee001d834c800760696001d83048007609a2) (ReplayFast.packedGroup 1 0x1d8001800760b32001d81bf8007606fa001d826a800760b26001d81bc800760962001d82b68007606da001d821e800760866))))
def a14 : List (Nat × Nat) := [(12,0x7f827812601e), (13,0xde06c52ab14ac4d426611703c019e0ae04982000fe071028013c08203e), (14,0xea04f024c06001e), (18,0x4f024c0f201e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe10027c038c009f004f002bc010c00af044b002bc12c400af0455002bc12dc00af0461002bc12a400af046d002bc127c00af0479002bc124c00af0483002bc16ec0915005182cc801460ada0051832b8014604f605a08027c159c009f04130027c1054009f056d0027c15ac009f05690027c142c009f05f50027c0034009f05ef0027c0354009f00e10027c038c009f00db0027c105c009f041b0027c010c009f04190027c1074009f041f0027c1084009f04270027c10bc009f04370027c110c009f043d0027c1504009f05450027c147c009f00ff029c400e60b3200398012800e609a2003982cb800e60b2a003982c9800e60ad6003982b4800e60ace003981a4800e606b2003982f8800e6069a003981a7800e606a2003981a9800e60072004f80208013e0bf2004f82fa8013e001a004f82f78013e01aa004f80708013e01c6004f806d8013e0976004f82618013e082e004f820d8013e0992004f82608013e003a004f82098013e082a004f820c8013e083a004f820f8013e0842004f82138013e085e004f821b8013e087e004f82248013e08a6004f822f8013e08d6004f823b8013e0902004f82448013e0b72004f82488013e0086004f82588013e096e004f82548013e093e004f82508013e092a004f824d8013e0aee048e8021c142c0087051b0021c14cc008703950021c151c0087011702e7401060be2004181a98010606a2004181ac80106069e004181a6801060b32004180128010609a2004182cb801060b2a004182c9801060ada004182b4801060ace00418285801060c420041820980106082a004182f680106084a0041821680106086a004181fa801060726004181f98010607ee004181fd80106094e0041826a801060b960041821e8010609620041833c8010609f200418220801060972004182e9801060892004182578010609ea0041822980106093e004182768010608be004182358010608ee00418240801060912004182dc8010609220041824a80106093a004182508010609560041825b801060cc2004182668010609b600418272801060082004382be8010e091e004382a48010e01a2004382a38010e0976004380728010e0982004382648130a008305f10020c0d4c008303510020c0d640083034f0020c0d34008305990020c0094008304d10020c165c008305950020c15dc008302750020c126c008304dd0020c03740083060b0020c130c008304bb0020c13240981003981a4800e60be2003981a9800e606a2003981ac800e6069e003981a6800e6000e003982c9800e60ae6003982b8800e60ace00398139800e6050a00398141800e604f2003980ea800e603b2003982bd800e603ba03f0801bc03f4006f01010308400d6000e003580e0800d60ae6003582b8800d604a6003580ef8076a006705990019c0094006704d10019c05cc0067068303404009609b200258304800960b36002582ce817da003b051d000ec190c003b04b1000ec1124003b04b7000ec114c003b04a9000ec117c003b060d000ec11ac003b05b9000ec11dc003b04890240400660b2e001982ca800660b26001982b6800660ad2001982b380066071a0019830b8006608ba001981e480066087a001982098006609620019820a80066096e001982f68006609520019821280066093e001982168006609260019821a800660b760019822080066091600198224800660906001982298006608f2001982368118a001b034d0006c033c069d000782cc8001e0b2e000782ca8001e0b26000782b68001e0ad2000782b38001e08660007830c8001e06da000781bc8001e06fa000781bf8001e0706000782098001e087a000782588001e09aa000783048001e09f20007820a8001e09a2000782e98001e0bda0007827a8001e084a000782768001e085a0007821c8001e0886000782258001e08aa000782308001e08da0007823c8001e0906000782458001e0b76000782498001e093e000782548001e096e000783308001e099a0007826d8001e09c2000782728001e09de0007833b8001e0cf20007825c8001e095a000782518001e094a0007824b8001e0932000782de8001e091a000782438001e08fa000782388001e08ca000782338001e08b2000782278001e088a0007821d8001e085e000782138001e08420007820f8001e0d32000781a58001e0692000783538001e00da000782df8001e06aa000780018001e065a0007812d8001e000e000d800680066070200198348800660032001d8338800760036001d800e8009600f60025803b8009600fa002581b78009606e2002581b0800960c46002580e180096038e002580e4800960372002580de815ea003b0599000ec0dfc003b037d000ec1354003b0593000ec0de4003b04b1000ec15b4003b036d000ec10f4003b0433000ec15a4003b0567000ec165c003b0595000ec1864003b0413000ec1054003b05ed000ec1094003b042d000ec10e4003b0443000ec112c003b0455000ec1184003b046d000ec11e4003b0483000ec122c003b05bb000ec124c003b049f000ec12a4003b04b7000ec1984003b04cd000ec136c003b0677000ec1a64003b034b000ec000c003b0609000ec1344003b0383000ec13e4003b05d3000ec13d4003b04ed000ec1394003b04e1000ec13bc003b0679000ec12e4003b04ad000ec128c003b0497000ec16f4003b048d000ec121c003b047d000ec11c4003b0467000ec1194003b0459000ec113c003b0445000ec10ec003b042f000ec109c003b0421000ec107c003b0349000ec1264003b006d000ec16fc003b0355000ec0cb4003b0007000ec0034003b0381000ec1294003b0691000ec0064003b0671000ec006c003b024f000ec0dd4003b0025000ec0e14003b0663000ec097c003b0259000ec10a4003b001d0019c167c006704dd0019c05cc006706810019c0b24006701a30019c06940067014d0019c0cd40067011f0019c0b540067048f0019c0cbc0067028f0019c0a440067037b0019c108c0067010b0019c00dc0225) (ReplayFast.packedGroup 3 0x57802b8017e0c42005f80208017e04f2005f80288017e0a46005f82f98017e072e005f81ff8017e080a005f83038017e0892005f82e58017e0962005f82298017e08be005f82358017e08ee005f82408017e0912005f82dc8017e0bc6005f802c8017e0992005f82618017e01ca005f806e8017e0a8e005f824d8017e0d36005f82528125200b30279002cc12fc00b304c1002cc12e400b304bb002cc179c00b304af002cc151c00b305c9002cc037c00b30495002cc12940935005782cc8015e004a005782688015e0b2e005782ca8015e0bea005782f78015e0976005782618015e099204c08027c17c4009f03590027c164c009f05fb0027c0074009f00510027c0104009f05f90027c0354009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f82ca8017e0ad6005f82b48017e06a2005f82f88017e0696005f802b8017e0b1a005f82c58017e0aee005f82cf815f200af0039002bc001c00af0573002bc15c400af0285002bc0a0c00af01d5002bc097403b1004f82cc8013e004a004f82688013e0b2e004f82ca8013e0b26004f82858013e06b6004f81a58013e06b2004f82f88013e009e) (ReplayFast.packedGroup 0 0x17e0b2e))))
def a15 : List (Nat × Nat) := [(3,0x27812601e), (6,0x71c09e049), (12,0x36202b812602e), (14,0x1b101a8005), (18,0xe0a0f2), (25,0x6c50bf033c12608003f819c07c037), (26,0xc1057824c12201e), (27,0xb002000e206102f0124040019), (28,0x24c08001e), (32,0xe0033812604e), (33,0x24c0d406602a802800c004), (39,0x1960c7049812c08e041), (40,0x38e0e4067832c12604b), (43,0x19e0cb063830412601e), (44,0x1b68d8a69c34d99c44aa1c70b1035819e0cb0390190096022), (47,0xcb063824c09401e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4490015c13a4005704530015c13840057045f0015c136c0057046b0015c1334005704770015c1984005704810015c12dc005704890015c12a4005705b90015c127c005706550015c1254005704e30015c01fc091d001782b38005e06be001782098005e082a001782c98005e0802001782588005e0812001782038005e09aa001782808005e0bae0017827f8005e0b32001782078005e09f20017827d8005e09e6001782748005e09c20017826d8005e099a001783308005e096e001782548005e093e001782b68005e07360017821e8005e009e001782128005e085a0017821a8005e0882001782248005e08a60017822f8005e08d60017823b8005e0902001782448005e0b720017824a8005e0caa001782718005e09220017824e8005e09560017803e8005e0926001782dd8005e0916001782418005e08f2001782368005e08c20017822a8005e0896001782218005e086e001782178005e084e001782108005e083e001781e98005e0cde001782b98005e0ae2001782b58005e0ad20017812d8005e04d60017800b800ae000e002b8045800ae038a01da800bc164c002f0401000bc12c4002f0409000bc101c002f04d5000bc1404002f05d7000bc13fc002f0599000bc103c002f04f9000bc13ec002f04f3000bc13a4002f04e1000bc136c002f04cd000bc1984002f04b7000bc12a4002f056d000bc0e6c002f043d000bc013c002f0425000bc10b4002f0435000bc1104002f0449000bc114c002f045f000bc11ac002f0477000bc1204002f0489000bc16e4002f0491000bc1284002f049f000bc1254002f0655000bc138c002f049d000bc12ac002f007d000bc0d94002f00a7000bc159c002f035f000bc104c002f0415000bc124c002f05bb000bc122c002f0483000bc11e4002f046d000bc1184002f0455000bc112c002f0443000bc10dc002f042f000bc109c002f0421000bc107c002f03d3000bc19bc002f04df000bc13ac002f065d000bc10c4002f0463000bc15d4002f0573000bc099c002f0263000bc096c002f026b000bc0c84002f00ad000bc00b4002f0001000bc0864002f03c5000bc002c002f0605000bc018c002f068b000bc1a54002f031b000bc19b4002f023f0047400060812000182038000609aa00018280800060bae0001827f800060b32000182078000609f20001827d8000609e6000182748000609c20001826d80006099a000182c9800060ada000181cd80006087a0001802780006084a0001821680006086a00018220800060892000182298000608be000182358000608ee00018240800060912000182dc800060b9a000182008000609620001833080006096e0001825480006093e0001824a800060caa000182718000609220001824e8000609560001803e800060cb2000182508000606ca00018053800060926000182dd800060916000182418000608f2000182368000608c20001822a8000608960001822180006086e0001821780006084e0001821080006083e00018214800060ace000181af8000608260001820a800060ae2000182b7800060ad2000181d8800060136000180008005e0cca001780158005a01370423004dc072c013701cd004dc161c0137030b00dd400c60aea003182b8800c6064a022e8013c0a4c004f029d0013c0b4c05d5001381e58004e074e001381b18004e07c6001380098009e007a005a8011c0c4c004701050011c008c004f00310013402660696009981a48026601620099805e8064a012701e1031e4024606ae009182df802460b320091829b8024609f2009182e98024609ea00918276802460b2600918298802460962009181f68024607d6009180478024609aa0091803f80246091600918272802460b760091826d8024609260091826680246093e0091833080246096e04a88047c013c011f04250047c10b4011f04350047c15b4011f047f0047c0e44011f04850047c10f4011f04770047c1104011f046b0047c1124011f045f0229402360a42008d82b5802360ace008d80df80236004e008d8198809f20117065b00034020e057e008382c7818ba006705990019c0094006704d10019c00cc010700790041c1374010701870041c167c09cd00758285801d600ea05fe8040c1664010300250040c1344010305970040c1654010305350040c14dc010304bb0040c130c010304c902604006e0946001b80d58006e0672001b82cc8006e004a001b82688006e0b2e001b82ca8006e0b26001b82b38006e0926001b82f58006e0932001b82528006e0af6001b82ee8006e0936001b828b8006e0a32001b82588006e09aa001b825b8006e0cc2001b82668006e09b6001b82708006e00fe001b82df8006e06ae001b800d8020609de0081827a802060ba60081827c802060a6a0081829b8020609760081826180206099204c0803fc0d3400ff034f003fc17e400ff0275026e401f606aa007d8253801f600da05be803dc0d5400f704a7003dc195c0b7d0077819c801de024e00778039801de02f6007780c08053200eb006101c6401ce0a4a0073807b801ce069a007381aa816fa00e3010f0038c05d40325006f819c801be0a9a006f82a78054a00c305130030c145400c1006b8191801ae0106006b8040801ae0a22006b82a8801ae0a76006b819d801ae0a8e006b80b5805a200bf0599002fc051400bf0147002fc052400bf0355002fc0f4400bf03cb002fc0f3400bf03c7002fc006400bf05bf002fc13e400bf04d5002fc198400bf0657002fc174c00bf04cd002fc137400bf04f5002fc136c00bf04ed02724015e06aa005782df8015e069e005782ba8015e0ae20057832b8015e0b5a005782d48015e045603de8027c15a4009f05670027c18cc009f05ed0027c105408250039801c8013e000e004f82b98013e0ae2004f80278015e069e005781ac8015e0b7e005781a58015e06aa005781ab8015e050e005781448015e03aa0057812e80762009f00390027c017c009f004f002bc0d3400af0359002bc16fc00af034b002bc015c06ad) (ReplayFast.packedGroup 3 0x4410051c13dc014704490051c13a4014704530051c138c0147045f0051c177c0147046b0051c16e4014704770051c1224090100a182ba802860ae600a1802d8028600ba00a1801e80286063600a1802580286047e039e8031c150400c706490031c135400c704e1026d400b60cc2002d82cb800b60b26002d82e6800b6092a002d825e800b6093e002d8263800b60952002d8261800b6096e002d8298812c2005703570015c16fc0057004f0015c10940057042d0015c10d4005705990015c164c0057056d0015c14040057040f0015c1024005704010015c101c0057039b0015c0ff4005705d70015c13e4005704b10015c13540057043d0015c0034005704ff0015c13ec005704410015c13cc0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa5811f80f720147004f0051c10940147042d0051c10d4014705990051c164c0147056d0051c102c014704f10051c180c014703990051c13e40147043d0051c174c0147) (ReplayFast.packedGroup 0 0x5d82ba801760ae6005d802d8017600ba00a5818c80296063600a58025802960062))))
def a16 : List (Nat × Nat) := [(0,0x7e02e01500a004982400f803e018008003e00e), (9,0x4b816c0ae054024c12006e03280f806001f), (11,0x7e03041620ae04982400f8041), (13,0x1abcd386732ab14ac4cc22e06602b812607f038813c08203e), (17,0x11c02d813408203c00e804401800b), (19,0x8003f41f20ec07483841a00cd05e02800f8060), (21,0x7e033812607c), (22,0x6ee338895c492093), (24,0xbe05c02dc14c093), (25,0x6c513509982fc0cf04982000fe06e02780f8076037), (28,0x32c12601e), (39,0xaf8093), (43,0xe705f024c09c036), (46,0x12e05f02f01700ae04981b807c03601800bc05a00e), (47,0xae04981fc0e206f), (48,0x4b815c06e01f00c005e023), (49,0x70307903a81c8023), (53,0x4d00f807803901a80cc03c01c00d4064014), (55,0x2e008003881b80ca030), (56,0x17e07f02000fe06e02b813c07c037), (57,0x1c40a2049), (58,0x12e057024c0e406e03200f807603701800bc01c004), (59,0x1f008003c81d80e206e02c0124070030), (61,0x9381ce04e), (62,0x133093849004e), (63,0x133071c19204f), (64,0x1b14126073), (65,0x4001e20ee0740334160070), (69,0xcf05f028012601e), (70,0x2380ec06803341940ac04e024c12003c010007403400c), (71,0x32402e812603a), (72,0x39019c0c905d024c0b603a), (73,0xc10568274126091), (76,0xe085f81fc07f03b01b80bc03d), (77,0x4300b8054028012c0940480218108018), (80,0x12e05f02f015c0a804981b807c03701800bc05a00e), (81,0x26712b83c0126070)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3350032c155400cb01230032c0c2c00cb02770032c03b400cb040d0032c0a3c00cb00f10265400a6015a0029818a800a609ce0029832f800a6009a0029809d800a600ca00298034800a602620029802a800a6025a0029805d800a60a7e00288057c0034015f007f0247402a6009e00a98212802a6085a00a9821a802a60b3200a982ca802a60ae600a982b8802a60ada00a98003802a6011600a980eb802a603b600a981ab802a6066600a98187802a60b7e00a98052802a6019200a98054802be081600af8278802be080600af81cc802be07f200af827c802be09aa00af821e802be001a00af82fa802be00fe00af82e9802be088200af825d802be091e00af827b802be089200af8274802be08a600af8270802be08be00af826d802be08d600af8266802be08ee00af8016802be090200af82dc81222015300c90054c0d5c015305bf0054c0d3c015300af0054c00c4015300a50054c19e40153034d0054c1664015305930054c030c015303f30054c0fd4015304a70054c0fec015303c70054c0e84015303b50054c0f7c015300c70054c12c4015304d50054c13e4015300a9005ac00f4016b00b3005ac12e4016b05d3005ac1334016b04af005ac13d4016b04db005ac127c016b04e1005ac124c016b04ef005ac16ec016b048b005ac120c016b0479005ac02fc016b00b50067c167c019f04dd0067c1564019f05550067c016c019f0067005b402d609ce00b580a1802d2018700c90061c0d5c018705bf0061c0d3c018700af0061c00c4018700a50061c19e40187004f0061c10940187042d0061c10d4018705950061c15b40187000d0061c17e4018705f50061c01fc018704dd0061c12ec0187048f0061c167c018700cd0061c12b4018704a30061c1264018705bb0061c122c018704830061c11e40187046d0061c1184018700cf0061c1334018700c30068c0e2c01a304510068c10f401a304570068c1124088100cf82418033e08f200cf82368033e08c200cf80528033e009e00cf82128033e085a00cf821a8033e0b3200cf82b68033e00c600cf821e8033e088200cf82248033e08a600cf82318033e08ae00cf822e8033e029600cf8228802d6009e00b58212802d6085a00b5821a802d60ada00b582cc802d6014a00b58031802d6087a00b58220802d6089200b58229802d6090600b5823c802d608da00b58231802d608ba00b581ab802d60b7e00b581a7802d6015e00b58018802d608be00b58235802d608f600b5823a802d6015200b58230802d608aa00b5805c802d6016a00cf826a8033e09b600cf82708033e014200cf801e8033e015200cf80438033e00d200cf82418033e08f200cf82cc8033e0aea00cf82b98033e0ada00cf82b58033e011200cf80658033e09f200cf82e98033e09ea00cf82778033e09ce00cf809b8033e009a00cf81018033e017e00cf802a8033e012e00cf811f8023a019b05990066c0094019b04d10066c165c019b05930066c12d4019b04b90066c1304019b04b10066c1324019b053102614032e0ac600cb82b28184a019303570064c16fc0193034f0064c02bc019300310064c0294019305990064c02c4019300b50064c1354019300c90065c1334019704db0065c1394019704ed0065c02ac019704f50065c1744019705d30065c13c4019704f90065c158c019705650065c0f44019703ad0065c0fec019700a90065c00f4019700890065c052c019706130065c021c014100c981ab803260b7e00c982ca80326016600c98063803260bea00c9806180326014604ba8063c013c018f04250063c10b4018f04350063c15b4018f03930063c129c018f043d0063c12ac018f04410063c1274018f04490063c1244018f04530063c16e4018f045f0063c1224018f046b0063c120408ed00c380598030e095200c3824f8030e092600c382dd8030e091600c382418030e0ace00c382c98030e0cc200c3800e8030e082600c3820a8030e003200c381ab8030e0b7e00c381a78030e069a00c382b48030e01aa00c380a58030e082e00c3820c8030e018a00c382248030e08a600c3822f8030e08d600c3823b8030e08f600c382408030e08ea00c382448030e015200c382dc8030e014200c380778030a018b004f0062c1094018b042d0062c10d4018b056d0062c15ac018b043f0062c1104018b04370062c10f4018b042f0062c1424018b04270062c106c018b04210062c107c083900c382ca8030e06ae00c382df8030e0bea00c3825d8030e001a00c380598030e095200c3824f8030e0b2e00c382c98030e092200c382e68030e092a00c382508030e097a00c382478030e0bba00c382638030e0aee00c380758030e098600c3806b8126a017f004f005fc1094017f042d005fc10d4017f0575005fc15bc017f056d005fc1444017f0317005fc00ec017f043d005fc089c017f0441005fc11a4017f0449005fc11bc017f045f0229402e6009e00b98212802e6085a00b9821a802e60ada00b98223802e6071200b98226802e60882043c805bc0224008d00b582a6802d60aa200b581fa802d6080600b581e5802d6074e00b581f1802d6029600b5801e802d6011200b58054802d6014200b580338011a016704b30059c165c016705950059c164c016706610059c12dc016704b10059c14bc016705310059c12ec016704c30059c131c097900b18027802c6084a00b18216802c6086a00b182cc802c60b2600b182b6802c6076e00b181c5802c6077600b181e0802c608a200b18258802c6087a00b1826a802c609f200b18220802c60ba600b18224802c609ea00b1822b802c609da00b18230802c609ca00b18236802c609b600b1823c802c6099a00b18241802c60cc200b18245802c6096e00b182dd802c6095200b1824f8124a015f056d0057c15a4015f05ad0333402ae0b3200ab82b6802ae0ad200ab8276802ae0b8e00ab827a802ae0b3e00ab82e9802ae0cce00ab827c802ae006203e88052c0d5c014b05bf0052c0d3c014b05950052c15a4014b05790052c166c0af9) (ReplayFast.packedGroup 3 0x7d0014c02bc005305bf0014c0d5c005306230014c124c005305bb0014c122c005304830014c11e40053046d0014c1184005304550014c112c005304430014c10dc0053042f0014c109c005304210014c107c005304630014c098c005302670014c086c005303bf0014c087c005303ab0014c02fc005303210014c09ac0053025b0014c0854005300a90014c0f3c005300150014c1734005306590014c137c005304eb0014c19740053035d0014c104c005304150014c02b4005305970014c15a4005304c50014c131c005304cf0014c130c005300d70014c00a400cb059f0032c137400cb06670032c0a6c00cb003f0032c00c400cb00670032c03bc00cb03e70032c022400cb00b70032c012400cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cd0014c02cc005304a90014c013c005304250014c10b4005304350014c15b4005303990014c10f4005304410014c1124005304530014c117c0053046b0014c11dc005304810014c1224005305b90014c1244005304a10014c127c005304950014c123c005305770014c126c005305670014c164c005306550014c138c0053049d0014c12ac0053) (ReplayFast.packedGroup 1 0x14c088c005306030014c100c005304d50014c13c4005305990014c102c005304f90014c174c005304f70014c13a4005304e10014c136c0053))))
def a17 : List (Nat × Nat) := [(20,0x6d9063030416209304881c0090041), (82,0x39419c093), (84,0x7802f81780b805702b01500a0049810406001e), (85,0x1cbc17c0b805702a0126036), (87,0x133092038e04f), (88,0x26707202b012602c), (89,0x1bb8d5e093), (91,0x12805401a008203701800a404c024), (92,0x2f202a0126028), (95,0x18801780b804980b4052025), (98,0x1738a82093), (99,0x357033812604e), (101,0x26c07301f00e006e026), (102,0x3631ac44ae093)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b802580196047e008e8026c15d4009b05730026c15b4009b056b0026c080c009b00550026c025c009b023f00474011e0aea004782b98011e0ade004782b68011e0ad60047809b8011e009a0047802a8011e00a6004781018011e012e0047804f8011e013a004781868011e047e004780e98011e044e0410801fc057c007f0067001fc096c007f0267001fc0854007f021f001fc0084007f001f001fc086c007f0223001fc013c007f0425001fc10b4007f0435001fc1664007f0593001fc15b4007f0321001fc0ecc007f00ab001fc0f8c007f03e1001fc11d4007f03e9001fc0e3c007f03e5001fc1354007f04b1001fc13e4007f043d001fc19e4007f04b9001fc174c007f0441001fc12b4007f04f5001fc1124007f04a3001fc114c007f045f001fc11ac007f047b001fc120c007f048b001fc16ec007f0493001fc1264007f049f001fc1294007f04a9001fc12bc007f00b3001fc1334007f04db001fc1384007f04e5001fc13bc007f007d001fc198c007f05dd001fc02bc007f05bf001fc0d5c007f0065001fc139c007f059f001fc1374007f003f0023c0484008f00950023c0304008d006580af8019600d20065809b80196009a0065802a80196017a014e8010c15d4004305710010c15b4004305690010c0c940043022f0010c08b4004305ab03334007e0642001f81358007e04b6001f81318007e04ce001f81118007e042a001f810f8007e0436001f80548007e009e001f82128007e085a001f821a8007e0b32001f82ba8007e0ae2001f82b68007e0816001f82788007e0756001f83018007e079e001f82018007e0732001f81df8007e09f2001f80568007e09aa001f821e8007e0ba6001f82208007e09ee001f82248007e09d2001f82298007e09c2001f822f8007e09b6001f82358007e099a001f823b8007e0166001f82408007e0952001f82448007e093e001f82dc8007e0926001f82488007e0caa001f824a8007e0b76001f824e8007e09be001f82718007e0916001f82558007e09d6001f82418007e00fa001f832e8007e08f2001f805f8007e015e001f800f800860042006582cf8019609ce0065832f8019600ce006580148019607ce00658117801960b56022c8014c00f4005300890014c02dc0053052b0024400860ada002181cc80086087a002183018008608060021826a8008609e2002182cc8008608160021827c800860ba60021827b8008609d2002182708008609b6002182668008601660021825480086093e00218249800860b76002182458008609060021823c8008608da002182308008608aa002182258008608860021821b80086085e002182138008608420021820f80086009e0021821280086085a0021821a800860882002182248008608a6002182318008608be002182358008608ee00218240800860912002182dc800860caa0021827180086079e0021824a8008609220021824e8008609560021803e8008609be00218275800860cba002182b38008606ba0021820980086082a002181d5800860ad20021826e800860cce0021814d80086007e002180928008600620021803380086016e03e6800fc15b4003f0223000fc0e64003f043d000fc180c003f0403000fc1354003f04f1000fc1664003f040b000fc13e4003f05d3000fc13dc003f04e9000fc1384003f04db000fc1334003f00b3000fc12a4003f049f000fc124c003f05bb000fc122c003f0483000fc11e4003f046d000fc1184003f0455000fc112c003f0443000fc10dc003f042f000fc109c003f0421000fc107c003f004f000fc1094003f042d000fc10d4003f0441000fc1124003f0453000fc118c003f0263000fc099c003f021b000fc0efc003f021f000fc0eac003f00bf000fc117c003f046b000fc11dc003f0481000fc1224003f05b9000fc1954003f04e3000fc0854003f03cf000fc1254003f0491000fc1274003f04ab000fc01f4003f04df000fc13ac003f065d000fc1284003f0593000fc1734003f0567000fc0d74003f0413000fc1054003f0321000fc09ac003f025b000fc02a4003f00ad000fc1654003f0571000fc15bc003f0569000fc123c003f0577000fc126c003f0065000fc167c003f04dd000fc199c003f0021000fc0a6c003f003f000fc00c4003f04bb000fc019c003f0087000fc0f9c003f04bd000fc0224003f00b7000fc00a4003f0553000fc15fc003f0583000fc0214003f01cf000fc007c06d1006583018019608060065826a8019609e2006582cc8019608160065827c801960ba60065827b8019609d2006582708019609b6006582668019601660065825480196093e0065802780196084a0065821680196086a006582b68019607320065821e801960882006582248019608a60065822f8019608d60065823b80196090200658244801960b720065824a801960caa006582718019609220065824e8019609560065803e80196015e006581e78019609be00658275801960cba006581df801960aea006582b9801960ad600658273801960cbe00658026801960276006580348019604060065802a80196012e0065811f80fba0043056d0010c0e640043043d0010c180c004304030010c1354004304f10010c16640043040b0010c13e4004305d30010c13dc004304e90010c1384004304db0010c1334004300b30010c12a40043049f0010c124c004305bb0010c122c004304830010c11e40043046d0010c1184004304550010c112c004304430010c10dc0043042f0010c109c004304210010c107c0043004f0010c10940043042d0010c10d4004304410010c1124004304530010c118c0043045f0010c11ac004304770010c1204004304890010c16e4004306550010c138c004303cf0010c1254004304910010c1274004304ab0010c01f4004304df0010c13ac0043065d0010c159c0043035d0010c104c004304150010c02b4004303ab0010c15a4004304dd0010c199c0043029b0010c00fc004300310010c021c004303e70010c0224004301770010c00840109) (ReplayFast.packedGroup 4 0x4d50026c115c009b04dd0026c12e4009b04610026c167c009b04ad0026c11b4009b04a30026c11e4009b04830026c122c009b05bb0026c124c009b04990026c127c009b04a50026c123c009b04a90026c12bc009b05770026c02cc009b007d0026c126c009b04cd0026c134c009b014b0026c1774009b00af0026c136c009b05bf0026c1384009b03570026c13bc009b06230026c09c4009b04e70026c09dc009b01350026c0a3c009b014f0026c06dc0995004782488011e09da004780278011e084a004782b98011e0ade004780268011e09ba004782728011e008e005382ce8014e09aa0053826d8014e099a005383308014e0166005382548014e093e005382508014e09260053824a8014e0b76005382478014e0916005382bb8014e00960053824d8014e02820053802a8014e00a60085804f80216061a008580e9819ca008f05990023c15b4008f05a10023c168c008f05fb0023c011c010b06610042c139c010b04cd0042c13bc010b04e3026b401360922004d82b6801360ace004d82cd801360b3e004d80f28013609aa004d80238013609ce004d82778013609c2004d826d80136099a004d8059801360952004d824f801360926004d82dd801360916004d802580136009a008580a080216092a0085825080216091e008582bb8126a00cb004f0032c109400cb042d0032c10d400cb056d0032c15a400cb04410032c031400cb043d0032c106400cb0507020b4012e0aea004b82b98012e0636))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb70023c00a4008f00490023c032c008f054d0023c0cd4008f01210023c04a4008f050d0023c0c2c008f04f90023c104c008f05d30023c1054008f04f50023c0194008f04490023c114c008f045f0023c11ac008f04770023c1204008f04890023c16e4008f00470026c0edc009b03bd0026c1144009b00b10026c0f0c009b04b10026c19e4009b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x263001fc099c007f0223001fc0854007f021f001fc086c007f00a9001fc02b4007f001f001fc1664007f0025001fc164c007f0567001fc00fc008f003d0023c0224008f) (ReplayFast.packedGroup 0 0x1fc057c007f0087001fc01a4007f0067001fc0c84007f026b001fc096c007f))))))
def a18 : List (Nat × Nat) := [(15,0x1820b104982440e0041), (16,0x17c0b805b82b8150093), (20,0x128054012408203701800bc052024), (31,0x12f06082c412609102080bc052024), (37,0x192017c0bc04980bc05a02b), (50,0x1738a56093)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1af001dc0e94007703af001dc003c0761001b80af8006e00ce001b81908006e04d6001b812d8006e04c6001b81338006e0446001b810a8006e043e001b810d8006e0152001b80568006e0042001b800f8006e009e001b82128006e085a001b821a8006e0b32001b82c98006e0aea001b82b78006e0ada001b82b48006e0ace001b801f8006e0a1e001b82888006e0aa2001b818b8006e0826001b821e8006e082a001b82208006e0892001b82298006e008a001b801d8006e017e001b81138006e08f2001b81eb8006e07b2001b81ed8006e08d2001b81ea8006e0906001b82588006e0cf2001b826a8006e09f2001b801e8006e0112001b82458006e0972001b82e98006e03e2001b82dd8006e095a001b827a8006e0926001b82518006e09da001b824f8006e094a001b824b8006e0932001b82548006e095e001b82de8006e0166001b82468006e099a001b82438006e09b6001b823e8006e09c2001b82728006e08e6001b82748006e00fa001b82308006e08c6001b82798006e0296001b82ee8006e015e001b822a8006e09f6001b82df8006e0896001b827f8006e0baa001b81ab8006e0886001b82818006e086e001b82ec8006e085e001b82138006e0852001b82108006e000a001b820f8006e091e001b82bb8006e0936001b800d8011e0282004782828011e02a2004783238011e066a004780908011e02520047826e8011e09fa004781388011e0586029e8022c013c008b04250022c10b4008b04350022c15b4008b003f0022c1444008b043d0022c1104008b04490022c159c008b050f0022c104c008b04150022c1544008b015f0022c019c008b03210022c09ac008b025b0022c098c008b02670022c088c008b02150022c087c008b021b0022c02a4008b00ad0022c0084008b001f0022c1664008b05930022c0edc008b03bd0022c0f04008b04510022c0ecc008b00b10022c12c4008b06790022c1354008b04f90022c115c008b003d0022c0224008b04b90022c174c008b04610022c12b4008b04f50022c11b4008b04a30022c11e4008b04970022c120c008b05bd0022c122c008b048d0022c16ec008b04870022c124c008b04990022c11f4008b049f0022c1294008b04710022c12a4008b04af0022c1194008b04670022c02cc008b007d0022c116c008b04cd0022c052c008b05dd0022c02bc008b044b0022c136c008b05bf0022c110c008b04e10022c0d5c008b04370022c13a4008b04ef0022c10bc008b04f30022c109c008b04290022c13ec008b04210022c13fc008b041f0022c140c008b05d90022c0014008b048f0022c15dc008b049b0022c006c008b05050022c0114008f014d0023c053c008f01210023c04d4008f04dd0023c167c09cd004582b3801160436004581de801160b260045831180116003e004581368011604d6004580db801160366004580d7801160772004581e180116001e03c48002c15c4000b056f0002c04ac000b00450002c0c2c000b00050023c07340845) (ReplayFast.packedGroup 4 0x810022c12dc0961003b82cc800ee0b2e003b82ca800ee0b26003b827c800ee0c36003b82a3800ee0ba6003b808c800ee09ea003b828f800ee09da003b81ff800ee09ca003b826d813520037001f000dc086c0037021f000dc088c00370599000dc164c00370321000dc057c0037001b001dc0e9c0077039d001dc0e8c007703ad001dc0ea4007700b9001dc12c4007704f9001dc19e4007704d5001dc1154007704b9001dc174c00770461001dc12b4007704f5001dc11b4007704a3001dc13b400770479001dc120c0077048b001dc16ec00770493001dc12640077049f001dc1294007704a9001dc12bc007700b3001dc1334007704db001dc1384007704e5001dc13a4007704ef001dc01f4007704f3001dc052c007705dd001dc02bc007704fb001dc16fc007704ff001dc0d5c00770503001dc17640077003f001dc06ac0077003b0282400fe012a003f80a7800fe09ba003f809b800fe0b3e04e6801dc159c0077021f001dc0ea400770593001dc1664007703ad001dc13e4007705d3001dc13d4007704ed001dc0e9c007704d5001dc02e400770455001dc11840077046d001dc11e400770483001dc122c007705bb001dc124c0077049f001dc12a4007700b3001dc1334007704db001dc139400770679001dc0e8c007704b1001dc12e4007704ad001dc128c00770499001dc12bc0077007d001dc02bc007705bf001dc0d5c00770623001dc007c0077026d001dc09ac007701b7001dc06cc0077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x54f00a84011e0142005c8022c013c008b04250022c10b4008b04350022c15b4008b043d0022c1104008b04490022c114c008b045f0022c11ac008b04770022c1204008b04890022c16e4008b05930022c0d34008b034f0022c195c008b02730022c1374008b048f0022c1254008b049f0022c12a4008b00b30022c1334008b003b0022c14cc008b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1582308005600b6001582568005608da0015800a801360946004d823c8013606aa004d81da801360906004d82df801360916004d803680136093205ba8024c15340093) (ReplayFast.packedGroup 0 0x1580588005609620015833c8005608ae0015801e800560972))))))
def a19 : List (Nat × Nat) := [(2,0x10c04a01700a8050024c0e204901c00c0052026), (10,0x5e311684b81c80d405702b012606e02a00f806e03001780b005201f), (13,0x4bc1820b1049824408202f), (29,0xe0626704981c80d40660320130090022), (31,0x26a1330930490170078033c100071037014006002d), (34,0x1c7067824c0d40660320130090022), (35,0x12e05f02f01700ae054024c0dc03e01800bc05a00e), (36,0x5c01e007103701940a0030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<856 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<856 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<856 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<856 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<856 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<856 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<856 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<856 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<856 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<856 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<856 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<856 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<856 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<856 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<856 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<856 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<856 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<856 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<856 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<856 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<856 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<856 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<856 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<856 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<856 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<856 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<856 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<856 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<856 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<856 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<856 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<856 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<856 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<856 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<856 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<856 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<856 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<856 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<856 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<856 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<856 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<856 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<856 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<856 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<856 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<856 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<856 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<856 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<856 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<856 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<856 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<856 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<856 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<856 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<856 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<856 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<856 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<856 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<856 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<856 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<856 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<856 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<856 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<856 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<856 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<856 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<856 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<856 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<856 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<856 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<856 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<856 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<856 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<856 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<856 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<856 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<856 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<856 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 36, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<856 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5028) : outRef i%2≠0 → outRef i/2<856 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5028 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5028 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5028 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5028 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5028 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5028 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5028 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5028 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5028 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5028 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5028 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5028 → wantedMask (newAt (704+i.val))=get4 s20 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5028 → wantedMask (newAt (768+i.val))=get4 s20 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 24, newAt (832+i.val)<5028 → wantedMask (newAt (832+i.val))=get4 s20 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<856) : newAt i<5028 → wantedMask (newAt i)=get4 s20 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
