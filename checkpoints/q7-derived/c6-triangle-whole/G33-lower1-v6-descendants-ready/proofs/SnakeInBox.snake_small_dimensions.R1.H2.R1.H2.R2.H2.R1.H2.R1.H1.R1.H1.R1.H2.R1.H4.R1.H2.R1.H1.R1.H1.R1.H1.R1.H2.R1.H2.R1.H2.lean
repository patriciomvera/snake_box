import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xe6c8e41ec827e443d0fd43850bc08ac22c1e8422d08b822f218485f21750e042ec1ba06ec1bc435417405d87bc0e603930e546fe0e5862e43ed0df42e847e09d027309c90de42e4226089c22915f057915dc57642e01b406d50af05bc17006c427609c426f09b016d05b827009b826d else 0x1c34721264c71d296471e263cacd1c7c990295cadd1c809912960acc1c089772914ab91c0497518d48ea18c88e72adc63423a09e94519113440485415b456c160857e160c56015749e81578a43157c84b279d10043910bf1210483120849826787c44510468266c39d0e648e60e68971) else (if page < 3 then 0x4328989262112d24489812608cf923bccf72148cde47451c2468112b43710b544690ea431c71a1c607162ff0bfd1c2870b1c24c5518ec639314d106431856e470d0db2cd450a159856430d90c512150da46710d942c8b340e942890a202850a102830a1828143610b1435d0b044090c1 else 0x1224eab3750dd33a88ea1374046a11b0e960e3c23638e4e36382ce0a3820e0738181f306fc1c12bb0aef2bc8af42bd51f947951d7463918345e9162454913b448110d43b90cd31b0ad92b60ad72b58ad545c1151319cd812af8ac03160ac13168cfc3584a49292ca4c30f89ed44e110a)) else (if page < 6 then (if page < 5 then 0x39dcf313d38f5f259496625ac968259cf46237085a2160e28389cf453898f3e388cf3d20f47b83774f263764f1b1e8cf1239d0ebb39c4eb93bc4eba3b88ef01bc06f11be06f51bc8ed53aa0ea73aa4ed2189062a18a062715c4e203b50e1e3874e1b3b34ecc3868556154ce95121c488 else 0x2dd0b702da4b6f38b8b6e38b4fd72db0e2b38a8fd12cb4b2c2cccb2b2cc8b313ee4b2a2cc0b2f2cb8eff2becb002bdcaf82bf4b052be4afe2c04b062be8aff2c08b043bdcf633bccef53d84f903bd8f623ba0f573b94ee63e38ee73d54ab02accab23b04ebe2904eb23ca0f323d44f60) else (if page < 7 then 0x3da8ff93d94f6b3fe8ff83408f5a3facf5c3fa505733d105233a4f383cf10493368caf32b8cad32b101a31c8c713be8ff13bf4ef83fccefe3be4ff43fc0efc3fc8eec3bbceeb3f98eea3bb50243f90c503b20ec64048bf92fe0e813a00fee3f08e7d3f7cfde2f24fba3ed8fb53ee0fb7 else (if page < 8 then 0x29349a0265898323c8869214c7cb1c9070c18f0589159c4a20e9828b3e90fa53ea0fa63eacfa73ea8fac3eb4d9f3678d9d3670d9b3e850613e64d90363cd7f3e4cf953e5d0293e50f9640acd7835dcd763e00f82405cf833e15019413cd3934e0d3434dcd3634d4d0d3430f663d90001 else 0x260097025408f0298088020007f01f407b01e408501e0067017c066017405a0160057015806301540510540149051013a058012f04700d9031c0a500e003600d0fec2f34fd02d40fae2c2cfa32b98da73690d95360cd6334f0d113420cfd33cccb531e0c6b3138c032b8cad12b08a60)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4f811b0460121045c11604801130478101042010703e80f703b80ec03940d703540df03500d303780d203700d1033c0cd03180cb03100ca030c0c903080bf02ec0b202e40b102bc0ae02b4158054414504f0130058c11d04100f4036c0c802900a302880a902840a002a009f029c09c else 0xeb1340480c17934393324cb53284a54c734c753184c4930c49d0b4e49acb0a4bf12f749812f32b2d2584bb8a564ba52474b9098e4b7d2de4b692d948c92311e992274b4471c4b392cb485046d4b1920808dd2040710143055814e0500136056c155051c13f04d012b04cc1540530146) else (if page < 12 then 0x4e6d39a4e64cb34a313974a2d3964e54c514a193934a153924e44c344a0d2824a0538e301527b4e3127a4e2d38a2f3127849dcb7549bd26e2ce13794de13744dcd36f4db936a4da52414d9536425c123e4d8135f238d35b4d6922c48ad3561c992224d4d3521bf134e4d353494d2120f else 0x2ca4b282c9ccdf33f8ce71c94ce0162058731585863150c52128449e2c98b24127cc372c8cd553170c400eacc5930f4c3807bc17704d4123043c10e02ac04e007001a05780aa013401b005d3af4eb92b434f52b04ea53a834ed2a44e953a433d529f4a793a1336d29c4a6d39d32d9299)) else (if page < 15 then (if page < 14 then 0x4094fd8408ceb53ef4fbc3eece9e4031009401ce863a44e8e40a8e8d40610143a3100b40210063938e4d3f9ce4c3f88fe02d3cfc437f8fb33ec8dba36ad00a3fa0fe33f30fc73f04f0c3c28f093a2ce893a20e8738a4e21387ce0c3824ddf375cdd53760dc6351cd3f219ccfa33d87c7 else 0x410c1672388d2f36e4d9a3a14bdf4114bd623648d847f8ce52aecda127b10472bd92c24ad52a54ab4da84040f113c2ceca480137e4df4f7441990654190f4d3f74f4c4168f4b4158f2b3cb8fbf3ef903d40ecf073c40f0f416cf0e413904b3c3503e40f103a3b84ede3b810273f64edf) else (if page < 16 then 0x10015a00f80be00fc0201bd808a00ec960023006c03601273bec166049011004f4049057c96a024495e012006901cc077042c0500234132024c06802f00bd023896c054808b011411f15f410a038809d0400717026896304540fb1bcc28a008cdac013016904480182c9503906c0019 else (if page < 17 then 0x194109016c01e012c492011804702480520250054014c06e01087b300e8021043001d03380dd03d803d05885df01ac06d3a10962048803c2ae09692fc804418acda90590075007c07604a010d010c06a01d008705a80221bd00720418099040809b1bdc16804940e7054c11a0340114 else 0x4ec00e000e405c31b490f03841110128126033004104ecdaa01bcb7304a4161)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2193ab25740473bf53ab02313ab4ead3ab02613ab12193ab4ead3ab4eac1064eac07704e0674040003f033c08f4ead3ab4ead3ab02013ab04041164eac09c0214ca2007c03203553ab00940680088da6000410d045c04c008003e0a10026008c021047c02432a8efe007809b009c01d else 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4eac13e4eac07f4ead3ab01213ab4ead3ab4ead3ab4ead3ab4eac04901293ab040815e4eacff44eac09e4ead3ab032406005200cb040cca54eac12a019cf5c3db13ab01d816402753ab36940f94eac96804d40f702f13ab4ead3ab4ead3ab) else (if page < 3 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4eac0d64ead3ab2bc93ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4eac0644ead3ab4ead3ab369c10538581f24eac0654ead3ab24293ab4eacf9d4ead3ab12493ab03e93ab4eac0c8 else 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab)) else (if page < 6 then (if page < 5 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab else 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab) else (if page < 7 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab else (if page < 8 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab else 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab else 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab) else (if page < 12 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab else 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab)) else (if page < 15 then (if page < 14 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab else 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab) else (if page < 16 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab else (if page < 17 then 0x4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab else 0x13ab4eac04401085534ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab4ead3ab)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x820310178046080c405e02d9702b80dc03e01800bc054026de02f015803e5a11f9684765a1199684465806c01e00c005a02a0120032580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600c005a02a0120032580ac03600f005a02a0120032580ac03600f006002d0120033580ec05e02bd603b01680afb01780b40572908cca42232805400e006002901300900112805401a006002901300900112805401a007003001480900112708bc9814c06601700a004e02200349814c06601b00b804e0220036e02f014809f081040420118202100c80460808403a011c2041010807e0808403e0118202100f80763e11d8f84663e1118f02780bc03e010007c034016be01f00b803ff00f805c01ff00d805c01f1d08cc742231c04e00f004001d00d00500191c04e017004001d00d00500191c04e017007802000e80500196c07601f00ddb01d80740376c03e01d00df601f00e806e321118c026007002000c80580280088c02600b002000c80580280088b843e2c09601b0078030017009001a2c09602b0078030017009001a2009002800c00400110060023f017807c01f4409e011007e202f008803e100f804401f0e047013805c010007802800d0e047013805c01e007802800d3c05e011007cf00f804401f7807c02200f,0xf000ed20ea40e400e120dfc0de60dd00dba0d560cf20c8e0c2a0bc60b620b340b060ad90ac30aad0a4909e50981096b090708a308760848081a07ec07be07900762074c0736072006bc068e06610635061f060905a5054104dd04af048104530426041003ac0348033202ce026a020601d901ab017e015100ed0089005b002d0000) else (0x50010004101f00f0070030010608204082021c104081040638204101880870410204101ce08104072021c102080e40638208102080f70408203d010e0810407a031c102080f40738208102080ff0408203f010e0810407e031c102080fc0738204101f80f7f810407e01ffe04101f80bff810407e037fe04101f80ee080fc07601f8203f01d80bfe810407a01dfa04101e80b6080f405a01d8203d01a80b7e810407a03b8203d01d8076080f407602d8203d01d80d67612d9d847e7611d9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401af603b019806fb01980ac037ec07a03b00df902080e40330407202900cf902080e406b0407203500cf902080e406f0407203700cc101c80dc0530407203701acdc23b3708ccdc2233605b01d807c03801b80c802d3605b01d807c03801b809802d3605b01d807c037019009802df80dc04e017ee03901b80cf901b80cc04f35096cd016807401e00e006a02400a7603701a80cf881040620118203101480478810406202d8203101680478810406202f,0xc930c2f0c000bd10ba20b730b440b150ae60ab70a880a590a2a09fb09cc099d096e0940091208e408b60888085a082c07fe07d007a207740746071806ea06d406be06a8064405e0057c054e052104f304c504970469043b040d03df03b10383036d0357034102dd0279021501e801ba018d0177011300e600b8008a005c002e0000)) else (if page < 3 then (0x2e2111b803c010007103701b00a0030b803c010007103701a00a0030b7849edc0ee03801bc0d406602700bbf81bc0d602ffe07103780bff81c40de06be206d03580b7e81c40da06bf207103480a7c81c40d2067b18566c6151b1851ec6127b1845ec610fb0847ec2119b08446c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280083081740b2051c205f02c8147f817c0b601ffe06102f807f0817c0b601ffe06102f816fe81840ba01dc205d02d8077e81840ba05bad8476b6111ad03680f405e02e016c09401aac854eb2117ac03600f006002c81580a8048ac03600f005902b0150090018f206102c8067081640ae019f206102c815eae111ab03580ec05e02c015c08c016a9845ea2147a8845ea210fa803400e00600288138098048e206102880473c0de04f007e7817c09e00fcf027811c01fbc09e047007df027811c01f9e04f025803e7812c08e00fa5845e9610fa3845e8e10fa0847682111,0xb660b500aec0a880a720a0e09e009b209840956092808fa08cc08b608a0088a0874085e08480832081c080607a2073e06da06ac067e0650062205f405c60598056a053c0526051004ac04960480041c03b8038a035c032e031802b4029e02880272025c01f801ca019b016c013d010f00e100b20084006e00580042002c00160000) else (0x1ac0b604f025c12408600b6b82dc13e097d704f825c10f6e09f04b821f5c13e09904bdb827c1320979f04c825c10fa809c04c025412408400a6a02d013809504902100296a09d04c8257401600a00488238118010cc056027012008d04200333415a091046e6827412208dcd04e82341175a09d046822f3412208d045d6824411a08b9d0488234117940aa04d023811808b0055402601200890430210011900a8048022410c0840044081c40c20418103f81840830207f0388106040fe079020c081fc0fa041bf85c6fe161bf856efe141bf84eefe137bf84befe12dbf84a6fe11fbf8476fe119bf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fafa135be84b7e81ec0da05d8103f81f40f7fc0f605b01dff03d81ac077fc0f606b02dff03e81ec077fc0fa07b02dff03e81ec0d70207f03c81dff81dc0ae037fe07703380dff81e40ee037fe07903b815fe81e40ea035b884a6e211d,0xc810c2b0bfc0bcd0b9e0b6f0b400b110abb0a650a3609e0098a095b092c08fd08ce089f0870084107eb0795073f071006e106b206830654063e0628061205fc05e605d005ba05a4058e05780562054c053604d2046e040a03a6034202de02c802b202840255022701f901cb019d016f0141011200e400b60088005a002c00160000))) else (if page < 6 then (if page < 5 then (0x6082c415e091c105882bc153820b105782b70417e0b1057df02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805dde0bf05782afb01780b0056829011802cea05d02b81580ab05100aba81740ac055828811402aeb05d82ac117d60af055822fac1760af055dd82bc15608beb05782b41575e0ad055822eec15e0ad055f402e01600a90520220051cc0b6054029c1440860137382bc14e087e705b82bc14f5e0a9053821edc15e0a9053f202b01500a505102100496a0ad0548297841820a1048f08304142099c10508274123820a104e8267841820a104fe0828413e099c1050827c13b820bf050827ef814009f04d025811c01ede050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01edf05f827c137be09f04d825efc13e09b04bef828413e097df050827c137780a004e826812808c00e6e02f014009d04d0250039b80bc050027413408c00e6e02f014009d04a0230039b40ba04e026c12408a00d6d82ec13608bdb05d827c137b609f04d822eec13e09b045dd827413608bdb04f82741377609f04e826e7c13a09b045ec02e014009904b0250031b00b8050026412808800c6c826412e095d604f026012e092043005b5816c09804b824810c016,0xf8f0f600f310f020ed30e7d0e270dd10d7b0d250cf60ca00c4a0bf40bc50b960b670b380b090ada0aab0a5509ff09d009a10972094308ed08be088f08600831080207d307a40775074606f0069a064405ee05980569053a050b04dc04ad0457040103ab035502ff02d002a102720243021401e501b60187013100db00ac00560000) else (0x7603701a00cd0650230099d60db065812f3c19608b025f5833c19604beb067832c117b60cf065812f6c19e0cb045f5836c19e0cbdb066832c097b60cd065822f3c19a0cb045ed833c19a0cbe7063821c08fae0c7043811f9c1ae0c7023e7831c10e047e7067831c08fae0cf063811f9c1ae0cf063e4831c10e047e7064831c08fae0c9063811f3c1920c7023c001820be05e02e01600a0808304142041808304162041c10588284083820b90508107041720b1020c041820bd020e082f4142041c105e82c4083820bd05c8106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e8107fc1820bf04fff830417e0afc105f82bc13f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bff41820bd04efe830417a0adc105e82b413b820bd05a8277f41820bd05de082f417609dc105e82ec15b7c0bc05d82c815409a01d7d02f81780bb0590268075f40be05e02ec15409a01d7c8304172099c105c82a4133ec0be05c02dc1640a601b7b82dc166097f705b82cc14fe20c105882a7c41820b1056f883041620af,0xcaf0c590c2a0bfb0bcc0b9d0b6e0b3f0b100ae10ab20a830a540a2509f609c709980969093a090b08dc08ad087e084f07f807c807980769073a070b06db06ac067d064e061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d002a1024b01f5019f0170014100eb00bc008d005e002f0000)) else (if page < 7 then (0x7f83bc1d60afff07783ac19fe20ef06782bffc1e20ef057ff83c41de0cff107783ac19ff80f007683901980ac0367883b419a0adfd07883b419be20ed07582b7c41da0eb066fe83c41da0ebfa07703b01d60ca05501aa020f907883a7e01d20e60720320150068f10748324153f20f107482a7e41e20e9073fb03b81d00e706302980cd0007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1c20df06e8367f81c00df06d035819c05efe070037c1b40d604f017bfc1be0cf04fff837c1ae0cfff06f836c13fbe0db067827ffc1be0db067ff83841be09fe106f833c13ffe0e106f833f841be0d7067f0837c1b609fe106f836c19ffa0dd0668277f41c20dd04ef0837419a09dfd070837419bba0db0668277841ba0db04efe83841ba0dbe106e836c19bf40de06e036c19409a02d7c83841b2099e106c835c133f20e106c835fc01c00d10670320120050f007003441980c80480143c41a20cf048f0834419e091f1070834419fc20d106783274419e0cd048f8834419e0cde1068833c19bdc0de068033c19408e02777837c19e0c7ef067832c18fbe0cf065831fbc1a20cf063ef834419e0c7,0xde70db80d890d5a0d2b0cfc0ccd0c770c480c190bea0bbb0b8c0b360b060ab00a810a520a2309cd0976091f08c80871084207ec079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903c303940365033602e0028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (if page < 8 then (0xb701bd980cec40635e02fad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f8083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41f20c18083fc1c20c18083fc1e20c18083fc1f20c18083fc1fa0c18003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1f60df05fff83ec1ee0ef8003f41f40f407603701790007e83e81e80dc05e01f2000fd07d03b01b80bc03e7f03f01f60f207502e80f5f60eb06d82effc1f60db05dff83ec1d60bbff07d83ac1b7fa0fb06d82eff41f60eb05dff83f41f60db8003e41ec0f407402e00f10007c83d81e80d805c01e2000f907b03a01b00b803c7b839c1ae0b7ff07b835c16ffe0f7073835fe41ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839e000f107703b01d00d00384001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e1fc0f007783a81cc0ce0377f03c01de0ea07302b80ddfe0ef06782bfbc1ce0cf057f783ac19e0af,0xd440d2f0d1a0d050cf00cdb0cc60cb10c9c0c870c720c5d0c480c330c1e0c090bf40bc40b940b640b340b040ad40aa40a740a4409ed0996093f08e808920863083407dd0786072f06d906aa067b064c061d05ee05bf0590053904e2048b045c042d03fe03cf03a00371034202eb0294023e01e70190013900e3008d005e002f0000) else (0x2e813c03a00f0016d813c03600f0016b813c02e00f0016a013c02800f00168c13c01e002f28270038005e004e0180038005ce04e0138038005b604e00d8038005ae04e00b8038005a804e00a0038005a304e007000b3c09c00f007000be609800c0016600e6018002f28260030005ce04c0138030005ba04c00e8030005ae04c00b8030005ac04c00b0030005a804c00a0030005a304c006000b3c09800f006000b3809800e006000bf809303e0017e0126078002c981cc00be0093038001794126005e0049818000b9c0930270016b812602e002d6024c0580059e049807800be6090008001754120010002c98240020005e7833b9e04ee5832b9604ae3831b8e046e0830382040808207fc0fffa07dfb03dfb81dfc40e3de06fed036f581afa40d3c2061df02fee8177640b3a2051bf01fde80f6ec07772039,0x9ce09920956091a08de08af08800844080807cc07900754072506e906ba068b065c062005e405a8056c0530050104c50489045a042b040903da03b80389035a032b02fc02cd029e026f0240022a021401fe01e801d201bc01a60190017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1e00d50380017f819c07e0270017e019c0780270017cc19c04e002e701cc09c005f006701c009c005e5067013800bc00ce030013800baa0ce0270017f817407e01d0017cc17403a002f282e8074005ce05d0138074005e505b00d800b9c0b602700d800be60b401a00173816804e01a0017f815c07e0170017e015c0780170017cc15c02e002d701cc05c005f005701c005c005e505700b800bc00ae03000b800baa0ae01700173815c04e0170016e815c03a0170016d815c0360170017f815807e0160017cc15802c002f802b00e002c002f282b0058005e00560180058005d505600b000b9c0ac02700b000b5c0ac01700b000be60a8014001780150060014001754150028002e702a009c028002db02a006c028002d702a005c028002d602a0058028002ff028c0fc005fc05181f000b46073002f8028c0e0005e0051818000baa0a3002e7028c09c005ba05180e800b6c0a301b0016b814602e002d6028c058005fe04f01f803c005fc04f01f003c005f804f01e003c005f304f007800b3c07300f0017c013c07000f00179413c01e002f002780c001e002ea827803c005ce04f013803c005,0xd390d0a0cce0c920c630c340bf80bc90b8d0b5e0b220af30ac40a880a590a1d09ee09b20976093a090b08dc08a008710835080607ca078e0752071606e706ab067c0640061105d50599056a052e04ff04c30487044b040f03e003b1038f03600331030f02e002b102820253022401e801ac01700141011200d600a7006b003c0000) else (0x212049004ab3154e9f081e06043001a6e07701ba57126e4d121e4311ce3911744bf2f03780bd17089312086b0d084308081b0307ee24b92819404afd87c224791818c046f8079be60ee7b81d188f7b81d2c780bc01e74838f11cf4438f8e0170038e386f7bd0d94463bd0d9e3005800c3661a9ec8351d4867fa80cf73e19488973c193889624052009328189888726189c400a00106242ffbf85d7750b5442b0a02500296a0b06c015588360c0460032aa104c100880047f01f80e6005fc07981f000bf00f303c0017cc1e0070002f801cc0e0005fe07281f800bf80e503e0017940e6005f007281c000be60e00300017800e6060002f283800c0005fc06a81f000bf00d503c0017540e6005,0x85e083a0822080a07e607c207aa0792077a075507310719070106e906d106ac0688066406400629061205ee05d705b3058f05780554053d0519050204de04c704b004990482045e043a041603f203db03b703a0038903650341032a030602e202cb02a702780249021a01eb01bc018d015e013c010d00de00af0080005100220000)) else (if page < 12 then (0x704378f02377f00376cc00e00306f036d896f781b77771b644b7bb8db7bb0db32d03680b5b70d8e257db86c9db46c512beda363ed8362cac0d602b6c83598957631ac44abb10d5e255d886b19501a8054d6469d127eb234feb034d893f581a77571a6e4e067013b4f1a2449ba70d0e24d93019804cd10673124e8633889264806401232e19272d191f2418d72318cf1a188719187f1018370f182f0617dc45f830bf3828bef1702b805d7e0bc622dbf05e5bec5e38b015802cbc85d1bc45cfba05bb111dce2dc888ee716ee22051008add169443f6e8b4f6e0b4b0f027803d698b27690b23648aff640afb5f0ace213,0x77b0763074b0733070f06ea06d206ad0695067d06590634061c05f705df05c705a3057e05590534051c04f804d304bb0496047e04660442041d03f803d403af038a0366034e0336031e030602ee02d602be02a6028102690251022d020801f001d801b4019c0184015f013a012200fe00d900c100a90085006d0055003d00250000) else (0x3b819c08fbc0ce047d2067023f7034819fac0d7ce067b101c80d4066032008b5819fd816c0377c0b601bf605f02ddd02d806fd81740b77c0ba05bee05700bd7023805fb815c08f7c0ae047b205700bf702c815ec815c08fe6073db02deb815ea407202d01580a8012e605be6057b6057a503280d404e026012c01546033015809c048023801b28016a801668016480165002d400ba0059002c280163002cc00b6005e005f2477fefc76bed4755139ce40f20397563a089c7ab1d0faa1d067007801c3a11cb44d7d08e5fd00e5b3503a80d5cb8e32267e58717133f2c38cccc0e603371838189978b1c044cbc58e073203900c9c10dde261,0x7ba07990778075707360721070c06c206ae068d066c064b062a060905e805c705a60585056405430522050104ec04d704c2047804640450043c03e5038e037a03660352033e032b0319030802f702e202cf02bd02ac029c0284026c0247022301fe01e601ce01aa0185016d01550131010c00e700cf00ab00860061004900250000))) else (if page < 15 then (if page < 14 then (0x1f60dd06dee836c197be0dd06deb831c12fee0d7063ef835c18fb20d7063ea8257d41abba0d5d906af903681ac0d404979824f6c127e60dbd7049f9835f6c1afaa093f306aed83575c1abda0cd046ee833411bda0dd066e8833411bda0d1066ee834419bd40da067033019604ad906883272418e089e9064831f641920c7e606b03381900c70437203501980c80427283579419baa0cde5064ea832734193660a3ab051d3828ecc1273609397049ca824f2c15608bcb04d822eac13608bab046822e6c11a08bc7053821f1c12e087a704b821e8c10f16087f6073ee073de06b015fb03781af781b40d79c08e027,0x76907470725070306e106bf069d067b06660651063c062705eb05d605c105ac05970582056d05580543052e051904f704d504b30491046f044d040403e203c0039e037c033302f702e202cd02b802a3028e02790264024f023a0225021001fb01e601c401a20180015e013c011a00f800d600c100ac009800840063004200210000) else (0x1acc1cba701ca0058b01ca0bc05802a8059e00e505f82800e1dc0e506082f816c0af055023810d3f03e81dc0e106f030417c07ee5070837c19e092e3819c09fc641e40ea07371c0ae04fbf00e505e02c011602ce505e02c015a08b0167283812b071c19e067be03f010007f03e81d00b804101df0107f03c81d40e607201faf80fc04001f40f4079036010406bd00e2e0ea0737e03e01e00a30408107c989ffab89cf9789ae5789be8812408a04302136c19c44aa1c706b57e051f602f01600ad051fd02f81760b2055026b9c1c6ce465dce065bf3059fd83cfdc1e7ea0f3fb07582afec1d60cbef07582afec1de0ebed07582afbc1da0ebe7063829fdc1ce0a7ef073831fa41ce0c7ed072f48397c81d40e6072028bcc147d60a3f3075f3828fcc1cfd60e7e5051f98397ac1cbce0e5fb06d826f6c19609bdf06d826fec1be0dbdf06d832f741b609b,0xa490a310a0c09c10985091508b008740851081f07fc07b007670751072006af065605e505b3056a0552053a0522050a04ce048f0477043b03f203dc03c403ac03970382036d03580336031402f202d002ae028c026a02480226020401ef01da019e01890174015f014a01350120010b00f600e100cc00aa00880066004400220000)) else (if page < 16 then (0x1fc0c103f81b80bc05b027810407a02000e8068022005fe06d03580fc005e0063830417c0b004f826c11c05e02d814009e04702080b804001d00d004400be20eb06382f81600af04700b8058005e0063830414409f04d816c09e04702080f404001d00d004400b9e0c105f027c12c09202d813c08202000f007403401100780178419e0c105f027c12c08e00f7002000c205e02d814007802000e8017040b004f020807403401900880179c19e0be05802bc11c0870174001ca0e006e02f017405e028010404001d002f5838017c0ba05802a811c06e03301780b405602080b804001d00d0016f81600a304700b800b2d83c81b40d6049015800bbe0d704ff903a81cc0e406d035800bc80d406602d015800bc80d406602b013800bdc0e506802c00e0005e004001840bc05c02800c0040011002f1c1e40e406b835015e0a204e826812408e002f7039c1820be05782a411c02e94033c1820be04f02380ce03801800b803c005ee075830417c0af054828812408e04200bb3c17c09e047010406202e00f004400b9e0c104f02380820390170078032005da060827c134096047010405c01e00e00176819e0c105f027c13409604700780380058b81680ac04e0238017901680ac04101f8078036017002e7830413c08e01b00b805001e002f003681ac060002e082b813e09a04b02380c002e00f00170416009f04d025811c08003801980b4056028013c08203c01c00b8058028010007803a019002c001d60dc05f02f01600af04701f00e002e0160017b81d60c705f02c015e08e01700b000b0007383041600af04f826812c08e038013c05c02800f00179c18e0be05802bc11c02e8003941b80bc03e00178010006102f01700a003c010007400b8205c027810407202000e804400bb40d6067013800b7f03b01b807c03b01c00dc06002f013006ea008103f814409c041002cd007803801a80c800bb409e027007800b820bf04f81f8074005b002000c205e02c01400416204f019809c01e002f5833c1820b0057829813e08e0177503800c004e002f502e809c03a002f0833c18209f04d025811c01ee0013c01f980ac04e017007801e005aa40849f82fc100075833819a0b003b01b80c205b0288138082011002e9a33880179c19c0560270016300ce04c016009c02000b002000b9c0ae047e0a0e488024009e03001000440180088c03941300580100058010005,0x1b551aa41a68196918ec1821175616f31676160615a3150b142613dd13851363130d12c5127d123411b7111f10bc10240f9a0f1d0ea00e160d8c0d420cd30c630c270baa0a7709d209550896084007f60779070906cd064205eb05a10565051c04c5047b040b03cf03930330030d02b802a001d301ae0172010100e000c800640000) else (if page < 17 then (0x6d0358130018002df82c415207f02000fe06e02f015808e03e002f803781b40d005002040fe04e020806000bae017008803c00b00073835019e0b0057010406202e0088016220fe06082e80fe07a037017808203e01d80dc0340178003b81ce0b805802bc13c08e02080c405c01e0088016000eb073033c1780b0057827811c04101880b803c011002c441dc0e705f02bc15009e047022c082030017007800bbc0c105f02b812c08e0170078030005b103c81cc0c105f819805c01e002f283781820be04b023803c018002ef030417c09604701cc03c018002c7008203b0100074034005e083bc1d60de06c033819a0ca057826411607603701780b604e01f0080034011002f703ac1cc0c105f02d815e0a2049023810c084017009b6019c0c806082dc15e0aa04b023810c06802d813808202e0130060022005e0005c01e005d7065831c09c047002e08104032017008803c00bb40d606082fc06c02e002ed035815c02e002ed035816c036002eb030417c096047015809c04101b00b803401900880165707503981b60a2002e6830416209d04d025008201cee075831c17c0b00578238082030017008003a01a002f9830417c09602080d806002000e806800be40ea07303681ac0a204975833c17c0b0057823811602e95c19c04e002eb830412c08e02f015809c04101f00d805c01a00c804400b3f05f81fc07603701780b603e01de082dc15e0aa054823805d33071c1ae04f8003b81c00da06b03401900bc058028013409204302000c205e0180080038011002ea82f014009d04d00728813e09d04d8218109b40d605180175c14009f04b023809c01e00e00170417c09f04b016c08202000f007003401100780176819c0c105f027c12c08e0270078038005f306f835819c0c104e81840bc05d02d8017c81ac0c704902280cc05b02380176819c0c105f027c13809604701780a0041017008003c01c0088017681ae0cf06082f813e096047010405c01e00e006800bb60cf063828013e096047011c03c01c002ed035813801c002e9c3398016d015809c02e00f003c00bb60c105f027c13a096047007b681ac0c104f825811c05a02b010405c01e00e0017681ac0ba01d0016780ac04e00f0017681ac09f04d8218074005e106082f813e096047013803c005dd06d82f813e096047007abe14fc00be40da06b02480b4056002de02e012607c03c00d000b00079837017807c002ef03681a00cf057828813608e03f013800bb40ae049013805c005e006d018009c005,0x1c9b1c5f1bc71b3d1b011a7619c41912185317a1172416b3164315d3157c146f13be12cc129c125311fd11a7116b112f107e10330fd00f1f0e950e3f0ddc0dab0ced0c7b0c250bf40ae70a9e0a550a2609b60912088807fe078e06b60605057b053f051a04c5046203be0382034602f00280022a020501af0159010f0085003c0000) else (0x8804001fc0f007783981b40d6067832018e0af051028012008403f81e80dc05e027010407c03b0100068030011006002000b6e44ae0ae0170017581820be057827811c05e027010407c02e01000680300170088017201820b1057828013209604a024010c04100c00167007703ac1be0da06b034019a0c105782780e005ef307703981820be05782a8144096047021808202e9603cc1b40d605782ac1160410180017781b40d605f028811c06f02b013800b2b83981ac0cf06382f815e0a20470218082031017004400babc1b40d602d015800b700b104a01e40ee06f035819e0c105f02bc14408e037016c0a004e02080c005c005de06d035819e0be057828811c07603701a00bc051027010407c0300100068022005ef07303681ac0cf05782880e0005eb067832c1900a20430212380f306d035817c0af04e022c08202000d0017b01c20d0066832813a08b0267983581820be057822c0fe07b02d8017c81d40e606d0358144005,0xb4809b9097a08a207fe075806b4063605b904f904ad03a00294022401ce013600d300560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1106 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5040 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100014001804004408180000080050001001084004000400040024800000105021120
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5041 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5041 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5041 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5041 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5041 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5041 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5041 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5041 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5041 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5041 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5041 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5041 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5041 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5041 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5041 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5041 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5041 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 18, refAt (1088+i.val)<5041 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1106) : refAt i<5041 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5041, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1106) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5041, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1106
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35811e800d60c7a00358083800d60c8a0035833e800d60d020035833f800d607c200358316800d6003200358003800d600fe0035809a800d60bc200358421800d60c820035801a800de07d200378334800de0cde0037811b800de0f2e00378159800de055a00378153800de1002003783fe800de10a60037840b800de03a2003780d2800de038e003783d5800de02aa00378054800de08160130801ac2174006b0429001ac00cc006b0433001ac1d1c006b042b001ac1984006b0815001ac109c006b0859001ac21e4006b062b001ac0f94006b062f001ac0054006b07c7001ac194c006b087f001ac08f4006b0833001ac18f4006b0107001ac1914006b067d001ac19fc006b0671001ac0f84006b062d001ac0064006b0007001ac01fc006b042d001ac1784006b0843001ac0b4c006b02e1001ac0484006b010b001ac0f8c006b063f001ac18dc006b0635001ac18cc006b0037001ac0ad4006b02b9001ac0af4006b02b3001ac0ab4006b02a7001ac1ff4006b0853001ac205c006b019b001ac21d4006b01a5001ac004c006b01b5001ac1024006b07a9001ac2194006b0821001ac20d4006b0235001ac1e5c006b0305001ac0c24006b0801001ac191c006b0839001ac1b9c00690037842e800de085200378019800de0866003783a3800de085600378330800de102a00378213800de10b20037843c800de0c56003781f2800de0c5e0037800a800de0f8e00378329800de10fe0037811e800de0c7a00378083800de0c8a0037833e800de0cfe00378216800de0bc200378421800de05c2003781f0800de105e00378118800de046e003781a5800de1026003783fe800de10ca003780cd800de036a01a4801ac194c006b087f001ac08f4006b02b5001ac0adc006b02b3001ac0a9c006b08a5001ac1ff4006b0817001ac1ba4006b019b001ac1a84006b06a5001ac0694006b01b5001ac0714006b0865001ac04e4006b0821001ac103404410033843c800ce10ba00338214800ce084e0033842c800ce07c200338321800ce0c82003381f6800ce000600338000800ce00860033801a800ce006e00338019801ae0866006b83a3801ae0856006b8216801ae0cc2006b82f0801ae1086006b816f801ae00d60351838980d460e3a0351838f80d460e9a0351824f80d460c06035183b780d460b0a035182eb80d460c12035182c480d460bfa035182c780d460be2035182ca80d460bce035182cd80d460bb6035182d080d460b9a035182d480d460f1a035182d780d460e86035182d980d460b7605b68035c10cc00d707470035c10ac00d706610035c178400d7062b0035c10b400d708430035c0b8400d705790035c15ec00d7080d0035c160c00d705870035c163400d708a10035c0b7c00d702d30035c18cc00d7062d0035c01ac06a306d701a8c1b9406a3084f01a8c1d4406a3067701a8c1c3c06a302f101a8c0e0406a3026301a8c1aec06a300c301a8c0c2c06a3070701a8c1c1406a301d901a8c1b4c06cd00c3833b8030e0d9600c383668030e06ce00c383858076200d7062b0035c10cc00d707470035c10b400d7042b0035c198400d705e10035c210c00d702e10035c15e400d7057b0035c203400d705830035c161c00d7058d0035c18c400d705930035c165c00d7059b0035c168400d705a90035c16bc00d705b30035c16dc00d705bb0035c1d0c00d7078d0035c173400d708a10035c227c00d702a50035c0ac400d702bd0035c0aec00d702b90035c0adc00d702b50035c0b7c00d702d30035c0f9400d7063b0035c18cc00d7087f0035c224400d708570035c1ff400d708170035c193400d7019b0035c229400d703510035c106400d7067d0035c1f7400d706770035c1a1c00d706830035c05c400d708810035c145c00d707110035c1aec00d7030f0035c0e3c00d708a90035c1b3c00d703710035c201c00d704c50035c032c00d7006b0061c030c0171035181f280d4610fe0351845280d460866035183a380d4608560351833080d460c560351821680d460bc20351842180d4605c2035182bc80d460af60351840680d460b06035182c380d460b1a0351831880d460b26035182cb80d460b36035182d080d460b52035182d780d460b66035182db80d460b76035183a180d460f1a035182e680d461122035183fe80d46102e035180cd80d460c9a0351816f80d4605a6035181f180d460c6e0351831a80d460c660351843a80d4611460351845380d460602035181a680d460822035181a8822ae110208ab8373822ae0e2208ab83a8822ae0d7608ab8454822ae002608ab8455822b6039e08ad80d4822b6036a08ad80e1822b610ca08ad8410822b603c608ad8198822b6043a08ad8403822b603da08ad8065822b609c208ad8051803fa115704330455c1d1c1157042b0455c18fc1157063d0455c18ec115706370455c18ac115705170455c04741157038f0455c048c115704170455c1b3c115703710455c1914115708070455c13141157067f0455c0344115701a50455c06ec00c908a98041822a6011208a98262822a60a2e08a981b880e3a06a3087f01a8c229406a307fd01a8c10cc06a3074701a8c10ac06a3067701a8c1c6c06a307dd01a8c1ba406a3067f01a8c1a8406a306a501a8c069406a3020901a8c06d406a303510454c21941153022104104229e086608a783a38229e085608a782168229e05be08a781698229e05c208a781f18229e0c6e08a7831a8229e0c6608a78453822a6110208a98373822a60e2208a983a8822a60d7608a98175822a6061608a98204822a6061e08a98009822a6011205168453c10cc114f07470453c10ac114f042d0453c0b4c114f02e10453c0f8c114f06370453c18d4114f06330453c1c3c114f071b0453c2224114f06bb0453c1ba4114f030b0453c0c3c114f04090453c1124114f00890009422960dd608a5837880822114707fd0451c10cc114707470451c10ac1147042d0451c0b7c114702d30451c0f8c114706370451c18d4114706330451c0dec1145) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x121001ac1f1c006b02e1001ac001c006b0645001ac194c006b007f001ac19fc006b067d001ac20cc006b087f001ac08f4006b0037001ac010c006b00350035c103c00d7066b0035c19b400d702310035c08d400d702b30035c204c00d708350035c1ff400d708210035c219400d7002f0035c06d400d700130035c1ea40359004384198010e0866004383a38010e085a004382158010e05c2004383198010e0096004380238010e1002004384108010e106a0796801bc101c006f00d5001bc204c046d0035842e800d6085200358019800d60866003583a3800d6085600358330800d6102a00358213800d610b20035843c800d60c56003581f2800d60c5e0035800a800d60f8e00358329800d610fe) (ReplayFast.packedGroup 2 0xcc00cc00330879000cc217400330429000cc109c00330859000cc0f94003303e3000cc0f840033063d000cc18dc00330635000cc18cc0033062f000cc18b40033062b000cc10cc00330747000cc10ac0033042d000cc1984003305e1000cc005400330815000cc210c00330019001ac041c006b))))
def a0 : List (Nat × Nat) := [(12,0x4e00b804401e005), (25,0x1f00b804401e005), (27,0x6d035814009f04b023810c04101f80bc03c005), (33,0xda06b033c18209f04b023809c0410108078022005), (97,0x1dc0eb06d834419a0ca055023811600a), (1105,0x22010007f03bc1b40d606782bc1440a003d01b80bc04e02080f807602000d0060022005), (1106,0x1aa0b8050026412c018), (1107,0x2200ee06f03681ac0d4067828811c04e0208080022005), (1108,0x2000f3077034019a0b002080c4022005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5870098c1634026305970098c166c026305a10098c16a4026305af0098c16cc026305b70098c16ec026307430098c1e34026305cd0098c22440263082f0098c0fac0263013100cec0d04033b07fb00cec1fdc033b03fb00cec00b4033b002f03c1404c607d6013181f1804c60c720131831b804c60c6a013183fe804c60ffe01318016804c6005e013180da804c60f060131807d821f2024300190090c00140243000f0090c00cc024308790090c2174024304290090c109c024308590090c0f94024303e30090c0f84024306370090c18d4024306330090c0464024301210098c1b8c026306e50098c04c4033b019d0133c206c04cf03450133c21b404cf02310133c08bc04cf08690133c0b2c04cf023d0133c0fa404cf02170133c085404cf07e70133c117404cf04510133c1d4404cf08650133c1fb404cf002f0133c1c8404cf07830133c0e0404cf07d10133c021c08ad019d8098806760c66019d83c8806760afa019d8317806760dca019d82bf806760b02019d82c1806760b0e019d8320806760dae019d82eb806760dc6019d81f1806760c86019d831b806760c6a019d8318806760916019d82438067608ee019d82c58067608f6019d8229806760f9e019d8311806760f0a019d8301806760b26019d82c8806760f06019d82ff806760b32019d80ab806760362019d82fa806760b3a019d82d1806760b56019d82d8806760b6a019d82dc806760b7a019d83a280676103e019d82e7806760bba019d82f2806760bd6019d82f8806760bc2019d82fe806760cc6019d832d806760c12019d8306806760c2a019d830e806760c4a019d8313806760c52019d83ac8067606a2019d809a80676070a019d80ce8099e076a026781d88099e0e42026783ea8099e10de026783a88099e0fda026781298099e04f6026781378099e07ea026681a8c0cdc06a3034301a8c121406a3049301a8c0744034d019d8211806760eea019d81e480676090a019d821281e82026b0493009ac069c026b0425009ac073c026b01d1009ac072c026b0489009ac1214026b0491009ac0c54026b0245009ac0ca406ad013181f2804c6057601318098804d607d20135809a80676068a0234809ac04c4026b03e9009ac0af4026b02b9009ac0adc026b02b5009ac18cc026b0791009ac15f4026b062f009ac1b94026b057f009ac1604026b0583009ac161c026b0641009ac1b5c026b05d7009ac1b8c026b03e3009ac190c026b0637009ac18d4026b0631009ac122c026b0487009ac11dc026b058b009ac11ec026b0623009ac1e14026b0603009ac164c026b0591009ac0ac4026b02a5009ac1d5c026b05ff009ac1664026b0493009ac11fc026b061f009ac17d4026b059d009ac168c026b05ab009ac16c4026b05b5009ac16e4026b05bd009ac1d14026b081f009ac173c026b05dd009ac1794026b05eb009ac17c4026b05e1009ac17f4026b0663009ac1824026b060d009ac1864026b019d009ac1c54026b0871009ac04d406a3078301a8c0cdc06a301b101a8c121406a301d100d3406760926019d823d8067608ee019d82438067607c6019d831b806760c6a019d8390806760c26019d81c18067610e6019d80cc806760f06019d80d880692026b0493009ac11ec026b0653009ac0f8c026b0637009ac18d4026b0715009ac0bc4026b0871009ac1e0c026b01b1009ac0694026b01a7009ac107c026b019d009ac0744026b0325009ac1244026b03290242404c6057601318319804c60f22013182be804c60c5e01318372804c60afe013182c0804c60b06013182c3804c60b1a013181f2804c607c60131831b804c60c6a01318098804d6055e013581a2804d6056601358153804d611420135811a804d609ba01358265804d60bc201358107804d60cc601358236804d610ca01358017804d6036a013583c1804d601f601a68098c0af4026302b90098c0adc026306330098c1e440263057d0098c18bc026306e50098c15fc026305810098c160c026305870098c1904026306d70098c175c026306e30098c0f8c026306430098c18dc026306350098c18c40263048b0098c121c026304770098c162c0263047b0098c188c026307850098c180c026305930098c1644026302b10098c0a94026302ab0098c1d5c026305ff0098c1664026304930098c11fc0263047d0098c187c026305f50098c1674026305a30098c16ac026305b10098c16d4026305b90098c16f4026307450098c207c026305cf0098c1774026305e50098c17ac026305f10098c1784026305fd0098c198c026306090098c1834026306190098c04c4026b0721009ac184c026b0383009ac21cc026b0199009ac21d40f050131823d804c605560131823e804c6054a0131823f804c6056201318249804c6057a0131815c804c6056a013181f1804c60c6e0131831a804c60e2a01318438804c60f06013180d8804c610ea013180d3804c6083e013180ce804c6039e013180e8804c6092201318244804c6090a01318194804c606d203ba8090c0064024301190090c00140243000f0090c00cc024308790090c2174024304290090c109c024308590090c0f94024303e10090c18cc024307910090c15f4024306310090c18bc024308330090c21540243087f0090c164c024300350090c01ac0243023d0090c1fcc024302310090c08dc024307c10090c0d2c024306a50090c1ff40243057f0090c0744024305810090c160c024305870090c1634024305970090c166c024305a10090c16a4024305af0090c16cc024305b70090c16ec024307430090c1e34024305cd0090c042c024303e90090c041c1121010b83318042e0cb6010b80d38042e038e07a08083c21e4020f00330083c01ac020f03e50083c2174020f04270083c10a4020f08590083c0064020f00050083c2154020f00350083c0f84020f087f0083c08f4020f02370083c1a94020f07f50417401ae091a006b821e801ae090606e8801ac21fc006b02b7001ac0aec006b02af001ac2294006b048d001ac10f40dd1) (ReplayFast.packedGroup 4 0x74c18c401d308790074c20cc01d305930074c18cc01d307910074c15f401d3062f0074c00cc01d3006b0074c048401d304070074c0f9401d303e10074c217401d304290074c109c01d308590074c21fc01d3023d0074c08dc01d306a50074c15fc01d305810074c160c01d305870074c163401d305970074c166c01d305a10074c16a401d305af0074c16cc01d305b70074c16ec01d307430074c1e3401d305cd0074c0fa401d300190074c0f8c01d306350074c18dc01d300e50074c1e0c01d301570074c03a4020f000f0083c1fcc020f01070098c1f04026308910098c196c02a10121800c80486000a012180198048610ba0121821480486084e0121842c8048607ca012181f0804860c8201218317804860c5601218090804c6086a013183a3804c60eda0131800a804c6024a01318098806760ca6019d83278067609ae019d82458067608c6019d815780676047a019d8433806760e0e02368098c18ac026300330098c2174026304290098c109c026308590098c0f940263062f0098c0064026301210098c10d4026307470098c1db4026300150098c057c026301250098c10ac026301130098c10b4026300050098c003c026308790098c0f8c026303e10098c18cc026307910098c15f4026306390098c18dc026306350098c18c4026308330098c21540263087f0098c01ac026305930098c00d40263023d0098c08c4026302370098c1a94026303e90098c15fc026305810098c160c0263))
def a1 : List (Nat × Nat) := [(26,0x1b40d606082fc15e0960208078030005), (53,0xda06b027803c005), (116,0x6d033c0bc02000b804401e005), (133,0x3f810007f03701840bc05702800f8040017), (144,0x17807c02000b804401e005), (154,0x5f81fc0de06d833c18209e04c81d80dc05e02080f803c005), (424,0xbf037c1b60cf04f01d80dc05e02080f803c005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11780f180762022307fd0088c10cc022307470088c10ac0223042d0088c1eb4022302d30088c0fb4022300390088c00fc022301b70088c21940223004f0088c0d34022301070088c072c0223019500d54041e1042010783198041e020e01118350804460d4a0111822380446089e0111811080446065e06ba8083c18cc020f06e90083c1dcc020f051b0083c201c020f032f035d403a6086600e983a3803a6085600e983c3803a6031a00e98318803a60c5600e98043803a6011200e9807d803a601e600e980d5803a6013200e98342803a607e200e98028803a602f20176804ac0f8c012b0643004ac18fc012b063d004ac18dc012b0635004ac18c4012b01a5004ac069c012b0199004ac03ec012b01cf004ac19cc012b0013004ac05940239004f80db8013e0076004f83fe8013e0f5a004f84198013e0866004f83a38013e085a004f84538013e0832004f81bd8013e0606004f843d8069a003303ed000cc10cc00330747000cc10b40033042b000cc1eb4003302e1000cc0aac003302b7000cc0aec0033087f000cc00cc003302bd000cc0a9400330817000cc0ac4003307fd000cc101c00330631000cc20cc00330593000cc18ac00330579000cc15ec0033080d000cc160c00330587000cc163400330597000cc166c003305a1000cc16a4003305af000cc16cc003305b7000cc16ec00330743000cc1e34003305cd000cc0f8c0033063f000cc18f400330637000cc18d400330891000cc19340033019b000cc009c00330039000cc00ec003300c1000cc06dc003300190027c229c009f034d0027c0c04009f04110027c013c012b0013004ac014c012b067d004ac1914012b07dd004ac048c012b0171008e4014e0866005383a38014e08560053831e8014e0c56005380d48014e034a005383d48014e0cfe0053809181912009f04330027c1d1c009f042b0027c03ec009f00ed0027c06a4009f00b90027c19f4009f068703ee400ce0db6003380ff82292003307ad000cc20cc0033041904514005600320015800a8005e02220017808b8005e08560017821a81d1a002b0019000ac0014002b000f000ac00cc002b0879000ac2174002b0429000ac109c002b0859000ac0f94002b03e1000ac005c002b03ef000ac03f4002b00e7000ac03bc002b00f5000ac03e4002b004b000ac011c002b00150027c013c00a70053004ac0abc012b0231004ac1c1c046d005382368014e041e07be8027c18cc009f07910027c15f4009f062f0027c1b94009f057f0027c1604009f05830027c161c009f06410027c1b5c009f05d70027c1b8c009f085d0027c10a4009f04270027c0f84009f06430027c18c4009f048b0027c121c009f04770027c162c009f04530027c1214009f04670027c188c009f07850027c180c009f05930027c1644009f032b0027c1d5c009f05ff0027c1664009f061f0027c17d4009f059d0027c185c009f05a30027c16ac009f05b10027c16d4009f05b90027c16f4009f07450027c207c009f05cf0027c1774009f05e50027c17ac009f05f10027c1784009f05fd0027c198c009f076d0027c1824009f07470027c1834009f06110027c10d4009f06190027c0464009f03370027c00d4009f03df0027c0af4009f03d90027c0f54009f04890027c1244009f01350027c06e4009f01c90027c1f4c009f017d0027c182c009f016d0027c1c540c25003581ac800d606ae00358362800d6061a06ba800ac2174002b0429000ac109c002b03e5000ac0f84002b0633000ac18bc002b062b000ac20cc002b0855000ac01ac002b07c1000ac2084002b07cb000ac00d4002b0231000ac1fcc002b0341000ac20d4002b020b000ac0834002b06a5000ac0fa4002b0435000ac1ff4002b0817000ac1d1c002b042b000ac10b4002b076d000ac1dc4002b0113000ac1a54002b02e7000ac0054009f08190027c0494009f015f0027c20a4009f019b0027c21f4009f071b0027c0704009f00b90027c0fd4009f026f0027c09dc009f028101c44005e0032001780028005e00660017843c8005e10ba001782148005e084e0017842c8005e07ca001781f18005e07c2001783208005e0c720017831b8005e0c6a001780908005e080e001780708005e01ca001783c18005e005e001780748005e0ca60017836b8005e0dc6001783728005e0bae0017800b8013e1036004f80278014e068a005383838014e086a0053811b8014e0e8e0053811e8014e0eda005382318014e08a2005383e2800b2009f06390027c18dc009f02310027c08bc009f023d0027c0fa4009f002d02284005e0c66001783c88005e0afa001783178005e0afe001782c08005e0b06001782c38005e00b6001780728005e01c6001782038005e07ca001783218005e0c760017831a8005e0c62001783158005e0916001782438005e08ee001782c58005e08f6001783118005e0f0a001783018005e0b26001782c88005e0eae001782ff8005e0b320017830f8005e0bea001782ce8005e0c2e001782d18005e0b56001782d88005e0b6a001782dc8005e0b7a001783a28005e103e001782e78005e0bba001782f28005e0bd6001782f88005e0bc2001782fe8005e0eda001783048005e0e8e001783088005e086a001783e98005e0c16001781c18005e0faa001784378005e08f2001783a88005e00b2001781298005e012a0017800b8013e00a6004e8074c006401d303e30074c18d401d306370074c217401d304290074c109c01d301210074c039401d307830074c00bc01d300e10074c101c01d300330074c21e401d308590074c0f9401d303e10074c18cc01d307910074c15f401d306390074c18c401d3062f0074c20cc01d3087f0074c01ac01d305930074c08f401d302370074c1a9401d303e90074c15fc01d305810074c160c01d305870074c163401d305970074c166c01d305a10074c16a401d305af0074c16cc01d305b70074c16ec01d307430074c1e3401d305cd0074c03a4020f04350083c1d1c020f076d0083c2244020f082f0083c0fac0059) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9d815280276102e009d81558027604f2009d8203802760866009d83a380276085a009d8215802760f5a009d8170802761066009d83198027600e2009d804e802ce016600e9807b803a601f600e980e6803a6039600e9804c803a6013600e981f8803a6011600e9813a803a6101200e983a8803a6112e06e88059c06c4016701010059c0274016704330059c1d1c0167042b0059c1e1c0167018d0059c192c016706430059c18c40167062b0059c06ac016701a70059c02cc01d300b70074c1a1401d300e9008ec03fc023b0097008ec19cc023b00a5008ec0fc4023b016100284045e1066011783198045e0c5a011781368045e0702011781838045e1102011783738045e0e22011783a88045e0d76) (ReplayFast.packedGroup 2 0x28c190c00a306330028c18c400a3062b0028c021c00a300890028c03cc00a307db0028c026400a306030028c1aec00a303f10028c0144016706090059c22a4016701610059c1dbc0167041503394027610ae009d842a802760562009d83fe80276031a009d815b80276056a))))
def a2 : List (Nat × Nat) := [(10,0xb804401e005), (11,0x17c09e00f), (12,0x6d03581820bf05782380bc056027010404001f00c0058022005), (25,0x1ac0d505c02d814009e04c8218030016), (26,0x2000e407083781b80d40678280108060), (39,0x23e0fe06f03681ac0d4057828011c07602f013808203e0100060022005), (40,0xe0613608003b81cc0d406803201820b605801d80e406602080f806e0310170058022005), (41,0xbf03f80fe07a03701780ac051027010407c005), (74,0x5f82200fe06803040fe07603901b80cc06002f013808203e01d8080022005), (78,0x2220ee06d03581a80c105f82380bc057027010405c02000d8058022005), (131,0x100070837c1b40d606a033c1900bc05001f0038005), (136,0x2000fe06d03581a80bc057828011c07602f013808203e01d808003e01a00c0058022005), (139,0x3bc1cc0da06b035019e0c806382fc15e09d04d023810c005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7110080c1d44020306bb0080c0bac020301010083c0c2c020f04190083c0dec020f087b00d3404060f5a01018219804060e8e01018216804060856010181708040605be01018019804060ece0101821380406081201018186804061002010180e88054201d306430074c1ba401d306230074c111c01d307570074c180c01d3061f0074c182401d306170308402de036200b780bf802de00b600b783fe802de07d200b783d6802de086600b783a3802de085a00b78215802de05c200b7816f802de006600b783b3802de084e00b78318802de106600b782c9802de0c5600b782bc802de0af600b78406802de0b0600b782c3802de0b1a00b782cb802de0b3600b782d0802de0b5200b782d7802de0b6600b782db802de0b7600b783a1802de0f1a00b782e6802de10aa00b7831e802de0bc200b78448802de112a00b78449802de004e00b78011802de0cde00b7840b802de104200b780d2802de035200b78029802de053200b7833f802de039e00b78322802de111600b780b1802de111e00b7839f802de0e820292804ec1ff4013b03e9004ec1eb4013b0433004ec1d1c013b042d004ec10ac013b02e1004ec0b7c013b0033004ec1d9c013b0427004ec18c4013b0833004ec164c013b062b004ec15e4013b057b004ec2034013b0583004ec161c013b058d004ec165c013b059b004ec1684013b05a9004ec16bc013b05b3004ec16dc013b05bb004ec1d0c013b078d004ec1734013b02d3004ec18cc013b062d004ec0274016f0891005bc197c016f08a7005bc1064016f037b005bc0e04016f0307005bc0c0c016f088b005bc21ec016f0881005bc0224016f01a7005bc1b9c016f0711005bc1cfc016f0741005bc06ec016f0751005bc1aec016f0897005bc0764016f0749005bc078c016f0817005bc00841041009f843f8027e0066009f83b38027e084e009f842a8027e1066009f831a8027e0c66009f836c8027e0db6009f83758027e0de2009f84408027e0ea2009f81c08027e0fa2009f84228027e03aa009f81638081a013b03e9004ec1eb4013b0433004ec1d1c013b042d004ec10ac013b02e1004ec0b7c013b0033004ec1d9c013b0427004ec20cc013b0027004ec008c013b0817004ec2084013b0299004ec20dc013b08a7004ec0e04013b0881004ec1cfc013b074101494013e10fe004f83d68013e0866004f83a38013e085a004f82158013e05c2004f816f8013e0066004f83b38013e084e004f800c8013e05a6004f842a8013e1066004f81f68013e07c6004f831a8013e0c66004f801c8013e0076004f802780276070a009d8453802760db2009d836d802760dd6009d8378802761102009d83a8802760fa2009d84228027603aa009d816580276058e02068027c06dc009f015b0027c00fc009f003b0027c21fc009f07ad0027c10cc009f07470027c10b4009f042b0027c0b84009f02df0027c00cc009f07670027c109c009f08550027c20cc009f06390027c18dc009f07fd0027c0144009f065f0027c195c009f004f004ec0b3c013b02c3004ec0b2c013b0245004ec0904013b0801004ec2084013b01d1004ec0554013b002d004ec050c013b01a7004ec1034013b00cf004ec1064013b0807004ec1ee41101004f843f8013e0f5a004f82198013e0e8e004f82168013e0856004f81708013e05be004f80198013e0ece004f82138013e05a6004f842a8013e1066004f81f18013e0c6a004f83198013e009e009d836c802760db6009d8375802760de2009d8440802760ea2009d81c0802760fa2009d84228027603aa009d81638081a00a307fd0028c1eb400a304330028c1d1c00a3042d0028c10ac00a302e10028c0b7c00a300330028c1d9c00a304270028c18c400a308330028c164c00a3062b0028c15e400a3057b0028c203400a305830028c161c00a3058d0028c165c00a3059b0028c168400a305a90028c16bc00a305b30028c16dc00a305bb0028c1d0c00a3078d0028c173400a308550028c0f8c00a306370028c18d400a305e10028c224400a308950028c224c00a3064d0028c004c00a300530028c065c00a307dd0028c19fc00a3067b0446400ce106600338319800ce085e00338218800ce05f60033817c800ce0ea2003383738220200330855000cc0a9400330817000cc0ac4003307fd000cc0aac00330857000cc101c00330631000cc20cc00330593000cc18ac00330433000cc1d1c0033042d000cc10ac003307ad000cc0b8400330579000cc15ec0033080d000cc160c00330587000cc163400330597000cc166c003305a1000cc16a4003305af000cc16cc003305b7000cc16ec00330743000cc1e34003305cd000cc0b7c003302d3000cc0fb400330639000cc18d4003302b5000cc0aec003302bd000cc0064006703e70019c029c0067001d0019c007c0067003d0019c027c006701b30019c00e4006703e90019c009c006700210019c2244006708210019c0634006708370019c026c006701170019c02dc006708a70019c06ac0067034d0019c072c020d0019815e8006605760019815b80066056a0019842a80066054a0019840b800660562001983fe8006605560019842b8006604f200198203800660c6200198419800660b2600198315800660866001983a380066085a00198215800660f5a00198170800660af2001982bd80066101a001982c1800660b0e001982c6800660b2e001982cd800660b42001982d4800660b5e001982d9800660b6e001982dd800660e860019816f8006605a6001981f6800660c820019843f800660066001982eb800660032005183a7801460c920051832580146031a005183c3801460bda005182f9801460bfa005180888014607d2005180108014610420051808b80146013a0051845380146069a0051818080146020e005180e5801460196005180ca801460356005180df80146038600518028803a601fe00e98054803a6016600e98374803a60d4200e98351803a6089a00e98191808220167073b0059c1cf4016705190059c0c8c074d) (ReplayFast.packedGroup 3 0xe90080c1cfc020307410149402de10aa00b78419802de0c6600b7836c802de0db600b78440802de108a0750804ec1ff4013b07ad004ec10cc013b0747004ec10b4013b042b004ec0b84013b02df004ec00cc013b0767004ec109c013b0631004ec20cc013b0593004ec18ac013b0579004ec15ec013b080d004ec160c013b0587004ec1634013b0597004ec166c013b05a1004ec16a4013b05af004ec16cc013b05b7004ec16ec013b0743004ec0b4c013b0855004ec0f8c013b0641004ec18cc013b009f004ec175c013b074f004ec0274016f0157005bc06c4016f00b70080c19240203064b0080c1e1c0203065f0080c195c020305ed0080c182c020305f30080c17f4020300e90080c1b9c0203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5830080c161c0203058d0080c165c0203059b0080c1684020305a90080c16bc020305b30080c16dc020305bb0080c1d0c0203078d0080c1734020306410080c0b0c020302cb0080c0904020308210080c0084020300230080c205c020308910080c17b40203064b0080c1e1c0203060b0080c02dc020305d70080c1d3c020305f30080c17f40203) (ReplayFast.packedGroup 1 0x80c0fa40203042d0080c10ac020302e10080c0b7c020300330080c1d9c020304270080c18c4020308330080c164c0203062b0080c15e40203057b0080c20340203))))
def a3 : List (Nat × Nat) := [(12,0x1b40d606082fc11c05e027010405c02000f8058022005), (25,0x72c1cc0da06b033c10c005), (39,0x6f03681ac0c1047017809c03e017008003e01a00c0058022005), (40,0x17e08803f81bc0da06b02f811c05e02b013807c02e0100068022005), (78,0x1fc0de06d03581820be05002380bc04e01f00b804001f00d8060022005), (79,0x3981b40d606a833c1900c105f028012008e04300b8030005), (89,0x4001e60e105c02640f0005), (91,0x3981b40d606a833c17c0b0047021805c005), (116,0x381899c1e40da06b03500e4005), (128,0x1c706d035819e0c105f028413208e017007c036005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11783878045e0702011784448045e022e013182eb804c60dd20131835d804c60e9e01318350804c60d4e01318092804c600460131808e804c610420131839c804c6109a02728092c1ba4024b044b0092c2244024b05ed0092c1e1c024b05f30092c182c024b00e902fe4045e0066011783b38045e084e0117842a8045e10660117831b8045e0c66011783168045e0d6a0117836d8045e016e011783a88045e05820117813d8045e04c6011780ec8045e03d2011781f5820da020304090080c00cc020307670080c109c020308550080c1ad4020306eb0080c1bb4020300b70080c0b34020302810080c0c6c0203041101ac4027607ce009d81f6802760866009d83a3802760856009d831c802760c6a009d801c80276007a009d800d80276003a009d832b80276014e08508033c1a8c0405004f83d68013e0866004f83a38013e085a004f82158013e05c2004f816f8013e0066004f83b38013e084e004f800c8013e10aa004f84198013e07da004f831c8013e0c6e004f843f8013e009e006781848019e00ce009d8167802760586009d8165802760482009d80808027604e6009d8410802760072009d801f8027610ca009d8016802760056009d840b8027601a6009d82068027604c2009d84038220200cf04330033c1d1c00cf042d0033c1eb400cf004f0033c0c2400cf03050033c0c0400cf087f0033c10ac00cf02e10033c0b7c00cf00330033c1d9c00cf04270033c006400cf06310033c20cc00cf05930033c18ac00cf05790033c15ec00cf080d0033c160c00cf05870033c163400cf05970033c166c00cf05a10033c16a400cf05af0033c16cc00cf05b70033c16ec00cf07430033c1e3400cf05cd0033c0b4c00cf08550033c0f8c00cf06430033c190400cf06370033c18d400cf06330033c18b400cf009f0033c175c00cf074f0033c027400cf03e90033c045c00cf06e70033c1c4400cf071b0033c1cf400cf073f0033c1d0400cf07510033c180c00cf06bb0033c047400cf08910033c17b400cf07870033c17cc00cf060b0033c17f400cf06090033c184400cf07550033c184c00cf01230033c205c00cf00210033c208400cf01e30033c076400cf025b0033c131400cf00830033c225c00cf00710033c004c00cf00670092c108c024b033d0092c0f34024b08010092c0f4c024b011b028b4019e07da006783fe8019e00ce034c8091c097c0e91006781f48019e0c7e0067831d8019e0c6e006783168019e0042006780cc8019e1042006780f18019e0662006784428019e03b20067810f8019e082e006781fa8019e04b6006782028019e05460067815f8019e058a0067814e8019e098a0067828d8019e0166006782708019e00ce012380e58048e0342075e808ec0fa4023b0027008ec008c023b0817008ec0a4c023b029904104045e10fe011783188045e1066011782c98045e0c56011782bc8045e0af6011784068045e0b06011782c38045e0b1a011782cb8045e0b36011782d08045e0b52011782d78045e0b66011782db8045e0b76011783a18045e0f1a011782e68045e10aa011783748045e1102011783508045e0d46011782258045e113a011781398045e04c20117840b8045e004e011784488045e0bda011783c38045e0be6011783058045e01d205fc804ec18c4013b0833004ec164c013b062b004ec10cc013b0747004ec10b4013b042b004ec1eb4013b02e1004ec15e4013b057b004ec2034013b0583004ec161c013b058d004ec165c013b059b004ec1684013b05a9004ec16bc013b05b3004ec16dc013b05bb004ec1d0c013b0641004ec0f8c013b02d3004ec0b7c013b0033004ec1d9c013b0427004ec0064013b009f004ec175c013b074f004ec013c013b0309004ec0c14013b0855004ec0fb4013b0633004ec18b4013b0039004ec00ec013b003f004ec01dc013b00c1004ec06dc013b009d008bc1b9c022f0711008bc1cf4022f073f008bc1d44022f06bb008bc221c022f01e3008bc0484022f0817008bc045c023b0423008ec0f34023b02cd008ec0f4c023b0273008ec145c023b0089044b4045e0c86011783888045e0c060117838d8045e0caa011782198045e0e8e011782168045e0f5a011781848045e0602011782158045e05c20117816f8045e0066011783b38045e084e011783fe8045e069a0117808b804760822011d8324804760f0e011d832f804760bda011d830580476023a012382f98048e0c26012382fe8048e0eaa01238308818220243025f0090c084403b1011d820180476012a011d80cc804760d0e011d80d58047601e200b8808bc1ff4022f0833008bc10cc022f0747008bc10b4022f042b008bc1eb4022f02e1008bc18cc022f06e7008bc1d44022f0655008bc0b7c022f0033008bc1d9c022f0427008bc18c4022f0593008bc18ac022f0579008bc15ec022f080d008bc160c022f0587008bc1634022f0597008bc166c022f05a1008bc16a4022f05af008bc16cc022f05b7008bc16ec022f0743008bc1e34022f05cd008bc2154022f03e3008bc18dc022f0635008bc1784022f0891008bc224c022f0883008bc004c022f0897008bc014c022f0273008bc19f4022f0281008bc1f74022f0171028b4027610fe009d842a802761066009d81f1802760c76009d831b802760dd2009d8440802760d42009d835180276113a009d8139802760f72009d81fa8027604c2009d812e802760106009d803680276018e08168027c21fc009f07ad0027c10cc009f07470027c10b4009f042b0027c0b84009f02df0027c00cc009f07670027c109c009f00190027c0b4c009f08550027c20cc009f03e30027c18ec009f06370027c013c013b0101004ec027c013b009d008bc0e14022f08a7008bc01c4022f0111008bc1ba4022f0881008bc1a84022f06a3008bc2274022f0273008bc1ee4022f03f5008bc0984022f025d008bc020c022f006d008bc031c102d01118211804460e7a0111839f80f12020f08170083c20cc020f06e90083c2204020f06a70083c0ecc0525) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4f800c8013e0c62004f84198013e0b26004f83158013e0af2004f82bd8013e101a004f82c18013e0b0e004f82c68013e0b2e004f82cd8013e0b42004f82d48013e0b5e004f82d98013e0b6e004f82dd8013e0e86004f83c68013e0b9a004f81698013e10aa004f81f68013e07c6004f83208013e009e009d81f38027600ce009d804e8045e0262011784408045e022e015181c08054605960151805b8054604e6015182eb805460dd20151839c805460e9e0151835380546023a01248098c0fa4026303e70098c18c4026308330098c164c0263062b0098c15e40263057b0098c2034026305830098c161c0263058d0098c165c0263059b0098c1684026305a90098c16bc026305b30098c16dc026305bb0098c1d0c0263078d0098c1734026306390098c18d4026306330098c18b4026306d90098c1b9c026307110098c1cfc026307410098c1aec026307510098c0474026301230098c0bac026308910098c205c026306570098c00840263001b0098c2084026300730098c078c026301d90098c096c026308970098c020c0989011781f48045e085a011782158045e05c20117816f8045e0066011783b38045e084e011783188045e1066011782c98045e0c56011782bc8045e0af6011784068045e0b06011782c38045e0b1a011782cb8045e0b36011782d08045e0b52011782d78045e0b66011782db8045e0b76011783a18045e0f1a011782e68045e05a60117842a8045e0c82011783198045e1102) (ReplayFast.packedGroup 1 0x4f83d68013e0866004f83a38013e085a004f82158013e05c2004f816f8013e0066004f83b38013e084e))))
def a4 : List (Nat × Nat) := [(39,0xda06b030411c05e02700f805c02000f8058022005), (51,0x1ac09e04c025c10c016), (128,0x7303781b40d606a834419e0c806082f8140090047021805c005), (131,0x3fc1e40e606d03581a80be05e0268074005), (136,0xff07983b81bc0be), (142,0x1f40da06b030417c0b202d807c036005), (144,0x6502ec15e09d047023011600a), (145,0x3e817c0bb05902bc13408b), (146,0xdb26af07903981b40d606a016808e005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f830b8013e0b42004f83088013e0b5a004f83048013e0b62004f82fe8013e0b6a004f82f88013e0b72004f82f28013e0b7a004f82ee8013e0e8a004f82e78207a007f02bd001fc0aec007f02b9001fc0ad4007f0407001fc10cc007f0747001fc10ac007f042d001fc0b4c007f0019001fc1b5c007f0653001fc0f8c007f0637001fc18d4007f0633001fc0ac4007f02a5001fc00fc009f03e90027c013c018306a90060c1aac018307130060c1c74018304a90060c126c018302750060c1aec018300210060c10640183037b0060c0c24018303070060c0c0c018304690060c128c0183032d0060c0224018301cf0060c0c940183041f0060c06a4018301b10060c004c0183011b0060c0d5c0f35008b80518022e019a008b804581e9a009f063d0027c10cc009f07470027c10ac009f042d0027c0b4c009f05bf0027c0b7c009f02e10027c1904009f06d70027c175c009f06e50027c1b8c009f06dd0027c0f8c009f063f0027c18ec009f06370027c18d4009f06330027c1d44009f003d0027c213c009f07210027c1e64009f05e10027c1d94009f06b70027c1dfc009f050f0027c1df4009f05130027c197c009f060b0027c1714009f05d30027c188c009f05cf0027c1724009f07570027c1774009f05c30027c187c009f05e50027c1d14009f05f10027c16f4009f05fd0027c16e4009f06050027c16d4009f060f0027c16c4009f06190027c16ac009f06130027c1dac009f01990027c0fdc009f00830027c0184009f00c70027c01b4009f00710027c06ec009f00130027c06ac009f01a50027c1024009f01cf0027c10640fb5003f8219800fe0e8e003f8215800fe085a003f8169800fe0032003f836b800fe07da003f81f1800fe0c6e003f831a800fe0c66003f801c800fe0076003f801f8013e0182004f8027805460d5201518355805460e260151838e8054609360151813a805460d76015184328054606f601518184805460606015182348054609460151819680546011201518009805460236015181ab81e6a009f063d0027c10cc009f07470027c10ac009f042d0027c0b4c009f05bf0027c0b7c009f02e10027c1904009f06d70027c175c009f06e50027c1b8c009f063f0027c18cc009f07510027c00f4009f084f0027c1c84009f07990027c1d94009f06b70027c1dfc009f050f0027c1df4009f05130027c182c009f05c50027c174c009f06230027c173c009f05c90027c1d5c009f05dd0027c170c009f061f0027c1794009f07450027c17c4009f05bd0027c17f4009f05b90027c1814009f05b50027c183c009f05b10027c1864009f05ab0027c184c009f076b0027c0664009f00610027c031c0171003d8179800f60866003d83a3800f60856003d8216800f605a6003d836b800f60c66003d8316800f60cee003d8387800f60702003d8131800f60d76003d8061800f60616003d8383800f60e0a003d80ec800f60da60366800cc10cc00330747000cc10b40033042b000cc0064007b0429001ec1d9c007b0431001ec216c007b07ad001ec0b84007b02df0019400660866001983a380066085a00198215800660c66001983c8800660afa00198321800660c8200198318800660c5e0019800c800f60ca2003d836a800f60dbe003d8370800f60dea003d816e800f60dee003d8171800f610b6003d82eb800f60afe003d8401800f60b96003d8279800f6093a003d827b800f60862003d82c0800f60f0a003d8301800f60e42003d82c9800f60c46003d83b3800f60b06003d82ff800f60cee003d8213800f60b0e003d83ee800f60b1a003d833f800f60cfa003d82cb800f60b36003d82d0800f60b52003d82d7800f60b66003d82db800f60b76003d83a1800f60f1a003d82e8800f60bba003d82f2800f60be2003d82fb800f60bfa003d82f6800f60c12003d8306800f60c2a003d830e800f60c4a003d8313800f60c52003d83ac800f6009e003d801e8054601ae0151806f8054609ce0151827e8054606fe015181d980f12007b0131001ec10cc007b0747001ec10ac007b042d001ec0b74007b0651001ec13dc007b049d001ec0b8c007b06df001ec13cc007b0721001ec19dc007b07dd001ec19fc007b067d001ec188c007b0643001ec180c007b0641001ec1b54007b05d7001ec172c007b0631001ec164c007b0633001ec1e44007b057d001ec18bc007b06e1001ec15fc007b0581001ec160c007b0587001ec1634007b0597001ec166c007b05a1001ec16a4007b05af001ec16cc007b05b7001ec16ec007b0743001ec1e34007b05d1001ec1774007b05e5001ec17c4007b05fd001ec1824007b060d001ec1854007b061d001ec1894007b0627001ec18a4007b0759001ec013c007b067b001ec1a04007b085b001ec10c4007b0767001ec109c007b02d5001ec1aec007b06f3001ec0b94007b06f5001ec1be4007b03ed001ec18e4007b0635001ec00e4007b003d00a8c054402b703e700adc210402b700a7000e405460862015183b380546084e0151831980546093a015183a88054604c60151822f8054610be0151843182182026304330098c1d1c0263042b0098c10b4026302dd0098c1274026304f30098c1b84026306df0098c1b54026303e90098c008c026307d702384013e07da004f82038013e0562004f81528013e09ce004f80138013e107e004f80db800e200330433000cc1d1c0033042d000cc10ac00330633000cc20cc003307ad000cc2154003302e1000cc0b4c003302df000cc00cc00330767000cc109c003300190027c013c026300d70098c037c026308170098c1ff4026303850098c045c026308810098c0274026306770098c1c3c026308890098c0984026303b30098c1ad4026306ed0098c1bbc026300b70098c0d9c026302cd0098c0b04026302810098c09ec026304170098c0dcc0263042101de4045e0dce0117839e8045e0e7e011783a88045e079a0117812f8045e059a0272804ec20cc013b0881004ec1ba4013b0261004ec0ecc013b06a5004ec1a9c0e91) (ReplayFast.packedGroup 3 0x5c500a8c172402a305c300a8c1d1402a305bd00a8c16e402a305b500a8c16c402a305ab00a8c169402a3050f00a8c188c02a3075700a8c1df402a305cf00a8c177402a305e500a8c17c402a305fd00a8c181402a3075d00a8c188402a302f300a8c030402a3076700a8c109c02a303e300a8c18dc02a3063500a8c033402a3001300a8c102402a3030b00a8c0cdc02a3050700a8c046c02a3061b00a8c0a040fb500cd81fd80336010600cd81398033604b6059e8060c10bc018302f502184013e0856004f82168013e05be004f83218013e0c62004f826b8013e0b4e004f824b8013e09a6004f84508013e0c46004f82c98013e0c06004f83b28013e0eae004f82cb8013e0c16004f830f8013e0b36))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62f00a8c1b9402a3057f00a8c160402a3058300a8c161c02a3058d00a8c18c402a3059300a8c165c02a3059b00a8c18f402a3043300a8c1d1c02a3042b00a8c10b402a302d300a8c16fc02a302df00a8c1b8c02a3064100a8c1b5c02a305d700a8c013c02a302e100a8c1d4402a3003d00a8c1c8402a3077f00a8c174c02a3063f00a8c1adc02a3) (ReplayFast.packedGroup 0 0xa8c18cc02a3079100a8c15f402a3))))
def a5 : List (Nat × Nat) := [(12,0x1b408e02f013805c02000f8058022005), (30,0x75836c19e0af047022c09c005), (31,0x19e0c105f82bc11c05e027010405c02000f8058022005), (39,0x2dc895438e0f206782b805c005), (69,0x4d008203b01b80d405a005), (78,0x1fe0f207303681ac0d405f02ec15e005), (96,0x72c1b60cf), (102,0x4580ee05f02bc11c08b02080c405c011), (139,0x1fe0f3077030417c0bb057828811c08604201f808202e), (152,0x6b82bc11c05b027007c036005), (168,0x110077036c19e0c105f028811c04e0170080022005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x633001fc10cc007f0747001fc10ac007f042d001fc1b74007f0843001fc1784007f0787001fc1b8c007f04f7001fc188c007f0757001fc187c007f0617001fc190c007f04f3001fc180c007f0641001fc1b5c007f05d7001fc172c007f0791001fc15f4007f062f001fc15fc007f0581001fc160c007f0587001fc1634007f0631001fc164c007f0597001fc166c007f05a1001fc16a4007f05af001fc16cc007f05b7001fc16ec007f0743001fc1e34007f05d1001fc1774007f05e5001fc17c4007f05fd001fc1824007f0611001fc182c007f02e7001fc1d44007f02d7001fc1aec007f02ed001fc10c4007f0767001fc109c007f072d001fc1ca4007f0657001fc1334007f03ed001fc18ec007f0637001fc18d4007f0407001fc09e4007f02a5001fc0aac007f02b5001fc0aec007f0275001fc139c007f04e3001fc0fd4007f0699001fc096c007f069b001fc12ec007f0083001fc031c007f006d001fc01cc007f0077001fc023c007f0789001fc00e4007f008b001fc0084007f04df001fc11c4007f01ed0111400ee0c66003b83c8800ee0afa003b8317800ee0032003b8372800ee0afe003b82c0800ee0b06003b82c3800ee0b1a003b8320800ee0dae003b82eb800ee0dc6003b8219800ee0e8e003b8027800ee0182003b83b3800ee084e003b801f800ee007600d1806b8034601be00d180688057e0d52015f83558057e0952015f81c2809ba01a300c10068c1d9c01a304270068c10cc01a307470068c10ac01a3042d0068c0b7c01a302e10068c1b9401a306e30068c18cc01a307510068c00f401a307210068c1e6401a305130068c086401a303b50068c097c01a303850068c0d0c01a303c90068c0b140521003b8219800ee0e8e003b800c800ee0dc6003b8320800ee0dae003b82eb800ee0c66003b83c8800ee0afa003b8317800ee0dca003b82bf800ee0b02003b82c1800ee0b0e003b82c6800ee009e003b8060800ee0ece003b8213800ee007e003b8215800ee085a003b816f800ee05a6003b836e800ee07c6003b8321800ee0c6e003b831a800ee007600d18354803460d5600d18389803460e3a00d183a6803460fce00d18137803460c0600d1835d803460ede00d182c28034607f600d1816580346059a00d1814080346083200d1818480346070a00d18304803460b1200d1825180346095200d182fe803460b1e00d180e7803460be200d182ca803460b3600d182d0803460b5200d182d7803460b6600d182db803460b7600d183a1803460f1a00d182e6803460bb600d182f3803460bc200d1832f80346034e00d180d880346002600d1808d803460f3600d18193800d200770433001dc1d1c00770019001dc1b8c00770641001dc1b5c007705d7001dc18cc00770791001dc15f40077062f001dc1b940077057f001dc160400770583001dc161c0077058d001dc013c007700c1001dc1d9c00770427001dc00fc0077063d001dc10ac0077042d001dc0b4c007705bf001dc0b7c007702e1001dc1b74007703ed001dc0f8c0077063f001dc18dc00770635001dc18c40077062d001dc164c00770751001dc165c007702f3001dc00f40077059b001dc213c00770721001dc178400770765001dc1adc0077077f001dc143c0077077d001dc197c00770657001dc182c007705c5001dc174c00770623001dc173c007705c9001dc1d5c007705dd001dc170c0077061f001dc179400770745001dc17c4007705bd001dc17f4007705b9001dc1814007705b5001dc183c007705b1001dc1864007705ab001dc184c007705a5001dc00ec01a300390068c0fa401a3015f0068c106401a3037b0068c0c2401a303850068c0c0c01a3050d0068c144c01a300890068c073c01a301a70068c06c401a301b30068c06ec01a300130068c1e0401a301630068c046c01a307990068c1e6c01a3025f0068c091401a301d90068c034402cb02cd00b2c0b0402cb035700b2c1bfc052100d1835b803460c6e00d183198034601a2016580f48059607ee0165814b81daa01a3063b0068c18dc01a302990068c078401a302910068c1dec01a303af0068c05bc01a305110068c034400c9015f81f48057e0c66015f83c88057e0afa015f83178057e0dca015f82bf8057e0b02015f82c18057e0b0e015f82c68057e0c62015f82c98057e0b2e015f82cd8057e0c7a015f82198057e0e8e015f82158057e085a015f81698057e0b7e015f816f8057e0dc6015f83208057e0dae015f82eb8057e009e015f81708057e0ea2015f801e8057e0e42015f83bf8057e0ba6015f831f8057e0d6e015f82e28057e0b92015f82e18057e0e8a015f82de8057e0b72015f82da8057e0b62015f82d58057e0b4a015f82878057e0c46015f83ab8057e0c3e015f84278057e0eca015f83058057e0efa015f82e78057e0bba015f82f28057e0be2015f82fe8057e0c0a015f83078057e0c32015f83098057e0eba015f83108057e0dba015f82f08057e0cbe015f81798057e0182015f83b38057e084e015f80668057e02a2015f80388057e0362015f80af805960846016581a18059602c6016583cc80596076a0165812f805960e92016581e2805960eee01658143809ba02c703e900b1c18ec02c7063700b1c18b402c7002100b1c11d402c7016100b1c076402c701e100b1c130402c700c700b1c018400d90161831d805860c6e016181fa8058604b60161826080586018e006c80afc1c9402bf072300afc144c02bf015b00afc069c02bf068500d54056e084a015b80e78056e0c36015b814080e4a00770433001dc1d1c0077042b001dc1b740077042d001dc0b7c007706e3001dc1904007706d7001dc175c00770633001dc1e440077057d001dc18bc007706e5001dc15fc00770581001dc160c00770587001dc16340077004f001dc0b8400770751001dc00f40077084f001dc17840077065f001dc1c84007700c1001dc1d9c00770427001dc00ec02b701b700adc054402b7041900adc0dec02b7038500adc143402b7051300adc073c034d) (ReplayFast.packedGroup 3 0x2182db800860b7a002182dd800860b72002183a1800860b6a002183c6800860b62002182e8800860b56002182ee800860b4a002182f2800860be2002182fe800860c1200218306800860c220021830c800860c160021838a8008605ae00218173800860e5200218396800860c260021835d800860ea200218176800860862002183b380086084e0021801f800860f6a002180668008604de00218165800860582002181408008604f6002181fa800860d320021812f800860d360021827a800860976002182738008602de0021806b8008600d2002180388008600ee002180098008600720021808d80086004200738278801ce08e2007381938087a007f0019001fc1b94007f003b001fc1274007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21831b800860c6a00218318800860076002182e58008609e60021824e8008609ee0021842180086099a002183c2800860c06002182c9800860c46002182f0800860bfe002182cb800860eae002183c3800860bea002182cd800860c3e002182f4800860b420021830b800860bbe002182d4800860baa002182d780086103e002182d9800860e8a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2182c1800860b0e002182c6800860c820021836b800860bae00218371800860dba002181f6800860866002183a380086085a002182158008607c600218321800860c76) (ReplayFast.packedGroup 0 0x218319800860f22002182be800860c5e0021800c800860dca002182bf800860b02))))))
def a6 : List (Nat × Nat) := [(16,0x18208e02f013805c02000f8058022005), (173,0x27007703b01d00c105782040fe041), (176,0x12c07282bc15608b02080ec060005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4070039c18ac00e705790039c15ec00e7080d0039c160c00e705870039c163400e706310039c20cc00e705930039c165c00e7059b0039c168400e705a90039c16bc00e705b30039c16dc00e705bb0039c1d0c00e7078d0039c173400e702d30039c0f8c00e706410039c18dc00e706350039c18cc00e708810039c19dc00e7070f0039c01bc00e705d70039c1ba400e706bb0039c1d3c00e706a30039c1a9400e7044b0039c049400e707970039c08d400e706490039c200400e703010039c1f7400e701d10039c19fc00e7067d0039c069c00e701b10039c004c00e7011b0039c112400e7036b01c7401be0c86006f8219801be0e8e006f8215801be085a006f816e801be05be006f8419801be1102006f8387801be0c06006f833b801be10a6006f83fe801be0c56006f8170801be0af2006f82bd801be101a006f82c1801be0b0e006f82c6801be0c62006f82c9801be0b2e006f82cd801be0b42006f82d4801be0b5e006f82d9801be0b6e006f82dd801be0e86006f83c6801be0b9a006f831e801be05a6006f82df801be0b82006f8019801be0ece006f8213801be07f2006f831f801be0d6a006f8280801be0b8a006f8311801be0b8e006f83ab801be0b9e006f830f801be0bb2006f830b801be0bc6006f802e801be0c92006f80cd801be0fba006f833f801be0d02006f833e801be034a006f80da801be037a006f80df801be0072006f803d801be012e006f802c801be016a0864802ec224400bb05ed002ec1e1c00bb05f3002ec182c00bb05fd002ec18440c110059841b8208200730833001cc18cc007303e9001cc20d4007308650410400860c5600218219800860e8e0021821680086085600218170800860af2002182bd80086101a002182c1800860b0e002182c68008605be0021800580086002a002181f0800860c8600218320800860c760021831b800860c620021831680086000e002180ae80086004200398329800e60dae00398371800e601820039840e800e60bae003983b3800e60c96003983c3800e60cae00398027800e6084e003983cf800e60ce600398435800e6068a0039833b800e60072005981bd801660076005983f3801660946005981fd8016605960059813d8016604660059824a8016607d20059810780166042e005980b78016608d2005983cc80166019e005984328016600c20059803a801ba007706e5001dc1b8c007703e3001dc18dc00770635001dc18cc00770751001dc1c8400770215001dc143400770233001dc02240077023f001dc08f400770507001dc1e040077011b001dc007c002500398219800e60e8e00398371800e60c5600398216800e6085600398170800e60af2003982bd800e6101a003982c1800e60b0e003982c6800e60c820039836b800e60bae00398027800e60072003b8354800ee0d56026e801cc0d14007306e5001cc1b8c00730433001cc1d1c0073042b001cc10b4007302df001cc0b8400730635001cc18cc00730751001cc054400730721001cc08540073001f001cc08cc0073023d03c04008600160021801f800860866002183a3800860856002182168008605be0021816e8008605c2002181f0800860c66002183d28008610660021842a80086006600218157800860ece002182138008600420039820c800e6070200398184800e6070a00398445800e61102003983fe800e60dce0039839f800e60e82003980e7800e60ea20039801c800ee034e003b806c800ee102e003b84098048a00730433001cc1d1c0073042b001cc10b4007302dd001cc20cc007302e1001cc18cc007306e7001cc1d44007302df001cc00cc00730767001cc109c00730089001cc1e94007302af001cc0f8c00730637001cc18d4007301b1001cc06d400730013001cc046c00730801001cc08fc00730233001cc0fa4007308350443400860866002183a3800860856002182168008605be0021816e8008605c200218019800860ece002182138008610aa00218419800860016002183d280086007e0021800a8008607c2002183198008600420039832a800e60db200398373800e60072003b83a8800ee04b6003b812f800ee098a003b840b800ee0106003b844b800ee00e2003b80dd800ee114e003b819f800ee0696003b8400800ee0ffa003b806c800ee03a2003b801d806aa007f0433001fc1d1c007f042b001fc19fc007f065f03c9400ee07c2003b8316800ee0c56003b8003800ee02ba003b8219800ee0e8e003b8215800ee0c86003b8318800ee0336003b80cc800ee103a003b83c3819ca007302af001cc18ec00730639001cc18d400730899001cc09cc0073026f001cc0fec0073027d001cc0fc4007304b7001cc0954007301f5001cc1194007300af001cc00740073005d002c400860c560021821680086085600218170800860af2002182bd80086101a002182c1800860b0e002182c6800860c620021816e800861066002182c9800860b2e002182cd800860b42002182d4800860b5e002182d9800860b6e002182dd800860e86002183c6800860b9a0021816f800860066002183b380086084e0021842a80086055e002181698008607c600218320800860c660021844080086004200398131800e604ba003983a8800e60d4600398352800e60db60039821f800e60f960039811b800e60bae00398041800e60596003983a7800e6109600398092800e6004a003981308205a004300330010c1d9c004304270010c2154004302af0010c09cc0043026f0010c0fec004302cb0010c09f4004303f10010c0084007306e9001cc1a8c007306a5011b400860066002183b380086084e0021831d800860c720021831a80086013e002182598008607ce0021805780086003a0021802e80162001704330005c1d1c0017042d0005c10ac001700150005c0f84001706330005c00040017000b0010c0064004306d70010c1b8c00430021001cc10a400730767001cc10bc00730431001cc0304007302fd001cc0bbc007304f3001cc127400730721001cc0b5c0d75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9780818025e00260097807f8025e0236009780528025e01520097828b8025e096e0097828c8025e06be038c8047c10cc011f07470047c10ac011f042d0047c0b7c011f02dd0047c0b84011f00330047c1d9c011f04270047c20cc011f030b0047c229c011f06c90047c1b34011f002f0047c2194011f021f0410401de0866007783a3801de085600778216801de05be0077816e801de05c200778019801de0ece00778213801de106600778116801de0072007780178229a00e704330039c1d1c00e7042b0039c10b400e702dd0039c1e9400e702a70039c205c00e702b30039c1ff400e702df0039c0b8400e700330039c1d9c00e704270039c0af400e702b90039c0ad400e702ad0039c08e400e7) (ReplayFast.packedGroup 2 0x23e0c66008f82198023e0e8e008f82158023e085a008f81698023e0e22008f836c8023e0d76008f816e8023e1066008f81708023e0dce008f83a88023e05d6008f816f8023e0066008f83b38023e084e008f81f18023e0c6e008f831a8023e011e0097819f8025e0602009784008025e03a20097841c8025e10ca009780648025e005e))))
def a7 : List (Nat × Nat) := [(5,0xbc04e00f804401e005), (16,0xcf060817809c02e010004401e005), (28,0x2380da06b027c13608602080ec040005), (29,0x1e00ea07303781b60c105f028813e08e043016008202000f0058022005), (31,0xee04e017007801e005), (44,0x6d03581aa0bc0500268038005), (46,0xe5c6d935789941cc0da06b016808e005), (55,0x1fc0f206d035419e0bc05b028013e05e02700f8076030017808002c005), (57,0x7903b81b40cf06082fc11c05e02700c005e02000f0058022005), (59,0xee06d035019e0bf04f826c11c04e01d8080022005), (71,0x2000f3077036819e0bc058028013e09a04701fc0bc04e01f00ec06e0300100068022005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33f0068c0d2c01a308010068c1ff401a300d70068c037401a300d103744035e0d4600d783538035e046e00d781618035e052a00d7839c80a4a01a304330068c1d1c01a3042b0068c10b401a302df0068c0b7401a302e10068c00cc01a307670068c109c01a307fd0068c074401a308130068c205c01a306430068c20cc01a308810068c1c3c01a306030068c18cc01a302d30068c222401a306770068c18ac01a305790068c15ec01a3080d0068c160c01a305870068c163401a306310068c164c01a305970068c166c01a305a10068c16a401a305af0068c16cc01a305b70068c16ec01a307430068c1e3401a305cd0068c18f401a305bf0068c170401a3063f0068c18e401a306370068c18b401a306b50068c1b6c01a305010068c171401a307510068c188c01a305c70068c099401a307570068c173c01a301d90068c187c01a305d90068c185c01a305e30068c017401a306490068c1f7401a3067f0068c19f401a301a70068c06d401a300d1006bc0fac01af0141006bc07a401af0029006bc0a5c01af00d3006bc0a4401af03ad028240346104200d1811d8027a016b0639005ac18dc016b03eb005ac05040055009f84108027e053200588047c10cc011f07470047c10b4011f042b0047c0b84011f02dd0047c1e94011f08130047c205c011f06330047c0b4c011f08330047c0b7c011f08810047c2224011f00330047c1d9c011f04270047c0f8c011f06390047c18dc011f06350047c08cc011f030b0047c08bc011f02cf0047c0b0c011f02c90047c08f4011f04090047c1a8c011f087f0047c0804011f00130047c1ba4011f07510047c007c011f06eb0047c1bbc011f02650047c0074011f02950047c02c4011f02890047c0e9c0a0500778219801de0e8e00778215801de085a0077816e801de05be00778419801de11020077833b801de0c5600778170801de0af2007782bd801de101a007782c1801de0b0e007782c6801de0c62007782c9801de0b2e007782cd801de0b42007782d4801de0b5e007782d9801de0b6e007782dd801de0e86007783c6801de0b9a00778019801de0ece00778213801de0f4a00778320801de01aa0077803b8023e011e009f82eb8027e0dd2009f83a78027e0d46009f82258027e024a009f84088027e0f92009f81178027e0c92009f84008027e004a009f81a58027e0fba009f84328027e0ffa009f833f8027e036a009f80cd8027e03a201aa8047c1e94011f04330047c1d1c011f042b0047c10b4011f02df0047c0b74011f02e10047c00cc011f07670047c109c011f00d50047c01dc011f06430047c20cc011f08810047c1c3c011f06030047c18cc011f02d30047c2224011f06770047c18ac011f05790047c15ec011f080d0047c160c011f05870047c1634011f06310047c164c011f05970047c166c011f05a10047c16a4011f05af0047c16cc011f05b70047c16ec011f07430047c1e34011f05cd0047c18f4011f05bf0047c1704011f03f90047c18fc011f062d0047c1ad4011f06db0047c1404011f05c50047c1d44011f06230047c171c011f07570047c173c011f061f0047c1764011f06170047c178c011f005d0047c1924011f05e10047c1f74011f05e70047c19fc011f06810047c19f4011f05f10047c17f4011f06090047c1834011f06150047c1874011f06250047c189c011f06290047c1d64011f008f004fc0d2c013f083f004fc06d4013f01bd004fc01ec013f03f5004fc017c013f01d9004fc12f4013f01e1004fc2084013f002504324023e0866008f83a38023e0856008f82168023e05be008f816e8023e05c2008f80198023e0ece008f82138023e0f4a008f81f18023e0c6e008f831a8023e0466008f81858023e0476008f82048023e1042008f80098023e004a008f80178219200ef0643003bc10cc00ef0747003bc10ac00ef042d003bc0b7400ef02df003bc20cc00ef0881003bc1c3c00ef0603003bc18cc00ef02e1003bc0b4c00ef0889003bc19dc00ef062b003bc15e400ef057b003bc203400ef0583003bc161c00ef058d003bc18c400ef0593003bc165c00ef059b003bc168400ef05a9003bc16bc00ef05b3003bc16dc00ef05bb003bc1d0c00ef078d003bc173400ef063d003bc16fc00ef05c1003bc00cc00ef0767003bc109c00ef03e3003bc18fc00ef0637003bc18d400ef06a5003bc00e400ef06e9003bc00bc00ef01b5003bc1ad400ef0501003bc004c00ef05c5003bc188c00ef0409003bc171c00ef0757003bc0c2c00ef05cf003bc187c00ef033f003bc0d2c00ef05d9003bc185c00ef0801003bc1ff400ef05e3003bc017400ef01d1003bc192400ef019b003bc1f7400ef067f00d5401ce0c5600738219801ce0e8e00738216801ce085600738170801ce0af2007382bd801ce101a007382c1801ce0b0e007382c6801ce0c620073816e801ce1066007382c9801ce0b2e007382cd801ce0b42007382d4801ce0b5e007382d9801ce0b6e007382dd801ce0e86007383c6801ce0b9a0073816f801ce0066007383b3801ce084e007383d2801ce07f200738169801ce0c8600738320801ce080e0073811c801ce056600738156801ce054e0073815a801ce05720073815e801ce0ffa00738429801ce102e00738039801de0db200778373801de0e220077838d801de0bae00778301801de0e9e0077803b8023e011e009f804b8027e067e009f81808027e1002009f80e88027e1072009f80648027e004a009f84488027e00ba009f832f8027e0eaa009f83098027e00c6009f80ba8027e0332009f80d28027e037a009f80e08027e0386009f803d8027e017a009f8048803fa012f0633004bc10cc012f0747004bc10ac012f042d004bc0b4c012f0711004bc1b64012f06bb004bc0b74012f0833004bc0b84012f06e7004bc1d44012f02eb004bc1ff4012f02df004bc00cc012f0767004bc109c012f030b004bc229c012f030d004bc1b24012f030f004bc06c4012f0801004bc201c012f0517004bc0744012f0195004bc05cc0351) (ReplayFast.packedGroup 4 0x8d80e8802360806008d8419802360c66008d8373802360ea2008d8388802360db2008d835d802360e36008d831d802360c72008d8316802361042008d80f18023603b2008d81fa8023604d2008d81fb80236053e008d810f80236081a008d836780236066a008d83ec802360a36008d808d802360196008d828b802360506008d81c8802361072008d8135802360826008d81b2802360a32008d81b1802360492008d827080236030a008d805680236011a00a580d181d8a012f0433004bc1d1c012f042b004bc10b4012f02df004bc0b74012f02e1004bc00cc012f0767004bc109c012f00d5004bc1e94012f0111004bc08cc012f02cf004bc0b0c012d008f839e8023e0e76008f836c8023e0866008f83a38023e0856008f82168023e05be008f816e8023e05c2008f80198023e0ece008f82138023e1066008f81f18023e0c6e008f831a8023e0c66008f81f48023e106a008f801c8023e1042008f80178023e0206008f80648023e0026008f84538023e067e008f81a58023e0456008f84008023e0ffa008f84248023e0236008f80e88023e0a2e008f807f8023e0802008f80528023e0152008f825b8023e0a32008f81af8023e07b603a8803bc01cc00ef0433003bc1d1c00ef042b003bc10b400ef02df003bc0b7400ef02e1003bc00cc00ef0767003bc109c00ef0833003bc1e9400ef03e3003bc220400ef00770047c205c011f08130047c023c01a3))
def a8 : List (Nat × Nat) := [(57,0x3b81b40cf06082fc11c05e02700c005e02000f0058022005), (59,0x3c81dc0da067830411c05e02700c005e02000f0058022005), (70,0xf307703981c00da06b03401940c806082b814009a04702180fe06102f01040760300100070022005), (71,0x7983b81b40cf06082f813e09b047013807c03b0180080022005), (75,0xf307703781b40cf06082f813408e02f013807602f0100078022005), (79,0xda06b03541820bb0500268038005), (90,0x4700c205b0100074034005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8270802360a36008d8062802360146008d80ca8023601fe008d80e1806a200f30433003cc1d1c00f3042b003cc10b400f302dd003cc1ff400f30633003cc0b4c00f30711003cc1b6400f306bb003cc0b7c00f302e1003cc00cc00f30767003cc109c00f30639003cc18dc00f30801003cc00d400f300b3003cc103400f30331003cc073400f30189003cc208400f301a7003cc032400f301b50014401de00de0077839f801de0e7a00778219801de0e8e00778216801de00e600778184801de08560077816f801de05ba00778170801de0066007783b3801de084e00778005801de0f4a00778010801de001a007781f1801de0c6e0077831a801de007200778017801de00260077803b801e600f2008d82118023606ee008d81e5802360a2e008d81ea8023602360800803cc10cc00f30747003cc10ac00f3042d003cc0b7400f30633003cc0b8400f3000b003cc1e9400f30833003cc20d400f30821003cc0fa400f302d3003cc01bc00f30711003cc1b6400f306bb003cc01cc00f30309003cc0b7c00f30033003cc1d9c00f30427003cc008400f307fd003cc029400f30425003cc074400f301cb003cc200400f3051b003cc08fc00f3032f001a401de0866007783a3801de085600778216801de05ba00778319801de05c200778005801de0f4a00778419801de106a00778410801de07d200778169801de00de00778388801de0db20077835d801de05be00778019801de0ece00778213801de004200778159801de056a0077815e801de0ffa00778052801de03a2007780e5801de10020077828d801de065e08068037c10cc00df07470037c10b400df00730037c0c2400df042b0037c0b7c00df02dd0037c0b8400df00330037c1d9c00df04270037c20cc00df000b0037c1e9400df00210037c003400df00150037c0f8400df08810037c0df400df07330037c1cd400df006f003bc01dc00f30817003cc204c00f30291003cc0b0c0465007781f0801de002a00778005801de004200778006801de0866007783a3801de085a00778039801de061200778215801de05ba0077816f801de106600778440801de06fa00778037801de0ffa00778399801de0e5e007781ba801de083200778170801de0066007783b3801de084e007783d2801de00ee00798119801e6045e00798167801e605860079811f801e6047600798351801e6100200798410801e60dd2007980e8801e6019200798376801e60dde0079827f801e6077e0079808d801e60a0a007980a181ec200ef0433003bc1d1c00ef042b003bc10b400ef02df003bc0b7400ef02e1003bc00cc00ef0767003bc109c00ef07fd003bc037400ef062b003bc15e400ef057b003bc203400ef0583003bc161c00ef058d003bc18c400ef0833003bc164c00ef0597003bc166c00ef05a1003bc16a400ef05af003bc16cc00ef05b7003bc16ec00ef0743003bc1e3400ef05cd003bc002c00ef07a5003bc003400ef03e3003bc18dc00ef0635003bc18cc00ef06a5003bc0fa400ef0835003bc00e400ef06e9003bc208400ef002f003bc02fc00ef01b5003bc13fc00ef00c9003bc004c00ef01cf003bc01e400ef01a7003bc197c1121006f8219801be0e8e006f8215801be085a006f816f801be05ba006f8170801be0066006f83b3801be084e006f83fe801be01ba006f83d2801be0472006f8156801be054e006f815a801be102e006f8037801de0dd200778351801de0d4a02348039c10cc00e707470039c10ac00e7042d0039c0b7c00e702dd0039c0b8400e700330039c1d9c00e704270039c002c00e707a50039c008400e7000d0039c005400e703e10039c18ec00e706390039c18dc00e70073003bc01dc011b073f0046c1d04011b008d0047c205c011f08130047c0a4c011f07490047c1014011f02970047c0b0c011f02990047c0a6c011f03f50047c1314011f02330047c2084011f051b0047c01b4011f033f0047c01d4011f08010047c050c0051008d8319802360866008d83a3802360856008d82168023605a6008d81f080236002a008d8005802360042008d80068023600ee008d8388802360db2008d835d8023605ba008d84198023605c2008d8373802360ea2008d81758023600e6008d816f802360066008d83b380236084e008d83d28023607f2008d806a80236011e008d804b80236067e008d8180802360696008d8400802360ffa008d80e880236015a008d8410802360476008c8056c10cc015b07470056c10ac015b042d0056c0b74015b07fd0056c0b7c015b02e10056c00cc015b07670056c109c015b00d50056c100c015b062b0056c15e4015b057b0056c2034015b05830056c161c015b058d0056c18c4015b08330056c164c015b05970056c166c015b05a10056c16a4015b05af0056c16cc015b05b70056c16ec015b07430056c1904015b06d90056c175c015b074f0056c190c015b07110056c180c015b07410056c1cf4015b071b0056c1e34015b05cd0056c0034015b03f90056c0324015b00a50056c0094015b08910056c0174015b065f0056c1d54015b06130056c018c015b01750056c0664015b01a70056c06f4015b01c10056c070c015b007b0056c02f4015b00ff0056c0fc4015b00910056c1004015b028b042940296086600a583a380296085600a582168029605be00a5816e8029605c200a58019802960ece00a5821380296019200a583fe8029601aa00a58315802960af200a582bd80296101a00a582c1802960b0e00a582c6802960c6200a58419802960b2600a582cb802960b3600a582d0802960b5200a582d7802960b6600a582db802960b7600a583a1802960c8200a5836c802960bae00a583a7802960c8600a58388802960c0600a5838d802960f1a00a582e680296001a00a581f1802960c6e00a5831a8029610ca00a5801780296017e00a580da80296002600a5803c80296112200a5802e802960cbe00a583aa80296035600a580cc8184a00f300d5003cc100c00f30649003cc066c00f30053003cc01e40171) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5bb003cc1d0c00f30641003cc01bc00f306d9003cc175c00f3074f003cc190c00f30711003cc180c00f30633003cc1b9c00f30751003cc0b4c00f306bb003cc1c6c00f30073003cc0c2400f30419003cc1e3400f305cd003cc002c00f307a5003cc003400f303f9003cc005400f303e1003cc08e400f302b3003cc0ab400f302b5003cc0adc00f302bd003cc08d400f307fd003cc214c00f30201003cc01e4011b01d10046c0234011f00c90047c0294011f00250047c2244011f005d0047c197c011f07550047c069c011f06130047c06f4011f01c10047c070c011f00630047c0664011f007b0047c03fc011f0091005e402360ffa008d84108023603c6008d811180236043e008d80f680236066a) (ReplayFast.packedGroup 2 0x3cc01dc00f30021003cc10cc00f30747003cc10ac00f3042d003cc0b7c00f302dd003cc0b8400f30033003cc1d9c00f30427003cc035400f30403003cc18ac00f30579003cc15ec00f3080d003cc160c00f30587003cc163400f30631003cc20cc00f30593003cc165c00f3059b003cc168400f305a9003cc16bc00f305b3003cc16dc00f3))))
def a9 : List (Nat × Nat) := [(55,0x1e40da06783040bc04e010004401e005), (57,0x1dc0da06783040bc04e010004401e005), (59,0x36819e0c104d817809c03b010004401e005), (60,0x36819e0c105f817809c03b010004401e005), (86,0x3f81e60da06782f810005e02700ec05e02000e804401e005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc781a28031e0dca00c783718031e0dae00c783298031e05be00c781f18031e0c6e00c7831a8031e0c5a00c781858031e081200c780098031e005e00c7805e8031e046600c7811f8031e012a00c780488031e0a2600c782548031e0d7600c783a88031e0e4200c783648031e018600c7839c80c92017b06e5005ec18cc017b03e9005ec083c017b0215005ec2194017b046903a8401e60182007983b3801e6084e0079806a801e60c6600798219801e60e8e00798216801e6085600798170801e605a60079804b801e600e6007981a2801e60dca00798371801e60dae00798329801e605be00798316801e6047200798159801e6056a0079815c801e6057a0079803c802f6017a00c782898031e095200c7835d8031e0ea200c783908031e018a00c781858031e0d9200c780618031e0e720324805ec0304017b0767005ec109c017b00d5005ec100c017b0633005ec10cc017b0747005ec10b4017b042b005ec0b84017b02d3005ec025c017b0641005ec1b5c017b05d7005ec1b8c017b0653005ec0fe4017b02df005ec0b74017b0643005ec18ec017b0637005ec0234017b0419005ec0c0c017b00a5005ec180c017b06bb005ec02f4018f04110063c0744018f00c50063c1c74018f074d0063c1294018f076f0063c0e1c018f05850063c188c018f06090063c1624018f07570063c17f4018f058f0063c187c018f05f10063c1654018f059b0063c1684018f05a90063c16bc018f05b30063c16dc018f05bb0063c1d0c018f078d0063c1d3c018f05cd0063c17bc018f05db0063c17ec018f05e70063c181c018f05e10063c1d94018f065f0063c195c018f060b0063c069c018f060f0063c06ec018f01c70063c1864018f01550063c184c018f040d0063c018c018f01990063c0c94018f03b90063c0dbc018f074b0063c1254018f00c70036403160dca00c58371803160ca600c58319803160c5a00c583a8803160e4200c58399803160e6a00c58192803160da201d8805ec1b94017b0653005ec18cc017b062d005ec02b4017b04a1005ec1e6c017b0751005ec1ccc017b0735005ec0c94017b06d100ec402b6064e03568052c1064014b070f0052c1c8c014b07250052c0e1c0147041b01c5402360c66008d8219802360e8e008d8216802360856008d81708023605a6008d804b802360122008c804bc1b94012f06d7004bc0ba4012f02f3004bc1aec012f071303a8402460182009183b380246084e009180e880246082200918329802460866009183a3802460856009181f1802460c6e0091831a80246061600918204802460026009183ec8024602ae009180d880246081a009183d080246064a0091832b80246083e009180d48024603560091833e8024602ea0091834481f72011b00c10046c1d9c011b04270046c1b5c011b04330046c1d1c011b042b0046c10b4011b02d30046c18cc011b00950046c0234012301cf0048c0244012f030b004bc1bf406ad00958372802560dae00958329802560866009583a3802560856009582168025605a600958170802560c660095831680256094200958283802560f36009583a8802560d7600958178802560616009583648025601860095839c80c92011b06d70046c10cc011b07470046c10ac011b042d0046c0b4c011b06330046c0234012b0713004ac1aec012b0327001a40246061a0091818a802460ef206ba8047c1b94011f06d70047c18cc011f04a10047c141c011f04730047c1d44011f06bb0047c0cb4011f01e3010f402360dca008d836b802360866008d83a3802360856008d82168023605be008d81698023605ba008d81708023607c6008d831b802360c6a008d8319802360ea2008d8179802360616008d820480236061a008d818a802360026008d835d802360362008d8387802360a1a008d84278023602e6008d82f0802360cbe01a6803cc01cc00f302b3003cc08e400f30345003cc030400f30767003cc109c00f30641003cc1b5c00f305d7003cc1b9400f306e3003cc10cc00f30747003cc10ac00f3042d003cc0b7c00f302dd003cc0b8400f303e3003cc190c00f30637003cc18d400f30633003cc0fa400f30215003cc1c2400f30229003cc1d4400f30823003cc1c4c00f3071d003cc1d3400f304a5003cc12a400f30865003cc180c00f3076f003cc161400f3002f003cc06d400f30609003cc162400f30013003cc17f400f3058f003cc102400f305f1003cc165400f3030b003cc166c00f30419003cc168400f305a9003cc16bc00f305b3003cc16dc00f305bb003cc1d0c00f3078d003cc173400f305db003cc179c00f305e1003cc1d9400f3065f003bc025400ef01d100d3401ce0c820073836b801ce0bae00738371801ce0c5600738219801ce0e8e00738216801ce085600738170801ce0af2007382bd801ce101a007382c1801ce0b0e0073816f801ce0c8600738318801ce091600738243801ce08ee007382c5801ce102a00738311801ce0c06007382c9801ce0b22007383c3801ce0eae007382cc801ce0c160073830f801ce0b3a0073830b801ce0b4600738308801ce0b5600738304801ce0b62007382fe801ce0b6a007382f8801ce0b72007382f2801ce0b7a007382ee801ce0e8a007382e78207a00df04330037c1d1c00df042b0037c10b400df02df0037c0b7400df02e10037c002c00df03e10037c1e9400df00330037c1d9c00df04270037c01cc00df03090037c01bc00ef073f003bc1d0400ef0077003cc205c00f30813003cc0a9c00f30233003cc0b0c052500778037801de0e7e0077839e801de0866007783a3801de085a00778039801de061200778215801de05be0077816e801de05c200778019801de0ece00778213801de0016007783d2801de0042007781f0801de00ee0079803c802360466008d816780236047e008d811d802361002008d841080236011a008f821180f2a011b04330046c1d1c011b042b0046c10b4011b02df0046c0b74011b02e10046c00cc011b07670046c109c011b07fd0046c07440159) (ReplayFast.packedGroup 4 0x77803c801de0182007783b3801de084e0077806a801de0c6600778219801de0e8e00778216801de085600778170801de05a60077804b801de00e6007781a2801de0dca0077836b801de07f20077816f801de05ba007781f1801de0c720077831b801de0c6a00778063801de083200778181801de00ee00cb81198032e045e00cb81678032e059200cb81658032e047e00cb811d8032e047a00cb80528032e040200cb835d8032e07fe00cb80628032e0d5200cb83568032e095200cb82348032e094200cb822a8032e051600cb80648032e03a200cb820e8032e034e00cb80d88032e036600cb80da8032e002600cb800d8032e029e0028803bc030400ef0767003bc109c00ef0641003bc1b5c00ef05d7003bc1b9400ef06e3003bc10cc00ef0747003bc10ac00ef042d003bc0b7c00ef02dd003bc0b8400ef0643003bc18cc00ef0215003bc02f400ef0751003bc00bc00ef01b5003bc1c4c00ef071d003bc1d3400ef04a5003bc12a400ef0603003bc1dbc00ef0585003bc182400ef0589003bc17f400ef058f003bc17c400ef0595003bc166c00ef05a1003bc16a400ef05af003bc16cc00ef05b7003bc16ec00ef0743003bc1e3400ef05cd003bc176c00ef05e7003bc178400ef0765003bc197c00ed00c7803c8031e018200c783b38031e084e00c7806a8031e0c6600c782198031e0e8e00c782168031e085600c781708031e05a600c7804b8031e00e6))
def a10 : List (Nat × Nat) := [(55,0xda06783040bc04e010004401e005), (57,0x1b60cf04f013803c005), (59,0x3f81b60cf06082380bc04e01d80c005e02000f0058022005), (60,0x1b60cf06082fc11c05e02700ec06002f0100078022005), (70,0x4001fc0ee06f036c19e0bf050026811c07f02f013807c0300178080022005), (71,0x1c00db06402f014009a0430180038005), (72,0x1fc0ee06f036c19e0ca04d02380fe06102f013807c0300178080022005), (74,0x1dc0e006f036c19e09a047018009c005), (75,0x1b60cf065832010c084), (81,0x2000f107603a01a00b0), (82,0x8003f81de0e607283401600ae), (86,0x8003841bc0db0680334140060), (94,0x11c06d827c13608602080ec040005), (98,0x7783981c80de06d83341940a204d023810c005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f82cd801be0b42006f82d4801be0b5e006f82d9801be0b6e006f82dd801be0e86006f83c6801be0ba2006f82ee801be0bca006f82f8801be0bfa006f8304801be0c22006f8171801be0c16006f833e801be0cfe006f816a801be0d76006f8172801be0ea2006f8390801be0dea006f837c801be0f0a006f82ff801be0bee006f82f6801be0c1a006f830a801be0c3a006f8312801be0c4e006f8314801be0eb2006f8240801be0c72006f831a801be0086006f8416801be0462006f8408801be045e006f8167801be0596006f811e801be1002006f81f4801be0426006f822f801be0282006f805a801be09ce006f8018801be036a006f8064801be003a006f83c7801be01ee07b08021c10cc008707470021c10ac0087042d0021c1eb40087085b0021c10c4008707670021c10a4008704270021c13e4008704f70021c188c008707570021c187c008706170021c190c008704f30021c180c008706410021c13bc008705d70021c172c008706310021c1274008705930021c18cc008707910021c15f40087062f0021c110c0087057f0021c1604008705830021c161c0087058d0021c165c0087059b0021c1684008705a90021c16bc008705b30021c16dc008705bb0021c1d0c0087078d0021c1744008705dd0021c1794008705f10021c17f4008706090021c1844008702e30021c182c0087067d0021c19fc008706f90021c1e14008705ff0021c17dc008705ed0021c1834008706150021c1874008706250021c189c008706290021c1d64008704810021c101c008702390021c0acc008702a70021c20c4008704e70021c00940087083f0021c06d410c900218005800860866002183a380086085a0021821580086002a002181f0800860c66002181708008605ba002181698008605be00218019800860ece00218213800860852002180108010e07de004380258010e008e0043801d8010e0dca004380398010e1046004381a28010e0086006f8119801be041e006f810a801be08d207508021c0d14008706e50021c1b5c008706330021c0ab4008702b50021c0af4008702290021c08040087008f0021c010c00df04750037c1aec00df0327001a4010e0656004381ac8010e040a0220801dc10cc00770747001dc10ac0077042d001dc0b7c007702dd001dc0b8400770033001dc1d9c00770427001dc011c0077004b001dc0fbc00770429001dc0b4c00770633001dc1e9400770833001dc010c00770801001dc2084007706a3001dc0cfc00770835001dc08cc007702b5001dc0af400770059001dc1ba400770711001dc1aec00770331001a400ce018200328010c10cc004307470010c10ac0043042d0010c0b7c004302dd0010c0b840043000b0010c0054004303e10010c00840077000d001dc01bc007706e5001dc030400770767001dc109c00770073001dc0d1400770077001dc01e40077008d001dc08cc0077022f001dc0b3c007702c3001dc0b2c0077023f001dc08ec0077023d001dc080400770095001dc0244007700c7001dc0df400770377001d4031e084600c781e48031e076a00d68048c0254012306330048c10cc012307470048c10b40123042b0048c0b84012302d30048c025c012306d70048c0fe4012302df0048c031c012300910065c0c0c019700a50065c03140d7500958355802560d5a0095814a8126a01230091004a4031e095200c782768031e0a2600c783208031e0dae00c782eb8031e0dca00c783718031e0c5600c782168031e085600c781708031e0af200c782bd8031e101a00c782c18031e0b0e00c782c68031e05be00c7816e8031e0c6600c783188031e0b2600c783a88031e0b2e00c782cd8031e0b4200c782d48031e0b5e00c782d98031e0b6e00c782dd8031e0e8600c783a78031e0bde00c782fd8031e0ec200c781db8031e04ca02908048c18cc012304330048c1d1c0123042d0048c10ac012302e10048c0b4c012300970048c0304012307670048c109c012300dd0048402360dca008d831980236042e008d810a8023609360750803cc18cc00f30433003cc1d1c00f3042d003cc10ac00f302e1003cc0b4c00f30097003cc0d1400f300c1003cc1d9c00f30427003cc1b9400f306d7003cc0b7c00f30407003cc08e400f302b3003cc0a9c00f302bd003cc1e8c00f304e9003cc126c00f306bb003cc1d4400f30215003cc0314011900778319801de0866007783a3801de085a00778215801de05c200778169801de012e00778039801de068a00778060801de0ece00778213801de0dca00778329801de05be0077816e801de08060077803c801de00ee00c780638032e059e00cb81618032e059200cb811f8032e047600cb811e8032e019600df81178037e040200df81ff8037e01ae00df81be8037e06ee00df83cd8037e007600df83548037e0d5a00df82518037e051600df808d8037e03a600df81e08037e0fb200df820680c920077084f001dc00ec01bf065702f04035e084600d783198035e086600d783a38035e085a00d782158035e05c200d781698035e012e00d780608035e0ece00d782138035e0dc600d7836b8035e05be00d781f18035e0c6e00d7831a8035e061600d781e48035e078e00d7804a8035e081200d7837f8035e076200d781d58035e073600d780098035e02ae00d780688035e0d7600d783908035e061e00d782348035e094e00d783ad8035e028601528068c1fac08e900cb82118032e068a00cb80608032e0ece00cb82138032e0dca00cb81f18032e0c6e00cb831a8032e0c6600cb810a8032e0e1600cb805e8032e0ea200cb81e48032e005e00cb82508032e06ee00cb80098032e023604a28063c18cc018f04330063c1d1c018f042d0063c10ac018f02e10063c0b4c018f00970063c01cc018f03450063c0304018f07670063c109c018f06e50063c0f8c018f06370063c18d4018f02330063c1c04018f02150063c02f4018f07510063c00bc018f00130063c1024018f030b0063c0ddc018f04a30063c046c018f04a10063c0f5406ad) (ReplayFast.packedGroup 4 0x8f82be8023e0c5e008f82bf8023e0b02008f82c18023e0b0e008f82c68023e0b2e008f82cd8023e0b42008f82d48023e0b5e008f82d98023e0b6e008f82dd8023e0e86008f83c68023e0ba2008f82ee8023e0bca008f82f88023e0bfa008f83048023e0c22008f84218023e07c2008f800a8023e0016008f80378023e0dba008f82f08023e0f0e008f83058023e05ce008f83a88023e05ae008f835d8023e05da008f82188023e0ece008f82148023e084e008f83068023e0c32008f838a8023e0c26008f83938023e0e52008f832f8023e0902008f81f18023e0c6e008f831a8023e080e008f81578023e0566008f81538023e0572008f815e8023e099a008f827e8023e09ce008f80068023e02ea008f80cc8023e034a008f80d88023e0026008f82048023e00f2008f808d8023e09e2008f819c802b200f3038d027a401de082203548037c120400df04330037c1d1c00df042d0037c10ac00df07ad0037c1be400df085b0037c10c400df07670037c109c00df006f003bc0fbc00ef00470418401be0866006f83a3801be0856006f8216801be0f5a006f842d801be0862006f83b3801be0852006f8213801be09f2006f827b801be0c46006f83ab801be0c3e006f830b801be0c86006f8279801be0c06006f8320801be09de006f82eb801be0b96006f8318801be093a006f82c9801be0c66006f83c8801be0afa006f8317801be0886006f82bf801be0b02006f82c1801be0b0e006f82c6801be0b2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8f827c8023e09ee008f83118023e0eae008f830f8023e0c2e008f83218023e09e6008f83018023e0c82008f82778023e0bae008f82e58023e0c62008f82c98023e0f22) (ReplayFast.packedGroup 0 0x8f80108023e0886008f824e8023e0c66008f82198023e0e8e008f82158023e085a))))
def a11 : List (Nat × Nat) := [(16,0x19e05e027004401e005), (25,0x3960e606b033c10c005), (29,0x6d033c11c04e0108078022005), (33,0xda06702fc11c05e027008003c005), (55,0xda06702380bc04e00f0058022005), (59,0x2000e106f03601a00a0), (60,0x10007703a01a00ce05801c009c005), (70,0x1b609f04d8218074005), (71,0x5f82800bc04e010004401e005), (74,0x17c0bc0518268074005), (104,0x8003941c00dc05e02e813805e0280104040005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d832180136090e004d8301801360c82004d8241801360bae004d83188013608ee004d82c9801360b16004d8319801360f22004d82be801360c5e004d821e801360afe004d82c0801360b06004d82c3801360b22004d82cc801360b3a004d82d1801360b56004d82d8801360b6a004d82dc801360b7a004d83a280136103e004d82e7801360bba004d82f2801360be2004d82fe801360c12004d8306801360c2a004d830e801360c4a004d8313801360c52004d83ac801360eae004d830f801360c2e004d8308801360f0a004d8300801360bfe004d82fb801360926004d8035801360bda004d80cd80136107e004d80d480136083a004d80c580136031e004d80e78013603a2004d830580136091e004d8244801360bf2004d818f8013606ba03a48010c11ec004304770010c121c0043048d0010c0224004304890010c0dec004308730010c21c40e41000b800a8002e07c2000b83198002e0f22000b82be8002e0c86000b83208002e0c62000b83178002e0866000b83a38002e0856000b82168002e001600218010801360b96004d827980136093a004d82218013609f2004d82778013609ee004d8421801360902004d8301801360b26004d82bf801360bae004d8311801360b02004d83ab801360b06004d830f801360b0e004d830b801360b1a004d82cb801360b36004d82d0801360b52004d82d7801360b66004d82db801360b76004d83a1801360f1a004d82e8801360bba004d82f2801360be2004d82fe801360c12004d83088013600de004d836e801360bc2004d83c3801360c16004d816b8013605ce004d835d801360ea2004d817680136042a004d8218801360ece004d8213801360852004d8026801e607de00798025801e6008e00798278801e608e20079819c801e6064e007980f1801e6043e0079815a808ca009b00210026c110c009b049d0026c18cc009b04330026c1d1c009b042b0026c10b4009b04f90026c13dc009b06230026c1d5c009b061f0026c185c009b06430026c13cc009b06030026c1904009b04ef0026c175c009b05cb0026c18c4009b05930026c1e44009b057d0026c18bc009b057f0026c1604009b05830026c161c009b058d0026c165c009b059b0026c1684009b05a90026c16bc009b05b30026c16dc009b05bb0026c1d0c009b078d0026c1744009b05dd0026c1794009b05f10026c17f4009b06090026c1844009b08430026c0f84009b00150026c002c009b006f0026c1b74009b05e10026c1e1c009b060b0026c0b9c009b07510026c0b5c009b06bb0026c0bb4009b04310026c1d9c009b04290026c109c009b07270026c1ca4009b06570026c1e14009b05ff0026c17d4009b05e90026c177c009b05d50026c207c009b07450026c16f4009b05b90026c16d4009b05b10026c16ac009b05a50026c16b4009b04810026c0f8c009b06370026c18d4009b004d003cc0b3c00f302bb003cc0b2c00f3023f003cc08f400f3007f003cc13c400f30789003cc007c00f30013003cc102400f3011b003c401360042004d822180136093a004d8319801360866004d83a3801360856004d82168013609f2004d827b801360c46004d83ab801360c3e004d830b801360c86004d8279801360c06004d83208013609de004d82eb801360b96004d8318801360b26004d83c8801360afa004d8317801360afe004d82c0801360b06004d82c3801360b1a004d82cb801360b36004d82d0801360b52004d82d7801360b66004d82db801360b76004d83a1801360f1a004d82e8801360bba004d82f2801360be2004d82fe801360c12004d8308801361086004d81f080136002a004d80058013600de004d836e801360bc2004d83c3801360c16004d8173801360ea2004d816b801360d76004d8176801360862004d83b3801360852004d8213801360902004d810a801360c1a004d830c801360e2a004d8309801360e5a004d8393801360e52004d832b801360cbe004d83c2801360bfe004d82fa801360bd2004d82ef801360baa004d840f801360e8a004d82de801360b72004d82da801360b62004d82d5801360b4a004d82d68013607c6004d831b801360c6a004d804780136046e004d8119801360672004d838280136068e004d82788013609fa004d80e88013600fe004d80268026e09ce009b803d8026e01ba009b80ba8026e034e009b80d88026e0366009b80dd8026e037e009b80098026e0f12009b82048026e0236009b80fa8026e09ea009b82718026e018e009b81628026e07b6009b81498026e09f6009b81fe8026e0152009a8063c13d4018f04e70063c18ec018f06370063c01e4018f03950063c0b04018f02830063c105c018f02910063c12ec018f03f50034401ee0b4e007b812f809ba009b06310026c1274009b05930026c18cc009b07910026c15f4009b062f0026c110c009b057f0026c1604009b05830026c161c009b058d0026c165c009b059b0026c1684009b05cb0026c1904009b04ef0026c175c009b04f30026c1e14009b05ff0026c17d4009b05e90026c177c009b05d50026c207c009b07450026c16f4009b05b90026c16d4009b05b10026c16b4009b05ab0026c1694009b04330026c1d1c009b042d0026c1ca4009b042b0026c0b9c009b07510026c01fc009b04fd0026c0744009b02d70026c1aec009b04f90026c13dc009b06230026c1d5c009b061f0026c190c009b06030026c16a4009b05af0026c16cc009b05b70026c16ec009b07430026c1e34009b05d10026c1774009b05e50026c17c4009b05fd0026c1824009b060d0026c1864009b07150026c184c009b07270026c0f8c009b063b0026c18dc009b06350026c0664009b00d90026c06ac009b01b10026c06cc009b01bb0026c06f4009b00130026c1e24009b04090026c046c009b01f50026c13d4009b04e30026c0244009b03f90026c018c009b01750026c01ec009b004d0063c12c4018f02850063c0e44018f04170063c0dc4018f0069025d402460b4e0091814081ed200ff007f0048c03340b4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5b90037c16f400df07450037c207c00df05cf0037c177400df05e50037c17c400df05fd0037c182400df060d0037c185400df061d0037c189400df06270037c18a400df07590037c1d5c00df061f0037c185c00df06110037c1e1400df06010037c17fc00df05f70037c137400df06e90037c17b400df019b0037c20fc00df01a90037c107400df018b0037c063c00df01cf0037c074400df060b0037c136c00df04d50037c17e400df031f0037c0d740749004d826980136092e004d826c80136099e004d831980136010e004d8041801360112004d843b80136095a004d825c8013609aa004d83908013606da004d81ba801360726004d81c78013606c2004d818781aea004302bd0010c0ae4004302b70010c0ad4004304070010c0f8c004306330010c1e440043057d0010c1904004306390010c18dc004306350010c18c40043062f0010c10f4004304870010c11dc0043058b0010c120c0043047b0010c15fc004307850010c164c004305d70010c0ac4004302a50010c0aac004305810010c17fc004304930010c11fc0043047d0010c160c004305f50010c161c004305910010c16640043059d0010c168c004305ab0010c16c4004305b50010c16e4004305bd0010c1d140043081f0010c173c004305dd0010c17ac004300210026c1e0c009b001f0026c06c4009b004d0037c1b7400df05e10037c063400df03510037c069c00df01350037c03dc00df001d022940136091a004d8245801360c46) (ReplayFast.packedGroup 2 0x37c136400df04d70037c188c00df06430037c134c00df06030037c190400df04cf0037c175c00df05a70037c18c400df04970037c164c00df06330037c1e4400df057d0037c18bc00df04410037c15fc00df05810037c160c00df05870037c163400df05970037c166c00df05a10037c16b400df05b10037c16d400df))))
def a12 : List (Nat × Nat) := [(5,0x5e027004401e005), (16,0x33c1820bf04f02380dc05e027810405c02000f0058022005), (38,0x10006782c015c04101880b8022005), (55,0x2fc10007f03681700ae037017808203e01d80dc05c005), (61,0x11703b817c0bb053023811602e), (72,0x11703c41ce0c706082f811c02e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3df003cc0f6400f303dd003cc122400f30491003cc123c00f3017b003cc064c00f3016b003cc06a400f300db03e14009600d60025824680096091600258311800960eae0025830f800960c2e0025832180096090e00258301800960c8200258241800960bae002583188009608ee002582c9800960b1600258319800960f22002582be800960c5e0025821e800960afe002582c0800960b06002582c3800960b22002582cc800960b3a002582d1800960b56002582d8800960b6a002582dc800960b7a002583a280096103e002582e7800960bba002582f2800960be2002582fe800960c12002583088009603620025802d800960f9e0025823d80096004a0079802b801e60846007981c2801e60692007981e3801e6073e007981cc801e6074200798305801e6091e0079823e801e6015207d2802bc104400af0487002bc1e1400af05ff002bc190400af0483002bc175c00af0631002bc11dc00af0593002bc162c00af0633002bc1e4400af057d002bc18bc00af043d002bc15fc00af0581002bc160c00af0587002bc164400af0599002bc167400af05a3002bc16ac00af05b1002bc16d400af05b9002bc16f400af0745002bc207c00af05cf002bc177400af05e5002bc17dc00af05ed002bc01ac00af048d002bc122c00af0623002bc1d5c00af061f002bc185c00af0643002bc180c00af05f1002bc17f400af0609002bc184400af07cf002bc11ec00af063b002bc18d400af0493002bc074400af07d9002bc199c00af01a9002bc06bc00af00e3002bc036c00af041d002bc1f4c00af047d002bc1f0c00af060b002bc094400af03f3002bc015400af02db002bc0e0c00af041301ad4009600d60025824680096091600258311800960eae0025830f800960c2e0025832180096090e00258301800960c8200258241800960bae002583188009608ee002582c9800960b1600258319800960f22002582be800960c5e0025821e800960afe002582c0800960b06002582c3800960b22002582cc800960b3a002582d1800960b56002582d8800960b6a002582dc800960b7a002583a280096103e002582e7800960bba002582f2800960be2002582fe800960c1200258308800960f0a002583008009600b60025823d800960bf20025819d80096006a002580128015e0846005781c28015e078e005781cf8015e0732005781d08015e0c16005782478015e08fa0057805481f4a004b04870012c1e14004b05ff0012c1904004b04830012c175c004b06310012c11dc004b05930012c162c004b06330012c1e44004b057d0012c18bc004b043d0012c15fc004b05810012c160c004b05870012c1644004b05990012c1674004b05a30012c16ac004b05b10012c16d4004b05b90012c16f4004b07450012c207c004b05cf0012c1774004b05e50012c17dc004b05ed0012c01ac004b048d0012c122c004b06230012c1d5c004b061f0012c185c004b06430012c180c004b05f10012c17f4004b06090012c1844004b01b10012c04ec004b005b0012c11ec004b063b0012c18d4004b04930012c009400af047f002bc015c00f300e3003cc036c00f307d3003cc11f400f307c3003cc182c00f30251003cc0e8c00f303f3003cc015400f302db003cc0e0c00f3041301ad4015e0926005782468015e0916005783118015e0eae0057830f8015e0c86005782438015e0c06005783208015e0906005782eb8015e0c620057823b8015e0b26005782c58015e0c66005783c88015e0afa005783178015e087a005782bf8015e0b02005782c18015e0b0e005782c88015e0b32005782ce8015e0b46005782d58015e0b62005782da8015e0b72005782de8015e0e8a0057840f8015e0b9e005782ee8015e0bca005782f88015e0bfa005783048015e0c1a0057830c8015e03620057802d8015e08f60057802b801e60e2a007981c1801e60faa00798309801e610de007980cb801e60ea2007980d4801e60fda007980e7801e605020488802bc124c00af048d002bc122c00af0623002bc1d5c00af061f002bc185c00af0643002bc121c00af0603002bc190400af0483002bc175c00af0631002bc11dc00af0593002bc162c00af0633002bc1e4400af057d002bc18bc00af043d002bc15fc00af0581002bc160c00af0587002bc164400af0599002bc167400af05a3002bc16ac00af05b1002bc16d400af05b9002bc16f400af0745002bc207c00af05cf002bc177400af05e5002bc17c400af05fd002bc182400af0611002bc11ec00af063b002bc18d400af0721002bc182c00af0381002bc098400af07d3002bc1f4400af026f002bc03dc00af0479002bc0fc400af01a7002bc19e400ad0025824980096081a00258243800960f0a002582ff800960c8200258241800960bae002583188009608ee002582c9800960b1600258319800960f22002582be800960c5e0025821e800960afe002582c0800960b06002582c3800960b22002582cc800960b3a002582d1800960b56002582d8800960b6a002582dc800960b7a002583a280096103e002582e7800960bba002582f2800960bee002582f68009601b2002580cd8009603520025809c80096039600258012801e60922007981998119a004303e30010c18cc004307910010c15f4004306410010c18dc004306350010c18c40043062f0010c101c004302b70010c0ae4004302bb0010c0af400430021003cc0abc00f302b3003cc0ab400f302a7003cc133c00f30441003cc169c00f30497003cc134c00f304dd003cc132400f304cb003cc175c00f3057f003cc164c00f30785003cc160400f30583003cc161c00f3058d003cc165c00f308a1003cc166c00f305a1003cc16b400f305b1003cc16d400f305b9003cc16f400f30745003cc207c00f305cf003cc177400f305e5003cc17c400f30601003cc013400f30783003cc04a400f301b1003cc01bc00f306dd003cc0d1400f305e1003cc063400f30127003cc069c00f3040b003cc073c00f301d1003cc135400f305f9003cc0c5400ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5782d18015e0b56005782d88015e0b6a005782dc8015e0b7a005783a28015e103e005782e78015e0bba005782f28015e0bee005782f68015e0f9e005782128015e00ae007981ea801e6079e00798242801e609220079809f81f6200af0425002bc121c00af0785002bc17fc00af0641002bc120c00af05d7002bc18c400af0477002bc164c00af058b002bc18cc00af0791002bc15f400af062f002bc10f400af057f002bc160400af0583002bc161c00af0591002bc166400af059d002bc168c00af05ab002bc16c400af05b5002bc16e400af05bd002bc1d1400af081f002bc173c00af05dd002bc179400af05f7002bc17b400af05f1002bc180400af07cf002bc124c00af0057003cc17e400f3) (ReplayFast.packedGroup 2 0xf30639003cc18d400f30453003cc1f340039005782438015e0f0a005782ff8015e0c82005782418015e0bae005783188015e08ee005782c98015e0b16005783198015e0f22005782be8015e0c5e0057821e8015e0afe005782c08015e0b06005782c38015e0b22005782cc8015e0b3a))))
def a13 : List (Nat × Nat) := [(16,0x33c1820bf04701b80bc04f023010405c02000f0058022005), (18,0x4442000da067830417c0a004f02380dc05e028012808202e0100078022005), (43,0x5f82e0128080836819e0c105f027811c06e02f014008202e0100078022005), (60,0x8c033c18209e04c023808202e010007802c005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc782948031e0a3e00c781258031e0ac600c782908031e0a6e00c782af8031e0a4a00c782ad8031e0a4e00c782ac8031e0a5600c782aa8031e0a5a00c782978031e0a6a00c7829d8031e0a7e00c782a18031e0a8e00c782a58031e0a9e00c782a88031e0aae00c782a68031e01d605528054c18e4015306350054c026c015301f90054c07cc015308530054c21fc015300a7000e4026e007208128047c145c011f04ff03744016e07f6005b80438016e0106005b80448016e01f6005b80768016e0fce005b804d8016e059e005b81618016e047e005b811d8016e047a005b80268016e00ae005b802d8023e011e00a983f1802a6044a00a98113802a6104200a983db802a60f6200a98206802a6028600a98403802a60f7608808047c1f9c011f00570047c016c011f02730047c09c4011f06330047c023c015306df0054c1b84015300a90063c08bc018f01fb0063c1d44018f025b0063c1304018f08450063c12ac018f07d50390402a60c6600a981f4802a60d3600a983a8802a6043600a98127802a604b204aa8047c1f9c011f008f0054c20840153022f0054c1ec4015306a30054c1a44015302010054c1034015301430054c0944015308070054c1eec1101009b81fd8026e0fce009b80448026e0106009b80438026e0c66009b804d802a6009a00a9842a802a609aa00a983f1802a607be00a981ed802a6046600a98118802a609a200a9826d802a607d200a980fb802a603f600a9822d802a6106a00a98097802a60fde046c804dc1f9c01370633004dc015c01370271004dc09cc01370055004dc1f8c0137008f004dc08dc013706a3004dc1a4401370751004dc096c013704c5004dc12f40dd1008f83198023e0d4a008f834d8023e0ea2008f81278023e096e008f825981ba200ab0233002ac01540461005b83198016e096a005b82858016e088a005b82838016e0fa2005b83ea81c8200af037b002bc0e0400af0383002bc145c00af050d0390401560d46005581388015604e600558348801560d3607508012c0084004b03e30012c18cc004b07910012c15f4004b06430012c1904004b06370012c18d4004b06310012c18bc004b048d0012c10f4004b04870012c11dc004b058b0012c120c004b047b0012c1f3c004b057f0012c1e14004b06030012c164c004b05d70012c1e0c004b05810012c17fc004b001f0012c00bc004b005b0012c04a4004b01570012c05fc004b01b10012c160c004b05f50012c161c004b05910012c1664004b059d0012c168c004b05ab0012c16c4004b05b50012c16e4004b05bd0012c1d14004b081f0012c173c004b05dd0012c1794004b05eb0012c17c4004b05fd0012c1824004b00790012c009400ab06dd002ac178400ab008f002ac015c00ab02cb002ac091400ab0485002ac015401370423004dc0e1401370343004dc0f1c013703c9004dc09c4013703b1004dc1cac0edd008f82128023e00fe008f82428023e0fb2008f83d08023e0cb2008f80958023e091e008f81ed8023e07a2008f81eb8023e0912008f80be8023e0926008f82488023e033e01ae803fc109400ff048d003fc122c00ff0623003fc1d5c00ff061f003fc190c00ff0487003fc180c00ff0641003fc120c00ff05d7003fc18c400ff0477003fc164c00ff058b003fc18cc00ff0791003fc15f400ff062f003fc10f400ff057f003fc160400ff0583003fc161c00ff0591003fc166400ff059d003fc168c00ff05ab003fc16c400ff05b5003fc16e400ff05bd003fc1d1400ff081f003fc173c00ff05dd003fc179400ff05f1003fc17f400ff0609003fc183400ff0619003fc185c00ff0611003fc0f7c00ff03d9003fc0f7400ff0489003fc05f400ff0491003fc123c00ff017b003fc05b400ff0169003fc184c00ff071503054015e090e005783c28015e0bfe005782fa8015e0c82005782418015e0bae005783188015e08ee005782c98015e0b16005783198015e0f22005782be8015e0c5e0057821e8015e0afe005782c08015e0b06005782c38015e0b22005782cc8015e0b3a005782d18015e0b56005782d88015e0b6a005782dc8015e0b7a005783a28015e103e005782e78015e0bba005782f58015e0dba005782f08015e0c86005783018015e0bca005782f88015e0bfa005783048015e08f6005782468015e00ae007f8242801fe00aa007f8211801fe070a007f81a1801fe078e007f81e4801fe083a007f81d8801fe024e007f83b7801fe0256007f81cb8123a00ab048d002ac122c00ab0623002ac1d5c00ab061f002ac185c00ab0643002ac121c00ab0603002ac190400ab0483002ac175c00ab0631002ac11dc00ab0593002ac162c00ab0633002ac1e4400ab057d002ac18bc00ab043d002ac15fc00ab0581002ac160c00ab0587002ac164400ab0599002ac167400ab05a3002ac16ac00ab05b1002ac16d400ab05b9002ac16f400ab0745002ac207c00ab05cf002ac177400ab05e5002ac17c400ab05fd002ac182400ab0611002ac18ec00ab0635002ac124c00ab01d1002ac1e8400ab040b002ac196400ab012b002ac069c00ab048f002ac038c00ab00db002ac0a3c00ab07d3002ac11f400ab07c3002ac182c00ab039d002ac0fcc00ab0055003fc104c0749005782418015e090e0057831c8015e0c6e005783198015e08220057819b8015e006a005782068015e0652005781958015e0922005782338015e01a600288012c121c004b07850012c17fc004b06410012c120c004b05d70012c18c4004b04770012c164c004b058b0012c18cc004b07910012c15f4004b062f0012c10f4004b057f0012c1604004b05830012c161c004b05910012c1664004b059d0012c168c004b05ab0012c16c4004b05b50012c16e4004b05bd0012c1d14004b081f0012c173c004b05dd0012c1794004b05f70012c06c4004b017f0012c016c004b002f0012c1f3c004b06390012c18dc004b05ed0012c015c004b0025003fc091400ff0241003fc121400ff0467003fc050400ff07d9003fc03c40051) (ReplayFast.packedGroup 3 0xa90063c1b54018f06df0063c07dc018f06f90063c07ec018f01fd0063c1574018f00cb0063c0334018f00c7006bc116c01af04c9006bc029c003900c780638035e070200d781c181c82019b06390066c18d4019b04550066c1264019b00a7000e4032e0c7200cb831a8032e09ca00cb82308032e014e001c8063c15dc018f07530063c15d4018f05730063c15c4018f056f0063c15ac018f05690063c159c018f05650063c031c019706a90065c1aac04dd00c781198031e0d4a00c7831d8031e0c7200c7831b8031e0c6a00c783198031e00aa00c783a88031e106a00c781608031e058e00c7813d8031e04fa00c7834d8031e0d3a00c7834b8031e03e200c780eb8031e0eee00c782b08031e0a46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x583006bc161c01af058d006bc165c01af059b006bc168401af05a9006bc16bc01af05b3006bc16dc01af05bb006bc1d0c01af078d006bc173401af00c7006bc038401af00d9006bc205c01af020d006bc00b4104100c783fe8031e034e00c780d48031e0cb200c7833382242015305310054c18e4015306350054c15b4015302330054c08c40153) (ReplayFast.packedGroup 1 0x1af0631006bc20cc01af0593006bc1ff401af0633006bc1e4401af057d006bc18e401af0637006bc18bc01af06a5006bc0fa401af057f006bc160401af))))
def a14 : List (Nat × Nat) := [(18,0xcf060827811c06e02f014009e04a023010405c02000f0058022005), (42,0x77037817c0b0057828814009f047021005c01e), (43,0x1de0cf05782880e0005), (45,0xda067830417c09f04701780a004f02080c405c02000f0058022005), (63,0x2e0101070830413c06e02800c003c005), (71,0x1e00da06b02480e0005), (77,0x11c06d035813e09b0430104040005), (84,0x11c08c03781b40cf06082f814009f04802380dc05e025011808202e010007802c005), (99,0x35785f81fc0da06b02000dc05e02e816407c005), (101,0x8c039416c098020808002c005), (102,0x8c02d8146098020808002c005), (107,0xbf04701fc0da06b030413e09b04001b80bc05d02c8104040005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6030026c164c009b05d70026c1d5c009b05810026c17fc009b061f0026c160c009b05f50026c185c009b05870026c1644009b05990026c1674009b05a30026c16ac009b05b10026c16d4009b05b90026c16f4009b07450026c207c009b05cf0026c1774009b05e50026c17ac009b05f10026c1784009b05fd0026c20ec009b06110304400860016002183ca800860852002182138008600060021800280086001e0021800a8008607c2002183198008602320021808780086022a002180108013607de004d807e8013601ce004d807a8013601f2004d8025801360092004d802380136009a005b802d802be015e00d1837280346068a00d1811980346046200d1810780346042a00d182288034608d200d180f981d42015f06330057c02a4015f02330057c08c4015f00a70057c21fc015f04550057c1144015f01fb041a402a60fc600a9819f81f02014f06330053c08cc014f02310053c07dc014f01f30053c20cc014f083504104016e0c66005b815e8016e055e005b82678016e09a6005b822d8016e08da005b82688016e004a005b819f8016e10aa005b81958049a009b048b0026c1214009b04530026c119c009b004d002dc0af400b7007f002dc0f5400b703d9002dc0f7400b70183002dc072400b70493002dc124400b7048f002dc1f4c00b701a7002dc06a400b70191002dc061c00b7019303ef401360906004d8243801360c66004d80128013600d6004d819b80136065601268012c0cec004b03210012c049c004b00770012c1b24004b0313035d4008607c600218319800860f22002182be800860c720021831b800860c6a00218317800860042002580128013600b6004d836b801360dba004d837280136068a004d82bf801360ada004d82c0801360b06004d82c3801360b1a004d805480136059e004d8161801360592004d816580136047e004d811d80136047a004d80f8801360a52004d80268029e0f0600a782a28029e003e00a780178029e014e00af805780346114200d1822d8034609a200d182f080346025a001a8057c1b8c015f00af0068c07e401a306910068c032c01a500af83f3802be0dca00af8371802be0dba00af831a802be0c6600af83a8802be108a00af8057803460e1a00d18283803460f0200d1823080346109e00d1809681782015f08450057c1f9c015f00dd0057c1c84015f07b502ae4029e068a00a783718029e0c7200a7831b8029e0c6a00a784078029e045e00a781f48029e042e00a7805e8029e01a200a780948029e003a00a780758029e014e00af8057804ae005a012b8236804ae08d6012b8237804ae049a00d28026c1f9c009b06e50026c1b74009b06330026c021c009b00830026c0224009b004d0095c015c025702710095c09cc0257012b0097c1a44025f02010097c1d44025f024d0097c096c0955012b83f3804ae068a012b8372804ae0dc6012b8319804ae101e012b8117804ae042e012b810a804ae01a2012b83a8804ae0fda012b8127804ae0e42012b812e812aa015303450054c1b94015306e30054c0f8c015306390054c18dc015306350054c08cc015302310054c0fa40153020f0054c085c015302150054c02a4025707830095c007c0257002f0095c02f4025701f90095c1a44025701f30095c032c025700df0095c034c0257027d0095c04a40257001d0095c029c025700af0257404a608ba0129843281142024f0411001a4037e0c7200df831a8037e08b600df82648037e014e001c8069c1a3c01a707ed0069c1e740e4100bd805e80232015302330054c0fa4015302310054c18e4015306370054c18d4015306330054c0fec015300890054c03cc015300ed0054c1f9c015307510054c07cc015300a90069c116c01a7046d0069c007401a700310016402a60fce00a98319802a600ae0054802dc009400b70021002dc0f8c00b70637002dc18d400b7005b0054c1e0c0153001f0054c00bc015301570054c06c4015300a90069c0b3c01a702c30069c0b2401a702cb0069c08fc01a7023b0069c08f401a705450069c02ac01a707e30069c18e401a706e10069c18cc01a706d50069c07c401a705290069c1b7c01a707e70069c18d401a7056d0069c034c01bf06f9006fc07ec01bf01fd006fc157401bf0751006fc032c01bf00dd006fc116c01bf04c9006fc029c003900dd83f3803760c7600dd831b803760c6a00dd831980376108a00dd839080376070600dd83ea803760aee00dd81398037603ae00dd83a98037604b600dd834f803760d3200dd828f803760aea00dd8125803760ac200dd8291803760a4200dd82b9803760a6e00dd8292803760ae200dd8293803760ade00dd8295803760ad600dd8296803760ad200dd8297803760ace00dd8299803760aca00dd829c803760ac600dd829e803760abe00dd82a0803760ab600dd82a4803760ab200dd82a5803760aaa00dd82a7803760aa200dd82ab803760a9a00dd80758154a01a706e10069c1b7c01a707e70069c18e401a706370069c18d401a706330069c08bc01a703e90069c209401a7002b0069c00b401a708650069c103401a700eb0069c033c01a700d3006ec007401bb07b3006ec117401bb045b006ec116401bb0213006ec096401bb0751006ec09cc01bb07ed006ec0e040e4100ab831c802ae0c6a00ab83e0802ae104200ab843f802ae003a00ab800d802ae025e00ab8096802ae01ee00ab8075802ae0f5e00ab8055803760fe200dd820680376028600dd82f680376100e00dd840481f92015303e30054c02a401bb07e3006ec0d2c01bb033f006bc18c401af0833006bc164c01af07fd006bc18cc01af0791006bc15f401af0639006bc18d401af062f006bc1f0401af01d1006bc1f6401af07a1006bc035c01bb0237006ec1a8c01bb057f006ec160401bb0583006ec161c01bb058d006ec165c01bb059b006ec168401bb05a9006ec16bc01bb05b3006ec16dc01bb05bb006ec1d0c01bb078d006ec173401bb00c7006ec038c01bb00db006ec214c01bb01f5006ec007410fd) (ReplayFast.packedGroup 3 0x8f0037c0de400df06bd0037c1fe400df07fd0037c1acc00df07e10037c06a400df06550037c220c00df019903ef4016e0c66005b83c88016e0afa005b83178016e080e005b815b8016e0576005b815e8016e055e005b81598016e055a005b81538016e0882005b824b8016e0992005b82658016e0afe005b82c08016e0b06005b82c38016e0b1a005b84508016e0bc2005b836e8016e0fc6005b837c8016e05ca005b80378016e046a005b841a8016e036a005b81f48016e08da005b802382192009b076d0026c18cc009b07910026c15f4009b06430026c1904009b06310026c18bc009b048d0026c122c009b043d0026c121c009b04770026c162c009b04830026c188c009b057f0026c1e14009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4350037c1d1c00df042b0037c10b400df076d0037c013400df005b0037c1dc400df03e30037c18dc00df06350037c18cc00df02330037c08c400df06a50037c1be400df06930037c215400df08330037c026c00df08130037c1d4400df002f0037c06d400df07830037c0fec00df00830037c022400df00fb0037c039400df00550037c1ed400df) (ReplayFast.packedGroup 0 0xdf))))
def a15 : List (Nat × Nat) := [(16,0xcf02f004401e005), (18,0x10007203841ae0d40678280132084), (38,0x1c704f013c03c005), (45,0x18e0c105f827c11c06e02f015808e0410170078022005), (55,0x3781b40ce060828011c06e02f013c08202e0100078022005), (83,0x1bc0da05f028013e0990470078038005), (84,0x1be0da067827c0c0005), (85,0x23010007003681ac0c105e02e013809802f014009e0410100058022005), (94,0x8e036c13e09b0430104040005), (107,0x5f82c011c08c03f81c00da06b030417c0a004f82380dc05e028010406002000f0058022005), (111,0x11805b02b8130041017008002c005), (147,0x10007203841bc0dc06a033c140084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62f0037c1b9400df057f0037c160400df05830037c161c00df058d0037c228400df06530037c0fec00df00830037c022400df07e70037c1ed400df084f0037c19dc00df07f90037c14540fbd00298372800a607c60029831b800a60c6a00298319800a6046600298118800a6042a00298349800a60ea20029805e800a60fce00298017800a607f60782800ec0f84003b000b000ec0014003b0003000ec1e54003b0427000ec10a4003b0021000ec10d4003b0747000ec10ac003b042d000ec1db4003b0113000ec0134003b005b000ec003c003b0015000ec0f8c003b0633000ec1e44003b057d000ec18e4003b0637000ec18d4003b0631000ec18bc003b006f000ec1f8c003b0833000ec164c003b00af000ec1e0c003b001f000ec00bc003b0071000ec055c003b01b1000ec0344003b06a3000ec08ac003b0693000ec15fc003b0581000ec160c003b0587000ec1634003b0597000ec166c003b05a1000ec16a4003b05af000ec16cc003b05b7000ec16ec003b0743000ec1e34003b05cd000ec2244003b0029000ec21fc003b001d0058c006c016300f70058c038c016300eb0058c02c401a700d3006bc1f0401af00d7006dc1f6401b700db006ec1fc4104100db83e08036e07d600db80708036e105600db81608036e00b206e88069c102c01a707e30069c190401a7063d0069c104401a703410069c04cc01a707fd0069c04dc01a70167043e400a6086a002983a3800a6085a00298349800a6045600298351800a60fc60029831c800a60c6e002980fa800a601ba00298410800a601ca00298069800a60f82002980a0800a60fb200298078800a201a707e30069c214c01a708550069c0d0401a707fd0069c034c01b700db007ac06a401eb0281007ac073c011d00e5831c803960c6e00e58333803960cde002a806ec1f8c01bb0855006ec0fac01bb00dd0072c1f0401cb00d70072c038401cb02c10072c0a0401cb00590072c023c01cb06e90072c074c01cb082b03ec403860f8200e18419803860c6600e183a88038610aa00e1821a803860e8e00e18216803860f6a00e1835e803860d6200e1837480386112e00e184158038604e600e183ec8038606f200e180e98023a01bb07e3006ec214c01bb0833006ec18cc01bb0751006ec215401bb0341006ec1ff401bb00db006ec034c01bb02c1006ec0a0401bb0059006ec023c01bb06e9006ec073c01bb088300d44034e10a600d383fe8034e01b600d384198034e0c6600d383a88034e10aa00d3821a8034e0e8e00d382168034e0f6a00d3835e8034e0d6200d383748034e112e00d384418034e04ee00d380d48034e07e200d3812a8034e084a00d380e68034e051a00b28068c002c01a303e30068c18d401a306370068c02bc01a307830068c06c401a3002f0068c18c401a300030068c008401a304350068c1d1c01a3004d0068c0f8401a300050068c1e5401a304270068c10a401a3042b0068c044c01a3006f0068c1f8c01a308330068c164c01a3042d0068c1db401a3005b0068c18cc01a307910068c15f401a306390068c18bc01a302370068c1a9401a303e90068c15fc01a305810068c160c01a305870068c163401a305970068c166c01a305a10068c16a401a305af0068c16cc01a305b70068c16ec01a307430068c1e3401a305cd0068c224401a3082f0068c0fac01a300b50068c00ac01a3002d0068c1f0401a306670068c03c401a300e10068c0d0401a301a903fe402be001600af8001802be004200af821a802be0e8e00af8026802be07c200af8002802be0f2a00af8213802be085200af8215802be022600af8037802be0fc600af8419802be10aa00af8216802be0eda00af802d802be002a00af831c802be0c6a00af8319802be07f600af8043802be010600af8044802be01f600af8072802be01e600af83da802be015e00d1843f80346003a00d1801880346036600d180688034e046e00d383518034e0d2600d380478034e0ea200d381008034e0ff200d384238034e096e00d382628034e04b6083c8068c10d401a307470068c10b401a307e30068c215401a307b50068c20cc01a3042b0068c18cc01a306a50068c0fa401a3009b0068c023c01a3068d0068c1a5401a302d90068c1fe401a302770068c09c401a308470068c0de401a306d90068c1c4401a304c50068c1ff401a3034f0068c1aec01a302590068c06a401a303df0068c13ac01a3021b0068c065401a3029f0068c0cc4100d00af81f0802be001600af8002802be000600af83ca802be084e00af8214802be004200af821a802be0e8e00af8215802be085a00af83b6802be022600af8026802be00b600af8037802be0fc600af842a802be07f600af83da802be011200af8041802be010e00af8419802be021a00af831c802be0c6600af8316802be07ce00af8057803460d4600d18115803460d2600d18047803460ea200d1835e803460ff200d18357803460d6200d18360803460d8600d1835f80346108e00d1836380346096e00d1826280346051a00d1812d80346040e00d1812b8034603b200d181248034603c201ee8057c0f84015f000b0057c0014015f00030057c1e54015f04270057c10a4015f00210057c10d4015f07470057c10ac015f042d0057c1db4015f01130057c0134015f005b0057c01bc015f07e30057c2154015f03fb0057c1ed4015f00ed0057c0394015f00fb0057c0224015f00830057c021c015f06310057c20cc015f05930057c003c015f06330057c1e44015f057d0057c18e4015f06370057c18bc015f02370057c1a94015f03e90057c15fc015f008f0057c1604015f07f90057c160c015f08470057c161c015f04b70057c1314015f058d0057c0a34015f05970057c166c015f05a10057c16a4015f05af0057c16cc015f05b70057c16ec015f07430057c1e34015f05cd0057c2244015f082f0057c0fac015f002d0057c1fec015f01b50057c0f7c015f03410057c0b44015f07fd0057c0a5c015f02a10057c06a4015f04eb0057c06540a35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4170034c05f400d300690261402be0a1200af828e802be03a200ae8068c0fac01a306330068c1e4401a3057d0068c18bc01a306e50068c15fc01a305810068c160c01a305870068c163401a308a10068c10d401a307470068c10b401a300b10068c0b0401a302810068c087c01a300d10069c1aa401a706ab0069c1c6401a703890137403460dca00d1836b80346085a00d18215803460c6600d183a880346109e00d180f1803460e1a00d1816b81aea016306330058c1e440163057d0058c18bc016306e50058c15fc016305810058c160c016305870058c1634016308a10058c1f9c016307b50427402be0d1200af8345802be035e051c8037c1b7400df05e10037c18cc00df07910037c15f400df) (ReplayFast.packedGroup 2 0x34c18cc00d307910034c15f400d3062f0034c1b9400d3057f0034c160400d305830034c161c00d3058d0034c228400d306d70034c10d400d307470034c10b400d3042b0034c18fc00d3063b0034c18dc00d307510034c213c00d3070d0034c0b5c00d307290034c1cb400d3031d0034c1aec00d3026f0034c0fd400d306990034c0bfc00d3))))
def a16 : List (Nat × Nat) := [(14,0x36814005e010004401e005), (20,0x1bc0db06382f814009f047013c08202e0100078022005), (52,0x4ae17009603c01d40e006e036c19c0ca05f02b0144090047021810006e02800c005c005), (55,0x36c18e0be04701980ac04101880b8022005), (87,0xbf03f81c00730370178082005), (88,0x257075036c18e0be058023805c005), (104,0x25707f03a81b80db067030417c0a004e826811c086037010405c005), (114,0x47013807b02d808003a005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f01e34002e0866000b83a38002e0856000b832e8002e085a000b82078002e0c66000b83188002e0c56000b83d68002e10aa000b84198002e05c2000b81698002e05be000b82c98002e0af2000b82bd8002e101a000b82c18002e0b0e000b82c68002e0b2e000b82cd8002e0b42000b82d48002e0b5e000b82d98002e0b6e000b82dd8002e0e86000b83c68002e0b9a000b84488002e0296000b80a38002e0ffa000b84008002e070a000b81ea8002e0222000b81e48002e1102000b839b8002e0e1e000b81858002e0202000b818681aea000b04330002c1d1c000b042d0002c10ac000b040f0002c18cc000b02bd0002c0014001706d50005c1b84001702dd0005c0b54001706f30005c200c001704f30005c0ac4001706bb0005c13f4001701490005c13c4001703590005c1b2406a900058219800160e8e00058215800160cba00058216800160c6200058315800160f5a0005842a80016106600058170800160562000582c9800160af2000583fe800160af6000580a580016101a00058448800160b06000582e6800160b0e000583c6800160b1a000583a1800160b2e000582dd800160b36000582db800160b42000582d9800160b5e05a88001c0f840007000b0001c0014000700030007c1e54001f04270007c10a4001f00210007c10d4001f07470007c10ac001f042d0007c1db4001f07710007c044c001f010d0007c0134001f005b0007c003c003f03ef000fc03f4003f00e7000fc03bc003f00f9000fc012c003f0049000fc011c003f001f0030c194c00c306dd0030c178400c300290030c1c1c00c306fb0030c0ce400c303470030c08dc00c305090030c11cc00c306930030c1f7c00c304150068400a60dca00298319800a6046600298118800a6041e0029810a800a60d260029823481d42003f0435000fc1d1c003f042d000fc18cc003f0791000fc15f4003f0631000fc18bc003f001d000fc1f8c003f0855000fc20cc003f05e1000fc1f04003f0821000fc164c003f0341000fc007c005306a30014c08ac005306930014c15fc005305810014c160c005305870014c1634005305970014c166c005305a10014c16a4005305af0014c16cc005305b70014c16ec005307430014c1e34005305cd0014c2244005300290030c1c5c00c307b50030c1ba400c302c1002c400a60c6200298419800a60b2600298319800a60f22002982be800a60c5e002982bf800a60b02002982c1800a60b0e002982c6800a60b2e002982cd800a60b42002982d4800a60b5e002982d9800a60b6e002982dd800a60e86002983c6800a60b9a002983a8800a60ffa0029821a800a60e8e00298216800a60c8600298320800a60c760029831b800a60c5a00298305800a60d7a00298357800a60d6200298359800a60bae00298374800a60c06002982ed800a60e360029839f800a60e8200298441800a60bce00298363800a60246002980d4800a60be200298275800a60376002982fe800a6112e00298304800a603b200298308800a603c2002983aa800a6098a00298309800a600c2006c800fc1ff4003f0821000fc20cc003f0855000fc10d4003f0747000fc10b4003f042b000fc18cc003f0237000fc2064003f06a5000fc0fa4003f020b000fc0834003f0835000fc20a4003f04eb000fc1a54003f02e7000fc1c6c003f019b000fc06a4003f01c1000fc02e4003f03f5000fc09dc003f026f000fc0a040711001d811880076014e001d837c821fa001f03e10007c002c001f00050007c000c001f07950007c109c001f04290007c0084001f04350007c1d1c001f042b0007c10b4001f076d0007c044c001f004d0007c016c001f07710007c003c003b0015000ec0f8c003b0637000ec18d4003b001d000fc0b3c003f02c3000fc0b24003f02cb000fc08fc003f023b000fc08f4003f001f0014c194c005306dd0014c01bc005305e10014c1e0c005300b10014c06c4005306770014c1f7c005304d70014c02bc005304230014c0d1c005303b10014c0dfc0791001f821a8007e0e8e001f80268007e0ee2001f83b68007e07c6001f831b8007e0c6a001f80348007e0fc6001f80558007e0052001f800f81e0a00d304350034c1d1c00d3042b0034c10b400d3076d0034c013400d3005b0034c1f9c00d307710034c0f8c00d306370034c18d400d306330034c01a400e307830038c007c00e3002f0038c02ac00e306df0038c1b8400e306f90038c0b8c00e302e50038c08bc00e308270038c1d4400e303e90038c219400e3069b0038c084c00e307fb0038c1fa400e304e90390401a6086a006983a3801a6085600698216801a60eda00698026801a600b6006983f3801a60ee200698319801a6010600698014801a60dbe00698370801a60df200698171801a605ca00698117801a6104e006983a8801a607d20069834d801a60426006983fd801a60fd200698390801a60ed204c08014c03b4005300f30014c03ec005300890014c020c005300870014c18e4005306370014c02ac0053087f0014c1f04005308210014c00c4005301590014c054c0053002d0014c1fc40053040d0014c050c005303e90014c1ef4005308070014c1a8c1015001d81f0800760016001d8002800760006001d83ca80076084e001d8214800760042001d821a800760e8e001d821580076085a001d83b6800760226001d80268007600b6001d83b880076001e001d81f1800760c66001d83c8800760afa001d831d800760c6e001d831a800760c5e001d800e800a60ca60029836e800a60dca002982f0800a60afe002982c0800a60b06002982c3800a60b1a00298450800a6005200698381801a60e0e0069837d801a60672006981a3801a6046e00698349801a600de006983c1801a600e2006980bf801a6036200698057801a60fbe0069833b801a6016200698140801a604f600698069801a6109e006980348035e0e5200d783968035e01e200d781378035e07ea00d780368035e097e00d780e88131a01a706a90069c1aac01a707190069c0e2404dd) (ReplayFast.packedGroup 3 0x73904404003e0866000f83a38003e085a000f82158003e0862000f842d8003e0f5a000f81708003e05be00328005c10cc001707470005c10b40017042b0005c103c001706330005c1e440017057d0005c1904001706310005c18bc001700050005c002c001f06d50007c1b7c001f06e10007c0b74001f06f70007c0b8c001f05d70007c15fc001f08030007c172c001f04f30007c1274001f05810007c1e14001f07210007c164c001f05830007c17fc001f05870007c1634001f05970007c166c001f05a10007c16a4001f05af0007c16cc001f05b70007c16ec001f07430007c1e34001f05d10007c1774001f05e50007c17dc001f05ed0007c052c001f01470007c13f4001f04f10007c0f54001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65d000fc10b4003f040f000fc18ac003f07ad000fc2154003f02e1000fc0b7c003f0579000fc15ec003f080d000fc160c003f0587000fc1634003f0597000fc166c003f05a1000fc16a4003f05af000fc16cc003f05b7000fc16ec003f0743000fc1e34003f05cd000fc2244003f014b000fc1ff4003f0385000fc0444003f03c9000fc09cc003f) (ReplayFast.packedGroup 0 0x3f0631000fc1f9c003f0593000fc10cc003f0747000fc10ac003f))))
def a17 : List (Nat × Nat) := [(1,0x2f004401e005), (2,0x1b40c105f82800be04e02080b803e005), (5,0x3681820a004802380be04e02080b803e005), (7,0xe5836809c005), (14,0x3781b40c705f028013e08e00f0070030005), (15,0x4001b40d605f02c011c05f02700b803e005), (20,0x1bc0db06382f814009f0470078038005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x579000dc20cc0037057b000dc164c0037080d000dc160c00370587000dc163400370597000dc166c003705a1000dc16a4003705af000dc16cc003705b7000dc16ec00370743000dc1e34003705cd000dc22440037066d000dc00cc0037023f000dc08ec0037023d000dc200400370821000dc21fc003700b5000dc00bc00370031000dc004c0037014d000d400ce0866003383a3800ce085600338216800ce05ba00338207800ce0cba00338419800ce00760033801980126112a00498318801260b26004983158012605c2004982bc801260af600498406801260b06004982c3801260b1a004982cb801260b36004982d0801260b52004982d7801260b66004982db801260b76004983a1801260f1a004982e680126112200498336801260cd6004983268012605be0049816980126102a00498010801260ece0049821480126084e004981f1801260c6e0049831a801260c6600498119801260d4a0049841a8012610260049804d801260ea2004984108012608060049806a80126005e0049805f80126036a0049834e80126019200498009801260172004982048012600c600498185801260fba0049833f80126007e004982118012606ee004981be80126011e004984238012602360049839e801260e7e004982858012607aa03ca801fc19ac007f0433001fc1d1c007f042b001fc1974007f0021001fc1d9c007f0427001fc103c007f0633001fc1ff4007f01ad001fc0514007f0425001fc072c007f0801001fc0d5c007f000b001fc1ba4007f0711001fc146c007f032f035d400ce0866003383a3800ce085600338216800ce05ba0033832e800ce0c6200338419800ce0b2600338315800ce05c2003382bc800ce0af600338406800ce0b06003382c3800ce0b1a003382cb800ce0b36003382d0800ce0b52003382d7800ce0b66003382db800ce0b76003383a1800ce0f1a003382e6800ce112200338336800ce0cd60033840a800ce0042003383b3800ce085200338213800ce081e00338203800ce05760033815e800ce056600338156800ce054e003383fe800ce10a6003380a2800ce100200338005800ce0066003f8351800fe0d4a02348019c10cc006707470019c10ac0067042d0019c0b74006708170019c1ff4006708330019c0b4c006702e10019c18cc006707510019c1ba4006707110019c1aec006701270019c0bac0067030d0019c0cc40067032f0019c0c2c006708210019c146c006704190019c2194006700c90019c072c006700bf0019c040c006701b50019c02ec006700ff0019c024c0359000b83758002e0dda03588003c000c000f00170003c10cc000f07470003c10ac000f065d0003c0004000f08150003c0084000f07670003c10a4000f04270003c10b4000f040f0003c0f84000f06330003c18b4000f062b0003c001c0017003f0005c2074001707930005c047c001706750005c002c006704f30019c1274006704430019c13e4006704cd0019c1eb4006707210019c0abc006706f90019c0b940067022f0019c08c4006708110019c1d44006702cb0019c20040067069b0019c0514006702730019c0dfc09f9000b82198002e0e8e000b82158002e0cfa000b833a8002e0cd6000b832e8002e102a000b80108002e0ece000b82148002e084e000b82168002e081e000b81708002e05ba000b801d8002e0eca000b842a8002e1066000b81578002e1126000b8005800ce046600338117800ce059e00338165800ce047e00338351800ce016e00338400800ce0dd2003380a2800ce0e7a0033839f800ce079607fc8005c10cc001707470005c10ac0017042d0005c0b74001708330005c0b84001703e30005c18dc001706350005c18cc001706a50005c204c0017009b0005c1d440017002f0005c06d40017069d0005c004c001704090005c0c2c001708050005c0e14001700d90005c1ea403590001800180006002e00018219800060e8e00018215800060cba00018010800060ece000182138000607c6000181f0800060002000a8010c10cc004307470010c10b40043042b0010c10bc004304310010c003c0043085b0010c0bd40043084302f04002e0866000b83a38002e0856000b832e8002e085a000b82078002e0c66000b83c88002e0afa000b83208002e0c5e000b8005800860dae0021836e800860dc600218372800860bae002182f0800860afe00218421800860b0200218169800860182002182c1800860ece002182c3800860852002182c680086009e0021800f800860d5200218355800860e260021838e800860d7600218010800ce0fce00338137800ce059600338166800ce070a00338181800ce0952003380a4800ce015a079a8010c18cc004306d70010c10cc004307470010c10ac0043042d0010c1974004306dd0010c1784004308430010c0b4c004306e30010c1904004305d70010c1e440043057d0010c18bc004306e50010c15fc004305810010c160c004305870010c16340043004f0010c007c004307130010c1aec0043071d0010c1aac004306a90010c0304004307670010c10a40043040f0010c0ae4004302bb0010c0af4004302b10010c12a4004302750010c0524004303030010c02b40f35001f82198007e0e8e001f82158007e085a001f84218007e05be001f81708007e0dca001f83198007e0ea2001f801e8213a001704330005c1d1c0017042d0005c10ac001706330005c1e440017057d0005c1904001706310005c18bc0017000f0005c1d9c001704290005c002c003f02cf000fc0aec003f02cb000fc1f9c003f0593000fc007c004306d50010c1b7c004306e10010c0b74004302e30010c0b94004305d70010c15fc004308030010c1d44004305cb0010c13cc004305810010c1e14004307210010c160c004305ff0010c098c004305870010c09cc0043058d0010c0dfc004305970010c13f40043059b0010c052c004305a10010c17b4004305a90010c17dc004305af0010c1794004305b30010c1774004305b70010c1744004305bb0010c1e340e85) (ReplayFast.packedGroup 4 0x3e10003c18cc000f07910003c15f4000f06430003c1904000f06390003c18dc000f06350003c18c4000f062f0003c001c001b000d0009c006c002705cb0009c13cc0027049d0009c110c002704f90009c13bc002704f70009c1e2c002707ad0009c1e14002706030009c1c84002705930009c15fc002706230009c175c002706f90009c0b54002705ff0009c19dc002705810009c1aec002707dd0009c160c0027067f0009c1a040027067d0009c161c0027058d0009c165c0027059b0009c1684002705a90009c16bc002705b30009c16dc002705bb0009c1d0c0027078d0009c1744002705dd0009c1794002705f10009c17dc002705fd0009c17b4002706090009c19940027066b0009c19b40027060d0009c18540027061d0009c1894002706270009c18a4002707590009c00c4002703ef0009c0b3c002702bb0009c0b2c0027023f0009c08ec0027082d0009c20040027002b0009c00bc002701b50009c1e3c002500318219800c60e8e00318216800c6085600318172800c60df20031824e800c60c720031831b800c60c6600318118800c6046a00318418800c6080e00318159800c6055a0031841a800c6008e00318015800c609fa00318271800c60142003180da800c601320031807b806b200370433000dc1d1c0037042b000dc197400370815000dc008400370767000dc10a40037042d000dc0f8c00370639000dc18dc00370635000dc18c40037062b000dc0b84003702dd000dc00ec0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30003c005c000f04330003c1d1c000f042b0003c1974000f00010003c2054000f00210003c1d9c000f04290003c109c000f042d0003c103c000f00150003c0f8c000f) (ReplayFast.packedGroup 0 0xf))))
def a18 : List (Nat × Nat) := [(0,0xf804401e005), (3,0x6d004401e005), (5,0x2000e106f0354140060), (15,0x95c1b60af051023809c005), (16,0xe5815809c005), (31,0x5f81fc0da06b03401900a004901d80dc05f02d813807c005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4330013c1d1c004f042b0013c10b4004f02dd0013c18c4004f08330013c164c004f062b0013c0b84004f05790013c15ec004f080d0013c160c004f05870013c1634004f05970013c166c004f05a10013c16a4004f05af0013c16cc004f05b70013c16ec004f07430013c1e34004f05cd0013c2244004f064d0013c0b7c004f02d30013c0004004f03e10013c18cc004f07510013c0054004f06b90013c1b64004f06ed0013c1bc4004f04390013c1c84004f06770013c0bdc004f07dd0013c19fc004f067b0013c19f4004f00090013c2004004f00450013c00cc004f02a90013c0df4004f08170013c0c2c004f0027001dc102400770319001dc023c00770081001dc074c0077017b001dc0604007700b5001dc016400770821001dc1a5c043900338022800ce002200338000800ce07c2003383fe800ce03a2003380d3800ce036a003380e4800ce005e003380f5800ce03b600338410800ce004600b48017c1024005f03190017c023c005f008100bd400260822000a8003c10cc000f07470003c10ac000f042d0003c0b74000f06310003c20cc000f05930003c18ac000f02e10003c15e4000f057b0003c2034000f05830003c161c000f058d0003c165c000f059b0003c1684000f05a90003c16bc000f05b30003c16dc000f05bb0003c1d0c000f078d0003c1734000f08910003c0b7c000f02d30003c0fb4000f000f0003c1d9c000f04290003c109c000f00010003c0f84000f063f0003c18f4000f062d0003c0024000f08550003c0414000f01090003c1914000f06710003c19fc000f067d0003c001c005f03010017c0c14005f03090017c191c005f002f0019c0fbc006702cf0019c0aec006702cb0019c004c006702730019c00c4006706e90019c2204006706a70019c10dc006707b90019c1ce4006707310019c090c0067011d0019c20840067084b0019c02140067038f0224400c60e7a0031839f800c6087600318123800c6069a0031821180f32005f03090017c0c04005f08550017c18c4005f08330017c164c005f062b0017c15e4005f057b0017c2034005f05830017c161c005f058d0017c165c005f059b0017c1684005f05a90017c16bc005f05b30017c16dc005f05bb0017c1d0c005f078d0017c1734005f08910017c1934005f05e10017c0fb4005f00010017c0f84005f06430017c1904005f06330017c006c005f00130017c175c005f05db0017c179c005f05f10017c17f4005f002b0017c1a9c005f06e70017c111c005f04370017c2204005f06230017c180c005f06bb0017c09fc005f01eb0017c1d5c005f06090017c09cc005f07b90017c0794005f060d0017c1ce4005f08210017c1854005f011d0017c0104005f06210017c212c005f0085044d400ae0002002b8374800ae002a002b813f810ea003703ed000dc0004003703e1000dc18cc00370407000dc0ae4003702bd000dc0ac4003702a5000dc1ff40037034d000dc205c00370411000dc066c00370027000dc0694003701b5000dc071400370139000dc103400370353000dc1bac00370015000dc111c00370437000dc1aec003701eb000dc079400370821000dc010410c900158419800560c660015800181d42000f03e10003c0004000f062b0003c18b4000f00090003c0424000f04330003c1d1c000f042b0003c10b4000f02dd0003c2154000f08330003c0b7c000f02d30003c0b84000f000f0003c1d9c000f04290003c109c000f063f0003c18cc000f000d0003c1d44000f0007000ac0fbc002b02bb000ac004c002b06e9000ac1c44002b073f000ac1d04002b043b000ac1aec002b011d000ac0c44002b0243000ac091c002b02eb000ac0c2c002b0821000ac221c002b0801000ac191c002b0385000ac0504002b013d000ac1ff4002b0883009c4001e0866000783a38001e0856000782168001e05ba000784198001e05c2000783198001e10aa000780068001e0ea2000781f08001e0002000783158001e0c5a000780048001e02120007816f8001e05a6000780078001e0ece000782148001e000e00158009800560dd2001580018005604fe043a8009c2154002700010009c0f84002704390009c09fc016d000780068001e0866000783a38001e0856000782168001e05ba000780078001e0ece000782148001e084e000782038001e056a0007815c8001e0562000781528001e0ffa0007840b8001e0336000780138001e034a000780e28001a001b04330006c1d1c001b042b0006c10b4001b02dd0006c20cc001b02df0006c0b4c001b02e10006c0004001b03e10006c18cc001b06db0006c1b9c001b04470006c10dc001b08810006c1aec001b03110006c0e04001b088901854001e0866000783a38001e0856000782168001e05ba000784198001e05be000781698001e05c2000780008001e07c20007831f8001e0c66000783168001e0ea2000780018001e0d720007836c8001e0dda000783788001e0872000783908001e07020007817b8001e0616000783238001e062e0007809c8001e1002000780a08001e00b2000784108001e0d2e021c8001c0004000703e10001c18cc000706e90001c1c440007043b0001c1aec000703110001c077c03d5000181f0800060c86000183208000600060001820780006002e00018219800060e8e0001821580006085a0001832e8000600020007840a8001e000e000d836b800360dba000d8371800360bae000d82f0800361086000d816f80036001a001383898004e0e3a001383a68004e0c06001383b78004e0b0a001383048004e0b12001382fe8004e0b1e001382f88004e0b2a001382f38004e0b36001382ed8004e0b42001382e68004e0b52001383c68004e0b5e001383a18004e0b66001382dd816da001b06330006c210c001b04330006c1d1c001b042d0006c10ac001b02e10006c0b4c001b00970006c0b7c001b06e50006c1b5c001b06530006c18b4001b084f0006c1d44001b070f0006c0854001b06bb0006c0314001b030b0006c1b24001b00c30006c1ce40649) (ReplayFast.packedGroup 4 0x5b3001dc16dc007705bb001dc1d0c0077078d001dc173400770891001dc1934007702df001dc0b4c00770001001dc0f840077063b001dc18e400770637001dc18cc00770751001dc0054007706b9001dc1b6400770439001dc1c84007701eb001dc19dc007701db001dc077400770699001dc1f7400770821001dc12f40077067f001dc19f400770041001dc008c007700cf001dc01f40077002d001dc01d4007701b5001dc01b400770065001dc017c00770417001dc205c00770367001dc0aa40077041f001dc06940ff9002780078009e0ece002782138009e08520027815e8009e0572002780038009e0022002782198009e0e8e002782158009e085a0027816e8009e0c62002784198009e0b26002783158009e05c2002782bc8009e0af6002784068009e0b06002782c38009e0b1a002782cb8009e0b36002782d08009e0b52002782d78009e0b66002782db8009e0b76002783a18009e0f1a002782e68009e1122002783268009e05be002781698009e0002002781f08009e0c6600278013800ee0db6003b8373800ee088e003b821b800ee1102003b835d800ee0622003b833b800ee1112003b8185800ee03d6003b83ee800ee0832003b81be800ee06ea003b8368800ee03ca003b833f800ee0ffa003b8224800ee024e003b8410800ee039e003b8400800ee0082003b8011800ee016a003b80da8069a004f000f0013c1d9c004f04270013c10a4004f02bd0013c0ae4004f02b50013c001c004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4330008c1d1c0023042d0008c009c002303090008c0c14002303010008c003c002307670008c109c002304290008c0ae4002300070008c00440077042b001dc0b7400770631001dc20cc00770593001dc18ac007702e1001dc15e40077057b001dc203400770583001dc161c0077058d001dc165c0077059b001dc1684007705a9001dc16bc0077) (ReplayFast.packedGroup 0 0x23))))
def a19 : List (Nat × Nat) := [(0,0x4401e005), (1,0x3681ac0d406783201600a0049022c01e005), (3,0xda06781780ac04e017007c01e005), (4,0x10007083781aa0a0), (6,0x6f036819e0af049813801e005), (8,0x36819e0bf05002480bc056027007c01e005), (9,0x3981b40d606a833c1820be04300b801e005), (10,0x3681ac0d406783201600a0049021801e005), (13,0x6f83681ac0d006783201820bf057828010c07603701780b604a020807c01e005), (19,0x3781b40cf05f82800bc056027007c01e005), (21,0x6d03581a80cf064030415e0a0049021801e005), (23,0x17006d03581a20cf049024410006e034010405e005), (24,0x10007983b81be0da06b030417c0a104f0178020005), (25,0x7f03681ac0cf058028012409104581d80dc06803081780b6041017807c01e005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := ReplayFast.packedGroup 2 0x4706bb0011c07ac004706770011c079c004701e50011c1b4c004707dd0011c10fc004708210011c19fc0047067d0011c01f4004700410011c008c005b00cf0016c00b400770075001dc06d40077006d001dc0fd400770367001dc107c007703c3001dc06940ff9
def a20 : List (Nat × Nat) := [(17,0x7703ac1c80df06d03581a80d0065032017e0b0050024c12208e04201c80bc05b02b013808e04101f00bc04801f00a0040018005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1111 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1111 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1111 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1111 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1111 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1111 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1111 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1111 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1111 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1111 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1111 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1111 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1111 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1111 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1111 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1111 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1111 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1111 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1111 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1111 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1111 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1111 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1111 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1111 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1111 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1111 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1111 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1111 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1111 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1111 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1111 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1111 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1111 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1111 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1111 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1111 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1111 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1111 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1111 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1111 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1111 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1111 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1111 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1111 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1111 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1111 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1111 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1111 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1111 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1111 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1111 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1111 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1111 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1111 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1111 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1111 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1111 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1111 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1111 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1111 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1111 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1111 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1111 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1111 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1111 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1111 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1111 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1111 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1111 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1111 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1111 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1111 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1111 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1111 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1111 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1111 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1111 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1111 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 43, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1111 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5035) : outRef i%2≠0 → outRef i/2<1111 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5035 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5035 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5035 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5035 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5035 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5035 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5035 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5035 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5035 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5035 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5035 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5035 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5035 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5035 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5035 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5035 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5035 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 23, newAt (1088+i.val)<5035 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1111) : newAt i<5035 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
