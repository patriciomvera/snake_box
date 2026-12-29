import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa00270548154054c1d0083c1a3066c19900940230088020007c01e007401c006c01a05f017205bc13404cc131006001600540130048011003c00e003400c0028008001800400c402c0098019002c00200a802400840170050010002400700140033c80a7c3e7cc443de0b880004000 else 0x25889bb258441210443f8245490b0ccc7cf21b033023b41f521b41c707881af06b87e806b41ac1f987e506a87e41f4015f0578182049c14605141431d107421cc003000bc02e00b46a813ac32916f832b13a468713a85bc06f01da143450a06983f1056014004fc41e04f43ff00ac029) else (if page < 3 then 0x41fcfc52ae812a04ac14d0530abe052cab82ad4ab40520aac2aacaaa3f10a982a50a8f2a1804903900e32a4c0e22a38a8c0384a852a0ca8029ed0ce431c6961a8c6a424206a524249cc1a9890a2734a41294868b23cc9bd1a24a3026f0a42170c87025905c121b8a2f258c4fd27387d3 else 0x2e40b8e0f04b8b2e28b892d6433a2d5cad22c1021d2bb8aec2ac0b562ac4ae907201e907a0a8d079ca8b2a281e62a24a882a1c19029e4191064819306501b82bcc1b62bb41b52bac1b42ba81b32ba01b22b9cae62b941b02b90ae305801870618a840614a822a0418429fca7e29f50ea)) else (if page < 6 then (if page < 5 then 0x1c20c4c3128707311cc4631146a91aa86ac1ab468f2d6cb5d1a50b5e2c245c61724b081720b072f944ff14605152bc85172e50af11458b932bc0b9213cc4f713d4ad52f3841310bc42c2af442e2e3cabc10b4b8d2aecb8c102ca922a44a9043e50ed2e68b962e443400f103c32e543c2 else 0x32a08fd2d94b612d8cc95451c815327c8762c3087521d0c9443947dc1fb07ef2bd87ee2bd4c501fb4af4313cc4e45187802b687d532387d92b647d82b60c7f1f5cad731f873b1d347502b0474f2b00c4b1d38abf3124c481cdca972a58a9544950fd43c4fcc3148c4d1abc70a1c24c51) else (if page < 7 then 0x291ca3428d8be828cca352f9cd1b28dcbe9325915845490e7434d0ca42450414074bd427249c8271c9c62f80c8f2704c82270cbd12708bd033e49c42f48c8143d092925949192e64b982e5d151453512c444910343990db43490ba42a90902dd89052410903240890d243cc8a2d88b64 else (if page < 8 then 0x3524d48351cd463514d44350cd423504d4034fcd3e34f4d3c00ec03a00e403800dc03600d403400cc0322990a65299ca6629a0cd3335115d457115a455115044dd12e43a50de43550bd4191043407cbfb2938a4d2930a4b295ca58456d15943a10d4432d0bc42b0beb28f8a3d28f0a3b else 0x21a0862218cd7a1f0c7ca1f107c53570d5b3568d5938cc68116e45b61404502392ce47390c4e113984e438b0e213868415105ce2238603f93560d573558d550c8c3223798dde3774dd437041ca0730dcb3708dbe3550d533548d513540d4f3538d4d3530d4b3654d8c36101633634d4a)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2a80a992a7ca9e2a74f1f39e8a7229a8a7529aca6f29dca6c29c0a7329e0a6d29c4a7429d8e6e3b50e6f3b54ef128fce5c3974ec73978ec83bb0a2728b4a2828a4e362758e373a9ce383aa0ee838589b326e49b426d4ee9257c95a256cee537ecdfc3a8cdfd3a90ec123908eb3b0c861 else 0x3cf4f793854f2f3cb8f2d3824b9e2e74ba42e70ba32e88b9b2e84ba02e7ce063800f433d60b6a3ce4dd8375cf2c3758f2b3ca8dd53ca4f283c9cd9b2b80adc2b74ade2b7cafc2be8acf3664d983c98d973c94f243658f233c88f213578aa42a94ac92b1cac63574a9c2a6caa22a68aa1) else (if page < 12 then 0x3d58fa53af8f553e90fa33220c873a78ea13d08ea03d04fa23a7cf403e84fa03a2cf323cc4f303a08c563154c5c3150c5b3168c533164c58315ce7b30e8c3e30f4c3c30ece7139ccf653d9cbf93d6ce583954f54395cf7e3d4ce563df4f523df0f4638c0e2d3cfce2f3decf3e38b8f7a else (if page < 13 then 0x41c0ff03d811d03b00dd03440c602b80a0017115f458115e3d84b553d30ae23cccaa73c50a5c3470cfb33c4ca13244c062fe8be12e1ca592920a38275c9c5259891023f88771f686ae172851913e0430103022107a81883460d1733d8cee3b9cf813e00f7f3298c9c3af4ec03d5cebf else 0x1eb07a31e747951f2478c1e1477b1db07651d6067819c866b196c68418a061017a45ae16a059b164c5ba15cc56a15884db13544bf139c49d11c0d0a0f843ea0f943df0f643f00ef43b20ea03a00df835e0c3c31a0c5030d0c182fe0c982e20b682cd0b0c2b80a6c28c0438117044810c))) else (if page < 16 then (if page < 15 then 0x2ca8b202c54a21286ca142834a0527ec9f228b09e527709ad269c9a0266c993262c9b825e097225b09532538947250c93d24e0932257892d249c92424748df23648d2232c8c222e48b023a88a5226c88f221087a2170856213c84a210883a20c0867209881e20408001fe87be1ee07b1 else 0x458d2b004b116101292af48b12ae48a12ad488d2ab4aa12164a912114a7d2994a4d1fd4a351f8341ccba2eec8d421447b3347cd0533fcce63384cdb3314cbf32e0cb131d4c7031a8717318cc3430b8c20305cd302f14d252f00d0b2ee8cea332cbb431e4c3f2eb0b4a2d10b3e2ce8b32) else (if page < 17 then 0x47311cb47291c94720a7a4bb12eb46e92e74b98a2e46c52e24b849ba46b92dd4b7096046852d84b5c8ec46792d34b48869465d2ce4b347cb46312ca462d2c91ac11834b1d2c64b1468546012c24b052c016ed2bd4af12bb45c51704ae116f0d052b54ad12b345991654ac92b10655162 else (if page < 18 then 0x4c5920c4c54c9348212074c492064c452054c40c7c4811203480930d480530c31752004c2d1ff4c293094c20c4147cd1f24c191f14c153042f911ec4c091eb4c051ea4c00bcd47a11e74bf91e64bf52fc2e991df4be91de4be52f82d511dc4bd91db4bd52f42c091d4474d2f14bc0ad0 else 0x4c9d22b4c98d3748a93254c90d2c48993234c88d124879320487531f335921a4c712194c6d31a334920e4c5d20d)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xcc032f2d093104c413103d68fa34c400010670194064818b0624186060818005f4179340ca532900a54297cb5a049411d046c114044810f04281080414101019402e005c0153e383e3069c12e03b40050d90195063011e045410b019002d005801439c0d174878e663b30de43988ddf else 0x4c413104c4012f1f04e674c413104c413104c413104c413102d20f5b4c40b994c4086129f53104c40ce63d98c1a4c413104c40ae126fd310201d31028989be4c406c71ab46a11a809ba4c40f650e78f634c409ac4c40b3a00393102994f6434113104c413103428f9525593100e38340) else (if page < 3 then 0x4c40ab14c400fc03f531017413104c412104c4131009f13104c4000d4810c4147f8aef2acc01203280bf2de80b32ba8ae502c8aad2aa0aa2488921933f131031093104c40ba94c413104c413104c4131048313104c413104c413102455207255d1f34c4094d47b93104c413104c41310 else 0x2e94ba00ed0b832dc0b6e4c413104c413104c413104c413104c413104c413104c401d4074cae90748ae42b881d12b10ac22afc1712aec17205cc17405d53104c413104c413104c413104c4131048852204c4121c4c413104c412144c40168059caac0598aa72a9416529f0a7a29e1310)) else (if page < 6 then (if page < 5 then 0x1becc4c31246fa30b0c2230813104c413104c413104c4131039853104c413104c413104c413104c4131014285072b3c5092efcacd1420bbd2b30bbb4c413104c413104c41310108841f2a3c4212e88a8d1080b9f2a30b9d0ff8b842dc4b6f4c4131032e8bc52ea032d0f3c3b62f083b5 else 0x4c413104c413104c413104c413104c413104c413104c413104c413101f7c7e22b487e12b44c621f80ad03180c5e4c413104c413104c413104c413104c413104c413104c413101d007432a487422a44c4b1d04a903120c451ca8c2d308cc214c40f594c413103198c4f1a787051bf0c63) else (if page < 7 then 0x4c413104c413104c413104c413104c413104c413104c413104c413103de032c4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c4090932b0ca4328d3104c413104c413104c413104c413104c413104c413104c413104c413104c413104c41310 else (if page < 8 then 0x34f0d3434c8d2b34a4d273488d203474d19344cd11343cd0d4c40d7e35d4d3534b0d233448d103438d0c4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c41310 else 0x4c40d8e4c413104c413104c413103c593103980e5f4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413103978de03778ddd4c413104c413104c413104c4131026953104c413103770d8535f4d7b35d0d7235bcd6b35a4d664c413104c413104c40d62)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x3454f3e3ce4d143c84f1c4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c4131038713104c413104c413104c413104c413104c413104c4094f4c413104c413104c413104c413104c413104c413104c41310 else 0x3dacf113820f693c40f6737c0f623d7cf5d376cde33e00de23db8f6a37853104c413104c413104c40f613d78f5c36a8da93cf4da83ce0f36369cf2b3ca8f283584ab92ad13104c413102ad4ab62adcd5f3578f203574f1b3c64d5c3c20f073c193104c413103460a7129c8d0b3458f60) else (if page < 12 then 0x3eccfb23a88ea53cccea44c413103cc8fa83a8cf313e98fa43a0ce863c54e853c50f9b3a10f133e60f963e50f923e40e5d3994fa93990f9c3e653104c413104c413104c413104c413104c413104c40e633e4cf913e3ce3338c0f3038c8f7d3cbd31038c4f7b3cb8f793828e073c48e09 else (if page < 13 then 0x4c413104c413104c413104c413104c413104c4131045753104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104b6d2e04c413104c413104c413104c40fb4 else 0x4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c41310))) else (if page < 16 then (if page < 15 then 0x4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c41310 else 0x4c413104c413104c413104c413104c413104c413104c413104c413104c412df4b753104b713104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c41310) else (if page < 17 then 0x4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c41310 else (if page < 18 then 0x4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c41310 else 0x4c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c413104c41310)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x5300b804c0074c02a013001c40120050018004401c00c004440120050018008002200e004440120050018008002200c00451008803c01b3c05e01f007cf017803c0176807401a00bb402200d005cb015802c0072c03600b001d601b005800e5803c016003ac01e00b001ec01e00b001cb006802c00758034016003d8034016003f006802c00724052019004c901480440134806402200992029004801e4806401200792011004801e3809c00e0038e017003800e700b801c0071c01e007001ce00f003800ee00f003800e3802400e0039c012007001dc012007001f802400e0038a025002800e2805400a0038a00d002800e2802400a003a3041808c00726083009800e2c10600b001c3820c00e00385041801400702021008802400a003001000706023009800e0c04600b001c1804c01600383011801c00706013003800e0c016007001c1808c00a0038300980140070600b002800e0c00e005001e244e2c5a54a0a,0xb170ae90abb0a5709f3098f09610933090508d808ab087d084f082207f407c7079b076d0740071406e906bb068d06600632060405d605a8057a054d051f04f204c60498046b043f041403e603b8038a035c032d02fe02cf02a00271020d01de01af01800151012200f300c4009500660037002f0028002000190011000a00020000) else (0x1e408203901af902080e406f0407203701acd816c07601f00e006e03200b4d816c07601f00e006e02600b4d016807401e00e006a03200a7603701a80cec40e2041018f102080c4023c4082031014f102080c405b0406202d008f102080c405f2e05701b807c03001780a801dc40da031016cb015806c01e00c005a02a0066d01680ac01bac07602b005eb01780ac017ac07602f015f602f015802f580b405600bd603b01680af580bc05a02bbc05a02b005f602f01680af881a40620299402a00d003801800a404c0089402a00d003801800a4048008d202901380264c0a603300b8050027011001b380dc04e007ce02f013801f380a404e007ce037014809f701780a404fa80b4052025c6033011800f180ac046003c6027011800f18094046003c105081040438408202100cc101080640238408202100ec101080740230404201d00ce1020808403f0404201f00cc1010807c03b1c02e00f004001d00d00500197403a01b006db01d807c0376c07601d00ddb00e806c0171804c016007002000c80580291804c016007001900b00500115c06e017003d700f805c00f5c06e01900bd700c805c00fa8074032015a6033009800e9806c026003,0xdcd0d9f0d710d430cdf0c7b0c170bea0bbb0b8d0b5f0b310b030ad50a710a4309df09b109830955092708fa08cc089e08700843081607e80784072006f2068e06600632060405d605a9057c054e052004f204c4049504670439040b03dd03af03810353032502c1029302650237020901a50141011300e500b70089005c002e0000)) else (if page < 3 then (0xa3849e8e103cf063813c08f46033015809c048023810800d4606301980ac048023810800d8e067023801f1c0ae047003e3819c0ae047c7027811c00f8e067027811f1c0ae04f023e702b813c08f8e049023801f1c0ce049023e3815c092047c7027812408f45081f283140ca045d5062815408b9a0c502681172418a049022d100c8054026012008a04200262819408a005c502a811400b8a06502a81171409a045002e2819409a045c502a813408b8a0490228017140ca049022e28154092045c5026812408b8c0a6045021d0426f4109ad0010004101f00f0070030010608104062021c102080e40438204101c80c70408203d010e0810407a031c102080f40738204101f80870408203f018e0810407e039c102080fc07b7e07f02080fff810407e01ffe04101f80bff810407e0378203f01b807ff810407e03b8203f01d80def40fa04101efd02080f403bf408203d016fd02080f406b0407a03500ec101e80d405bf408203d01dc101e80ec06b3a05d01e807c03c01d80a80357207902080e7c8104072029,0xc3c0c260c100be10b7d0b190aea0abb0a8c0a5d0a2e09ff09d109a209730944091508ff08d008a10872084307df07b007810752072306f406c5069606670638060905db05c505af054b051c04ed04be048f04600431040203d303a403750346031802ea02bc028e02600232020301d501a70179014b011d00ef00c1005d002e0000) else (0x34c0e6057029e9816c0ae053d302a814c027a607302a814f4c0b6055029e9815c0aa053d1038814409fc40a204f008f1030814409fc40a204f024f1028813c09b9e04f025803f3c0de04f025e7817c09e04bcf027812c08f9e05f028813ef814409e047cf028813c0974c06601b00b80500268128019b409a045006dd026811401bb40ba04d022d1026811401bb40a204d022dd028813408b34096045006ed026812c08b7409a04b022d1026812c08b4a035016809c04c02581080154a06501a80b404e026012c0854a065016809c04c02581080154a06501a809c04c02581080154a06501a80b404c02581080154a06501a80b404e02581080159605b025802f2c0d605b025e5813c09600bcb035813c097ac09e04b005e5816c09e04bb604f025802f5816c09e04bcb026812c0179606b026812f5813409600bcb02d8134097ac0b604d025e5813c09a04b9e04d025802f5813c09a04bb604f026812e900c803401600a004902300234812408a009b2049022802748164092045a2049022802748144092045b205102481164811c08a009d20490238116c812408e045a204902381168e145,0xd2e0cff0cd00ca10c720c430c140be50bb70b890b5b0b2d0afe0acf0aa00a710a420a1409e509810953092508f708c9089b086d083f081107e307b5075106ed0689062505c1055d052e04ff04d004a104730444041603e803b9038a035c032d02ff02d002a20274024601e201b401860158012a00fc00ce00a00072004400160000))) else (if page < 6 then (if page < 5 then (0x1c6067031808f8c0e6067031f181ac0ce063e3032818c047c6073032818f8c0d6065031f1819c0ca063c20590288087081740a2021c205d02c80870817c0ba021fe05f027807ff817c0ae04ffe05f02d813ff81840be01ffe06102f813f740fa05d026fd02e813403bf40c205d00efd030817409bf40ba05b00efd02e816c09bf40c205d02dd681b407a02f01700b604a00d7b02d814c0376c0a604b00dfb02d814c0977c0b605300dfb02f816c0a77c0b6053025dd02d814c037ec0ba05b029dd02d814c0977c0ba05b029f902c8124033e40c205900cf902c815c033e40b2057024f903081640af5606b01d80bc05802b811802ddc0ae05300bd7029811c02fdc0ae053023df02b814c02fdc0be057029df02b814c08f640ae05300bf702c815c0a7640ae053023df02c815c0a7540a604500af502a814c08b740aa053022d902a814c08b530a3d4c28be60d3039814f6c1a605b029eb834c0ae053a901c80b405602a014c084012d3039814c027a605b029804f4c0e605b029e9815c0a6013,0xc010bd20ba30b740b450b160ae70ab80a8a0a5c0a2e0a0009d209a409760948091a08eb08bd088f08610833080507d707730745071706e906bb068d065f0631060305d505a70579054b051d04ef04c1045d042f040103d303a503770349031b02ed02bf029102630235020701d901c301ad017e014f012000bc008d005e002f0000) else (0xef03f81c40dffc0e206f017ff03881bc09fc40de067027f103781ac09ffc0e206f035db42c76c07601f00da06a0320130059da07d03881b7e81c40da02dfa0710368137e81b40d602de206d03580b7e81c40da06bb58506d40ea03d01b80d806b02500ab5818c09602bf606b03180afd81ac0c604bde06b03180af781ac0c604bf606f035818f681ac0c602bda06b031812fd81b40d6063de06d035818ed2163b403a00f00690330190090028e903881a4093c40d2049014f481e40e2069f207103480a7c81c40d2049f206903380a7c81a40ce049e903881a40cfc40d2067014f1034819c093e40e2069033d981cc07603701a00ce04601367031811c04fdc0ce063013f7033818c08fbc0ce063013ef033818c08fdc0de067031e9033818c04fa40ce063023f7034819c0c7bc0d2067031e5031811404bd40ca063022ed032818c08ba40ca063022d8c2a7630a3d8c28b63081f5838c0d6063e7071819c0c76203901a80cc0640318108045c6073031808f8c0d6063011f181cc0d6063,0xbf00bc10b930b650b370b090adb0ac50a610a320a0409d609a8097a094c093608d208a408760848081a07ec07be079007620734070606f0068c065d062f060005d205a405760548051904eb04bd048f042b03fd03cf03a103730345031702e902bb028d025f0231020301d501a70191017b0165014f012000f1008d005e002f0000)) else (if page < 7 then (0x1f40f607501eff03d816c077fc0f606b01dff03d81ac0b7f40f605b01dfd03d81ac077f40f606b02dfd81fc0fa07bfe07d03d80eff81f40f605bfe07d03d81aef2171bc85aef2141bc84def2135bc84a6f2119bc8446f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81dc0ea059f207703a81a7f81dc0ae037f703f81dc0cffc0ee06701bff03b819c0afe40ee06701bf903b819c0afee07f03c81dff81e40ee037fe07903b815ff81e40ee067ba8516e80f403e01d40e406402a00d3e81e40ea035e606302980cfd81cc0c6053ee073031814fa81cc0c6053b885aee2167b8855ee214db88526e2141b884eee2137b884bee212db884a6e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881b40a2031e206d03480c7881bc0da069fe06f033813ff81bc0d604f,0xbf50bc70b990b6b0b3d0b0f0ae10ab30a840a560a2809fa09e409ce09b809a2098c09760960094a08e60882081e07ba0756072806fa06cc069d066f0641061305e505b60588055a052c051604b204840456042803fa03cc03b603a0038a0374035e03480332031c030602f002da0276021201ae014a00e600b8008a005c002e0000) else (if page < 8 then (0x31c12e087041d3825c10e083c7047821c1074e08f043820e5c11e087041e3822410e083a7044821c1072e089043820e3c112087041e2829410a083c504a82141078a08d042820f14112085041e1028812408a043021010746093041800e8c116083001c9822c106003a3043820c00726087041800e2c10e083001d1821410600393042820c00716085041800e1c10a083001c081e40e20418103e81c40830207d03c8106040fe071020c081fc0f20418103f81e40e30207f03e81c6fe17dbf85e6fe171bf85aefe167bf856efe157bf8506fe13bbf84defe12fbf8476fe119bf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0de03ffe07b03b80fefa179be85c6fa141be84defa135be84befa12dbe03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803c,0xbea0bbb0b8c0b5d0b2e0aff0ad00aa10a720a430a1409e509b609870931090208d308a408750846081707e807b9078a075b072c06fd06ce069f06700641061205fc05e605d005ba05a4058e05780562054c05360520050a04f404de047a041603b2034e02ea02bc028e02780262024c02360220020a01f40190012c00c800640000) else (0xec05e02c015a0aa05200b3b01600ad055029011802cec05e02b41540a404600b3a01700b00548298148088b805802a414c0a404400a3a01700b00548298148028e805802a414c0a404400a3a01700a90530290110028e3059828c107c60ab051820f8c14e0a3041f18294146083e10608284133bc0be050027c13408e00f6e02f014009d04d0250039b80bc050027412808c00e6d027813809b0490228035b40ba04e026c12408a00d6d82ec13e09bdb05d82741377609f04e826f6014009904b0250110018d805c028013209604a0063601700a004c8258110018f706b82dc12f7e0b704f825ee416e09904beb0278130097049021802dac0b604f025c12408600b6b82dc13e097b704f826412fa809c04c025412408400a6982cc126083d304d824c107a6097049820f4c12a093041e802c01400910470220021a00b005002441180880086782bc13e08fcf057824411f9e09f048823fb419a0ad046d882b412208dcc04e024011a08a04200333015809c046822810800ccd056827411b9a0ad0488236b413a091046e582ac116083cb04d822c1075609b045820f2c11e08b041d5823c1160839b047822c1079608d045820eac11a08b041cd82341160838f046822c107d20c90548226e4152099044d882a4122089c80540240112086042002324152099044e3829c10e083,0xf680f120ebc0e660e100dba0d640d0e0cb80c890c5a0c2b0bfc0bcd0b770b210acb0a750a1f09f009c10992093c08e6089008610832080307ad0757072806f906a306740645061605e70591053b050c04dd04ae047f045003fa03a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0xd5066831408b920c50428117941920c5022ea832418a045cd064831408bc60d3062830e000c105f02f01700b00504041820b1020e082c4142041808304172041c105c8284083820b90588106020c105e81070417a0a1020e082f4162041c105e82e40830106082fc083820bf05081070417e0b1020e082fc172041c105f82f4083820bf05b827f0417e0b7057e082fc17609fc105f82ec15f820bf05d82dff017a0ba05a02b013803cc105e82b413b820bd05a82770417a0b5056e082f417609dc105e82ec15b820bd05d82d6f81780bb05902a813403afa05f02f01760b205500ebe81780bb05902a813403afa05f02ec1640aa04d00eb041720a904ce082e416a039c105c82d4133820b905a82a7041720b704ce082e416e0a9c105c82dc16bec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc1640a601b7b02e016e0b2053025806dec0be05b82c814c09601b6082f41720b5f405e02e016a0b205200d3d01700b50590290128034f405e02d41640a404a00d2ec16e0b5059e082c4152091c105882b4123820b105682a7041620af048e082c415e0a9c105882bc15b7c0b005782a814c08e0177702f81600af055029805d820bd05882b6f01600ad055029011802c,0xe5c0e2d0dfe0dcf0da00d710d420ceb0cbb0c8c0c5c0c2d0bfe0bce0b9f0b700b410b110ae20ab30a840a550a2609f709c80999096a091408e508b608870858082907fa07a4074e06f806a206730644061505e605b705880559050304ad0457040103ab037c032602d0027a024b021c01ed01be018f0160013100db008500560000) else (0xd906b834c18fbe0d906b834f541a60c504afa83541a60c5dd06a834c18bb20d50698317c81b40d606a034c184092f3069824c0a7b60d3049814fcc1b60d3029eb834c126053f306b834c0a7b60d7069814f541a6093029f983541a6053db06a834c0a7ae0d5069814f841a20cf048e8833c192091e1068833c193c20d10678337bc19e08f027ef834419e0c7ed066831411bba0cd0628237b41ba0cd062e8833418a08ded068833418bba0d10668317341960c5046f683341960c5dd066832c18ba20cd0658317a81b40ce066032c18408aea06d03381980cb061012b6819c0cc065830811404aea06703301960c2045012ba81b40cc065830811404aea06d03381960c2045012b6c19e0cb025ed833419604be806c03401920c60440123a41920c5044ec832418a089e906c832418ba20c90628227a41a20c9062ec83441920c5c90638314113d20c90638317641920c7062e8832418e0c5e606b03381900c7061021b981ac0c8063830810c046e606b033818e0c2043011b5c19e0c7023eb832418e047cf064831c08fc80d4066032018a0c204272831410a045d5062821408bca0d506281173418a085022f2833418a045,0xd940d650d360d070cd80ca90c7a0c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e070806b2065c060605b0055a052b04fc04a604770448041903ea03bb038c035d032e02ff02d0027a022401ce019f0170014100eb00bc008d005e002f0000)) else (if page < 12 then (0xef075838c197f60ef075838fb41d60e3055f683ac1c60cbfb07683ac1c7de0ed075838fe01e00e90730390190068f807803a41cc0e405401a39c1c60c7053fb839c1c60a7f7073838c18fde0e7071829fbc1ce0e3063fb83bc1ce0e3e9073838c14fd20e7071831fdc1d20e7071f783a41ce0e3e5071831414bea0e50718317b41ca0e3062f483941c60c5f207503981c80e3061028bcc1c60a3031f5838c146063f3075838c0c7ce0e3051818fcc1ce0e3031f5839c1c6063e5071828c0c7e60e5071818fac1ca0e3031f383941c60638003841bc0dc06c0340141c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00306f835c19e09fe106f833c13fc20df06b833f841be0db067ee836c13a05de106e836c19bf60db069826f6c1a60cb04dfd836c1a60cbdf06d834c137f60df06d834f7c1b60d3065ee836c1a609bfb06e836c1a7ba0db069832f7c1ba0db069f083641ae0c9f706b834c12fae0d3063825fdc1ae0d3063ef835c1a6097f706f835c1a7be0d7069831f641ae0d304bfb83641ae0d3,0xd240cf50cc60c970c680c390c0a0bb40b5e0b2f0b000ad10aa20a730a440a1509e609b709880959092a08fb08cc08760847081807e907ba078b075c072d06fe06cf06a0064905f3059c054504ee049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 13 then (0x5181cc00be00a3038001780146060002ea828c00b9c0a30270016e814603a002db028c06c005b405180d000b580a30160016a0146028002d18240020005e5071c381ce0e307078c1c0e7833b9e04ee5832b9604ae3831b8e046e0830382040fb03dfb81dfd40ebda06de9034ef817f740bbb2059d1028df80fef407b7603bb901cdb80ded406b62031af017d680b6a4053420219d00ecd806e640332e0179500ac7803e3401b12009fe07e03ec1e40ea06d01ebf81f80fb07903a817407afe07c03dc1e40e606b01dbf01f00f507903901a8074f3071834c167f60f3071834fdc1e60e3069fa83cc1c60d3fe07803bc1d40e606701bbf01e00ed075039019806ceb071832c157f60eb07182afec1d60e3065f783ac1c60ab,0x8bf089d086e083f081d07ee07bf079007610732070306d406b1068e06780662064c06360620060a05f405de05c805b3059e05890574055f054a05350520050b04f604e104cc04b704a2048d04780463044e04390424040f03fa03e503d003bb03a60391037c032602d0027a022401f501c601970168011200bc008d005e002f0000) else (0x54028c0e6028f0054028c0e0028a80518194051c00a80518180051aa0a805180a2a01460550146702a014604e0145d02a014603a0145a02a01460340145702a014602e0145602a014602c0147f028c13c07e00f7e028c13c07c00f7c028c13c07800f78028c13c07000f6a828c13c01eba051827807401eb4051827806801ea8051827805001efe05182700fc01cfc05182700f801ca304e01cc039e00a304e01c0039aa0a304e00733814609c0270072e814609c01d0072d814609c01b0073f814609803f0063f014609803e0063c014609803800635414609800c67028c13004e00c56028c13002c00c7c0394126078f807281e0027fc0a303f004ff014607c009fc028c0f0013f005181c0027aa0a3009e7028c09c013ba05180e80276c0a301b004ed0146034009d4028c050013a304e0070027f00e504801e0021fc0a304801f8021f80a304801f0021f00a304801e0021460900398043c01460900380043541460900085182400aa010ce051824009c010ba0518240074010b6051824006c010b40518240068010ac0518240058010a80518240050010f807281e000bfc0a303f0017f014607c002fc028c0f0005,0xd870d580d1c0ced0cb10c820c530c170bdb0b9f0b630b270aeb0aaf0a730a370a0809cc09900954091808dc08ad08710842080607ca078e0752071606da06ab066f0633060405d505a605770548051904f704c80499046a043b040c03dd03a10365032902ed02be02820253022401e801ac0170013400f800bc008d005e002f0000)))) else (if page < 16 then (if page < 15 then (0x33814606502770033814606002767028c0aa04efe05d028c0fc03afc05d028c0f803af805d028c0f003aba05181cc075e00ba05181c0075740a303280eb801740a303000eb541740a301d5d028c0aa03ace05d028c09c03afe05b028c0fc036fc05b028c0f8036f805b028c0f0036b605181cc06de00b605181c006d6c0a303280db5416c0a301b5b028c0aa036ce05b028c09c036ba05b028c074036fe05a028c0fc034fc05a028c0f8034f805a028c0f0034b405181cc069e00b405181c0069680a303280d3801680a303000d3541680a301a5a028c0aa034ce05a028c09c034ba05a028c074034b605a028c06c034fe057028c0fc02efc057028c0f802ef8057028c0f002eae05181cc05de00ae05181c005d5c0a303280bb8015c0a303000bb5415c0a301757028c0aa02ece057028c09c02eba057028c07402eb6057028c06c02eb4057028c06802efe056028c0fc02cfc056028c0f802cf8056028c0f002cac05181cc059e00ac05181c0059580a303280b3801580a303000b3541580a301656028c0aa02cce056028c09c02cba056028c07402cb4056028c06802cae056028c05c02cfe054028c0fc028fc054028c0f8028f8054028c0f0028,0xde20db30d770d480d0c0cd00c940c650c290bfa0bbe0b8f0b600b240ae80aac0a700a410a0509d609a70978093c090008c40888084c081d07e107b207760747071806dc06a00664062805ec05b005810545051604da04ab047c0440040403c8038c0350031402d802a9026d023e020201d301a40168012c00f000b40078003c0000) else (0xa7c207a7c52b81810c006a54205810108004a2b4509fe281a28501a004eb13dd00276cec26b89de7613666c13166212bc4df3109632c093626d96049d9384899104758e845f12fc74230c602258977f81f00e503f01e3e01e00e503c01c3e01ca07802afc039415c0780177c03941580780167c03941500780147f03f014607e03e7f03e014607e03c7e03e014607c03c7f028c0fc073fc05181f00e7f00a303c01cff81e00a303f01c3f01e00a303e01c3e01e00a303c01c3c01460730387f028c0fc065fc05181f00cbf00a303c0197e01ca078011f8028c0e0065fe070028c0fc060fc070028c0f8060e005181cc0c1e00e005181c00c1fc0d505181fbf814607e02afe035414607cfc05181f00abf00d505181e3e014607802aea828c0e7e00d505181c3c014607002aea828c0cbc00d505181838014606002aff033814607e0277e033814607c0277c033814607802767028c0e604ef0067028c0e004e,0xafc0ae40acc0aa80a900a6c0a610a3c0a2409ff09e709c209aa0992096d095509300918090008e808c308ab0886084a080e07df07a30767072b06ef06b306770648061905ea05ae05720536050704d804a9047a044b041c03e003a403750339030a02db02ac027d024e021f01fd01ce019f017d014e011f00e300a7006b003c0000)) else (if page < 17 then (0x19d8cc2243ce865f121e7232e890f38196c4879b8cb2243908184042cb8649cb4647c9063311de4831ae46319c740ba01d63430f88df1a188719187e3605b00db10182c46b880c1b878c171a02d0069830bee22fc185f9c145f78b815c02ebf05e3116df82f2df62f1c580ac0165e42e788a6f21746f1173e2805400a2e816ec447740b7b738b72223b9c5bb888144022b785a710fdbc2d4dba2d3db82d2c3c09e00f5a82c98876d41656d3164ed216461c04e0072ca1606c915fec815f6c015ac4275f8ad2213afc56baf8567109c2409200956a2abd682aad662a9d562a0882eaa14fc417550a83548a7f050228015500a56207,0x7a1077c07570732070d06e806c406ac0694066f0657063f061b05f605de05c605a2057d0565054d0529050404ec04d404b0048b0473045b0437041203fa03e203be03990381035c0344032002fb02e302cb02b3028f026a0252023a022201fe01e601ce01b60191016c0154012f010b00f300db00c3009e00790061004900250000) else (if page < 18 then (0x3a11cbfa01cac4d7d00e5b3503a80d5cc0e36267e5c719133f2e38df2c38b899f961c67951c544cfca8e2f3303980cdc68e0a265e30703132f1638089978b1c0f8a1bfc4cbc50e033203900c9c10dde261e086f1e046ed130f02377f00376efe375cc00e00306f036d896f771b644b7bb8db7bb0dae25bdd86d9dd46d79681b405adb46c512beda363ed8361895f6c1b176b1b044afb58d872b03580adb18d62255d886af12aec4358ec23568957611abf601ab65406a0153581a6c49fac0d3bab8d3224fd5c69bd5869993819c04ed38687126e9c344e9a34289374d1a1f4c1a164c06601334419cc493a18ce2249d0c673d08671920190048,0x7ca07b2078d07750751072c070706ef06ca06b2068d06750651062c060705e205ca05a5058d05690544052c050704ef04d704bf049b047604510439041403fc03e403c0039b0383035e03460321030902e502c0029b0283025e0246022e020a01e501cd01a8019001780154012f011700f200da00c2009e00790054003c00240000) else (0xf53ea0f2627ff507959f81fc07ef2877f13ef943c0f923bfcf80fc03e7803b589e7c01db7bf1dae7807c01e3b61d5c4e7db0eb3da8eaa273ed47579c81e4072eb0743138f583a2f563a089c7ab1d0faa1d067007801c3a21cbc4d7d10e63d08e5a26b,0x314030902e402cc02a80283026b0253022f020a01f201da01b6019101790154013c011800f300db00b6009e00860062003d00250000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1178 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4904 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4904 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4904 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4904 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4904 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4904 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4904 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4904 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4904 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4904 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4904 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4904 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4904 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4904 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4904 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4904 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4904 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4904 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 26, refAt (1152+i.val)<4904 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1178) : refAt i<4904 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4904, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1178) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4904, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1178
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56182b3800120abf000702afc1594000905518003815460ac6000482a7c001c0a9f0561000241536000e054d82af800120a9705510007415260a9e000e82a3c1534001d054582a58003a0a8705490007415060a8e000e829fc1514001d053d82a18003a0a7705410007414e60a7e000e829bc11b40a7905358236814ea0a67046d029c414ae08da05368294c11b40a6905278236814ca0a4b052b00074148e0a52000e8290c149c001d051f82928003a0a3b052300074146e0a42000e828cc147c001d0517828e8003a0a2b051b00074144e0a32000e8285c11b40a2d05098236814520a0f046d028941416001e050582368142a001b000f0006c14240019050380078140e0a0e000c8280c003c0a0305050006413fe001e04ff82818003209fb000f027ec1404001904fb8007813ee09fe000c827cc003c09f304fd0006413de001e04f7827d8003209eb000f027ac13e40019046f8007811be09ee000c8236c003c08db00070236c13d4001500038001811b608de000a8235c000c08d7046d0005411a60006046982358002a087f0003021fc11a40015043d8001810f6087e0006821dc000c0877043d0003410e600060439821d8001a083f0003020fc10e4000d041d820f8000a0837041d00014106608360002820bc106400050415820b8000a08270415000141046082600028207c10440005040d82078000a0803040d000140ffe0802000281fec0ffc000503fb81fe8000a07f303fb000140fde07f2000281fac0fdc000503f381fa8000a07e303f3000140fbe07e2000281f6c0fbc000503eb800180fae07da000e81f4c000c07d303eb000740f9e000603e781f48003a07cb000301f2c0f9c001d03e381f28000a000300030000c0f8c000103e1800180f8607c2000081efc000c07bf03df000040f76000603dd81ee8000207b7000301edc0f6c000103d9800180f6607b2000081ebc000c07af03d7000040f56000603d581ea8000207a7000301e9c0f4c000103d1800180f4607a200008198c002406630331000240cbe0012032f819780012065b00090196c0cb40009032b800480cae06560004816fc0b7c001102dd816e8002205b702db000440b6605b20008816bc0b5c001102d5816a8002205a702d3000440b4605a200088167c0b3c001102cd816680022055f02af000440ab6055a00088155c0aac001102a9815480022054f02a7000440a96054a00088151c0a8c001102a1815080022053f029f000440a76053a0008814dc00240537029b000640a6600120299814c80032052f0009014bc0a5c00190295800480a56052a000c8145c00240517028b000540a260012028981448002a050f00090143c04fc050d0285800480a16050a000a8141c002405070283000540a060012028181408002a04ff0009013fc09fc0015027d8004809f604fa000a813dc002404f7027b0005409e600120279813c8002a04ef0009013bc09dc001502758004809d604ea000a8139c002404e7027300054093e049e00048126c09340009024b8125800120493024900024091e048e00048122c091400090243812180012048302410002408fe047e0004811ec08f40009022f811780012045b022d0002408ae045600048114c08a400090227811380012044b022500024088e044600048110c08840009021f810f80012043b021d00024086e000a021b810d8003204330005010cc08640019021780028085e042e000c810ac0014042b021500064083e000a020f81078001a041b00050106c0834000d020b80028082e041600068104c00140413013f01044081e000a020781038001a040b00050102c0814000d020380028080e040600068100c0014040302010003407fe000a01ff80ff8001a03fb000500fec07f4000d01fb8002807ee03f6000680fcc001403f301f90003407de000a01f780fb8001a03eb000500fac07d4000d01d980ec8003203af01d700064075603aa000c80e9c074c001901d180e880032039f01cf000640736039a000c80e5c072c001901c980e480032038f01c7000640716027e01c480e1c04fc038501c1809f80702037f013f00df406f6027e01bc80ddc04fc0375019580ca80032032701930006406460322000c80c7c063c0019018d80c6800320317018b0006406260312000c80c3c061c0019018580c280032030701830006405e6027e017880bbc04fc02ed015d80068057602ba000e80adc003402b7015b000740566001a015980ac8003a02af000d00abc055c001d0155800680556027e015480a9c003402a70153000740546001a015180a88003a029f000d00a7c053c001d014d800680536029a000e80a5c00340297014b000740526001a014980a48003a028f000d00a3c051c001d0145800680516028a000e80a1c003402870143000740506001a014180a08003a027f000d009fc0014027f013f0004402d6000200b5805a80022016700010059c02cc001100b18000802c6016200088057c0004015f00af00044020e00020083804180012010300010040c02040009007f8000801fe00fe0004803ec000400fb007d0002401ae00d600008034c01a40001006780338000200cb006500004018e00c600008030c01840001005f802f8000200bb005d00004016e00b60000802cc01640001004b8025800020093004900004011e008e00008022c011400010043802180002008300410000400fe007e0000801ec00f40001003b801d80002007300390000400de00020037801b80032006b0001001ac00d4001900338000800ce0066000c8018c0004006300310006400be0002002f80178000a005b00010016c00b40005002b8000800ae005600028014c00040053002900014009e0002002780138000a004b002500004008e0002002380118000a004300010010c00840005001f80008007e003e0002800ec0004003b001d00014006e0002001b800d8000a00330001000cc00640005001780008005e002e0002800ac0004002b001500014004e0002001380098000a002300010008c00440005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x882d1c002c0b4705c3000441686001605a182e0800220b3f000b02cfc16fc0011059d82d28001a0b3705a30003416660b42000682cbc167c000d059582ce8001a0b27059b00034163e0b32000682c6c165c000d058b82ca8001a0b13059300034161e0b1e000682c2c1634000d058382c58001a0b0305890003415fe0b0e000682bec1614000d057b82c18001a0af305810003415de0afe000682bac15f4000d05738003815ce0af6000e82b8c001c0ae305790007415be000e056f82bb8003a0adb000702b6c15d4001d056b8003815ae08da05728002c001c000b05710002415a6000e056982b7800120acf000702b3c15b4000905658003815960ad6000482b1c001c0ac70569000241586000e) (ReplayFast.packedGroup 2 0xb9b000b02e6c175c001d05cb80058172e0baa000e82e4c002c0b93046d02e9400260016000982e8800220b8f000b02e3c173c001105c58005817160b9a000882e1c002c0b8705cb000441706001605c182e4800220b7f000b02dfc171c001105a58005816960b8a))))
def a0 : List (Nat × Nat) := [(0,0x146093), (1,0x1660a3), (2,0x1e6093), (4,0x1e60a3), (6,0x1ca085), (8,0xe005), (9,0x16005), (10,0x26005), (11,0x46005), (12,0x16007), (13,0x26007), (14,0x46007), (15,0x2600b), (16,0x4600b), (17,0x46013), (18,0x408084022009002800c004), (19,0x10a005), (20,0x10e007), (21,0x11600b), (22,0x126013), (23,0x146023), (24,0x12005), (25,0x1a005), (26,0x2a005), (27,0x4a005), (28,0x3c012007), (29,0x5c012007), (30,0x9c012007), (31,0x11c012007), (32,0x5c01e007), (33,0x9c01e007), (34,0x11c01e007), (35,0x9c02e007), (36,0x11c02e007), (37,0x11c04e007), (44,0x3c01a00b), (45,0x6c01a00b), (46,0xac01a00b), (47,0x12c01a00b), (48,0x6c01e00b), (49,0xac01e00b), (50,0x12c01e00b), (51,0xac03600b), (52,0x12c03600b), (53,0x12c05600b), (62,0x2a013), (63,0x2e013), (64,0x36013), (65,0x66013), (87,0x4a023), (88,0x4e023), (89,0x56023), (90,0x66023), (159,0x43), (160,0x9a049), (161,0xaa049), (162,0xca049), (163,0x92005), (164,0xaa04d), (165,0xca04d), (166,0x9a005), (167,0xca055), (168,0xaa005), (169,0xca005), (170,0x28806402a0130090004), (171,0x192049), (172,0x19a04d), (173,0x1aa055), (174,0x1ca065), (187,0x51818c06602b012008e006), (188,0x5180cc056027012008e006), (193,0x144092047), (194,0x164092047), (195,0x1a4092047), (196,0x12408e009), (197,0x1640a2049), (198,0x1a40a2049), (199,0x144092009), (200,0x1a40b2049), (201,0x164092009), (202,0x1a4092009), (221,0x52819406a02d013809600a), (222,0x52819406a02d013009600a), (223,0x52819406a027013009600a), (224,0x52819405a027013009600a), (225,0x52819406a02d013809804b), (226,0x5280d405a027013009600a), (227,0x14409a04b), (228,0x17409a04b), (229,0x1b409a04b), (230,0x13409600d), (231,0x1740a204d), (232,0x1b40a204d), (233,0x14409a00d), (234,0x1b40ba04d), (235,0x17409a00d), (236,0x1b409a00d), (250,0xae055), (251,0xb6055), (252,0xe6055), (253,0xaa013), (254,0xb6057), (255,0xe6057), (256,0xae013), (257,0xe605b), (258,0xb6013), (259,0xe6013), (260,0x2a407202d01580a8012), (261,0x1ae057), (262,0x1b605b), (263,0x1e6073), (266,0xb2055), (267,0xba055), (268,0xea055), (269,0xaa015), (270,0x17c0b2057), (271,0x1640ae047), (272,0x1dc0b2057), (273,0x1640ae017), (274,0x17c0ae047), (275,0x1dc0be057), (276,0x17c0ae017), (277,0x1dc0ae047), (278,0x15c08e017), (279,0x1dc0ae017), (286,0x17c0ba05b), (287,0x1740b604b), (288,0x1ec0ba05b), (289,0x1740b601b), (290,0x17c0b604b), (291,0x1ec0be05b), (292,0x17c0b601b), (293,0x1ec0b604b), (294,0x16c09601b), (295,0x1ec0b601b), (313,0xce065), (314,0xd6065), (315,0xe6065), (316,0xca023), (317,0xd6067), (318,0xe6067), (319,0xce023), (320,0xe606b), (321,0xd6023), (322,0xe6023), (323,0x2c407203501980c8022), (324,0x1ce067), (325,0x1d606b), (330,0xd2065), (331,0xda065), (332,0xea065), (333,0xca025), (334,0x1bc0d2067), (335,0x1dc0d2067), (336,0x1a40ce047), (337,0x1a40ce027), (338,0x1dc0de067), (339,0x1bc0ce047), (340,0x1bc0ce027), (341,0x1dc0ce047), (342,0x1dc0ce027), (343,0x19c08e027), (358,0x1bc0da06b), (359,0x1ec0da06b), (360,0x1b40d604b), (361,0x1b40d602b), (362,0x1ec0de06b), (363,0x1bc0d604b), (364,0x1bc0d602b), (365,0x1ec0d604b), (366,0x1ec0d602b), (367,0x1ac09602b), (405,0xea073), (406,0xee073), (407,0xf6073), (408,0xe6033), (488,0x10e085), (489,0x116085), (490,0x126085), (491,0x146085), (492,0x116087), (493,0x126087), (494,0x146087), (495,0x12608b), (496,0x14608b), (497,0x1840a2049022810c084), (498,0x112085), (499,0x11a085), (500,0x12a085), (501,0x14a085), (502,0x23c112087), (503,0x25c112087), (504,0x29c112087), (505,0x31c112087), (506,0x25c11e087), (507,0x29c11e087), (508,0x31c11e087), (509,0x29c12e087), (510,0x31c12e087), (511,0x31c14e087), (512,0x23c11a08b), (518,0x26c11a08b), (519,0x2ac11a08b), (520,0x32c11a08b), (521,0x26c11e08b), (522,0x2ac11e08b), (523,0x32c11e08b), (524,0x2ac13608b), (525,0x32c13608b), (526,0x32c15608b), (527,0x12a093), (540,0x12e093), (541,0x136093), (542,0x166093), (543,0x14a0a3), (564,0x14e0a3), (565,0x1560a3), (566,0xc3), (567,0x19a0c9), (634,0x1aa0c9), (635,0x1ca0c9), (636,0x192085), (637,0x1aa0cd), (638,0x1ca0cd), (639,0x19a085), (640,0x1ca0d5), (641,0x1aa085), (642,0xe406a0330190084), (643,0x1cc0d6067031c10c046), (644,0x1cc0d6064031c10c046), (645,0x1cc0d6067032018e086), (649,0x3441920c7), (650,0x3641920c7), (651,0x3a41920c7), (652,0x32418e089), (653,0x3641a20c9), (654,0x3a41a20c9), (655,0x344192089), (656,0x3a41b20c9), (657,0x364192089), (658,0x3a4192089), (659,0x1d40da067032c11404a), (660,0x1d40da066032c11404a), (661,0x1d40ce066032c11404a), (665,0x1b40ce066032c11404a), (666,0x1d40da067033019604a), (667,0x1d40da067033019608a), (668,0x34419a0cb), (669,0x37419a0cb), (670,0x3b419a0cb), (671,0x33419608d), (672,0x3741a20cd), (673,0x3b41a20cd), (674,0x34419a08d), (675,0x3b41ba0cd), (676,0x37419a08d), (677,0x3b419a08d), (678,0x1ae0d5), (679,0x1b60d5), (680,0x1e60d5), (687,0x1aa093), (688,0x1b60d7), (689,0x1e60d7), (690,0x1ae093), (691,0x1e60db), (692,0x1b6093), (693,0xf206d03581a8092), (694,0x1b20d5), (695,0x1ba0d5), (696,0x1ea0d5), (697,0x1aa095), (698,0x37c1b20d7), (699,0x3641ae0c7), (700,0x3dc1b20d7), (701,0x3641ae097), (702,0x37c1ae0c7), (703,0x3dc1be0d7), (704,0x37c1ae097), (705,0x3dc1ae0c7), (706,0x35c18e097), (707,0x3dc1ae097), (708,0x37c1ba0db), (709,0x3741b60cb), (710,0x3ec1ba0db), (711,0x3741b609b), (713,0x37c1b60cb), (714,0x3ec1be0db), (715,0x37c1b609b), (716,0x3ec1b60cb), (717,0x36c19609b), (718,0x3ec1b609b), (719,0x1ce0e5), (720,0x1d60e5), (721,0x1e60e5), (722,0x1ca0a3), (735,0x1d60e7), (736,0x1e60e7), (737,0x1ce0a3), (738,0x1e60eb), (739,0x1d60a3), (740,0xf207503981c80a2), (741,0x1d20e5), (742,0x1da0e5)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf38199803ce06de00f38079803d601f200f581b1803d6072200f581d7803d606ae00f581c3803d6060a03a28063c1954018f00a90063c1b0c018f06570063c04ac018f06250063c1e64018f049d0063c03fc018f03cf0063c15cc018f056f0063c0004018f03dd0063c13b4018f04e10063c112c018f04b50063c0e3c018f07590063c111c018f06f70063c029c018f033d0063c0b04018f06d10063c0d5c018f04630063c115c018f03630063c1dac018f00f3007c4028e0b9200a380008028e0ad600a383ce8028e0caa00a3832b8028e093a00a380878028e0f3200a381998028e07ba00a3827a8028e0a1600a383c98028e07c200a380638028e0c5600a3807a8028e0c5200a3822e8028e08be00a382688028e080a00a38051804ee014e013b809d8102609da038e8202c0f74080b04f50202c142c080b07a10202c1024080900c783cc8031e0caa00c7832b8031e093a00c7807f8031e079e00c781ee8031e09ea00c782858031e0f4200c782b98031e0ade00c783688031e018e045382048114e0276045382028114e09ae0453826f8114e0c82045382308114e071e0453811c8114e08a6045581aa8115606ca0455809c8115601d604558077811560e220455821081a5a08a700030229c11a408a7033d0229c0cfc08a704a103ac410160276040583cc810160caa0405832b81016093a0405807f81016079e0405823481016087e0405821381016080a0453808e8114e06c20453809c8114e06ca045381aa8114e06ae0453811c8114e0582045381618114e071e0453837b8114e09e2047481b0c03c406c1040983cc810260caa0409832b81026093a0409807f81026079e040981ee8102609ea04098285810260f42040980018102608d2040982748102609da0409826c8102606be040983618102606c2040981c781026047204098202810260c2e040981aa8102606ca0409809c81026023a0409824f81d62080b00030202c11a4080b033d0202c0cfc080b049f03ac40e3e0ade038f82b680e3e0f1a038f82d980e3e0aa605b881b0c11ac06c3046901b0c039c06c300ef01b0c1cac06c3069701b0c10c4090d035f83cc80d7e0caa035f832b80d7e093a035f807f80d7e079e035f825680d7e096a035f83ac80d7e0dee035f819e80d7e023a035f816080d7e01da035f81ab80d7e06ca01388063c1b44018f07990063c1954018f06570063c1274018f00ff0063c0f3c018f05730063c15bc018f04f50063c0f74018f03d70063c04dc018f00a90063c1b0c018f04550063c04ec018f04090063c1874018f04ad0063c1384018f06f70063c1014018f07590063c1184018f02c10063c0cf4018f04210063c0d5c018f07110063c0d7c018f00b70063402a60ade00a982b6802a6013e00a9805480d8601560361837080d860d2e036183c680d860b5e036182ae816ea02770573009dc15b4027704530361403d60ade00f582b6803d60caa00f5807a804ee013a013b8052804ee014e013b8370804ee0d2e013b83c6804ee0b5e013b82ae816ea01eb062b007ac1e7401eb0655007ac195c01eb049d007ac043c01eb0799007ac0ccc01eb00ff007ac1e4c01eb03cf007ac1e8401eb0573007ac15b401eb00f5009dc0214027706c3009dc115402770453009dc1024027704ad009dc1bdc02770759009dc0b04027700ed009dc0cf40277011d009dc0d5c02770365009c403d60f3a00f5832a803d60cae00f5824e803d6021e00f583cc803d6066600f5831b803d601fe00f583c9803d6079e00f583d0803d609f600f58235803d6087e00f581f0803d607ae00f581c7803d605da00f58177803d6090600f58388803d60c3e00f58214803d6085600f5823f803d609c200f5826b803d6098200f583b5803d6023200f58213803d601e600f5819e803d601ea013b809d80d8606c204b9809c812e6060e03568213c000c084f04690213c12940eb1038f83ce80e3e0caa038f832b80e3e093a038f808780e3e0c6e038f83d080e3e0f26038f827d80e3e0006038f823580e3e08d2038f821f80e3e07c2038f81eb80e3e0c12038f825c80e3e0c3e038f821380e3e0852038f824880e3e0c62038f823f80e3e09c2038f826b80e3e0982038f83b580e3e06de038f81c380e3e071e04cb807a8132e01e604cb825281d620973079d025cc195409730657025cc12740973010f025cc18dc097307a1025cc000c0973046b025cc1d0c0973036f025cc0dc40973076b025cc132c09710743832b81d0e0f3a0743824181d0e093a0743831b81d0e0f420743832a81d0e08d60743821f81d0e0c360743843b81d0e070e074381c981d0e09960743809c81d0e01d60743823d81c4208ab0573022ac15b408ab045503614132e0cae04cb832a8132e000604cb82358132e087e04cb82718132e09ae04cb825b8132e0996047d8318811f20907046b0241c10fc090702ed0241c0bbc090707110241c11ec09070483023e412760ae6049d82b8812760006049d821f812760e86049d824b81276093a0498825bc18f4096d08778001821de08d60877808c821de02460877825b81daa10eb0657043ac195410eb03bd043ac0f0410eb0311043ac04bc070d06678333819920fe3090303f6c243c0fd3091903f3c24840fc7092903efc24cc125d0611843f818420fbb087d030841f6e10f6061083ebc21e40c210613843b81846027e06118236821d20c1f07d70306c1f6c0c1b07dd0306c1f7c0c0f07e30302c1f9c0c0b07e90301c1fb4001707f503f84001e0016000783098001a0c03000b0300c1844000d05ff8005817fe0c1e000682fec002c0bfb060d0003417ee0c0e000a82fcc1814001505f783018002a0beb06010005417be0bfe000a82f6c17f4001505eb82fd8002a0bd305f900054179e0bee000a82f2c17d4001505e382f78002a0bc305ed00054177e0bd6000a82eec17a4001505db82f38002a0bb305e500054175e0bc6000a82eac1784001505d382ef8002a0ba305dd00054003e0016000f82ed8003a0b9f000b02e7c1764001d) (ReplayFast.packedGroup 3 0x13b81b7804ee04c6013b8073804ee05fa013b809c804ee0766039e8063c195c018f06550063c000c018f04690063c137c018f04ed0251402860eb200a183cc802860f3a00a1832b80286093a00a18199802860f4200a1832a80286000600a1823480286018e00a1805380286094600a183708028609be00a1805080e3a01530651030b4029e0caa00a780548029e0d8600a7832b8029e025600a783128029e0f3a00a7824e8029e021e00a783cc8029e01fe00a781e78029e0f4200a782b78029e0ada00a782218029e0eb200a780798029e0ed600a7807a8029e014a00a78053804ee0d2e013b83c6804ee0aba013b82d7816ea01eb0573007ac15bc01eb06d1007ac115c01eb04c30231403ce067a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc70042c0e3c010b013b0042c0d84010b04a30042c0d7c010b04ab0042c1124010b06c30042c1bdc010b02390042c0b04010b03510042c0d74010b03650042c0244010b01390042c021401eb0119007ac03d40ed5013b832a804ee0cae013b824e804ee021e013b83d0804ee0c82013b8266804ee089a013b8269804ee0ed6013b8370804ee0e56) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x79d0042c1954010b06570042c1274010b010f0042c1e64010b03330042c03fc010b03cf0042c1e84010b00030042c11a4010b00010042c0f74010b07590042c0284010b) (ReplayFast.packedGroup 0 0x42c1894010b))))))
def a1 : List (Nat × Nat) := [(3,0x1e60b3), (5,0x501), (7,0x1ca0a5), (66,0x3820fe07e03e01ec0d606a833c18e0a3050025c0e2036), (81,0x3820fe07e03e01e40f007503981c80da06b031c140096), (83,0xe083f81f80f806a833c1460a004f825c0e2021), (84,0x1fc0f807b83c81cc0d6), (99,0x38210107b02dc146036), (121,0x7f03f01f00b604001fc0fa07903880f807803b01c00dc06a016), (432,0x35419e0be05181c4082031), (531,0x1aa0be05c028c12c036), (574,0x1d80b005682a814808c), (590,0x6a8304146034), (603,0x1f40be05d82c815409a), (743,0x1ea0e5), (744,0x3bc1d20e7), (745,0x3dc1d20e7), (746,0x3a41ce0c7), (747,0x3a41ce0a7), (748,0x3dc1de0e7), (749,0x3bc1ce0c7), (750,0x3bc1ce0a7), (751,0x3dc1ce0c7), (752,0x3dc1ce0a7), (753,0x39c18e0a7), (754,0x3bc1da0eb), (755,0x3ec1da0eb), (756,0x3b41d60cb), (757,0x3b41d60ab), (758,0x3ec1de0eb), (759,0x3bc1d60cb), (762,0x3bc1d60ab), (763,0x3ec1d60cb), (764,0x3ec1d60ab), (765,0x3ac1960ab), (766,0x1ea0f3), (767,0x1ee0f3), (768,0x1f60f3), (769,0x4ed), (770,0x4c5), (771,0x4b1), (774,0x475), (775,0x461), (776,0xcec661), (777,0xcdc659), (819,0x39c1c6), (1003,0xce065b), (1005,0xce465d), (1006,0xce865f), (1007,0x795), (1009,0x781), (1011,0x76d), (1012,0x759), (1014,0x745), (1016,0x731), (1082,0xe085fc1f80f004001f40f407403881b80d8068)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d8461805f611a2017d8471805f611e2017d847d805f61212017d848b805f6123e017d8491805f61256017d848e805f6124a017d807e805f6067a017d8061805f60c9e017d8199805f609360858809ec196c027b0585009ec160c027b0003009ec11a4027b04a10086403ce0b9200f3809d803ce01ea00f3832c803ce0cb600f38288803ce0a1e00f382c2803ce0b0600f382a6803ce041600f38001803ce08d200f38253803ce01e6010c809dc24cc02770659009dc196c02770511009dc143c0277054d009dc0004027703dd009dc0f5c0277092d009dc1a14027707b3009dc1ae40277079f009dc1f0402770789009dc24c4027707f7009dc236c02770813009dc228c02770913009dc05bc0277016d009dc058402770927009dc1fe4027707fb009dc23a402770881009dc247c02770801009dc245c02770807009dc24240277080f009dc23ec02770819009dc23c40277081f009dc238c02770827009dc234402770831009dc230c02770839009dc22dc02770843009dc22b40277084b009dc226c02770853009dc223c0277085b009dc221c02770863009dc1f5c027708710435404360fce010d832c804360cb6010d8288804360a1e010d82a6804360002010d81ee8043607ae010d8355804360ce6010d83aa804360eae010d83ad804360ebe010d8430804361026010d83fb8043602de010d80b68043602c2010d84518043611b6010d8489804360ff2010d83fd8043611d2010d8440804361236010d8400804361216010d84038043611fe010d84078043611ea010d840c8043611ca010d840f8043611a6010d841380436118e010d8418804361176010d841c80436115e010d842180436113e010d8425804361126010d8429804361112010d842d804360fb6010d84338043610e6086c8079c0f2401e705c90079c0f5c01e705050079c056401e7011d0079c042c01e700fd0079c0cf401e5010b809f8042e0cb6010b832c8042e08d6010b82348042e005e010b83e18042e0d02010b83d78042e0d6a010b83cb8042e0f7a010b83c28042e02de010b80b68042e02c2010b817d8042e02aa010b83058042e02be010b81088042e051e010b80128042e0412010b81438042e04ca010b80d58042e06da010b81728042e073e010b81dd8042e05c2010b806d8042e090a0734807ac1f9c01eb0659007ac196c01eb0511007ac143c01eb054d007ac000401eb03dd007ac0f5c01eb07b5007ac241c01eb067d007ac1eac01eb06b3007ac1e4401eb0781007ac244c01eb07f7007ac236c01eb0813007ac228c01eb016f007ac05b401eb0161007ac246c01eb07f9007ac1fec01eb08e9007ac220401eb090d007ac200401eb08fb007ac201c01eb08f1007ac203c01eb08e3007ac206401eb08d1007ac207c01eb08c3007ac209c01eb08b7007ac20c401eb08ad007ac20e401eb089b007ac210c01eb088f007ac212c01eb0887007ac214c01eb07d7007ac216c01eb0871007ac21ac10c500f381e3803ce0b9200f381eb803ce0a0a00f380ac803ce0cb600f3832c803ce08d600f38234803ce018600f3810c803ce053200f38195803ce0c9e00f38079803d601ea010b81998042e0d06010b835b8042e0f0e010b80b08042e05f6010b80aa8042e0c16010b81088042e0412010b81328042e073a010b81d98042e0272010b80738042e090a0736807ac196c01eb0659007ac000c01eb046b007ac11a401eb043f007ac126c01eb073f007ac19c401eb06a9007ac058401eb02fb007ac055401eb060b007ac084401eb0209007ac099401eb039d007ac0ecc01eb0139007ac039c01eb04850390403ce0c9e00f38001803ce08d600f3821f803ce014e00f3824d803ce0e9e00f381bf803ce021200f3830d803ce0976073c8061c0f1c018703d70061c1414018701590061c000c018704690061c10fc018706150061c030c01e703550079c0d5c01e701910079c085401e702950079c0b0401e702c30079c11d401e700a30079c1bcc01e706ff0079c1c0c01e7066d0079c1a9c01e702fb0079c055401e702110079c082401e702650079c0e7401e703b30079c04e401e7010f0079c126c0ddd00c381e38030e000600c382348030e087e00c381b28030e018600f38160803ce058600f3823a803ce014600f38381803ce027200f38087803ce093606ee8061c0efc018703690061c0d94018700030061c10fc018705f30061c028c018701390061c029c0187049b0061c1cfc018702fb0061c0e74018701df01864029e08d600a7821f8029e021e00a780858029e021a00a7838e8029e0dae00a78212812020147046b0051c11a40147043f0051c03ac014700ed0051c03bc014704750051c1a24014706eb0051c108c09010085832b802160caa0085832d802160b92008580008021607ba008582b58021609ea008583c9802160f32008583ce802160f420085828580216079e0085824e8021601fe0085819980216021e0085805480216010a00a383168028e09ba00a382758028e09de00a381b08028e012200a380508028e067a00a3808e8028e06ae00a381b2804e2014300030050c11a4014304a303ac4024608d20091821f802460582009181618024608ea06f68042c04fc010b00a90042c1724010b00010042c15ac010b079d0042c1954010b06570042c1274010b010f0042c1e64010b03330042c03fc010b06590042c196c010b03dd0042c13d4010b050b0042c05ec010b07930042c0f3c010b06b10042c19e4010b07a10042c1e54010b078f0042c056c010b04690042c00bc010b00a30042c1894010b00850048c18e40123033d0048c0474012300f30048c111c0123076b0048c029c012304d10048c0d84012301390048c04f4012302e30048c0d94012300f70048c0d54012303570048c012c012302af0048c06440123021f0048c0b04012301790048c05f40123017f0048c0604012302130048c0a44012300250048c030c012301550048c0824012302870048c036c012302fd0048c0bac012301a10048c0db405c1) (ReplayFast.packedGroup 3 0x213807e8084e067a00c280d0c08640343079700d0c03f40343033d0061405fe0ffe017f8000805fe07c2017f81eb805fe02fe01a18400806860ff201a183fb80686002601a1800a80686100601a1840980686101201a1840c8203a02ff081700bfc204402ff000100bfc0f8402ff080700bfc203c02ff081900bfc204c02ff080b00bfc007c1005017d83f3805f60fc6017d83ef805f61236017d8485805f611fe017d847a805f611ca017d8469805f6118e017d845d805f6115e017d844f805f61126017d8444805f60fb6017d8439805f610da017d8432805f60006017d821f805f610b6017d842f805f610c6017d8435805f610e2017d83eb805f6110e017d8447805f61136017d8456805f6116e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17d846d805f60342017d8451805f607ba017d80b7805f602da017d80b0805f60ff6017d8474805f61102017d80bf805f602fa02e3840f80b8e10a602e3841380b8e109602e3841880b8e10860838807dc000c01f7043f007dc03ec05c700fd0171c126c0e99029183278185204c7032b0131c0cb404c707bd0131c03f401850213814c8084e0f5e) (ReplayFast.packedGroup 1 0x17d832c805f60416017d82a6805f60cb6017d8287805f60a22017d807a805f60276017d809e805f604c6017d8489805f60426))))
def a2 : List (Nat × Nat) := [(66,0xe387041fc0fc07c03c81e00ea07303901b40d6), (72,0x3541700b005181e40e2069), (80,0x1ec0d505f02e0146036), (81,0xe806682f01700b005181c4082031), (83,0x7e03341780b0051810407a035), (97,0xfe07e03e01e40f007303901a80ce06402f01700b005181fc0f207603a01c40ac04702080f8070020), (121,0x1c707f03f01f00f207803a81cc0e406d035c17c0bc05c02c0082020), (122,0xe383c81e00e6072035c146070), (125,0x7c03d01780b80518104072037), (133,0x38e0fe07e03e01e00ea073033817c0b005182000fe078038815809803e), (134,0xe383c81cc0e406b82d8146036), (157,0xe383f81e40e6072035c14607e), (158,0xe383c81cc0e406b82e0146036), (190,0x1c707f03f01f00f207803981c80d705e02e01600a3027810407c020), (191,0x15f840e0a3), (328,0x1f80f807a83c81c80d4)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8148801be0006006f821f801be005e006f8061801be02ea006f8139801be04fa006f8153801be02ca006f80b6801be0cee006f8357801be02aa006f8079801be02be006f8108801be0666006f8012801be0412006f839f801be06da006f8262801be098e006f824c801be0746006f8386801be0d9e006f8311801be0756006f80378024e0126009b812b8026a042703c90109c11ac042704690109c0854042702190109c1dec042703550109c0bec042703650109c182c042701390109c039c0427048503944030e11d200c382e48030e07ae00c382828030e02b200c381e48030e021600c3832c8030e08d600c382348030e005e00c384518030e01860213833b8084e0d5e021383bf8084e0f060213810980cd6050e0335814780cd60526033580aa80cd60412033580c280cd6030e033581b680cd606a6033581b280cd6077e0335809c80cd607460335807380cd605fe0335824281c9a042703c90109c11ac042704690109c0bd40427036b0109c182c042703a30109c0ecc042701390109c039c0427048503934030e0fce00c383f68030e0cb600c3832c8030e0b9200c381ee8030e02de00c380b08030e05f600c383fd8030e110200c383058030e02fe00c3840f8030e104e00c384188030e107200c384218030e109600c3819b8030e066a00c384858030e11a600c3848d8030e122600c3813b8030e050200c3846d8030e11f200c384728030e120a08f48053c1954014f05c90053c0214014f00f50053c04ec014f03c90053c0f5c014f054d0053c1964014f065b0053c143c014f05050053c0564014f05110053c082c014f06570053c030c014f04d90053c0434014f011d0053c029c0215010d832d804360b0a010d82c1804360006010d823480436093e010c8053c1f9c014f07ed0053c1954014f06570053c0214014f00c30053c1364014f063b0053c0d7c014f05c90053c04ec014f00f50053c1964014f065b0053c1444014f050f0053c1534014f03dd0053c084c014f016f0053c05b4014f01610053c0bec014f07fb0053c23a4014f08810053c182c014f017f0053c207c014f08270053c20c4014f08390053c210c014f084b0053c214c014f085b0053c218c014f086b0053c21c4014f07d70053c221c014f088f0053c226c014f00a701b1c044c06c7033701b1c242c06c7091b01b1c244c06c701f901b1c09dc06c7028101b1c228c06c708db01b1c23e406c7033501b1c241406c708d301b1c23d411c90337819b80d8e11b6036380a780d8e04ea0363845180d8e11f20363819a80d8e12020363846980d8e11e208e0819bc23fc066f08f5019bc214c066f085b019bc218c066f086b019bc21c4066f07d7019bc221c066f088f019bc226c066f08a7019bc22cc066f03c9019bc11ac066f0469019bc2394066f08d3019bc0cd4066f08a3019bc07dc066f0219019bc22fc066f08c5019bc2344066f08e3019bc23c4066f0901019bc23e4066f02e5019bc0dac066f0387019bc0e4c066f0139019bc039c066f0485039440cd6118e0335845d80cd610a60335842d80cd610c60335843580cd610e2033583eb80cd6110e0335844780cd611360335817d80cd607920335823580cd608d20335845680cd6115e0335845b80cd6113e0335846480cd611260335845f80cd611120335813280cd606da033583ed80cd6073e0335843980cd607660335843680cd602720335843280cd601ce0335842e80cd6090a0335842b82142022707df0089c2494022707b10089c1e6c022707bf0089c24ac022708db0089c228c022709130089c247c022708ad0089c245c022708b70089c2424022708c30089c23ec022708d10089c23c411c500a7832a8029e0cae00a7826c8029e0c7600a782a68029e052200a7809d8029e079200a781eb8029e0cb200a7832d8029e0a1e00a782828029e02b200a781058029e005e00a780538044e02260335834180cd60f620335835b80cd60f36033583a780cd602aa0335825780cd609520335810880cd6051e0335819b80cd60e060335808680cd605820335819e80cd606ba033583df80cd6066a036381ab80d8e077e03a281aec0cbc06bb020901aec0de4050d011380018044e08d6011380848044e02220113808980d760976035c81afc194c0c35035d823580d76087e035d838580d760d9a035d821281202042706550109c195c042704d90109c17240427013b0109c0f5c0427054d0109c19640427065b0109c143c042705050109c1444042700030109c11ac042707870109c084c06bb02e301aec186c06bb030501aec0d7406bf010901afc12ec0ecd035d832c80d760cb6035d828880d760f0e035d831d80d760caa035d832b80d7609da035d827580d760792035d82be80d760aee035d809c80d7606ca035d81c980d76070e035d81c180d760666035d832380d760e7e035d825780d760962035d825480d760de6035d836080d76021a035d816080d76067a035d81a980d760472035d82dc81df2060b046b0182c10fc060b02ed0182c0bbc060b047f038640b8e000602e3823580b8e06de02e381b880b8e097607668131c11ac04c7043f0131c18c408fd021382358084e087e021380758084e01de021383868084e0d2602138211812020303033d00c0c18e40303065b00c0c19640303015500c0c03cc0303021100c0c0a3c0303004900c0c012c0303017500c0c08240303028700c0c03dc0303037900c0c0bd4030303af01d1405f60cb6017d832c805f602ca017d80c1805f6030a017d80c3805f611d2017d81ac805f611e2017d81b4805f61202017d847c805f605ea017d817280c4a01e701550079c060401e702110079c05e401e702090079c0a8401e702a70079c0db401e703570079c0efc074500c382a68030e052200c382e48030e027600c3807a8030e0cb200c3832d8030e0a2200c382878030e041600c380798030e0c8200c3809e8030e01f600c380be8030e0f0a00c383c38030e067a00c380d08030e066600c280d0c000c0343043f00d0c126c0e7d) (ReplayFast.packedGroup 3 0x50f0037c141400df01590037c144400df020b0037c195c00df046b0037c11a400df002f0037c029c00df04e10037c18fc00df04d70037c04f400df011d0037c042c00df00fd0037c0cf400df02130037c01bc012706830049c1ec4012706b70049c1e1c0127016d0049c0584012702fb0049c05540127060b0049c08440127028f0049c0d74012703a30049c0ecc012701390049c039c01270485039b401be027e006f82e4801be0caa006f832c801be0cb6006f8042801be0a22006f807a801be0276006f8053801be0c7e006f832b801be09ae006f8270801be027a006f808e801be0416006f81eb801be0a9a006f8287801be0a0a006f80ac801be0792006f8085801be01fa006f819e801be0426))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9380b68024e02c2009383fd8024e11d2009384408024e02fe009380898024e103e0093844d8024e104e009384478024e1062009384438024e1072009383eb8024e1086009384388024e1096009384358024e10a6009384318216a00df06550037c172400df00850037c03d400df013b0037c0f2400df03d70037c153400df06590037c196c00df) (ReplayFast.packedGroup 0 0x93832c8024e0cb6009382888024e0a1e009382a68024e07ba009383c38024e02de))))
def a3 : List (Nat × Nat) := [(55,0x1c70e083f81f80f807903c01d40e60720368160020), (73,0xe383f01e40e6072035c14607c), (134,0xe383c81cc0e406b82f8146036), (137,0x357899c1f80f2072035014607c), (190,0x1d08e2e1c707c03c01d40e604001fc0fa07903b01d00e2049), (192,0x38e0fe07c02000fe07d03c81d00e407103201580a804e026012007c03801b8088024004), (208,0x3d019c0bc05c028c09c034), (305,0xec05e02c015a0a3), (369,0x6702f81780a303f81f40f604e), (386,0x6702f01600a303e81c40da04e), (430,0x2c415203f81ec0cc06402b0150044012), (431,0x1fc0fc07d83c81d40da)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab8453802ae116600ab80558030e123a00c383d78030e0f2e00c383de8030e124600c3846d8030e114600c384898030e122e00c384568030e121200c3845b8030e11f600c384618030e11e200c3847182342015707e70055c0bec015706590055c0cf4015700ab0061c030c01e703a30079c0e7401e7032f0079c0dac01e7036d0079c077c01e709130079c23e401e708bf0079c0c3401e7091b0079c231401e703690079c242c01e708d10079c0d5c01e709010079c0a6401e708f10079c238c11b500c381de8030e077e00f28055c0bec0157065b0055c1964015701610055c05b4015704690055c10fc0157002f0055c0a54015702c10055c0b0c015704750055c1bd4015706ff0055c19b4015706a70055c05540157009b0055c0a3c015703a30055c0a1c015703bd0055c0b940157030f0055c07bc015701f30055c16d40df10071809f801c60cae0071832a801c600de0071809b801c6026a00718095801c60b9200718042801c60126007181af801c60a9a00718148801c601ea0071809d801c60792007181eb801c60cb20071832d801c60a1e00718282801c602b200718288801c60afa007182bb801c6041600718235801c608d20071821f801c6005e00718086801c602160071819e801c600e200ab8061802ae02de00ab80b6802ae02c200ab817d802ae0c1600ab806b802ae074600ab81d7802ae077600ab81de802ae077e00ab8053802ae015600f98276803e601e600f9814a803e6058200f98161803e608ea00f9837a803e60dfe00f98336803e602aa00f980af803e6042200f98147803e6004a00f98104803e6050e00f980d5803e605ca00f98170803e601b600f9824281bb201e700030079c10fc01e703110079c0d5c01e702ed0079c0bbc01e703330079c098c01e7049b0384402ae05f600ab832b802ae0caa00ab809b802ae015a00ab81e4802ae015600f38188803ce061a00f38176803ce05de00f380f7803ce03e600f38131803ce0b6a0712806bc000c01af046b006bc00bc01af032f006bc0dbc01af04bb006bc1da401af076f006bc19d401af06ad004d402ae0cae00ab832a802ae015a00ab8279802ae02b200ab8001802ae08d600ab8017802ae052a00ab80558035e065e00d781b58035e06de00d781438035e097600d781478035e0ed200d7833a80552015702c10055c0bec015706570055c1954015701370055c04c40157012b0055c02b4015703c90055c0e8c015703bd0055c0f04015700d70055c07bc015700ab0079c0c3c01e702ed0079c0bbc01e702630079c1bac01e704b5035f4035e02b200d7806b803ce0b7200f382a0816d201af02c1006bc0a5401af002f006bc19ec01af078b006bc1e9401af06f9006bc055401af04af006bc0a3c01af0745006bc0a1c01af0333006bc0b94070d00c3832b8030e0caa00c3809b8030e026200c380958030e015a00c381e48030e05c600c381828030e018600d781d18035e077a00d781e08035e062200d781878035e070600d780678035e0c8600d781378035e09da00d782da81df20187046b0061c11a4018702fd0061c0bfc018704850393401c60b9200718042801c6021a0071809d801c604160071832c801c60cb600718288801c607ae007182a6801c60a1e00718282801c602b20071807a801c60cae0071832a801c600de00718095801c6079200718085801c6067a0071809b801c6026a00718056801c60126007182be801c60aee00718235801c608d200718017801c609c200718273801c600e200c3833b8030e0d5e00c383bd8030e0efe00c383c18030e013600c380678030e018600d7817e8035e05fe00d7824281c9a018703a30061c0ef4018703bf00614033e08d200cf821f8033e058200cf81618033e08ea06f28061c0d4c0187030d0061c190c018702710061c16d40ef9009b832d8026e0cb2009b81b58026e06da009b81048026e0422009b81498026e02aa009b80b280a1a00e307e70038c172400e300850038c043400e3013b0038c082c00e306590038c196c00e305110038c0f5c00e3054d0038c143c00e305050038c056400e300f50038c195c00e306550038c01bc00e3012b0038c0f2400e3010b0038c0cf400e301370038c04d400e301310038c02b400e300930038c15f400e305770038c0f7400e3016f0038c05b400e301610038c0bec00e307fb0038c23a400e308810038c182c00e3017f0038c207c00e308270038c20c400e308390038c210c00e3084b0038c214c00e3085b0038c218c00e3086b0038c21c400e307d70038c221c00e3088f0038c226c00e308a70038c22cc00e30071004dc053c013701f7004dc07e401370215004dc085c01370219004dc236c013708bf004dc244c01370355004dc23140137091b004dc0e5c013708d1004dc242c01370385004dc238c0137036b004dc23c401370901047c401c60fce00718451801c6115a0071845b801c6118600718468801c600e2009b81978026e06d6009b81b68026e1226009b847c8026e117e009b848d8026e1192009b84858026e11a6009b84808026e11e208e08038c0bec00e306550038c195c00e304e70038c0f2400e303a30038c0eb400e303af0038c0ef400e303c10038c029c00e30071004dc0a5401370297004dc0a6410e90071846d801c600e2009b84718026e02aa009b804d823c2014f06390053c01fc014f0083007c4026e0fce009b833f8026e1226009b848d8026e1216009b84808026e11f2009b81728026e061e009b81c18026e03de009b80f98026e0c8e009b82de819ea00e3013f0038c00bc00e3015f0038c0a3c00e3009b0038c01c4014f00250053c19fc014f02870053c0b94014f030f0053c0e0c014f01ef0053c07cc014f06470053c16f40cf500718319801c6005e007180388029e01ca00a7806d8029e01ae00a780678029e050e00a783b98029e09820718804dc11ac01370469004dc00bc01370485004dc1ccc01370287004dc0b940137030f004dc0e0c013701ef004dc07cc01370647004dc16f40e59) (ReplayFast.packedGroup 3 0x5050037c056400df05110037c15f400df05770037c082c00df06570037c00bc00df006f0038c02b400e3012b0038c04c400e301350038c04dc00e300710055c135c015704d90055c137c0157013d0055c02ac018706770061c1abc0187077b0061c1dfc018707830061c1e14018703050061c0684018700cf0061c026c0187033d0061c0ccc018703570061c0e5c070d00ab83f1802ae0b9200ab81eb802ae0a0a00ab80ac802ae0cb600ab832c802ae07ba00ab80b7802ae02da00ab80b0802ae0ff600ab8474802ae110200ab80bf802ae103e00ab8413802ae106200ab841c802ae108600ab8425802ae10a600ab842d802ae10c600ab8435802ae10e200ab83eb802ae110e00ab8447802ae1136))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7183c2801c603420071819e801c6066600718087801c60302007180c2801c6030e007181a9801c606ca007181cb801c6077e0071809c801c6070a007181d0801c60c8e00718135801c60b72077c8037c172400df00850037c024c00df054d0037c0a4400df06550037c03d400df013b0037c0f2400df03d70037c196400df065b0037c143c00df) (ReplayFast.packedGroup 1 0x71807d801c6023a007181e4801c60cb200718017801c60cee00718357801c60ef6007183bf801c60f06))))
def a4 : List (Nat × Nat) := [(55,0xe387041fc0fc07c03c81e00ea07303901b40b0), (56,0x71c2000fe07e03e01e80de06c03381780b805182800fe07d03d01c40ac04e026010406e030), (77,0xe381fc0fa07b03901900ac0540260088024004), (83,0x26c07601f00e006e013), (107,0x38e0fa05f02f014607f03e81ec0ac04c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3508086c03d4021b081f0086c209c021b08310086c20e4021b08430086c212c021b08530086c216c021b08670086c2194021b085f0086c000c021b043f0086c2164021b049b0086c12cc021b04a90086c0d4c021b033d04304035605ca00d582b0803560cb600d5832c80356000600d5823580356000200d581f08035607ae00d58237803560a1a00d58289803560a2a00d5830480356111600d5844b80356029a00d580cd8035603d600d580b5803560fee00d5817080356116200d583fc80356117200d5840080356118600d5846a8035601aa010d8401804361016010d8408804361036010d84098043601b6010d80888043601a2010d8069804360706010d84288043610d2010d812e80436099e010d825e8043608b206a4806dc11ac01b7043f006dc0f8401b703d7006dc212401b7047f006dc11ec01b704ef006dc13c401b7042b006dc187c01b70429006dc076c01b705a9006dc096401b705b304664035608d600d5821f8035601b600d5806a8043610a2010d8424804360912047e807cc196c01f30659007cc05bc01f30167007cc225c01f3050d0440403d6000200f581f0803d607ba00f581eb803d602fe00f583fd803d6002200f5800c803d6003600f583fb803d6100600f58409803d60ff200f5840c803d60ffa00f584078202201bb0659006ec035c01bb089b006ec223c01bb065b006ec11a401bb043f006ec220c01bb0887006ec223401bb0891006ec227401bb0881006ec11bc01bb050d006ec145c01bb0519006ec182401bb088b006ec225c01bb01eb006ec0c4c01bb030f006ec0b0401bb00eb006ec03c401bb0473006ec098c0dd500d780c18035e030e03128067c1f9c019f09330067c246c019f090b0067c01c4019f08f50067c2394019f08d30067c231c019f08bb0067c22bc019f089f0067c224c019f006f0067c153c019f02910067c1584019f06570067c1954019f065b0067c1964019f05c90067c0004019f03e10067c0f74019f03d70067c044c019f08ad0067c0f2c019f08b70067c22f4019f08c30067c22c4019f08d10067c2354019f01730067c0804019f021f0067c0894019f022b0067c058c019f016b0067c238c019f07fb0067c204c019f08f10067c05fc019f08fb0067c207c019f09090067c2434019f08270067c245c019f09070067c20c4019f091f0067c0b94019f08390067c249c019f08430067c24c4019f084b0067c24b4019f08530067c0bd4019f036b0067c216c019f03a50067c218c019f03bb0067c0ef4019f03bf0067c0f04019f086b0067c21c4019f07d70067c220c019f00cf006bc142c01af0897006bc19dc01af046f006bc228401af07f7006bc182401af088f006bc224401af07f9006bc221401af088b006bc200401af07db006bc21cc01af086d006bc219401af085d006bc215401af084d006bc211401af083d006bc20cc01af0829006bc208401af081b006bc204401af080b006bc200c01af01a5006bc0b8401af00db006bc035401af00dd006bc1c9c01af070d006bc1d9c01af0489006bc130404c500cf84138033e106200cf841c8033e108600cf84258033e10a600cf81e58033e0cb600cf832c8033e0a1a00cf84408033e111200cf83ed8033e10e600cf84368033e10ca00cf842e8033e10be00cf842a8033e109a00cf84278033e108a00cf84238033e107a00cf84198033e105600cf80498033e010a00cf831d8033e06a600cf81aa8033e058200cf81998033e108200cf825782162012703cb0049c1394012704e70049c18fc012703870049c0e0c012703330049c191c012708590049c1314012704c70049c2124012708230049c03ac0127025b0049c0c3c012708cd0049c190c012705ab02db4021607960085800180216087e0085805580216021e0085824d8216200e307ed0038c1f9c00e308ff0038c241400e3090b0038c23e400e3091b0038c0a041225006f832b801be0caa006f832d801be0cb2006f82e4801be07ba006f81eb801be010a006f8105801be0a9a006f82bb801be0afa006f8287801be0a22006f8282801be02b2006f807a801be0276006f81e4801be0522006f81af801be0126006f8037801c609de00718278801c60c6a0071826d801c609c600718274801c6021a0071806b801c6023a0071807d801c600e200cf80b78033e02da00cf80b08033e05f600cf83fd8033e11d200cf84408033e02fe00cf840f8033e104e00cf84188033e107200cf84218033e109600cf84298033e10b600cf84318033e10d600cf84388033e0fae00cf84438033e111e00cf844d8033e01e600cf807c8033e076600cf81df8033e078200cf809c8033e021600cf819e8033e015a00cf80618033e114600cf80678236a021707e30085c2474021707af0085c1e5c021707bd0085c248c021708db0085c228c021709130085c245c021708ad0085c2424021708b70085c23ec021708c30085c23c4021708e30468403e6074600f981cf803e6065a00f9819e803e604ca00f98340803e60f5e00f9835a803e60f2e00f98104803e6042201548079c000c01e7046b0079c10fc01e7010f0079c042401e7049b0079c12ec0e7900cf83f88033e0fce00cf847b8033e11ce00cf842d8033e10c600cf84358033e10e200cf83eb8033e110e00cf84478033e113600cf84568033e116e00cf832b8033e0caa00cf80988033e015600cf84858033e123600cf84898033e040600cf81958033e117e00cf81aa8033e070a00cf84648033e0c8e00cf81368033e11b200cf82dc82332018702950061c0a6406ad00ad810a802b6043203548055c23fc015708f50055c2394015708d30055c231c015708bb0055c216c015708630055c21ac015708710055c1f5c015708870055c223c0157089b0055c000c0157043f0055c22b4015708af0055c22dc0157089f0055c230c015708930055c2344015708890055c238c015707db0055c23c4015708730055c24040157086d0055c23e4015708650055c0b940157085f0055c0e1c015703330055c126c10b1) (ReplayFast.packedGroup 4 0x885004cc1f6c01330873004cc21bc0133086d004cc21940133085f004cc217401330855004cc213c0133084d004cc211c01330845004cc20f401330833004cc20ac01330659004cc0354013304e1004cc138c013304e5004cc139c0133063f004cc04d401330881004cc035c01330317004cc0c7401330395004cc0e1c01330383004cc0ccc01330859004cc1314013304c7004cc12fc01330849004cc208c01330869004cc03ac01330119004cc034c013300e1004cc026402090135832d804d60cb201358234804d6087e01358237804d60a1a01358289804d60a2a0135828b804d60a3201358445804d6112e0135823c804d603d601358420804d6058201358189804d6072a013581c1804d604be0135812c804d60b6608cc8098c196c026306590098c058c0263016b0098c22040263050d044b4035606d600d581ee80356113600d584478035601ea00d5840f80356104e00d5841880356107200d5842180356109600d584298035610b600d584318035610d600d58438803560fae00d5844380356110600d5844680356113a00d5807c803560ff600d5844880356110a00d583ed8035610e600d584378035610da00d584328035610ba00d5842b8035610aa00d5842780356109a00d5842280356107a00d5841980356105200d58410803560cb200d581728035605ea00d5806e80356064600d581948035606d200d581ca8035601aa01318440804c6030a013180c3804c6021a0131807f804c60666))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d7004cc220c0133088d004cc2264013308a9004cc01bc0133054f004cc0a4401330561004cc195c01330655004cc033c0133089b004cc223c01330887004cc227401330131004cc22c4013308b9004cc230c013308d1004cc238c013308f1004cc23ec01330909004cc243401330917004cc241c0133091f004cc249c0133092b004cc24c401330925004cc24b4013303cf004cc0bd40133036b004cc0b9401330561004cc226c0133088f004cc03d40133081f004cc209c01330831004cc20e401330843004cc212c01330853004cc216c01330863004cc21ac01330871004cc1f5c01330887004cc220c0133088d004cc227401330131004cc22c4013308b9004cc230c013308d5004cc22440133) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x71004cc23d4013308e5004cc1724013300f5004cc207c01330827004cc20c401330839004cc210c0133084b004cc214c0133085b004cc218c0133086b004cc21c40133) (ReplayFast.packedGroup 0 0x13307e7004cc1f7c01330933004cc246c0133))))))
def a5 : List (Nat × Nat) := [(55,0x71c3820fe07e03e01e40f007503981c80da), (56,0x1cbc1e40ea), (66,0x1d08c1626713289544922340be03f01e80ea05e02e014607d03d01e40e2041), (73,0x98046822c10e05f02e00fc078036c19e0c105e81f40f407903881b80d8041), (76,0x139899c4ca2550e387041fc0fc07c03c81e00ea07303900f206b), (85,0x1d08c16267132895449217c07e03d01d40bc05c028c10007d03d01e40e203c), (86,0x5e01f008003c81d80aa038), (97,0x5e01f008003c81d80ca038), (107,0xb803c010007103701b0092047), (109,0x4c022c0a603b01b60d806803301820bc05181f40d8050026812808202c), (110,0x35719c438e17007e03c01d40e405e028c10007903881b80d8041), (121,0xfa07a02f81780b805181f408203d), (122,0xafc0a3), (124,0x127092038e007), (133,0x357899c1f00f20720350146078), (134,0x6340bc03e01e80c105e028c10007f03c81a00b0034), (152,0x127092038e057), (154,0x26012709304501c708003f01e00c905c02c01460a004001f40f407903881b80d803c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5832c8029601ea00a5840f80296104e00a5841880296107200a5842180296109600a584298029610b600a584318029610d600a58438802960fae00a581ca80296072e00a5805280386062200e1817d803860efe00e1828680386110200e1844380386111e00e1844d80386115a00e1845e80386116200e1810f80386045603588052c0f3c014b02990052c0a54014b00030052c11a4014b00e70052c03b4014b01330052c1cbc014b06fb0052c0d5c014b033d0052c1d6c014b04d30052c12ac0945009983f38026600de009982a7802660522009982b0802660cae0099832a802660b920099807a80266103e009984138026610620099841c802661086009984258026610a60099842d8026610c6009984358026610e2009983eb80266013200a584518029603ea00a580fc80296042a00a5810b80296043200a583c8802960f3600a583cf80296116200a5848980296079e00a5848d80296121600a580528038611d200e1806e80386113600e1845380386117200e184618038611a200e184718038611e200e184808038611f200e181b58038605ea00e1817280386071200e181c580386071a00e181ca80386072e00e180968038600ea00e181888038602660350803ac1e4400eb02f5003ac195400eb03cf003ac195c00eb0469003ac10fc00eb02c1003ac0b0c00eb06f5003ac04d400eb0475003ac11c400eb0635003ac122c00eb048f003ac101c00eb030f003ac1ca400eb070f003ac1a5400eb011f003ac034400eb00e1003ac01d401c90135810c804d6042a0135831d804d60956013581aa804d6067a07568096c0f3c025b02190096c0854025b00030096c10fc025b01150096c04b4026b010f009ac0d44026b0741009ac0b04026b049b009ac12bc0de900dd80a480376028600dd844180376111e00dd844880376110e00dd84458037608de08808052c1954014b07910052c0f3c014b079f0052c1e6c014b02190052c085c014b02150052c195c014b065b0052c1964014b03d70052c0a84014b02a70052c0aac014b016d0052c0d64014b077b0052c0da4014b03970052c0efc014b050d0052c1414014b00a5006ec035401bb0311006ec0bb401bb02ef006ec036c01bb0385006ec0494074500db83878036e0cae00db832a8036e000600db82358036e087e00db81b88036e06de00db83b48036e098200db825d8036e09b6047e806ac195c01ab0655006ac04bc01ab030901c0402960f2200a5823580296087e00a5818980296061a00a581768029605de00a580778029601e200a58387802960d2a00a58211811f2013307e7004cc01bc01330561004cc196c01330659004cc1724013300f5004cc207c01330827004cc20c401330839004cc210c0133084b004cc214c0133085b004cc218c0133086b004cc21c4013307d7004cc220c0133088d004cc0264014b08e90052c09ec014b027d0052c0594014b016d0052c05c4014b08f90052c244c014b08b10052c246c014b090b0052c2404014b08ef0052c2394014b08d30052c231c014b08bd0052c22b4014b089b0052c2274014b088f0052c225c014b08870052c14341101009983f3802660b920099807a80266103e009984138026610620099841c802661086009984258026610a60099842d8026610c6009984358026610e2009983eb8026600de009982b080266019e009984618026611a2009984718026600e20099847a8026611ca0099846980266118e0099846a8026611e20099804c8029611f200a5848080296121600a5848d80296122600a583df802960f8200a580528035603fe00d5845680356117a08b0804cc0a04013300990489402960fd200a583f3802960caa00a581e580296113600a5844780296110a00a583ed8029610e600a584368029610ca00a5842e8029610aa00a5842680296108a00a5841e80296106600a5841480296104200a5807a80296103e00a5841380296106200a5841c80296108600a584278029607ba00a584258029610a600a5842d8029610c600a584358029610e200a583eb80296110600a5844680296113a00a584438029601f200a583fd802960a9e00a5832b802960cb200a5823580296087e00a580008029607c200a581eb80296121600a5848880296123600a5848380296122600a5810380296065600a5819680296065e00a5833f80296102600a583fb80296103600a583fc80296102200a5840080296101600a584018029601aa00a5828280296110200a580c180296030a00a580c380296031200a581ac8029606b600a581b480296072e00a5806d8029605da00a5817780296109200a5806e8029608fa00a5830f80296084a00a58211802960daa00a5834d8029601de00a58052801da01bb0635006ec122401bb030d006ec0bf40e6500db832b8036e0caa00db81858036e025e0386806ac195401ab03cb006ac03d401ab081f006ac209c01ab0831006ac20e401ab0843006ac226c01ab088f006ac221401ab07db006ac21cc01ab086d006ac219401ab085d006ac215401ab084f006ac212c01ab0853006ac216c01ab0863006ac21ac01ab0871006ac1f5c01ab0883006ac224401ab088d006ac227401ab0657006ac196c01ab0659006ac11bc01ab050d006ac144c01ab0515006ac222c01ab0897006ac067401ab02eb006ac07ac01ab02fb006ac182401ab00d5006dc037401b70323006dc0e5401b700db009ac0444070d00d5807a80356103e00d5841380356106200d5841c80356108600d584258035610a600d5842d8035610c600d584358035610e200d583eb80356110600d5844d80356112200d5823780356111600d58175803560caa00d581e580356111e00d58442803560fb600d584398035610da00d584328035610ba00d5842a80356109a00d5842380356111a00d5844e803560cae00d582708035609c600d582728035609ce00d5831f804d2019f08830067c2234019f08990067c22a4019f08b70067c22e4019f08ad0067c22c4019f089b0067c2274019f088f0067c221c0261) (ReplayFast.packedGroup 3 0xa5846980296118e00a58052804f601c2013d809b804f61136013d8456804f6117a013d8458804f6043e013d8112804f60456013d81a8804f606d2013d81df804f6027a017f8092805fe0252017f81c3805fe07360310809ec1ecc027b0657009ec1954027b0003009ec11ac027b0469009ec0e84027b039d009ec0dc4027b036f009ec0bf4027b02ff009ec1dbc027b072f009ec133c027b0485009ec138c0975013780a5804de028a01378441804de111e01378448804de110e01378445804de08de08808070c000c01c304690070c10fc01c300fd0070c03fc01c301030070c1d6c01c307470070c128c01c304d7024d402960f5600a581e780296053200a5814b80296052a00a580a2802960cb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99841880266107200998421802661096009984298026610b6009984318026610d600998438802660fae0099804c8029611b600a580a78029604e600a5813a8029604ee00a5814a80296052e00a5814c802960f5600a583d8802960f6600a584518029611d200a5847c80296122600a581e780296123600a5848580296120200a584788029611c2) (ReplayFast.packedGroup 1 0x2660fce00998037802660ac200998054802660a9e00998148802660cae0099832a802660cb2009982e48026601ea0099840f80266104e))))
def a6 : List (Nat × Nat) := [(58,0x7042f017009704b01f00f005181fc0f206c03581a40aa03c), (76,0x71c3820fe07e03e01e40f007503981c8079), (103,0x6d8338895438e0d6), (106,0x38217c07e02000fa07403881700a2031), (109,0xe083b014607f03e81ec0aa02c), (110,0x1a68ce2055), (112,0x7b03d01820a303c8194082039), (150,0x5e01f00f4060828c0fa079038815408203d), (154,0x2f00f806082e41520a304001fc0f2055), (155,0x1a68ce2065)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99813a8026604ee0099814a80266052e0099814c802660f1e009983d5802660f5e009983d8802660f660099809b802661146009984748026611f200998489802660522009981e28026611360099848d80266062600998456802661216009981b480266072a0099845b802661202009984788026611c20099846980266118e0099846480266117a0099804c80296116200a582b080296117e00a581b680296047e0388804cc1ecc013307af004cc0a6401330295004cc082c0133033b004cc02a4013300e101ab401be0fce006f82e4801be01ea006f840f801be104e006f8418801be1072006f8421801be1096006f8429801be10b6006f8431801be10d6006f8438801be0fae006f8000801be0cb2006f832d801be00de00998334802660cba0099832f80266013200a5846d80296029e00a581398029604ea00a5813b802960f1e00a5809b80296114600a584748029611f200a5848980296113600a5848d80296115a00a5848580296116e00a584808029611e200a584708029611a600a5846380296119200a5845e80296014a013d82b5804f61162013d8298804f602d6077e8052c1584014b05110052c22fc014b01af03bf402660fce0099807a80266103e009984138026610620099841c802661086009984258026610a60099842d8026610c6009984358026610e2009983eb80266013200a580a78029604e600a5813a8029604ee00a583c780296026e00a584518029611d200a5847c80296122600a5844d80296123600a5845680296121600a5845b80296120200a584618029611e200a5847182342013307e7004cc197c0133065d004cc196c01330659004cc03d40133081f004cc209c01330831004cc20e401330843004cc212c01330853004cc216c01330863004cc21ac01330871004cc1f5c01330883004cc00040133002f004cc01c4013300990052c0294027b08e9009ec23d4027b08e5009ec234c027b013d00adc15ac02b7015b00afc13ec02bf079500afc19e402bf06b100afc244c02bf091b00afc242c02bf015f00b1c22dc02c708ab00b1c227c02c7016100b1c0a1c02c701a700b1c222c02c7089100b1c225402c7089b00b1c228402c7088700b1c229c02c7013100b1c22e411610161809f80586051a01618147805860526016180b08058e0412016380b98058e02c601658012805960352015480b0c04fc02c3028f00b0c0a3402c301a300b0c06e402c3015500b0c059c0049015f832f8057e0cba015f84618057e1192015f84688057e117e015f84718057e036e015f84788057e120208f8809ec1f9c027b0071009ec23d4027b08e5009ec234c027b08c7009ec22ec027b0659009ec196c027b00a5009ec197c027b065d009ec03d4027b081f009ec209c027b0831009ec20e4027b0843009ec212c027b0853009ec216c027b0863009ec21ac027b0871009ec1f5c027b0883009ec153c027b052f009ec14c4027b013d00afc228c02bf00cf00afc230c02bf08d100afc238c02bf015f00b0c22bc02c308f100b0c22b402c308bd00b0c22c402c301ff00b0c05ac02c3091300b0c225c02c3091b00b0c228402c3090b00b0c224402c3090100b0c222c02c301a7047c4057e0cba015f832f8057e0a62015f82978057e111a015f844d8057e113a015f84488057e112e015f80cf8222a027b013f009ec00bc027b0151009ec07e4027b01fb009ec1dec027b016f009ec06d4027b01b3009ec0094027b028d0143402960fce00a5832f802960cba00a5807a80296103e00a5841380296106200a5841c80296108600a584258029610a600a5842d8029610c600a584358029610e200a583eb80296110600a584468029604f600a5813e8029602ca00a580b68029602e200a5847c80296122600a5845880296123600a5848580296120200a584778029611ca00a5846980296118e00a5845e80296014a013d82a7804f60a62013d83bd804f6112e013d8451804f6115a089c8052c231c014b08bd0052c22ac014b089f0052c197c014b065d0052c03d4014b081f0052c209c014b08310052c20e4014b08430052c212c014b08530052c216c014b08630052c21ac014b08710052c1f5c014b00010052c15ac014b04f50052c13ec014b08810052c221c014b088f0052c2254014b089b0052c222c014b08a70052c068c014b08b90052c2324117d0099809f8026607c200998017802660416009982b0802660a220099829b8026602b20099804c8029602ea00a5813e8029602ca00a580b6802960ef600a5833b802960d5e00a580aa8029602be00a5810880296004a00a580dc80822013307e7004cc144401330561004cc1534013300f5004cc207c01330827004cc20c401330839004cc210c0133084b004cc214c0133085b004cc218c0133086b004cc21c4013307d7004cc220c0133088d004cc01c4013308e9004cc23d4013308e5004cc234c013300990052c1dec014b07830052c225c014b08a30052c244c014b089d0052c246c014b08ad0052c242c014b08b70052c230c014b08c90052c2344014b08bf0052c238c014b01b70052c23c4014b0901047c40266027e00998287802660ac2009982a68026601ea0099840f80266104e0099841880266107200998421802661096009984298026610b6009984318026610d600998438802660fae009980178026602de009980b080266036a009980d980266035e0099844080266117e009984438026611920099844780266116e0099844d80266115a009984518026602a2009980fc8026603f60099814380266051a00248037c1f8c00df05c90037c03d400df081f0037c209c00df08310037c20e400df08430037c212c00df08530037c216c00df08630037c21ac00df08710037c1f5c00df006f004cc153c01330561004cc0264014b091d0052c1ebc014b07970052c1ef4014b09230052c236c014b08a30052c244c014b09170052c033c014b09090052c230c014b08fb0052c2344014b08e30052c23ac014b08f10052c23f4014b08e90052c09ec11f1) (ReplayFast.packedGroup 3 0x90100adc242402b708f900adc245c02b702d100adc247c02b7038700adc24ac1249013d816d804f60496013d847c804f6117e013d8480804f6118a013d8478804f611c608d08096c195c025b06550096c085c025b079b0096c04b4027b0381009ec0e14027b02ed009ec0bbc01b500e1844180386111a00e1844c80386114e00e1845480386113600e1806e8228a014b06570052c1954014b03570052c049c0739009983f38026600de00998333802660cc6009983308026603ce009980ee802660cca0099832b802660caa009982e48026601ea0099840f80266104e0099841880266107200998421802661096009984298026610b6009984318026610d600998438802660fae009980a78026604e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15f81de8057e014a015f81968057e0672015f819e8057e067e015f84898057e11d2015f848d8057e1216015f809e8057e073e015f80908057e0246015f80928057e02b6015f84788057e11c6015f84688057e118a015f845f8057e047e015f81c28057e0ec6015f83738057e088a049e80adc1f9c02b707df00adc246c02b7090b00adc23ec02b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15f84258057e10a6015f842d8057e10c6015f84358057e10e2015f83eb8057e0a9a015f80708057e1166015f82b08057e0cae015f832a8057e0006015f82348057e072a) (ReplayFast.packedGroup 0 0x57e0fce015f807a8057e103e015f84138057e1062015f841c8057e1086))))))
def a7 : List (Nat × Nat) := [(55,0x1c707f03f01f00f207803a81cc0e4), (76,0x1fc0fc07c03c81e00ea07303900ca04b), (82,0x1c10bf05e01fc0f804001fc0f207603a01b80d005e), (112,0x1b08ce20d4), (150,0x1c10be05e01f80f807a028c10007f03c81d00e2055), (158,0x3a11b5c4ce26507503680f604b), (173,0xe5a2730be03f01d408003d01d009603c), (175,0x13287042f017107f03f01f00f207503981ae0a304001fc0f207403701a00bc04b), (176,0x58c1960c703901900a804b0238088024004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x667003dc198c00f70661003dc079c00f701e5003dc077400f701e9003dc199400f70657003dc195400f705c9003dc01c400f7015f003dc0acc00f702bf003dc0b0400f702c3003dc23a400f708f5003dc239400f708d3003dc05fc00f700df003dc01ec015704d90055c13840157006f0055c199c015706610055c0264015708db0055c15840157015f0055c0acc015708e90055c0684015708b70055c1724015702bf0055c0b04015700710055c23d4015708e50055c234c015700df0055c198c015701e50055c079c015700f50055c207c015708270055c20c4015708390055c210c0157084b0055c214c0157085b0055c218c0157086b0055c21c4015707d70055c1534015700e10055c22cc015706650055c1954015706570055c0d7c015702c30055c05fc0157016d0055c0ef4015702910055c0774015701e90055c220c015700ab009ac13a4026b013500d1c228c0347018100d1c22b40347089b00d1c223c0347089100d1c221c0347088b00d1c11bc110101a183f38068600e201a1847a8068611ca01a1846980686118601a184648068611a201a1845f8068611c601a1810180686035601a1847880686122601a1847c80686120201a1848d8242a0303046b00c0c10fc0303015900c0c072c0303030f00c0c1824030300e700c0c03ac030300ef00c0c11fc02cd00df84638037e117600df82b08037e0a9a00df807a8037e103e00df84138037e106200df841c8037e0dea00df84208037e114600df84238037e115e00df84268037e113e00df842a8037e112600df842e8037e10ca00df84368037e10e600df83ed8037e110a00df84448037e111e00df844a8037e110200df844d8037e08de00df84568037e111600df845b8037e033200df8464822fa015707e70055c1584015700f50055c207c015708270055c20c4015708390055c210c0157084b0055c214c0157085b0055c218c0157086b0055c21c4015707d70055c1534015700e10055c22cc0157016d0055c0f04015700710055c23a4015708f50055c2394015708d30055c231c015708bb0055c0d7c0157007b0055c1bd4015706ff0055c1c0c015708410055c228c015709130055c03cc015708470055c22bc0157091b0055c21340157089f0055c242c015708550055c04f40157085d0055c02ac01bf0865006fc220401bf086d006fc11bc01bf0873006fc1f6c01bf0885006fc225401bf088b006fc0bac01bf01c901c1401ee0ac2007b807a801ee103e007b8413801ee1062007b841c801ee1086007b8425801ee10a6007b842d801ee10c6007b8435801ee10e2007b83eb801ee0a9a007b8070801ee1166007b80b6801ee077a007b81d6801ee074e007b8234801ee087e007b823a801ee08e2007b831a801ee0916007b8247801ee080e007b830e801ee0302007b8072801ee061e007b816f801ee0396007b80cf801ee05da007b806f801ee00f6069e80cfc00bc033f070f00cfc1c64033f066f00cfc0a1c033f028f00aa405b60fce016d80b68067e073e019f84858067e065e019f848d8244a030307e700c0c03d40303081f00c0c209c0303083100c0c20e40303084300c0c212c0303085300c0c216c0303086300c0c21ac0303087100c0c1f5c0303054d00c0c0384030308b300c0c15840303073300c0c1cdc0303070700c0c244c030302ed00c0c246c0303030f00c0c242c030303bd00b6405fe0006017f8235805fe08d2017f821f805fe0232017f808e805fe023e017f8090805fe0246017f80b9805fe0976017f83a9805fe0e4a017f8378805fe0916017f8255811d202e7046b00b9c11a402e7043f00b9c138402e704e300b9c11d402e706ed00b9c1b6c02e7043302434057e0fce015f82e48057e01ea015f840f8057e104e015f84188057e1072015f84218057e1096015f84298057e10b6015f84318057e10d6015f84388057e0fae015f82a68057e01c2015f84598057e0ac2015f81af8057e0522015f804c8057e11b6015f80378057e0cce015f83318057e0cc2015f80f38057e03ca015f80ee8057e0cca015f832b8057e0caa015f80018057e08d2015f80af805ce065601738489805ce123601738485805ce02d6017381de805ce02da0173808c805ce023a01738090805ce0246017380b8805ce09c2017380b9805fe0666017f80ba805fe097e017f83a9805fe0dbe017f82228129202eb000300bac11a402eb073b00bac1b7402eb04450252405ce000601738234805ce0ec601738373805ce088a04a480b8c000c02e3046b00b8c05bc02e304bb00b8c1cf402e3033303bb405be0006016f8235805be087e016f831b805be0936016f826c805be0952016f825d81d4a02db039f00b6c0e7402db013d00b6c0ce411d1016b8001805ae08d6016b821f805ae0626016b8186805ae0c9a016b8071805ae01ce016b8077805ae01e2016b80b2805ae08fe016b838e805ae02ce016b8199805ae09b2016b824d81c2202cb046b00b2c11a402cb04d700b2c059c02cb04c500b2c059402d7033300b5c1cdc02d7069f00b5c10c4090d016782358059e08d2016783838059e0d16016782188121a02cb046b00b2c11a402cb072100b2c1a3402cb043102434058e0626016381868058e0c9a016380718058e01e2016384248058e098a026280afc1f9c02bf05c900afc03d402bf081f00afc209c02bf083100afc20e402bf084300afc212c02bf085300afc216c02bf086300afc21ac02bf087100afc1f5c02bf054d00afc038402bf08b300afc158402bf009900afc236c02bf006f00afc199c02bf066300afc198402bf01e700afc079402bf01dd00afc199402bf065700afc195402bf002f00afc057c02c7031300b1c0c3402c7064d00b1c038c02c701cb00b1c0b4402c7012900b1c04bc02c7013300b1c23e402c7035700b1c0cb402c7033900b1c244c02c708e900b1c0a1c02c7091b00b1c0bcc02c7090b00b1c0bc402c7013d00b1c240402c7039f00b1c23c402c703c100b1c238c02c7038500b1c234402c7023f00b1c2314117d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7b832b801ee0caa007b8441801ee08d2007b821f801ee0002007b81f0801ee07ba007b81eb801ee00f600df84968037e0d0a00df835c8037e0f3e00df83e08037e0f8e00df84988037e0fee00df84098037e114600df84898037e124e00df83fc8037e123e00df848b8037e121200df80558037e11d200df813d8037e056600df847c8037e11fa00df84758037e11c600df84688037e118600df84628037e116e00df845f8037e115a00df81258037e035a00df80cc8037e047e00df844d8037e100600df84478037e112200df84428037e110e00df84458037e0fb600df82378037e10e600df84408037e0be600df84368037e10ca00df842e8037e10aa00df84268037e108a00df841e8037e106600df84148037e104200df840d8037e102200df84058037e100200df83fd8037e01be00f3809a803ce0c5e00f3823a803ce0c6a00f3826d803ce09c600f38247803ce061a00f380798057e0e3e015f81ca8057e05da0382809ac0acc026b0705009ac0404026b00ed009ac0144026b00bd009ac0c34026b031500644037e056600df831d8037e01be01358382804d601da01358028804d6017a01358186804d6062a00c8806fc18ec01bf04b5006fc12bc01bf06c9006fc1d4401bf023b006fc0ccc06a100ab847d802ae118200ab8467802ae11be00ab8476802ae11e200ab847e802ae11c600ab847c802ae11a200ab80d5802ae118a08be803dc158400f7035f003dc026400f708db003dc01bc00f7) (ReplayFast.packedGroup 2 0x7b8499801ee0b92007b807a801ee103e007b8413801ee1062007b841c801ee1086007b8425801ee10a6007b842d801ee10c6007b8435801ee10e2007b83eb801ee0a9a007b8070801ee1166007b82b0801ee06be007b8148801ee0132007b846d801ee00de007b8333801ee0cc6007b8330801ee03ce007b80ee801ee0cca))))
def a8 : List (Nat × Nat) := [(61,0x2f00fe07e03e01e40f007503981c80d704001e40e204b), (85,0x3a01b5c4ce265075036809e04b), (177,0x11605c01e00c105a828c10007103701a00a0041), (178,0x7e033c1820bd058028c0f207502080b8058010), (179,0x6782f81600ac05180b8058010), (181,0x5c01f80f4078033c1820a304001e40ea07103701a00a0041), (182,0x1b5c4ca17e07f03c81d40e606d02000fe079037017809603e), (183,0xfa07a03041780b50518104074036), (184,0x7e03e81e80c105f02f014607903a8104074036), (185,0x1d00cf06082f817a0a302080b805001e), (186,0x6b82f81700b405180d806801e), (191,0xfa074033c1820a303f810407e028), (192,0x17007e03c01d40e406782f81780b005182000e206e0280134096041), (207,0x56028c0d4066032013009002c), (208,0x36c899c4ca0f2075036809e04b)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a382478068e04c601a38270811d2033302bf00ccc03d40333081f00ccc209c0333083100ccc20e40333084300ccc212c0333085300ccc216c0333086300ccc21ac0333087100ccc1f5c0333088300ccc11ac0333043f00ccc039c033300eb00ccc03bc033300f100ccc04bc0333013300ccc0c1c0333016d00ccc02b4033308a300ccc22b40333089b00ccc223c0333089100ccc22140333088700ccc1f6c0333088100ccc21cc0333046f00ccc21b40333060900ccc222c0333086500ccc07240333085d00ccc0e040333085500ccc05940333084f00ccc11fc1091016d83f3805b6065a016d81a6805b61226016d81c3805b61236016d816d805b61216016d8480823e202bf07e700afc0efc02bf03bd00afc0c4c02bf030d00afc05ac02bf02d100afc04cc02bf08f900afc0d5c02bf090100afc0cb402bf090b00afc246c122500e383ef8038e013200e3846d8038e0b9200e3807a8038e103e00e384138038e106200e3841c8038e108600e384258038e10a600e3842d8038e10c600e384358038e10e200e383eb8038e00de00e383338038e0cc200e3806f8038e11a200e384718038e11d600e380558038e00f600e380548038e0cc600e380f38038e03ca00e380ee8038e0cca00e3832b8038e0caa00e3813d8038e04fa00e381598038e11f200e384898038e11fa00e384848038e026a00e3848b8038e067200e3848f8038e125600e384928038e01c6015f81488057e01e6015f81de8057e077e015f81868057e02d6015f809980d5a01e706570079c195401e700030079c11a401e703a50079c0e7401e703710079c0dbc01e7011d0079c048c01e701290079c0c3401e703690079c029401e701710079c0ccc01e704e10079c128c01e707530079c12fc0e7500e380558038e01ea00e3840f8038e104e00e384188038e107200e384218038e109600e384298038e10b600e384318038e10d600e384388038e0fae00e384418038e111a00e3844c8038e114a00e3845a8038e0a9e00e3824e8038e01fe00e381998038e06ae00e381b48038e077e00e381868038e0252016c806fc220c01bf088d006fc226401bf08a5006fc22d401bf08c3006fc231401bf08b9006fc229c01bf00e1006fc226c01bf04fb006fc153c01bf0891006fc22fc01bf01990445402ae0fc600ab807a802ae103e00ab8413802ae106200ab841c802ae108600ab8425802ae10a600ab842d802ae10c600ab8435802ae10e200ab83eb802ae123a00ab83cc802ae0f7a00ab8491802ae01c200ab8489802ae117200ab848b802ae118600ab8484802ae11a200ab847d802ae11c600ab8475802ae11e200ab847e802ae11d200ab813d823e200f707e3003dc026400f708db003dc01bc00f70667003dc198c00f70661003dc079c00f701e5003dc077400f70665003dc195400f705c9003dc03d400f7081f003dc209c00f70831003dc20e400f70843003dc212c00f70853003dc216c00f70863003dc21ac00f70871003dc1f5c00f70883003dc11ac00f7043f003dc153400f70561003dc038400f708b3003dc01ec015707c30055c2474015707970055c1edc015707bd0055c0f34015709230055c228c015709130055c245c015709090055c02ac01bf08e9006fc09ec01bf08f9006fc23f401bf08eb006fc238c01bf08d1006fc230c01bf08c5006fc22dc01bf08bf006fc22b401bf024b006fc066401bf089b006fc223c01bf0891006fc221c01bf088b006fc11bc01bf0881006fc0ad401bf00df0071c0ef401c703130071c0c3401c7064d0071c038c01e700ef0079c03c401e7071b0079c1a7401e70423023e4037e0f8a00df80018037e08d200df81d28037e073e00df81a38037e069200df80908037e024600df83b08037e093e00df822281b9200f7006f003dc199400f70655003dc172400f7007b006fc0f1c01bf03cf03dd401ee0b92007b807a801ee103e007b8413801ee1062007b841c801ee1086007b8425801ee10a6007b842d801ee10c6007b8435801ee10e2007b83eb801ee0a9a007b8070801ee1166007b82b0801ee06be007b804c801ee11b6007b8037801ee0cce007b8331801ee0cc2007b80f3801ee03ca007b80ee801ee03c6007b8332801ee0cae007b832a801ee01be007b803d803ce06d200f381df803ce01e6015f81598057e0582015f81618057e11d2015f80558057e1212015f809a8057e02fe016c809ac24cc026b092d009ac1f04026b0931009ac244c026b0927009ac247c122d00f3807a803ce103e00f38413803ce106200f3841c803ce108600f38425803ce10a600f3842d803ce10c600f38435803ce10e200f383eb803ce0a9a00f38070803ce116600f382b0803ce08d600f38234803ce062600f38186803ce0c9a00f38071803ce01ce00f38077803ce01e200f38094803ce02da00f3838f803ce0e7200f38350803ce04c600f38218803ce09ae0486806fc1f9c01bf05c9006fc03d401bf081f006fc209c01bf0831006fc20e401bf0843006fc212c01bf0853006fc216c01bf0863006fc21ac01bf0871006fc1f5c01bf054d006fc038401bf08b3006fc158401bf0883006fc11a401bf043f006fc000401bf03e1006fc0f7401bf03d7006fc1ed401bf07bb006fc241c01bf067d006fc1acc01bf0791006fc244c01bf07f7006fc204c01bf08a3006fc246c01bf07f9006fc243401bf00ab006fc23a401bf027b006fc0ce401bf08f9006fc23f401bf08eb006fc238c01bf08d1006fc230c01bf08c5006fc22dc01bf08bf006fc22b401bf024b006fc06b401bf0199006fc226c01bf03a5006fc200c01bf088f006fc224401bf03b9006fc221401bf0887006fc222c01bf07db006fc11bc01bf0873006fc220401bf086d006fc0aec01bf0865006fc0ac401bf05f3006fc217401bf0855006fc213401bf0845006fc20f401bf0833006fc20a401bf0821006fc206c01bf0811006fc202c01bf0801006fc1fec01bf00bf006fc030401bf00bd006fc1cc401bf075d006fc1bf401bf048b006fc12ac08e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15b848d8056e1216015b84808056e11f2015b81b58056e05a2015b81d28056e073e015b808c8056e024a015b80948056e061e015b81b48056e072a015b80ad805b602da01a5810c80696066601a581a780696114601a5845680696113601a5844780696110a01a583ed8069610e601a584368069610de01a5843280696021a01a584348069610be01a5825f82162034707df00d1c2494034707bf00d1c24ac0347091300d1c247c122d019983f3806660522019980af8066605860199816080666057e019981e080666077e019981de8066608d20199821f80666033201a381878068e0c9a01a380e58068e05a201a381768068e033e01a3847c8068e120201a384858068e123601a384898068e0dfe) (ReplayFast.packedGroup 2 0xadc23ec02b7090900adc068c02b7013500adc0a4402b7019900adc056c02db091300b6c0cb402db032f01d24056e0fce015b847d8056e1212015b80d18056e026a015b807a8056e103e015b84138056e1062015b841c8056e1086015b84258056e10a6015b842d8056e10c6))))
def a9 : List (Nat × Nat) := [(61,0x1fc0fc07c03c81e00ea07303901ae04b), (85,0x132895c1f00f20750398146078), (111,0x6ec338895c09e04b), (113,0x25707f03f01f00f207803a81cc0e404001c40ce04b), (121,0x7042fc0fe07e03e01ec0f4078028c10007f03e81e40ec07103701a00bc050), (154,0x75507f03c814607e), (173,0x1cb4d880fe07e03e01e40f007503901a80cf060828c10007903881b80cc06402f0140096041), (175,0x1cb42fe0fc07c03d01e40f0075033c1820a304001e40e206e0340140096041), (209,0x75507e03c814607c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8630042c21ac010b08710042c1f5c010b08830042c11a4010b043f0042c0214011b046f0046c222c011b08910046c2254011b089b0046c2214011b010b0046c22b4011b07db0046c22dc011b08730046c230c011b086d0046c2344011b08650046c238c011b085d0046c23c4011b08550046c2404011b015f0046c2134011b08f90046c0b04011b02c30046c211c011b02d10046c2104011b030f0046c03c408e9008583f18021601ea0085840f80216104e0085841880216107200858421802161096008584298021610b6008584318021610d600858438802160fae008580708021611660085846080216119e0085846f8021611da008581de8021603fe008584898021608d20085821f80216010a008d848e802360216008d8491802361136008d848b80236111e008d848480236110e008d847e802361102008d847c8023605a2008d818980236061e008d816280236058e008d80788023608ea07008042c1f9c010b01f50042c228c010b00710042c23d4010b08e50042c234c010b08c70042c22ec010b08af0042c227c010b08930042c0a44010b03c10042c0ef4010b01ff0042c244c010b091b0042c242c010b00f50042c207c010b08270042c20c4010b08390042c210c010b084b0042c214c010b085b0042c218c010b086b0042c21c4010b07d70042c0cec010b008b0042c2204010b08870042c2224010b088f0042c1f6c010b089b0042c21cc010b01130042c22b4010b086d0042c22dc010b08650042c230c010b085d0042c217c010b08d10042c2354010b08550042c238c010b084d0042c213c010b08f10042c2114010b09010042c20f4010b08f90042c20cc010b036b0042c0b44010b082b0042c024c0109008b81df8022e077a008b815f8022e046a008b80b580d62010f07e70043c01ec010f00df0043c22c4010f01ff0043c244c010f091b0043c1724010f00010043c0804010f08130043c07d4010f00a90043c0264010f08db0043c01bc010f06670043c198c010f06610043c079c010f01e50043c078c010f06650043c195c010f06550043c03d4010f081f0043c209c010f08310043c20e4010f08430043c212c010f08530043c216c010f08630043c21ac010f08710043c1f5c010f08830043c000c010f04690043c0f84010f03dd0043c0f5c010f07b70043c1ee4010f07bb0043c241c010f067d0043c1e4c010f033b0043c0f2c010f090d0043c1fdc010f02910043c0384010f056b0043c228c010f08fb0043c1fe4010f08b30043c2304010f08cf0043c237c010f00e30043c0ebc010f03b50043c0efc010f03c10043c03ec010f08e90043c23b4010f08f10043c23f4010f08e30043c23e4010f08d10043c066c010f01b10043c230c010f08030043c22dc010f08ad0043c226c010f088f0043c2244010f08850043c221c010f088b0043c1f6c010f046f0043c21cc010f08810043c21b4010f02350043c2194010f02310043c2174010f08550043c2134010f08450043c20f4010f08330043c20a4010f08210043c206c010f08110043c202c010f08010043c1fec010f00870045c022c011b008d0081c1b14020706e30081c1d74020704ad0081c1354094500fb80fa803ee0f2600fb8451803ee0f6e00fb83dc803ee079600fb819d803ee000200fb8100803ee102600fb807a803ee103e00fb8413803ee106200fb841c803ee108600fb8425803ee10a600fb842d803ee10c600fb8435803ee10e200fb83eb803ee110600fb8001803ee08d200fb813d803ee11f200fb847e803ee11d600fb8471803ee11a200fb8461803ee116e00fb8456803ee113600fb8447803ee112200fb8442803ee110e00fb83ed803ee10e600fb8436803ee10ca00fb842e803ee10aa00fb8426803ee108a00fb841e803ee106600fb8414803ee104200fb840d803ee102200fb807d8040e1116010382378040e11020103815d8040e046a010381188040e06a6010383128040e01fa01038081804460942075c807dc0f5c01f7067d007dc1fdc01f707f9007dc1edc01f707b9007dc0f2c01f70003007dc11ac01f7043f007dc0f8401f703dd007dc056401f7019d007dc072401f701cb007dc200c01f70609007dc202c01f70801007dc1fec01f700fb0088c0e0c022301150088c043c022301110091c1d24024707170091c126c024704e9023f403ee0f6e00fb83dc803ee079600fb819d803ee000600fb8235803ee06e200fb81b7803ee0ee200fb8091803ee02b600fb825d803ee09b200fb8266803ee0eba00fb807d805b60182016d8046803da02b707b900adc18fc02b704bf00adc0e0402b7033303a44048e0006012382358048e0242012380918056e0dc6015b822d812da01c707bb0071c000c01c7046b0071c0e9401c7039d0071c0dc401c7036f0071c048401c701230071c1dc401c706e30071c116c096d00df83f38037e013200df846d8037e00de00df83338037e0cc200df82e48037e01ea00df840f8037e104e00df84188037e107200df84218037e109600df84298037e10b600df84318037e10d600df84388037e0fae00df806f8038e11a200e384718038e11d600e380718056e0f6a015b84838056e1226015b848d8056e121a015b847d8056e11fa015b84788056e11f2015b813d823a201c705c90071c026401c708db0071c02ac01c7006f0071c199401c706550071c0f3c01c707e70071c026401c708db0071c172401c700f50071c207c01c708270071c20c401c708390071c210c01c7084b0071c214c01c7085b0071c218c01c7086b0071c21c401c707d70071c01bc01c706670071c198401c700df0071c234401c708e30071c02ac01c706630071c079c01c701e50071c077401c706650071c195c01c706550071c220c01c700710071c038c02b708e900adc23d402b708f100adc239402b708d300adc231c02b708bd00adc056c02db04fb00b6c153c02db079500b6c068402db091300b6c22e402db091b00b6c229c02db090b00b6c226c02db090100b6c224402db08f900b6c066c1115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8e50049c234c012708c70049c22ec012708af0049c227c012708930049c0a44012703c10049c0ef4012701ff0049c244c0127091b0049c242c012700f50049c207c012708270049c20c4012708390049c210c0127084b0049c214c0127085b0049c218c0127086b0049c21c4012707d70049c0cec0127008b0049c2204012708870049c22240127088f0049c1f6c0127089b0049c21cc012701130049c22b40127086d0049c22dc012708650049c230c0127085d0049c217c012708d10049c2154012708e30049c2134012708f10049c211c012709010049c057c012708f90049c0b040127036b0049c0b44012708410049c0c3c012704af0049c04bc012708590049c0ccc070d008d807a80236103e008d8413802361062008d841c802361086008d84258023610a6008d842d8023610c6008d84358023610e2008d83eb802361106008d8445802361122008d844a802361136008d844280236115a008d83ed80236116e008d8439802361186008d84368023611a2008d84328023611c6008d842e8023611e2008d842a802361202008d84278023611f2008d816880236061e008d83048023601d6008d813182122010b07e70042c07d4010b08a30042c01c4010b08f50042c2394010b08d30042c231c010b08bb0042c22bc010b089f0042c0a44010b03bd0042c07fc010b09130042c246c010b090b0042c03d4010b081f0042c209c010b08310042c20e4010b08430042c212c010b08530042c216c010b) (ReplayFast.packedGroup 0 0x49c1f9c012701f50049c228c012700710049c23d40127))))
def a10 : List (Nat × Nat) := [(66,0x13389942fe0fc07c03c81e00ea072036c1a80cf06082e014608003f81c40dc0570280130096041), (67,0x1fc0fc07c03c81e00ea07303900e004b), (69,0x17f07e03e01e80f0067830414608003c81d80e206e02b8140092041), (70,0x74234e099c4ca2550b803f01e00ea07203301780b005182000e206e0280130096041), (73,0x13389942fe0fc07c03c81e00ea072035019e0c806082e414608003f81e40e206e02b8140096041), (111,0x4ae0fe07e03e01e40f007503981c804b), (113,0xbf03f81e00db05182000fa07603801b80bc041)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd8484802f611fa00bd8475802f611c600bd8468802f6118600bd845b802f6115a00bd844d802f6111e00bd8442802f60fb600bd8439802f610da00bd8432802f610ba00bd842a802f6109a00bd8422802f6107a00bd8419802f6105200bd8410802f6103600bd8408802f6101600bd8400802f60ff600bd805e802fe017e00c18060806060e0a0181839c806060eca018182558060609a604a28052c195c014b06550052c000c014b04690052c0294030303a500c0c0e740303064f00c0c194c0303064100c0c04640303011d00c0c03cc0303017100c0c1d8c030304e10251403c6000600f18235803c6000200f183e1803c60f8a00f183cc803c6068a00f182b5803c6074a00f181ce803c60ca600f181b7803c60c8200f18090803c60eea00f18372803c608b604b68065c192c019702b30065c0adc0197029f0065c1f14019703a50065c0e740197065300bf40216010e0085803d8021601be008584588021603fe008580fa80216013200858037802160cce00858331802160cc2008580f38021603ba00858332802160cae0085832a802160b920085823480216087e008581de802160782008580428032e033600cb80e58032e062600cb81878032e0c9600cb8065803c601e2018180c0806a601f601a98159806a608ea070080c0c072c0303030f00c0c04bc030300f100c0c03bc030300eb00c0c039c0303031300c0c032c0303064b00c0c244c0303019900c0c242c030308f900c0c2404030301c900c0c0504030308db00c0c1724030300f500c0c207c0303082700c0c20c40303083900c0c210c0303084b00c0c214c0303085b00c0c218c0303086b00c0c21c4030307d700c0c00bc030308e900c0c0a1c030308f100c0c0b2c030308e300c0c0b24030308d100c0c230c030308b700c0c06a4030300e100c0c228c030308b300c0c22b4030308c100c0c226c030308cf00c0c223c030308df00c0c2214030308ed00c0c1f6c030308fd00c0c21cc0303090900c0c21b40303086f00c0c04d4030301a300c0c21940303038300c0c0e040303085d00c0c0dbc0303016500c0c215c0303086900c0c0604035704cf0428406a60f3a01a9824e806a60666038080d3c24cc126101a583ef824aa034307e30491406660fce091a80b6c1fa41221015f83f68241202b707f1047b404fe0fea07f28005c002c0fdd013d830181faa0247060503f2404560c0e07e08088c18340fb1010b830781f520117046d01f140096027e00248042c1f9c010b03c10042c0efc010b00870042c01ec010b00df0042c22c4010b01ff0042c244c010b091b0042c242c010b01f50042c0264010b08db0042c01bc010b06670042c198c010b06610042c079c010b01dd0042c1994010b06570042c1954010b05c90042c03d4010b081f0042c209c010b08310042c20e4010b08430042c212c010b08530042c216c010b08630042c21ac010b08710042c1f5c010b08830042c00bc010b00850045c13ec0117054f0045c15c4011707990045c1e74011707a10045c19e40117049d0045c222c0117033b0045c03fc011703330045c043c011708910045c022c021703570085c226c021701550085c0acc021708a70085c0a3c021708e90085c22cc021702870085c04f4021702d101c3402160fce008581e080216077a008580438021600f60085806f802161162008580ff8021612260085848d802161216008580fa8021601320085846d8021600de00858333802160cc6008583308021603ce008580ee802160cca0085832b802160caa008582e48021601ea0085840f80216104e0085841880216107200858421802161096008584298021610b6008584318021610d600858438802160fae0085823480216087e008580008021601c2008582b580216114600858459802161182008584678021611be008580818021611d20085847680216010a010b83e28042e0f8e010b809a8042e1212010b847e8042e11f2010b81688042e05b6010b81898042e061e010b81608042e0586010b80788042e025e010b83828042e070e010b823a8042e095e010b819981d42020700f50081c207c020708270081c20c4020708390081c11a40207043f0081c09ec020708f90081c2404020708ef0081c2394020708d30081c231c020708bb0081c22bc0207089f0081c03ec020701030085c03b4021700f10085c02340217046f0085c222c021708950085c2214021707db0085c21cc0217086d0085c21940217085d0085c21540217084d0085c211c021708410085c11d402170525023b4023601e2008d80778023601da008d80758023608d2008d821f8023607ae008d828280236011a010b81838042e0216011182f98044608ea06ea8046c03c4011b03130046c0234022302b90088c135c0145010b82358042e08d2010b821f8042e0c9a010b81838042e08fa010b82f98042e0846010b823a81a22020704690081c10fc0207030f0081c0c34020702b30081c0adc020702b90081c1f0c020707010081c0bb4020704750081c123c0e3500fb8274803ee09b200fb8270803ee011a00fb8326803ee04c600fb8049803ee061a00fb8159803ee0f8600fb817681c6a012700e70049c03ac012700ef00b34023608d6008d8234802360626008d8187802360566008d80738023601de008d839a802360d3a008d82188121a010b07e70042c1f8c010b00f50042c207c010b08270042c20c4010b08390042c210c010b084b0042c214c010b085b0042c218c010b086b0042c21c4010b07d70042c0384010b08b30042c2304010b08cf0042c237c010b01f50042c228c010b03bd0042c07fc010b09130042c246c010b090b0042c11ac010b04690042c01c4010b08f50042c23b4010b08e50042c234c010b08c70042c22ec010b08af0042c227c010b00850046c13a4011b04d90046c1384011b008d0049c11bc01270093007dc247401f70923007dc245c01f70909007dc23f401f708f9007dc0b4401f7030f007dc039c01f700ef007dc1cd401f7069d007dc10c4090d) (ReplayFast.packedGroup 3 0xf5005fc207c017f0827005fc20c4017f0839005fc210c017f084b005fc214c017f085b005fc218c017f086b005fc21c4017f07d7005fc220c017f0003005fc11a4017f07a1005fc04d4017f08a3005fc2424017f0103005fc23f4017f0325005fc0da4017f08eb005fc238c017f08d1005fc230c017f08b7005fc22b4017f089b005fc223c017f0891005fc221c017f088b005fc11bc017f0881005fc08d4017f0353005fc08c4017f063b005fc03f4017f0625005fc12840ec900bd832b802f6000600bd8234802f607c200bd81ee802f607ae00bd80a6802f6033a00bd80e5802f60fee00bd8401802f60ff200bd8189802f6064e00bd81b4802f6056200bd8052802f60f4200bd809a802f61146))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x665005ec199c017b0661005ec198c017b01e3005ec0774017b01e5005ec079c017b0099005ec236c017b007b005ec02a4017b00df005ec22c4017b01f5005ec0004017b0201005ec204c017b0087005ec0214017b027b005ec23e4017b0655005ec195c017b00cb005ec03c4017b0341005ec02f4017f01ff005fc244c017f0199005fc242c017f) (ReplayFast.packedGroup 0 0x17b05c9005ec01bc017b))))
def a11 : List (Nat × Nat) := [(5,0x9d627b), (18,0x204022009002800c004), (66,0x5fc1fc0fc07c03c81e00ea073039010004b), (69,0xa2049022810c084), (70,0x2e00f807803981c80d406783201820b805182000e206e0338140082031), (73,0x6782f81600ac05181c4082031), (82,0x38217e0bc03f81f80f807b03c014608003f81e40ec07103701a00bc050), (94,0x7f03f01f00f207803a81cc0e404001f80ce04b), (101,0x17e07f03e019e0c105182000e206e034819c0bc041), (120,0x2fc0fe07e03e01e40d605182000f006e03381780ae041), (125,0x2e00fc07c03c019e0c105c828c100071037019c0a0041), (129,0x74213289542e00fc07c03c01d40e6072035019e0c105182000e206e0338140098041), (133,0x89625d), (136,0x8be25f), (138,0x93626d), (145,0x95e26f), (158,0x9ae277), (159,0x9fe281), (173,0xe36267), (175,0xe5e26b), (182,0xe86271), (204,0xeae273), (208,0xed6279), (210,0xefe27d), (211,0xf2627f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85841c802161086008584258021610a60085842d8021610c6008584358021610e2008583eb802160f26008580708021611660085846080216119e0085846f80216009e0085823480216087e008584758021611da008584718021611d2008584688021606720085846280216010e008581ab80216117e00858322802160c960085815e8021606da0085837e80216070a0085823a802160c8e008581298021609de00858278802160f46008582d6816e200f700f5003dc207c00f70827003dc20c400f70839003dc210c00f7084b003dc214c00f7085b003dc218c00f7086b003dc21c400f707d7003dc1e4c00f700e1003dc22cc00f707bb003dc1d2400f7007b0042c131c010b04bf0042c1b4c010b07710042c0dbc010b01190042c0e7c010b03b70042c0eec010b00890042c23e4010b08fd0042c23ac010b08e30042c2344010b08c30042c2314010b08b90042c22c4010b05610042c22fc010b00950042c095c04a100518483801460b92005183da801461226005180cc80146121a005183c8801460f2600518451801460522005183d58014611b6005183dd801460f7200518037801460cca0051832a80146009e00518026801460cce00518331801460cc20051832b8014601ea0051840f80146104e0051841880146107200518421801461096005184298014610b6005184318014610d600518438801460fae005180018014608d20051821f8014600020051810580146067600518054801460ad600518071801460752005181d780146076a005181dd80146077e005181e080146011e005184748014604f6005180b48014611f20051847e8014611d6005184718014611a20051846180146116e005184568014611360051844780146110e005180288021601320085803d8021609c6008582728021609ce0085826b80216010a00bd8118802f60c4a00bd8253802f60eba00bd807e802f606a600bd8325802f6057a00bd823a81bf201330469004cc10fc013300ff004cc0ccc01330087004cc0d5c01330235004cc08dc0133064b004cc0af401330881004cc1b14013306fd004cc100c08e1008f819d8023e01ea008f840f8023e104e008f84188023e1072008f84218023e1096008f84298023e10b6008f84318023e10d6008f84388023e0fae008f83c98023e01c2008f84598023e1182008f84678023e11be008f847d8023e0f22008f84518023e0f72008f80278023e11e2008f84768023e11c6008f847e8023e11a2008f847c8023e1186008f81b58023e116e008f84568023e1136008f84478023e110e008f80288023e0112008f81998023e021e008f80438023e070a008f83228023e0466008f811a8023e046e008f83238023e0f46008f84408023e0d8a008f82d58023e08ce008f82ac816ea011307490044c01ec011304c50044c12fc011307170044c1dc4011302e90044c034c05c10087807f8021e06660354803dc000c00f7043f003dc126c0e910051819d8014609d6005182768014609c200518028801ee0eba007b8042801ee023a007a8042c1914010b02330042c08d4010b07a30042c2204010b05ab0042c15640b69007b8028801ee0eba007b831d801ee0006007b821f801ee06a6007b81aa801ee0666007b83a4801ee092e007b8258801ee095e007b8311801ee0d8a007b837e801ee0112007b807b801ee018a008e8028c18ec00a304ad0028c12a400a306c50028c1d2400a302370028c0ccc06a9004f802780146079e005181e581ee2009f07c30027c0f340f6d004d8037801360cca004d832a801360b92004d804380136009a004f81e48013e079e07c48026c021c009b007b0026c037c009b08b10026c07fc009b09130026c02a4009b00990026c236c009b006f0026c199c009b06630026c1984009b01e70026c0794009b06650026c195c009b06550026c1724009b00f50026c207c009b08270026c20c4009b08390026c210c009b084b0026c214c009b085b0026c218c009b086b0026c21c4009b07d70026c000c009b046b0026c11a4009b00850026c02f4009b08e90026c0134009f07c30027c1f14009f091d0027c1e64009f01a10027c0384009f09170027c22cc009f09090027c2304009f08cf0027c237c009f08ed0027c23f4009f08f90027c0dac009f03a50027c0e7c009f034b0027c1904009f011f0027c0484009f07610027c1cd4009f06e50027c128c009f04330027c13a4090d004d8000801360402004d84098013603ea004d80f38013603ca004d80ee8013603c6004d832b8013601ea004d840f80136104e004d8418801361072004d8421801361096004d84298013610b6004d84318013610d6004d8438801360fae004d84418013608d2004d821f8013607c2004d81ee8013607ae004d8052801360d0a004d83d080136026a004d83fb8013601c2004d8451801361212004d83fc801361166004d847d801361182004d847880136119e004d84718013611be004d84688013611da004d84618013611fa004d845b8013611f2004d8456801360336004d8168801360362004d844d801361006004d8447801361122004d844280136110e004d8445801360fb6004d82378013610e6004d84408013610da004d815f80136046a004d8432801360626004d842e801360642004d842a80136032e004d8426801360c3a004d842280136107a004d8419801361052004d8410801361036004d8408801361016004d8400801360ff6004d802780136009a00518028802fe0d9200bf8350802fe0e0a00bf825a802fe092604768052c195c014b06550052c0cec014b03a50052c0e74014b06530052c0294017f064b005fc0b0402fd00a5832b802960caa00a581ce80296025200a58052802fe06d2030c805ec0214017b0087005ec01ec017b00df005ec22c4017b00a9005ec01bc017b0667005ec198c017b0661005ec079c017b01e5005ec0774017b0665005ec195c017b0655005ec1724017b00cb005ec03c4017b0341005ec02f4017f039d005fc0294017f0129005fc0da40619) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7b841c801ee1086007b8425801ee10a6007b842d801ee10c6007b8435801ee10e2007b83eb801ee0f26007b8070801ee1166007b83d5801ee11b6007b8483801ee0f6a007b8489801ee0332007b8486801ee0112007b8471801ee11a2007b8462801ee00a2007b8461801ee1172007b8458801ee0ac2007b845f801ee06da007b8148801ee00de007b8332801ee0caa007b8027801ee009a007b8333801ee0cc6007b832b801ee00f60085804780216077e008581e080212011f07bb0047c000c011f04690047c0e94011f039f0047c1944011f033d0047c1904011f04a303ae4022611f6008984758022611e20089847e8022611d20089813d823e2010b07b90042c043c010b03330042c241c010b07b50042c244c010b01990042c2434010b08fb0042c03d4010b081f0042c209c010b08310042c20e4010b08430042c212c010b08530042c216c010b08630042c21ac010b08710042c1f5c010b07930042c0384010b08b30042c1e44010b08a30042c013c010b08830042c11ac010b043f0042c0004010b056b0042c0214011308fd0044c23e40113027b0044c0dac011308e90044c0e14011303870044c23c40113064d0044c0754011302e90044c238c011307170044c2344011308c30044c2314011308b70044c22fc011308ad0044c095c0113089b0044c1b4c011308910044c13240113088b0044c109408f5008583dc80216021e008581998021601fe0085807a80216103e00858413802161062) (ReplayFast.packedGroup 0 0x1ee0b92007b83dc801ee0f76007b807a801ee103e007b8413801ee1062))))
def a12 : List (Nat × Nat) := [(38,0xfe07e03e01e40f007503981c804b), (39,0x1f80f8078028c102041), (40,0xfe07e03e01e40f007503981c807903801b80bc057), (61,0xfe07e03e01e40f007503981c80b803c81c00dc05e), (67,0x17807c02000fa07903b0160082035), (68,0x3a01c5c1d40e6), (82,0x1c10bf03f81f80f807b03c019e0a304001fc0f207103701780ae050)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe384378038e10ca00e3842e8038e10aa00e384278038e01be00e383048038e04c600e384248038e01d600e381888038e077a00e381d28038e073a00e383298038e06de00e383208038e09760868806fc193401bf02ed006fc098c109100cb84218032e109600cb84298032e10b600cb84318032e09c200cb82718032e09ca00cb82738032e09ae00cb82db8032e0b6a00cb82c68032e0b1e00cb82d38032e0c8a00cb825b8032e0a0a00cb84458032e0a4200cb82918032e112a00cb823c8032e110a00cb83ed8032e10e600cb84368032e10de00cb84328032e10d200cb842e8032e06de00cb842a8032e074a00cb84268032e077e00cb84238032e06a600cb808082102018302730060c236c0183027b0060c23e40183027d0060c244c018301990060c242c018309010060c23bc018308e50060c234c018308c70060c22ec018303390060c0144018302b30060c01bc018306670060c1984018302fb0060c1724018306650060c19540183004f0060c198c018306570060c03d40183081f0060c209c018308310060c20e4018308430060c212c018308530060c216c018308630060c21ac018308710060c1f5c0183046b0060c10fc018300010060c15ac018308bf0060c07dc0183036d0060c228c018303a50060c22bc018303bd0060c227c018300c50060c040c018300c10065c190c019701ed0065c07bc019701f10065c2254019708cd0065c2214019708870065c16b4019707db0065c2204019708730065c11bc019705910065c21b4019708650065c2174019708550065c213c019700cb006fc193401bf02ed006fc212401bf00cd006fc11fc01bf04e5006fc139c0b6900cd832b803360caa00cd82778033609e205b48065c0ef4019706570065c1954019703110065c21d4019706090065c18d4019700e70065c03ac019701650065c098c109100c580f58031605d603128060c03d40183081f0060c209c018308310060c20e4018308430060c09cc018308db0060c09ec018308f90060c2404018308ef0060c2394018308d30060c231c018308bb0060c22bc0183089f0060c224c018306550060c195c018302b30060c0ef4018300990060c2224018307db0060c21cc0183086d0060c21940183085d0060c21540183084f0060c013c0183046b0060c10fc018301030060c222c018306430060c07bc018301f10060c11bc018308cd0060c17cc018305ad0060c02f40183064d0060c0bb4018308490060c0304018b04e30062c1394018b04e70062c11f4018b054902db4030608d600c1821f8030604c600c1823d8030609de00c18278803060a9205b6805fc13a4017f04e1023f402f601ea00bd840f802f6104e00bd8418802f6107200bd842e802f610aa00bd8426802f6108e00bd8421802f6109600bd8429802f610be00bd81de802f60cae00bd832a802f6062200bd843a802f60c6a00bd8073802f601d600bd8076802f6066600bd80b2802f6108200bd842c802f6095e00a28052c1534014b054f0052c22c4014b01fd045f4025e04fa009784898025e0332009784858025e0672009780288025e0566009780378025e0cce009783308025e00f60097817d8025e0b92009783328025e0caa009780278025e0cc60097832b8025e01ea0097840f8025e104e009784188025e1072009784218025e1096009784298025e10b6009784318025e10d6009784388025e0fae009784418025e012e00a5845f802960ac200a5805480296116200a580fa80296114600a5845680296113600a5844780296112200a5844380296013200a581de80296014a00bd80f5802f603da00bd8445802f608de0880804cc013c0133008f004cc07ac013302eb01894025e05f6009780278025e01ea0097840f8025e104e009784188025e1072009784218025e1096009784298025e10b6009784318025e10d6009784388025e0fae009784418025e03ee009781b68025e1146009781d28025e115a009781de8025e1136009784478025e1122009784438025e011e009780f58025e05d603128047c013c011f01030047c222c011f01ed0047c11bc11010085815980216009e0085831d8021601f6008581a9802160316008580f5802161102008582378222a00a3006f0028c199c00a306610028c172400a300f50028c207c00a308270028c20c400a308390028c210c00a3084b0028c214c00a3085b0028c218c00a3086b0028c21c400a307d70028c1ed400a307bb0028c241c00a307ab0028c1e4c00a309130028c236c00a300e10028c066400a308b30028c243400a308c10028c233c00a308df0028c022400a308e30028c234400a308c30028c231400a308b90028c01ec00a300510042c0c04010b03030042c23e4010b08e90042c23f411d9007b8132801ee04ce007b845f801ee0ac208b08028c172400a300f50028c207c00a308270028c20c400a308390028c210c00a3084b0028c214c00a3085b0028c218c00a3086b0028c21c400a307d70028c220c00a307910028c1e4c00a308a30028c1eac00a308db0028c241c00a307b50028c244c00a301990028c243400a300890028c238c00a308d10028c230c00a308b70028c22b400a3089b0028c224400a300e10028c22e400a308b30028c231400a307bb0028c1ee400a3006f0028c199400a306550028c013c00a3004d0028c199c00a306630028c195c00a300030028c11ac00a30051003dc22c400f70561003dc0d7c00f708bf003dc0db400f7007b0042c13a4010b04eb0042c13b4010b04d90042c1384010b00850047c023c012f039f004bc0464012f04bb03b84023e0f72008f81b68023e0ac2008f80018023e08d6008f81d68023e076e008f81e08023e04a2008f83148023e096e008f83b88023e0212008f808c8023e012e008f81c18023e0dc6008f83268023e0b62008f82328023e04c6008f83108023e085e008f82198023e0e2e008f834c8023e0e62008f80748023e019a00e48042c191c010b02530042c0954010b07a30042c222c010b05ad0042c155c0b6d) (ReplayFast.packedGroup 3 0xbd8159802f60caa00bd8027802f60cae00bd807a802f6103e00bd8413802f6106200bd841c802f6108600bd8425802f610a600bd842d802f610c600bd8001802f608d600bd8071802f608de00bd82f9802f6110200bd8444802f60fb600bd8439802f610da00bd8437802f610ca00bd842e802f610aa00bd8427802f601be00bd8074802f6077a00bd805e803c6062200f18329803c606de00f18051803c610d200f1826c812ea01d303a50074c0e7401d306530074c0dbc01d306410074c12ec10d100e3807a8038e103e00e384138038e106200e3841c8038e108600e384258038e10a600e3842d8038e10c600e380018038e08d600e384458038e112a00e384428038e0fb600e384398038e10da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3005ec11ac017b0469005ec10fc017b03d7005ec190c017b01eb005ec07b4017b01ef005ec07c4017b08cd005ec16ac017b00cb005ec02f401c704ef0071c13c401c700cd0071c16dc01c706450071c169c01c7088b0071c225401c708850071c1f6c01c708730071c21b401c7086f0071c03a401c703bf0071c021c021900bd8449802f60672) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x339005ec0acc017b02fb005ec1954017b004f005ec195c017b00f5005ec207c017b0827005ec20c4017b0839005ec210c017b084b005ec214c017b085b005ec218c017b) (ReplayFast.packedGroup 0 0x17b))))))
def a13 : List (Nat × Nat) := [(40,0x1fc0fc07c03c81e00ea07303900f2070), (61,0x25a12b01fc0be04f), (66,0x4982480bc05c01f80f8078033c1820b905181e40ec071037019c09e041), (71,0xe8426512a893049017007e03e01e00ea07303901a80cf060828c0e206e033813c098041), (75,0x6c413289684ac0fe07e03e01e40f007503981c80d403f81f40f2067), (76,0x1d084ca25512609202e00fc07c03c01d40e6072035019e0c105181f40e206e034019c09e041), (82,0x9684ac0d5), (94,0x1a704c01c107f03f01f00f407803a81cc0e406d835019e0a303f81f40f207103381780a204f), (95,0x7603041720ad055029008202c), (96,0x26012d03f81f80f807903c01d40e607203681a807f03e81e40ce05e), (98,0x17007802000fa07103701a009e04d), (102,0x7041c20de06c0340162060), (111,0x8b01780b005181f40e206d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f831a8027e091e009f82488027e0e06009f834f8027e0582009f80f880c32012b05c9004ac03d4012b081f004ac21b4012b0865004ac2174012b0855004ac2134012b0845004ac20f4012b0833004ac20ac012b0827004ac20c4012b0839004ac210c012b084b004ac214c012b085f004ac0144012b006f004ac199c012b0661004ac0bec012b0291004ac1994012b0655004ac013c012b004d004ac198c012b0657004ac0004012b056b004ac22fc012b0379004ac027c012b00950082c18d4020b04e30082c05c4020b00d90082c1c74020b048f0082c1244020b07030082c1a7c020b02c10082c07c4061900d981738036601a602e0804ac013c012b00f3004ac1384012b00fb004ac025401b300eb006cc0b9c0621009582708025601f60095831f80256009e0095838e80256099200958262802560982009584118025610b2009583bb80256012a00d9807f80366020a00d981ab8036601b2010780b58041e03e201648079c03cc020f02e10083c05c4020f00d30083c1c74020f010700bac182404c501718001805c608d60171825d81dda02d304d700b4c136402d304db00b4c03cc02d300fb00b4c0c4c02d3031100b4c07ac02d3088b00b4c03ac020f046b0083c10fc020f071d0083c1204020f054b0131403ee08d200fb821f803ee0c9600fb8160803ee08ea07028079c193401e702e70079c098c0e39009f807a8027e103e009f84138027e10da009f84328027e10ba009f842a8027e109a009f84228027e107a009f841a8027e1062009f841c8027e1086009f84258027e10ae009f817d8027e0ca2009f819e8027e0ec6009f804f803ce09a600f38266803ce09aa00f38428803ce0eee00f38416803ce01ce00f3806c803ce00e600e4804fc1d8c013f00f5004fc207c013f0827004fc21b4013f0865004fc2174013f0855004fc2134013f0845004fc20f4013f0835004fc20c4013f0839004fc210c013f084b004fc214c013f085f004fc216c013f0003004fc11ac013f0469004fc032c013f04a3004fc127c013f063b004fc12ac013f04ad004fc12a4013f0445004fc1c0c013f06c7004fc2164013f082d004fc03b4013f0107004fc027c027100e3804b8038e11d200e380378038e0cce00e383308038e00f600e380288038e05f600e380528038e0b9200e383328038e0caa00e380278038e0cae00e380018038e08d600e382348038e01c600f38328803ce067600f3819e803ce116200f382b0803ce06be00f3845f803ce01e600fb81cf803ee06da00fb81be803ee0eee00fb83b1803ee099a00fb825d803ee09c204a28079c07dc01e708a30079c158401e7035f0079c0cb401e709130079c066401e7090b0079c0cf401e706510079c014401e7006f0079c199c01e706610079c0bec01e702910079c172401e706650079c195401e7004f0079c198c01e706570079c03d401e7081f0079c209c01e708310079c20e401e708430079c212c01e708530079c216c01e700030079c11ac01e704690079c190401e701190079c048401e701250079c04a401e703990079c032c01e708730079c1f6c01e708850079c223c01e7089b0079c044c01e708ad0079c22dc01e708c30079c234401e700e90079c03c401e703110079c0e5401e703830079c0e1c01e702570079c0ccc01e701710079c138401e704a30079c05d401e704c70365403c6052e00f18172803c611b600f1847c803c611c600f18480823c201d3064b0074c0b0402fd00e3804b8038e11d200e380378038e0cce00e383308038e00f600e380288038e05f600e380528038e0b9200e383328038e0caa00e380278038e0cae00e3807a8038e103e00e384138038e106200e3841c8038e108600e384258038e10a600e3842d8038e000600e382358038e08d200e381d28038e073a00e381978038e0ca600e383208038e023200e3808e8038e024e00e380948038e122600e380cc8038e121600e380658038e10e600e383ed8038e110a00e384478038e113600e380898038e06d600e381b68038e11f200e3845f8038e120200e382b08038e11e200e384588038e03ea00e38071803a6114600e9846d803a6115a00e98471803a6116e00e984688230a01c702950071c0a5c01c700c30071c0da4062100cb84318032e10da00cb84378032e10ce00cb84348032e10c200cb825d8032e09c200cb82518032e094a00cb8227802a2012f006f004bc199c012f0661004bc01ec012f0051004bc0bec012f00a5004bc0a44012f05c9004bc1994012f0655004bc013c012f0663004bc195c012f00f5004bc207c012f0827004bc20c4012f0839004bc210c012f084b004bc214c012f085b004bc218c012f086b004bc21c4012f07d7004bc220c012f0003004bc11ac012f0469004bc09cc012f027d004bc0ce4012f08db004bc244c012f0199004bc242c012f00970065c1e6c019701a30065c228c019709090065c0224019708e30065c2344019708c30065c22dc019708ad0065c226c0197088f0065c2244019708850065c221c019707db0065c21cc0197086d0065c21bc019708650065c2174019708550065c215c0197084d0065c21140197083d0065c20d4019700cb0071c0e9401c7039d0071c194c01c706410071c046401c7011f0071c048401c708690071c214401c7082d0071c12ec01c704330071c138c090d00cb81398032e11b600cb81598032e009e00cb81de8032e077e00cb80478032e03d600cb80b58032e061a00cb809980d5a012f0273004bc236c012f027b004bc23e4012f027d004bc244c012f0199004bc242c012f0901004bc23bc012f08e5004bc234c012f08c7004bc22ec012f0339004bc0144012f02b3004bc01bc012f0667004bc1984012f007b004bc0bec012f00a5004bc0a44012f05c9004bc1994012f0655004bc013c012f0663004bc195c012f00970065c22dc019708c30065c2354019700c10065c1584019700a90065c22c4019701f50065c228c019708af0065c227c019700bd0065c03cc019703bd0065c03140205) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x95844180256014a0095804b8025611d20095808980256113600958448802560346009584848025601c20095845980256118200958467802560f620095846d8025611be009584768025611fa0095847c8025602d20095844780256110a009583ed8025610e6009581df802560776009581d9802560762009581d680256052200958026802560cc6009580018025608d20095804a8027e0ac2009f80548027e1162009f819d8027e013e00fd8270803f609c600fd8272803f609ce00fd807d803f601e600fd807e80416094607628079c013c01e703530079c0d5c01e706450079c08cc01e7016b0079c1e9c01e706430079c16ac0b69009f817d8027e02e2009f81bd8027e01b2009f80798027e0e3a) (ReplayFast.packedGroup 2 0x2560b9200958037802560cca0095832a802560cae00958333802560cc2009580278025600a20095817d8025601c6009581de8025601ea0095840f80256104e0095841880256107200958421802561096009584298025610b6009584318025610d600958438802560fae))))
def a14 : List (Nat × Nat) := [(74,0x9684ac0fe07e03e81f00f207803a81cc0e403f81f00f203e), (75,0x25a12b03f81f80f807903c01d40e607201fc0f2067), (101,0x1920c3e0fe07d03e01e40e606082f81640aa0530104074036), (108,0x16a07501e80e206e035812807602d), (113,0x25a12b05f81fc0fc07c03c81e00ea07303900fe079), (116,0x1f40cf060828c0fe07903881a408203f), (120,0x3a11c044ce0ea07201f40e206d), (121,0x1780b804001f80f807a03c01b60cf060828c14007c03c81d80e206e034015c082038), (125,0x7e02e01600a303e01e40e2069), (180,0x9302e00fc078030417e0a304001f00f207103701ac09e041)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x958333802560cc600958330802560cae0095807a80256103e009584138025610620095841c802561086009584258025610a60095800180256087e009580388025605f60095804b8025611d20095847a8025601c6009581de8025607820095804a8059601aa0165826b8059609b20165826d8059601460165807780596020a0165846d80596005e016584728059606d6016581728059611a60165808980596118e0165824d8059611760165842c805960e820165842f8059611460165843280596115e0165843680596113e01658439805961126016583ed80596110a0165844480596112a016584408059608de088a8082c0a54020b02970082c0c44020b00eb0082c03f40e2900ef8234803be087e00ef80ac803be03d600ef8175803be018a00ef8304803be061e00ef8325803be058200ef8131803be01d600ef823a81baa005f04690017c10fc005f002f0077c03ac01df02ed0077c0c4401df064b0077c0b0401df04750082400be005e00ef80cf803be0c9a00fc8051c0f5c014701570051c0afc014701ed0051c1414014705f30051c028c061900d581e080356077e00d581de8035605f600d5832a80356009e00d5832b8035601f600d5806a803be052e00ef8326803be05d600ef8176803be01de0165801780596057e016580f680596061a0165831a8059604c600928017c00bc02cb019f00b2c098c02cb063500b2c124402cb048f00b2c041402cb02c100b2c0c3402cb01f100b2c1a5402cb066b00b2c1a6c02cb015500b2c0a3c050d01058017804160dea0105837f804160cda0105814380416051e01548077c195c01df06550077c11a401df043f0077c00bc01df04e10077c138c01df00ef0082c192c020b02bf0082c0b04020b04750082c1bd4020b06ff0082c19b4020b02870082c0a3c02a900ef832a803be0cae00ef8270803be05f600ef8027803be01de010581868041603da010580cf80416098a010580b28041601fe010581998041606ae010580968041202cb067100b54041600060105823480416005e01058196804160ca20105819e80416050e0105825180416051e010583398055201df04e30077c138401df00030077c11ac01df04690077c039c01df00ef0082c04cc020b01650082c0d5c020b06510082c0cf4020b04a30082c1a3c020b07230082c10c4090d00d581e080356077e00d581de8035605f600d5832a80356009e00d5832b80356020a00d582708035609c600d582728035609ce00d580b480356062200d581898035601e600d580738035601d600d5807780356026600d58049803560c8600d580f78035606de00d580b280356098200d5806a805c606a2017183b6805c60c8e01718322816ca02d3046b00b4c11a402d3043f00b4c00bc02d3029500b4c192c02d302bf00b4c0b0402d3047500b4c1bd402d306ff00b4c19b402d3028700b4c0a3c02d3015500b4c07ac02d3030f00b4c039c02d300ef00b4c1bb402d3068900b4c10c4090d0105817d804160caa01058027804160cae010580018041608d60105801780416025e0105818880416061e0105814a804160c960105815f804160582010580f580416020a01698199805a6022601698096805a6065e01698329805a606de01698143805a6097601698147805a60cea01548097c18d4025f00eb0097c03f401250105809780416005e010580b48041609d201058082805c601d601718188805c6061e0171814a805c6057e017180f5805c602d601718257805c60dea0171837f805c602aa0171814780a1a02d7002f00b5c1d2c02d7074100b5c0a1c02d7028f00aa405a6000601698234805a6087e0169824d805a60dde0169823a805a60c6a01698249805a6061e016980f881a32025f00030097c10fc025f066d0097c19c4025f04af024d4041e0006010782358041e06be0107830c8041e0b3a0107831e812f201f703c1007dc0ef401f703bb007dc0bec01f70657007dc195401f70003007dc11ac01f7036b007dc0b9401f702e1007dc03cc01f7064b007dc0b0401f700fb0083c0c3c020f01f10083c044c020f00d30083c041c025f035f0097c1864025f059d0097c18f4097900d382348034e087e00d382708034e09c600d3823a8034e0dde00d382628034e097e00d383758034e01a606f08083c000c020f043f0083c041c025f04e90097c126c025f068d0097c124c0ddd01078083804120227010f0089c0ccc070d010780018041e08d6010782348041e01a6010780688041e0976010783928041e0d22010782188121a020b04690082c10fc020b00fd0082c1bac020b07090082c12bc08e900fd8235803f6087e00fd8131803f6090200fd82168182201f7046b007dc10fc01f70635007dc039c01f700eb007dc03bc01f7012f007dc024c01f70387007dc059401f70481007dc098c01f7054b0304403ce077a00f3832b803ce0caa00f38235803ce087e00f3843a803ce062200f3831a803ce01ce00f38075803ce01de00f38049803ce02ca00f38131803ce090200f3821681822013f0129004fc03a406210095807180256077e009581de80256012e009584748025600a200958037802560cce009583308025605f6009582e48025601ea0095840f80256104e0095841880256107200958421802561096009584298025610b6009584318025610d600958438802560fae009580528025601c2009584598025611820095846780256052200958332802560caa00958027802560cc60095832b802561106009580018025608d600958234802560f62009580d18025602260095846d8025612120095844d8025611be009584478025611220095847680256110a0095847e802560fb60095847c8025610e6009584368025610ca0095842f8025602d20095804f80256012a00f3808c803ce023a00ca804fc000c013f046b004fc194c013f035f004fc1864013f0561004fc1674013f063d004fc22c4013f04bd004fc0cec013f04e1004fc138c013f04e5004fc139c013f04bf004fc03ec013f0859004fc03fc01e5) (ReplayFast.packedGroup 3 0x8870039c220c00e708910039c1f1c00e7004f0039c190400e704d70039c136400e704db0039c037c00e700970039c0c6400e703690039c0e5400e701650039c03fc00e7010f0039c0ccc00e701130039c0e0400e702410039c22fc00e705610039c22c400e701690039c23a400e708ed0039c23f400e708f90039c0b7400e703750039c1de400e704cf0039c134400e707390039c1ba400e700e70039c01cc01c901698159805a60682035680b2c000c02cb043f00b2c126c0ea100e3817b8038e05f200e3847c8038e11d200e3847e823b2012f004f004bc028c012f00ef004bc2204012f046f044540256014a009581488025600a2009582e48025600de00958332802560caa0095802780256009a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x85b0039c218c00e7086b0039c21c400e707d70039c029400e700e10039c22cc00e708c10039c233c00e707b30039c236c00e708df0039c038c00e7079f0039c228c00e700890039c238c00e708d10039c230c00e708b70039c22b400e7089b0039c223c00e708850039c1f6c00e708730039c21b400e708650039c217400e708550039c213c00e7) (ReplayFast.packedGroup 1 0xe700f50039c207c00e708270039c20c400e708390039c210c00e7084b0039c214c00e7))))
def a15 : List (Nat × Nat) := [(23,0x2e00fc07803a81c80c105e02e01600a304001f40f207103701a80cc0640278130090041), (57,0x1d004b425607f03f01f00f407803a81cc0e406082fc14607e03c81c409e041), (74,0x12d09581fc0fc07c03c81e00ea07303900fe079), (79,0x2e00fa078033c1820a304001fc0f207103701b008203f), (81,0x17007c03c01cc0e406a02f01700b005182000f2071037013c092041), (105,0xe806082f414606b02080d0056028), (106,0xe085fc1fc0fc07c03d01e40f0075039019e0be05181fc0fa079038819809e04a), (113,0x1d00e2a0ea07301c40de04f), (119,0x17007e03c01d40e405e02e01600a304001f40f2071037013c09a041), (121,0x1c10bf83f01e00ea072033c17c0a304001f40f407903881b80d8068), (125,0xe085fc1fc0fc07a03c81e00ea072033c17c0a304001fc0fa07903881ac09e04a), (126,0x1f80f007503901780b0056828c0d802c), (130,0x17007e03c01d40e405e02c014608003881b80ca041), (131,0xfe07e03ec1e40ea05f02f014607a), (137,0x17c07e02000fa07a03c81b0082035), (151,0x7e03c01d40e406782f81780a303881b0082031), (178,0x3f81e80bc05c028c0fc034), (180,0x17807c02000f2074038819c0ae038)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f005dc0ccc01770265005dc0db401770199005dc242c01770095005dc226c017708a7005dc22e4017708c3005dc234401770097005dc02e4017708e9005dc03c401770113005dc027c017703c101cf402e6056600b9819c802e6074a00b981df80d5a012f0395004bc0ef4012f0387004bc0e94012f00f1004bc0ce411d10095827d8025609ea0095844180256111e0095844880256110e0095844580256028208808049c03d40127081f0049c209c012708310049c20e4012708430049c212c012708530049c216c012708630049c21ac012708710049c1f5c012708830049c01cc012704f50049c13ec0127078f0049c236c012708e30049c2344012708c30049c22e4012708a70049c226c0127088f0049c2244012708870049c222c012701410440401ce11c200738469801ce118e0073845e801ce01c20073845c801ce118600738468801ce11c60073846d801ce029e0073809b801ce1146007384568226a00af05c9002bc03d400af081f002bc209c00af0831002bc20e400af0843002bc212c00af0853002bc216c00af0863002bc21ac00af0871002bc1f5c00af07b3002bc1e8400af0135002bc236c00af00e1002bc242400af08b9002bc022400af08c3002bc238c11a1005380288014e0b92005380378014e0cca0053832a8014e009e005380268014e0cce005383318014e0cc20053832b8014e01ea0053840f8014e104e005384188014e1072005384218014e1096005384298014e10b6005384318014e10d6005384388014e0fae005380528014e0522005380708014e1166005384608014e119e0053804a8014e0f66005383cf8014e0f82005383e38014e026a0053846d8014e1146005384898014e12120053846f8014e0332005380448014e1216005384718014e11a2005384618014e116e005384568014e1136005384478014e110a005383ed8014e10e6005384368014e10ca0053842e8014e10aa005384278014e00e60053809c8014e012e005383a88014e00a60057831a8015e0126005780b48015e098a00de8029c172400a707510029c0da400a703270029c0c6400a703150029c04d400a709090029c03d400a7081f0029c209c00a708310029c20e400a708430029c212c00a708530029c216c00a708630029c21ac00a708710029c1f5c00a700e10029c22cc00a708c10029c233c00a707b30029c236c00a708df0029c038c00a7079f0029c228c00a700890029c238c00a708d10029c230c00a708b70029c22b400a7089b0029c223c00a708870029c000c00a7046b0029c11a400a7043f0029c000400a703d70029c040400a701650029c125c00a7063b0029c13a400a704eb0029c12bc00a704a90029c12c400a706230029c1c1400a707650029c1b2400a704410029c0b0400a705f10029c02ec00a708e90029c23b400a708fd0029c23e400a70053002bc032400af00b9002bc1ce400af0485002bc1554090d0053830e8014e00ae0053802980346110200d18350803460ab600d1821b80346086a00d1831080346085e00d1821880346084200d18374803460e7200d1838f80346023600d180688039201770705005dc0d0c017700bb008bc0d4c022f02b1008bc0324022f0645008bc08ec022f0239008bc05ec022f061d008bc2204022f07a9008bc15640a59010182e4804060ea2010181948040601ea0101840f80406104e0101841880406107201018421804061096010184298040610b6010184318040610d601018438804060fae010180708040611660101846080406119e010183d98040611b60101846f80406026a010184848040600060101823480406087e010180008040607ae010182708040609c60101827280406098e0101826280406097e0101824c804060e3e010183bc804060c46010182208040602d60101847c8040611fa010184768040611d2010181598040602e20101807b804060eca010180ba80406094a01018227802a201ef0101007bc18bc01ef0627007bc0da401ef031b007bc0c5401ef0639007bc0d0c01ef0117007bc02ec01ef0353007bc03dc030300c900c0c19140303062500c0c187408a101718234805c6087e01718382805c602e20181823b80606081605f280bac000c02eb046900bac128c0ec901718234805c6087e0171823a81c1202d70375006c405a60c6a01698049805a6098a012e809cc03d40273081f009cc209c02730831009cc20e402730843009cc212c02730853009cc216c02730863009cc21ac02730871009cc1f5c02730883009cc1e7c027308a3009cc1ecc027308db009cc0224027308e3009cc2344027308c3009cc22dc027308ad009cc226c02730891009cc223c02730887009cc0274027300e1009cc22cc027308c1009cc233c027308df009cc038c027307c7009cc013c02730469009cc10fc02730099009cc23a4027308ed009cc23f4027308f9009cc0b9402730313009cc0c3c0273064b009cc0b0402730635009cc04bc02730705009cc138408e9009d80f58027603da009d84458027608de0880804cc0acc0131009783e38025e06660097807f8025e01ea0097840f8025e104e009784188025e1072009784218025e10da009784328025e10ba0097842a8025e109e0097809a8025e1212009784258025e10a60097842d8025e0006009782358025e08d2009781b48025e072a0097804b8027611f2009d847e8027611da009d8474802760566009d80b48027606ae009d8458802760ca2009d81a1802760ac2009d83b28027606be009d845f802760946009d80658027609d2009d82708027606ee009d806f8044a012f0395004bc0c7c012f07c7004bc043c012f00ff004bc03d4012f081f004bc209c012f0831004bc20e4012f0843004bc212c012f0853004bc216c012f0003004bc11ac012f0469004bc0b94012f0113004bc194c012f0373004bc0dd4012f08bf004bc1de4012f00cb004bc12dc012f04bb004bc1164012f045b004bc138c012f04c1004bc1b64012f06e9004bc024c012f009d004bc046c0271) (ReplayFast.packedGroup 3 0x913004bc0664012f090b004bc025c013f00f1004fc027c01cb03110072c041c01cb064b0072c0b0402e500d1819980346021e00d1817d803460b9200d1810180346041a00d1813280346122600d181af80346033200d1848580346012e00d1807880346022600d1804f803460782039e805dc172401770053005dc024c01770089005dc2424017701a3005dc01440177006f005dc199c01770661005dc015c017702fb005dc199401770655005dc013c01770663005dc195c017700f5005dc207c01770827005dc20c401770839005dc210c0177084b005dc214c0177085b005dc218c0177086b005dc21c4017707d7005dc153c01770795005dc12740177035f005dc22fc01770913005dc03fc0177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f81488027e00a2009f83338027e0cc2009f802b8027e05f6009f80278027e009a009f83318027e0cae009f81de8027e0782009f806a8027e070e009f826b8027e09b2009f826d8027e052e009f81728027e05d6009f8051800ba012f0333004bc043c012f05c9004bc0e7c012f03a5004bc1904012f011f004bc0484012f0129004bc0cb4012f) (ReplayFast.packedGroup 1 0x9f82e48027e00a6009f80498027e0112009f84848027e0346009f81998027e00de009f83328027e0caa009f80878027e0176))))
def a16 : List (Nat × Nat) := [(41,0x9684ac0fe07e03e01e40f007503981c8079), (43,0x95c1fc0f207503981c807e), (57,0x716338895c1c80d4), (73,0x38b095c1c80a3), (74,0x1a68ce20d5), (75,0xe022670bf03f81f80f207803a81cc0e4067830410007f03e81e80f20710370178082035), (76,0x1d084ca25512609202e00fc07c03c01d40e6072035019e0c105181f40f2071037019c09e041), (78,0x24c12401c40a204f), (79,0x4b417f07f03f01f00f207803a81cc0e403d01e40cc035), (92,0x7f03e010007f03d01e40e8071037019c0bc038), (93,0x9681fc0fc07c03c81e00ea07303901aa079), (104,0x70113383f81f80f207803a81cc0e4067830410007f03e81e80f207102d813c082035), (123,0x2e20f805c028013208003c81a00ce04101d80dc060029), (180,0xfc07803a81c80cf06082f816a0a303881b0082031)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1258092804b609c2012d825f804b6094607528092c041c02dd00d3817d8034e06ce00d381b48034e05c200d381878034e062200d380f08034e0c9600d381608034e073e00d3806980496020e017e808dc014c02370057008dc172402370093008dc022402370909008dc068c023700c1008dc23a4023708f1008dc034402370071008dc23d40237009f008dc03d40237081f008dc209c02370831008dc20e402370843008dc212c02370853008dc216c02370863008dc21ac02370871008dc1f5c023700bb008dc0384023708b9008dc230c023708d1008dc0a4402370051008dc01bc02370667008dc1984023702fb008dc199402370655008dc013c0237004d008dc198c02370657008dc000c0237043f008dc080c02370277008dc0cac0237032d008dc1d2c023708bf008dc236c02370561008dc2394023700a9008dc234c023708c7008dc22f402370117008dc0354023700e7008dc0e8c023700e5008dc0e5c0237012501c34045e09ae0117826c8126a01a3032f0068c0dac01a309130068c23e401a301990068c242c120100c1804f8030600a600c182e48030601ea00c1840f80306104e00c1841880306107200c1842180306109600c184298030610b600c184318030610d600c18438803060fae00c1805d8030601c200c1845c80306118600c1814880306012600c1804480306121200c180d18030600a200c18037803060cce00c183308030600ae00c1817d803060cca00c1832a80306009e00c18331803060cae00c180018030608d600c1821f8030604e600c1813d8030604fa00c1819c8030611b600c1847c80306122600c180cc80306121600c184808030611de00c184728030611a600c1846a80306118e00c1845e80306115600c1844f80306018200d180688045e06d2011781ca8045e077a011780738045e0ca6011781b78045e0202011784398045e0fb6011784428045e111e0117844d8045e115a011784518045e0432012c8080c216c020308630080c21b40203086f0080c2194020308690080c217c020308590080c12fc0203049b0080c1364097500e7807a8039e103e00e784138039e106200e7841c8039e108600e784258039e10a600e7842d8039e10c600e780018039e08d600e782348039e074600e783208039e023200e7808e8039e024e00e780568039e114600e784568039e113600e784478039e110a00e783ed8039e10e600e784368039e10de00e780658039e10ca00e784348039e020e00e7842f8039e097e08588068c0acc01a302fb0068c195401a3004f0068c195c01a300c50068c034401cd00c180298030604e600c1846d8030604f600c1847c8030604fa00c1848980306033200c1848580306120200c184778030611ca00c1846980306118e00c1845e80306115600c1844f803060b9200c1807a80306103e00c1841380306106200c1841c80306108600c184258030610a600c1842d8030610c600c184358030610e200c183eb80306017600c1807080306117200c184618030611aa00c1814880306012600c1804480306121200c180d18030600ae00c180288030600de00c18333803060cc600c18330803060cca00c180f080306017a00c08073c09cc01cf08db0073c0ce401cf02b30073c013c01cf01030073c0c3401cf08a30073c04a401cf01330073c02b401cf03bf01d14027e00a6009f82e48027e01ea009f840f8027e104e009f84188027e1072009f84218027e1096009f84298027e10b6009f84318027e10d6009f84388027e0fae009f805d8027e01c2009f845c8027e1186009f81488027e0126009f80448027e1212009f80d18027e00a2009f80378027e0cce009f83308027e00ae009f817d8027e0cca009f832a8027e009e009f83318027e0cae009f807f8027e0666009f804f8039e04e600e7813d8039e04fa00e781598039e067200e7846d8039e11f200e784898039e06ae00e780cc8039e06d200e781df8039e121600e784808039e11de00e784728039e11a600e7846a8039e118e00e7845e8039e115600e7844f8039e01a200e7805c8039e074600e780f08039e0252030c8068c195401a3004f0068c0bec01a302b30068c031401a302730068c236c01a306570068c0db401a308bf0068c02f401a301030068c0c4c01a308a30068c193401a302ed006d402f603c200bc804fc1724013f0053004fc024c013f0089004fc2424013f01a3004fc015c013f08e9004fc23c4013f009f0068c0cbc01a3036b0068c244c01a308f90068c066401a3090b04804027e11d2009f82e48027e00a6009f80498027e0112009f84848027e0346009f80378027e0cca009f832a8027e021e009f807a8027e103e009f84138027e1062009f841c8027e1086009f84258027e10a6009f842d8027e10c6009f84358027e10e2009f83eb8027e0176009f80708027e1172009f84618027e11a2009f80288027e0cce009f83308027e00ae009f817d8027e009e009f83318027e0cae009f80688027e117e009f82b08027e0152009f804f8039e012e00e781348039e03c200e780728039e022600e781c58039e071a00e781cb8039e072a00e780498039e11e200e780388039e11ea00e7832a8039e009e00e7832b8039e01ea00e7840f8039e104e00e784188039e107200e784218039e109600e784298039e10b600e781898039e061e00e7814a8039e0c9600e781608039e0c6a00e780738040601d6010180948040611b6010181d18040611ca0101819680406067a01018469804061226010184638040603320101845e804061216010184808040611f20101803a804061146010184568040611360101844780406110a010183ed8040610e6010184368040610ca010184338040610ba010184308040610aa0101842b80406109e01018428804061092010182698040602e600fc8072c000c01cb046b0072c11a401cb043f0072c193401cb02ed0072c03c401cb090b0072c066401cb09130072c0cb401cb07190072c0e8c01cb00bf0072c190401cb011d0072c128c0ebd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8390069c210c01a7084b0069c214c01a7085b0069c218c01a7086b0069c21c401a707d70069c02ec01a700e10069c22e401a708c30069c234401a700890069c242401a701a30069c03c401a700570069c034401a7009f0069c0a4401a7006f0069c199c01a706610069c0bec01a706650069c195401a7004f0069c013401a706630069c195c01a700030069c11a401a701690069c034c021b00e70086c1944021b033d0086c0494021b01090086c0464021b039f0086c0784021b030f0086c0e54021b03870086c0864021b034d0086c0d3c021b08a30086c22b4021b089b0086c223c021b08850086c1f6c021b08730086c21b4021b08670086c0434025b08610096c13840945012580018049608d2) (ReplayFast.packedGroup 2 0x69c014c01a700710069c030401a708e90069c23d401a705c90069c024c01a708f10069c046c01a709130069c066401a7090b0069c240401a708f90069c09d401a708db0069c239401a708d30069c231c01a708bd0069c014401a700f50069c207c01a708270069c20c401a7))))
def a17 : List (Nat × Nat) := [(79,0x9681fc0fc07c03c81e00ea07303900f2035), (94,0xd382600e083f81f80f807a03c01d40e6072036c1a80cf05181fc0fa079038819c0a204f), (96,0x9681fc0fc07c03c81e00ea07303900f2067), (104,0xe5a0f207501fc0fa07b), (105,0x25a0bf03f81f80f807903c01d40e607202f816a079), (114,0xe022670bf03f81ec0f207503901820a304001fc0fa07a03881b80da041), (115,0x36205f82f00fe07e03e01e40ea07303501820a304001fc0f407903b01b8082034), (128,0x1920c160fa07a03041640aa0520104074034), (139,0x7a030417e0b50590290082034), (141,0x9681fc0fc07c03c81e00ea07303900f2073)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x831004fc20e4013f0843004fc212c013f0853004fc216c013f0863004fc21ac013f0871004fc1f5c013f00e1004fc22cc013f08c5004fc2344013f008d004fc013c013f0883004fc0264013f08f1004fc23a4013f0273004fc09f4013f02b3004fc0ce4013f08db004fc244c013f08e5004fc0664013f08d3004fc242c013f08c9004fc22dc013f010d004fc22b4013f00ff004fc0ccc013f089b004fc0d5c013f088f004fc2244013f0369004fc221c013f00c500474026611c2009984718026611a60099846d8026611920099809b80266116e009984568226a010b00530042c01bc010b06650042c195c010b05c90042c03d4010b081f0042c209c010b08310042c20e4010b08430042c212c010b08530042c216c010b08630042c21ac010b08710042c1f5c010b06370042c1274010b0085004cc236c0133014f004cc09cc01330275004cc09dc01330137004cc228c013308e9004cc23e401330913004cc226c01330199004cc22b40133090b004cc22dc01330901004cc2324013308f1004cc238411a500858029802160b920085807a80216103e008584138021610620085841c802161086008584258021610a60085842d8021610c6008584358021610e2008583eb8021600de00858332802160cae0085831b80216093a00858070802161166008584628021611a20085804980216010a00998028802660cce009983308026605f6009980468026605220099832a80266009e009980388026611c60099804f80266113e0099844980266013200bd8474802f611ea00bd8478802f611ca00bd8068802f611a600bd8464802f6116e00bd805e8030610e600c183ed80306110a00c1844480306111e00c1844a80306113600c1845680306114600c180a180306029200c184408030608de088a805ec03d4017b081f005ec209c017b0831005ec20e4017b0843005ec212c017b0853005ec216c017b0003005ec11a4017b086d005ec219c017b00bd0060c0464018303a30060c19440183033d0060c2184018304a90251402f601ea00bd840f802f6104e00bd8418802f6107200bd8421802f6109600bd8429802f610b600bd8431802f610de00bd831b802f6000600bd8235802f6087e00bd8080802f610d200bd825f8041a01330053004cc1724013300f5004cc207c01330827004cc20c401330839004cc210c0133084b004cc214c0133085b004cc218c0133086b004cc21c4013307d7004cc01bc01330665004cc195c01330637004cc1274013300e1004cc22cc013308c5004cc234401330093004cc021401330051004cc199c01330661004cc0bec0133008d004cc0a4401330655004cc013c01330663004cc220c01330003004cc11ac0133043f004cc09ec0133027d004cc0acc01330339004cc23e401330913004cc06640133090b004cc2404013308ef004cc2394013308d3004cc2324013308b7004cc22e4013300bd004cc228c013308ad004cc226c0133088f004cc224401330885004cc221c013307db004cc0264018308730060c0da4018300e70060c194c0183036f0080402f6000600bd8235802f603ea00bd810a802f6042e00bd810c802f6116200bd81ac802f60ac200bd81cb802f606be00bd805d802f60ed200bd825f812ea01770109005dc0dbc0709009f80388027e11e6009f84738027e11ae009f84658027e1176009f84558027e115e009f845b8027e1146009f84648027e03f2009f84698027e1226009f84728027e0332009f84778027e11ea009f84858027e11d2009f84808027e04f608f88049c1724012707b30049c04d4012708db0049c24240127008904714021600a6008582e48021601ea0085840f80216104e0085841880216107200858421802161096008584298021610b6008584318021610d600858438802160fae00858037802160cca0085832b802160c6e0085824e8021601c20085845980216118a0085846880216011a008581488021600a20085832a80216009e00858026802160cce00858331802160cc2008580428024e01aa0093807d8024e113e009381398024e04fa0093847c8024e11560093846d8024e12260093845b8024e0332009384648024e1216009384698024e12020093847782392011b05c90046c1ec4011b01a30046c236c011b09090046c022411c5008580288021600de00858333802160cc20085817d80216077a00858029802160b920085807a80216103e008584138021610620085841c802161086008584258021610a60085842d8021610c6008584358021610e2008583eb802160cca0085832b802160c6e0085824e8021601c20085845980216118a00858148802160caa0085802780216009a008583318021600060085823580216087e0085806a8021601f6008581398021604fa008581598021606720085847c8021611b60085848980216018a008580cc802161216008584808021611de008584728021611aa00858042802360fb6008d84398023610da008d84328023610ba008d842a80236109e008d80b180236017a008d81af802360202008d81b78023601e6008d83268023605da008d842480236098a008d805f8126a010b02b30042c224c010b03bf0042c0ef4010b004f0042c2214010b08890042c2254010b009d0042c0214011b088b0046c0c34011b046f00464014e00a2005380268014e00de005383338014e0cc6005383308014e0cca0053832b8014e0caa005382e48014e00060053821f8014e00e2005380298024e00ae009380498027e0112009f84848027e0346009f805d8027e0522009f804f80306018200d384748034e11ea00d384788034e023600d384898034e033200d384858034e120200d3847c8034e04ea00d3846d8034e11ca00d384698034e118e00d3845e8034e021a00d3808b8034e01aa00d28086c03d4021b081f0086c209c021b08310086c20e4021b08430086c212c021b08530086c2164021b07410086c217c021b08a30086c2194021b08ad0086c21b4021b089b0086c21cc021b088f0086c22140fb5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbd8331802f6013e00bd803a802f6114600bd8068802f605f600bd8148802f60caa00bd8027802f6009a00bd832b802f6000600bd8234802f600e200bd814a802f6057e00bd8159802f611b600bd8474802f601aa00bd847a802f6012e00bd8472802f60c9200bd8130802f604ce00bd8469802f611aa00bd8466802f6119200bd845b802f6117200bd8456802f6116200bd844d802f60ac200bd8447802f606be00bd8442802f6110e00bd8074802f60fb600bd8440802f6074600bd8439802f60ab200bd82c8802f60ca200bd819e802f610da00bd8433802f610c200bd8063802f6094600bd8275816d200eb00d1003ac195400eb004f003ac07e400eb0215003ac085c00eb0219003ac1d0400eb0913003ac03fc00eb010f003ac066400eb0385003ac242c00eb038b003ac0e3400eb0395003ac0e5c00eb0901003ac0d4400eb08f9003ac0b9400e9009f82e48027e01ea009f840f8027e104e009f84188027e1072009f84218027e1096009f84298027e10b6009f84318027e10d6009f84388027e0fae009f80708027e1166009f84628027e11a2009f80468027e0caa009f80278027e0cae009f804f802f6114600bd80a7802f6042a00bd810b802f6043200bd83a0802f611b600bd807f802f6021e00bd8471802f611e200bd8474802f6056600bd819c802f606a600bd81cb802f6070a00bd81c0802f60c9a00bd81768036a013f08ef004fc0bec013f05c9004fc03d4013f081f004fc209c013f) (ReplayFast.packedGroup 2 0x2f60b9200bd8037802f60cca00bd8028802f6010a00bd8029802f601ea00bd840f802f6104e00bd8418802f6107200bd8421802f6109600bd8429802f610b600bd8431802f610d600bd8438802f60fae00bd8070802f6116600bd8462802f611a200bd8046802f6012600bd8333802f60cc2))))
def a18 : List (Nat × Nat) := [(41,0x4b40fe07e03e01e40f007503981c8079), (58,0xe5a1c107e03e01e40f007502d014607f03e81e40e2055), (66,0x3f81f80f807903c01d40e607202f816a079), (70,0x1c041f80f207503981c807c), (73,0x1c041fc0f207503981c807e), (76,0xe2c701338896c4aa0e4), (79,0x72c12d87041f80f807903c01d40e6072035019e0b403f81e40e204f), (93,0x17c07e02000fe07d03a017008203b), (94,0xfe07e03e01e40f007503981c80d405f01e40d2035), (134,0x6c406a02d0146034)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758462801d600f600758441801d60f2e00758451801d611860075845b801d6115a0075844d801d6112200758447801d6110e0075804e801d6110a007583ed801d610e600758436801d610ca0075842e801d610aa00758427801d6009a00758460801d6119e0075846f801d6122a00758485801d60f8600758027801d60cc600758001801d608d600758234801d600ea0085804280236077a008d80468023e05ca008f81758023e11f2008f80478024611fa00918476823a2011b07b70046c013c011b04690046c10fc011b00530046c1384011b03130046c0c3c011b064b0046c03b4011b0475038040216073a008581cf802160ca6008581b68021606de0085806580216117e008581a5802160ac208b0803ac11ac00eb0469003ac047c00eb0121003ac1cd400eb06e5003ac10cc090d005383db8014e0f8a005383e18014e009e005380018014e08d6005380978014e061e005381de8014e00a2005381cf8014e020e0053808c8014e097607748028c000c00a3046b0028c194c00a3036f0028c12ec0ee9004d83db801360f8a004d83e180136009e004d83208013609ae004d826d8013601be004d80268014601d60051818780146077a005181ce80146073e005181b68014606de0051845f801460eea005182b080146099a0051845880146069607608026c03f40e35002f82e4800be00de002f8332800be0caa002f8027800be0cce002f8331800be0cc2002f832b800be01ea002f840f800be104e002f8418800be1072002f8421800be1096002f8429800be10b6002f8431800be10d6002f8438800be0fae002f8001800be08d2002f821f800be00a2002f8029800be009a002f8320800be09ae002f826c800be09b6002f8048800be0522002f8070800be1166002f8462800be11a2002f8046800be0126002f817d800be012e002f804f800be01a2002f803a800be1146002f804c800be017a002f807f800be021e002f8199800be0182002f8474800be005e008581d180216073e00858196802160ca2008580f08021612260085807280216033200858089802161216008581ca80216010a00a381878028e0c9600a381608028e01d600a3823a8028e01fa06ea8017c013c005f03bd0017c0f04005f01050017c03bc005f00a30017c0e1c005f02e5001740306056600c1819c80306074600c181df80d5a017b05c9005ec01c4017b0747005ec1d2c017b010d005ec236c017b0913005ec22dc017b0199005ec2324017b090b005ec234c017b0901005ec2394017b08f9005ec23d4017b027b04744025e0c6e01168048c01bc012306650048c1954012306570048c0134012304df0048c1374012304db0048c1364012306410048c014c012300510048c17240123004f0048c199c012306630048c1984012300f50048c207c012308270048c20c4012308390048c210c0123084b0048c214c0123085b0048c218c0123086b0048c21c4012307d70048c15b40123056f0048c1e3c012307950048c1e74012307a10048c1274012300950048c0244012f08db004bc244c012f02fb004bc03fc012f0333004bc226c012f0199004bc229c012f090b004bc22cc012f08c5004bc2344012f08e3004bc0214012f08e9004bc0ce4012f0357004bc0efc012f039d004bc1924012f0261004bc16e40f19008581998021605f60085832b802160caa008584788021601e2008580688021610ea0085808980216012e008581ca8021603c203128026c014c009b00510026c1724009b006f0026c1994009b06550026c013c009b004d0042c199c010b06630042c1984010b06570042c03d4010b081f0042c209c010b08310042c20e4010b08430042c212c010b08530042c216c010b08630042c21ac010b08710042c1f5c010b0085005ec1534017b0571005ec1e3c017b0795005ec1e74017b07a1005ec1274017b0095005ec0d84017b00a9005ec236c017b0913005ec0bec017b089b005ec0664017b08a7005ec242c017b08b3005ec2314017b08d1005ec238c017b00bd0060c23a4018300d50060c23c4018300f10060c0344018301130060c025c018303950060c0784061d00bd824e802f6066600bd807f802f60f4200bd817d802f606c200bd8235802f6087e00bd8159802f6067200bd81ab802f606d200bd81df802f6062200bd8186802f60c9a00bd8176802f603c200bd8388802f6073a00bd805f802f6023a00a08042c0214017b0053005ec0144017b006f005ec199c017b0663005ec1984017b0665005ec1724017b00f5005ec207c017b0827005ec20c4017b0839005ec210c017b084b005ec214c017b085b005ec218c017b086b005ec21c4017b07d7005ec01c4017b00e1005ec22cc017b08c5005ec2344017b0093005ec027c017b00bd0060c1d1c0183074b0060c0434018308db0060c244c018308b70060c0664018308c90060c242c018308d30060c2404018308e50060c23e4018308f50060c09ec11d100bd8029802f60b9200bd807a802f6103e00bd8413802f6106200bd841c802f6108600bd8425802f610a600bd842d802f610c600bd8435802f610e200bd83eb802f601c200bd8459802f6118a00bd8468802f6012600bd8046802f600de00bd8332802f60cce00bd8330802f60cc600bd8028802f6010a00bd804f802f601a200bd817d802f60caa00bd8027802f60cae00bd807f802f6066600bd805e80306018200c781ab8031e06d200c781df8031e074a00c781d18031e03c200c7809480c32018300bd0060c014c018305c90060c03d40183081f0060c209c018308310060c20e4018308430060c212c018308530060c216c018308630060c21ac018308710060c1f5c018300e10060c22cc018308c50060c2344018300930060c02340183006f0060c1994018306670060c1984018306630060c0144018300850060c027c018300d10060c0bec018302910060c19540183004f0060c0134018306570060c1944018303390060c23a4018300d50060c025c018300e50060c0784018301130060c0e540625) (ReplayFast.packedGroup 4 0x17c1724005f00f50017c207c005f08270017c20c4005f08390017c210c005f084b0017c214c005f085b0017c218c005f086b0017c21c4005f07d70017c220c005f006f0017c1994005f06670017c1954005f06570017c1984005f06630017c013c005f002f0026c1f0c009b07c50026c2474009b07af0026c1e5c009b07990026c1edc009b07bd0026c0bec009b01a10026c236c009b08a30026c0384009b09130026c2454009b00ab0026c22cc009b09170026c242c009b08c10026c2424009b08cf0026c0224009b08df0026c238c009b08d10026c230c009b08c50026c22dc009b007b0026c22b4009b089b0026c223c009b08910026c2214009b08870026c1f6c009b009d0026c21cc009b086d0026c2194009b085d0026c2154009b084f0026c013400a300750028c138c00a300510029c014c010b02e50042c0bac010b02ed0042c23e4010b071b0042c23f4010b04890042c23b4010b07350042c23a4010b011f0042c040c010b03bd01cf401d60b9200758037801d60cca0075832a801d60cae00758017801d60f6e00758333801d60cc2007583e2801d605f6007583d7801d611b600758055801d601ea0075840f801d6104e00758418801d6107200758421801d6109600758429801d610b600758431801d610d600758438801d60fae007583cc801d601c200758459801d6123a007580d0801d60f7a00758489801d6122e00758484801d6011200758471801d611a2))
def a19 : List (Nat × Nat) := [(23,0x7f03f01f00f207803a81cc0e4), (75,0x3d01820bf05a82c8148041)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5584288015609120055824580156091a005583e5801560f920055835180156058a0055802a801b600ee006d803c801b60192006d8036801be0086006f8401801be07b207fa8029c0e7c00a7039d0029c0db400a7036b0029c22fc00a708f90029c158400a708fd0029c22c400a708ed0029c0d1411d1005182d2801460f5a0051841b801460d7a0051835d80146102600518006801460d0e005183fb801460ff2005183fe80146100a0051840680146102a0051840e80146104a0051841780146107600518421801461096005184298014610b6005184318014610d600518438801460fae00518441801460a02005183e7801461146005183e98014607860051827e8014605ca005181758014605da0051847c801461116005183e58014611fa005184488014609120051844d801460f9a0051845680146023e0051845b80146073e005181ce801461186005181b68014611a20051845f8014611ba005182b08014611da0051845880146068a08e88026c18d4009b05a50026c1eb4009b08370026c1af4009b06bb0026c204c009b000d0026c1a1c009b07f70026c1fe4009b07fd0026c2014009b080d0026c2054009b081d0026c2094009b082f0026c20ec009b08430026c212c009b08530026c216c009b08630026c21ac009b08710026c1f5c009b07d10026c13f4009b04f70026c0c3c009b030d0026c0bac009b02ed0026c222c009b07cb0026c2254009b048f0026c221c009b07c90026c0b141101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5583fc801560ffa0055840280156101a0055840a80156103a0055841280156105e0055841d801561086005584258015610a60055842d8015610c6005584358015610e2005583eb80156110600558280801560f9e00558451801560112005584708015611a6005584638015611760055845780156113e005583e98015607860055827b8015611220055844a8015611360055844280156110e00558456801560fb60055844080156116e00558439801561186005584368015611a2005584328015611ba0055842e8015610aa0055842b80156109a0055842280156107e0055841880156104e0055840f8015610320055840780156100e005584048015610020055802980156023e00558093801560256) (ReplayFast.packedGroup 1 0x36c02dc00db08590036c125409350055831a801560b4a005583d680156106e0055835e801560d760055840980156001a00558343801560fee))))
def a20 : List (Nat × Nat) := [(38,0x34e05c01f00f0072830416208003e81e00dc050), (40,0xe8025a12b05f81fc0f807503981ca0c105881f40f007103701b40bc041), (41,0xe8071512d09582fc0fe075039810007f03e81b80bc03e), (42,0x74012d095849a17e09404401fc0f807503981ca0c105881f40f007103701780a0041), (54,0x4680f405e02ec1700b705200b4052025)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1178 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1178 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1178 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1178 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1178 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1178 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1178 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1178 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1178 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1178 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1178 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1178 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1178 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1178 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1178 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1178 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1178 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1178 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1178 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1178 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1178 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1178 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1178 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1178 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1178 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1178 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1178 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1178 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1178 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1178 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1178 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1178 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1178 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1178 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1178 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1178 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1178 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1178 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1178 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1178 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1178 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1178 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1178 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1178 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1178 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1178 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1178 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1178 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1178 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1178 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1178 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1178 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1178 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1178 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1178 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1178 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1178 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1178 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1178 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1178 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1178 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1178 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1178 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1178 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1178 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1178 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1178 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1178 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1178 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1178 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1178 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1178 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1178 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1178 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1178 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1178 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 16, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1178 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4880) : outRef i%2≠0 → outRef i/2<1178 ∧ newAt (outRef i/2)=i := by
  by_cases he0_38 : i<2432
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
    · by_cases he19_28 : i<1792
      · by_cases he19_23 : i<1472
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
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
      · by_cases he28_33 : i<2112
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
          · by_cases he30_31 : i<1984
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
  · by_cases he38_57 : i<3648
    · by_cases he38_47 : i<3008
      · by_cases he38_42 : i<2688
        · by_cases he38_40 : i<2560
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
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases he44_45 : i<2880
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
      · by_cases he47_52 : i<3328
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
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
        · by_cases he52_54 : i<3456
          · by_cases he52_53 : i<3392
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
          · by_cases he54_55 : i<3520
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
    · by_cases he57_67 : i<4288
      · by_cases he57_62 : i<3968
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
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases he67_72 : i<4608
        · by_cases he67_69 : i<4416
          · by_cases he67_68 : i<4352
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := routePg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases he69_70 : i<4480
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
        · by_cases he72_74 : i<4736
          · by_cases he72_73 : i<4672
            · have h := routePg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · have h := routePg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
          · by_cases he74_75 : i<4800
            · have h := routePg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4880 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4880 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4880 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4880 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4880 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4880 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4880 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4880 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4880 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4880 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4880 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4880 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4880 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4880 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4880 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4880 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4880 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4880 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 26, newAt (1152+i.val)<4880 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1178) : newAt i<4880 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
