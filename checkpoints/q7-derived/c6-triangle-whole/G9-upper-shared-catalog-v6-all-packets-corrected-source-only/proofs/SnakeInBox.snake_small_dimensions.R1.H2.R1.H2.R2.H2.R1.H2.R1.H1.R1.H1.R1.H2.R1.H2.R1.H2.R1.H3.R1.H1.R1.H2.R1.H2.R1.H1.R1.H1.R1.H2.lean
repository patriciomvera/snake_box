import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xff45af0e685a91b085ab3b28eb8155868c0d745543b2450e18d42f215485a70bb85e4153459f3b20eb63ad457203d0570134406901a006714104d70b5c3e60b083540e50eb30dfc0f003bc3780c9005f017831a0278244014405003980e508dc23304b012903580d5028c0a20104040 else 0x16d87d2236455d1e848b415708c73c88eff3b3cebd10583a50e807d021c07ce0da879b0da085d1e643030bf07970bfc7c81e483011fa87941f18f1c3bd0ece3af0ebb05000fd1ea47a83c28ef23ae80721d9475a3bc4ecb3ae4443125848d124049118743f20fec3fe10145f40fc46c5) else (if page < 3 then 0x3c44ef93b4cec13cc0f2e3cacf083be0eed3b006dd1b286cc1b246cb21d06cd21dc8de3cb4f2a3c3cef73b44ebf1a6c69e21908cd22e8f293c8cf1e3c60ef63bacede3b40ebe185462518a481a20546272058628205c8ef23805fc18208021ff88ca20008db16c85b71f4c5b41f448b7 else 0x35f0d0e360cd09366cbfa342cd803688cf433c8d7835dcbac3418d373404ba53534b693484acc3470ce82928cef291ccd22e6cc372e00c512e0cb602d70b5f305cc112f28afc2d5cb622d50b632d64b562d54b0e2bf4afa1cb873422807352284736228890e243cf323cc4f2f3cb0f26)) else (if page < 6 then (if page < 5 then 0x38acc903234e6e311cc423908c0038a4e283008e62389cbbe2edce262ee8e3d388cbbc3918e2538ecb7038c4e2f2a64e123840e0f31dc73f1d287401d1474c1d047461d20c8a1d347421d1c7491d2cdb131a4d573178da1354cdc63198d5534f8d3934ecdc130f0d3a3614dc73494c23 else 0x15f451812bc42a0e343320c2826f0510df237d8df73a14eaa37e0e863aaceac376ce7939e8dde39ecdd03a94db839d0da739a0daa39acd8c3a48d602474921249891e248c929247c92424ac927248092524b092824a8d5a3578e4d3a64d413514e453508e433a40e443444d1638b0d13) else (if page < 7 then 0x22708521f887bf1e2c6bd1a205d916545420f1c3c60ee43b40eb43ac0f442a32588959252893822648501f807bb1a185d5164854127e83ce0a6463d35a862e330096e2584957255494323d48e923508bb22a8890220486d219482520247d51ec87a61dd06fe1b786af1a7c62a183c5ba else (if page < 8 then 0x2f3ca0330ec9f52fe49f42fb8ac52aa4a0427ec9ec27a8ac829189eb27a451714548b523248b622cc38c0e247ae0e2887121bc3310cb8770218076f0cbc85f1db885c13a03990dec0a90c7831d0e7035c0d480fa03cc0f103640d801b406001200440108f4e3d34f4825a095b2530939 else 0x325074e32bccad0bcca631f5058f044800f160400931fc00b153cc8035a469132b8d0d2998a1325e4b3c11c4d9f23b89a534a0d2b38e0e3738d8cf733e8e1d3824cb932e0e9832dce8f3a30e1a2f84e192f80e633860e613610d7532d0cb332c8cb13100b072c10c162a34a8c2fd0a8a)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xa6c15e0a680d708e4a080a7078236f4c062b646201af89f038a853c36b88c01a54f4a0f30af026ec54e2430cac1774a19363c9cf279c24d3d3cc0b0a742162838c701f08cb612c0ddf3920c6f31b82c531f094024f4e4939fc9c427689b924fc93c08e023600940030f2074f2990ca9 else 0xc4c31624c093123088ad22b096a0ea43aa0eac4bf12f84c00d0c3440e443930d3c351216c7c33d18f471b00f451afcf441920f43191cf42165cf413d00f3f3cf0ea9242c89f20e07e61e3868a0a94df02110f3a0090d6b18ac78d1f90e0410dc7272bb8a681bf4be400384931cc4593) else (if page < 12 then 0x301cde63760dd539d8b722dd0cbf3128c08345c7261c7cae32b94cbd2fa4be83184d6f3544aa43658d972facbed2868a122824a183540b5e12d833400404bc12ec4ba12e44b812dc00a0ce00230088021008001f007801d007001b0068019006001700580150050013004801115a0312 else (if page < 13 then 0x2d34b50382cb5237ecd182c84ae439f8de33794bc22f0ca5a295cce232f871e2988a6532ecaed37f0a6e29c0b5129bcae80484a542d10b3d2830a0a2834a0b33fca722bb0af12bbcada295856d2f8cd49048cdad34c0b403380de83790bc129a4bc412c8c82320cdaf36c0dd43938c84 else 0xba49d60a786982a746960f409e61d840ba36ac7382cccb2f086838e02380781b488661a8c4470ccc0c1030044c11144c51b4c6d5220820213d81ee04501f100ac21d1bc42231d4c36e063c07d0244092061c6ea1bb46f011d880b11f8475046810511cc30f02306a2379cb4b3a0cc7b))) else (if page < 16 then (if page < 15 then 0x2ce8255091c8d3061871a1c6023f08d4dd11088b372ba47fa22143111098a7502681d1207cca322b87fb0f781e632841d81fc816e05ac60906e46071048418275c9d8188415c257c9511804b651104193040c16a080417d03ec1eb077c1de25981fa05c82b90ef409c00347d81c54965 else 0x309c8783060e323114e5938fce403094e333960e5a2a84aa030c4aa62a9ce2e38d0c2e30bce6036e4dba39a4e353970e5f37304b5102c226238c8421220b4135b81b708ac3f435b4670106cc98068c26c06986f71be0ca7364c41c0ba845b06f46d120d8241079c240215c1ba0620403) else (if page < 17 then 0x366485912c447f3990dcd3694da3358ca0632c087f1200dd9298419a066481d12f418919ac14812d061312cc59422ac4c1182cf3e32e81b60fb071236243d91d10e7d087860a37882d132886f50e9c16f31e4c9e0f4c2270f5400c1970cb51c8437621b883c3064de131f8de02714c26 else (if page < 18 then 0xb608f215545f90690a0007040eb0b6ca0521ec22a0b2070627f89f91c88d70001472919c44c22850d9c31b42af064068e2a7cbb136fc06b210c4893638209245caa324707f42bcc3df2bac15432940e029c420011e41b517dc4041fe4c9a3258c9d069cc29244c164074cdc8396c481 else 0x3d4c9f812b046423945ef076c8e719d040f368046323988e81e549f6000479f1e8c434281cb31129c4601e8079c27cc9f109403f50bd816d31b09f205d025e27dc21f08807a427f42c431e048b084c20f17d49ed0f3c6f3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xae4f593d64f593d64f593d643853d64dd80e94f593d642c710f8f591540f592ce0f59101c8c93d649f20a54f593d64f591cf0f590780f593d642f33d64f593d64f593d641af3d64f593d64f593d6436a3d6400023b0f432c5c95032e4049109ccb732f08ca056821523184771e3405b else 0x37108c52820f593d648e1180c8be3988a053d647111ac4f59231c8743d64f593d642ba3d64f593d64f590708f593d64f590c14f593d64f593d644823d64f593d649fb12983083d6417d23b42692320f59187c9ff3d64f590b28f593d64f59281807f28089f3069c4083d64f593d64f59) else (if page < 3 then 0x3d64f593d64f593d64f592268f593d64f59227c89b3d64f593d64f5915f8f593d64f593d644550cc800d3d640043d64f593d6400e1b640083d640ba0028f593d6400c146421a3d6418528280c23d64f593d64f593d640c1280ccb63d647f200a0f591c28f593304f593d643cb1fec583 else 0x7cf593d64f593d64f593d64f593d6401e007401b0068f593d64f590064f593d6401713ecf593d640162a800143d64b743d64f593d64f590044f593d64f593d64f593d647330060f5900840153d64f593d64f593d64f593d64f590024f592050f59227889d2270f593d64f593d64f59)) else (if page < 6 then (if page < 5 then 0x1928c9e32c8f593d64f593d64f593d645c93d64f593d64f59091cf593d64f5908f02443d6409a32c0cb13d64caf3d64f590f303ce3d64f593d643cd3d64f593d64f593d640203d64f593d64f593d6401c3d64f593d64f593d64f593d64f59004cf590040f593d640123d64f593d64f59 else 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d6444f2b7cf593d64f593d64f593d64f5905184043d64f593d64f593d64f593d64f593d64f593d64f593d64f591230f593d64f5906981a318dc00b3d64f593d6477f) else (if page < 7 then 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59 else (if page < 8 then 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59 else 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59 else 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59) else (if page < 12 then 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59 else (if page < 13 then 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59 else 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59))) else (if page < 16 then (if page < 15 then 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59 else 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59) else (if page < 17 then 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59 else (if page < 18 then 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59 else 0x3d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f593d64f59)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4101f80ec03ff408203d016c101e80b403b0407a035016fd02080f40770407a03b016cec23f3b088f902080e4053e408203901bc101c80dc03304072037014cdc23fc80dc066027fc072037019f102080c4023c4082031014f102080c405bc406202f008f102080c405fc406202f014f101880bc05b2f08fcbc2232d088eb01d80b4057780b405600bec05e02d015f202901380977017809c00fb80a404e007bc052027003ee02f014809f280b4052025c204101080470810404201f8202100f80460808403e0198202100f80763e111b603b00f806ed807c03600bec03e01b005db00f80740375c06e01f00bd700f805c00fb807c02e007ae01f00c805e100880340133c05e01f007cf00f803c00f7807c01e0079e01f007802ef00f803c0173c05e011007de01f008803e680b402200d9a01d00880366804401a00bb402200d005c9014804401324032011004c9008802400f48044012007,0xac70a990a6b0a3d0a0f09e109b3099d09870959092b08fd08cf08b9088c085f0831080307d507a70779074b071d070706f106db06ad06800653062605f905cc059f05720544051604e804ba048c045e0448041a03ec03bf039103630335030802da02ad027f0251022401f601c9019b016e0140011200e400b70089005b002d0000) else (0x7103681ac05bc40da06b026fd03881b40d7e40e2069014f903881a4093e40e2069032f1034819c053e40e2069033d8429f6109bd8423f61088ff02f813c03ff40c205d00ee102e813403bf40c205d026fd03081740b7840ba05b026f90308164033e40c2059024e102c815c033e40c205902be102c815c093c40c2051008f10288124023c40c2051024f10288134023c40c2051026f10288134093c40a204f008f1030814409fc40a204f024f1028813c09b4f0a6d3c25f4f08fd3c2234d088ed026811401b3c09a04b005eb02781340976c09e04d025d2428349097d242235c09e047003d7027812408f9409a049022d0425f4108fd0422340040010407c03c01c00c004182081020808704082031010e08104072021c102080f40438204101f80c7f80fc05e01ffe03f01b807ff80fc07601ffe04101f807ff810407e02f8203f017807ff810407e03b,0xa530a2509f709c9099b096d093f091108e308cd08b708a1088b085d082f080107d307a507770749071b06ed06bf069106630635060705d905ab057d054f052104f304c504af04990483046d0457042903fb03cd039f03890373035d032f030102d302bd02a70291022d01fe01cf01a001710142011400e600b8008a005c002e0000)) else (if page < 3 then (0xbf8506fe12fbf847efe111be85e6fa171be8586fa13bbe84befa12dbe8447e81ec0ea03dfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc8506f212fbc847ef2111fe07702b80dff81e40ee037fe07903b815ff81e40ee067fa07903a8196e2161b8853ee214db88526e212fb884b6e2129b8847ee2111b802000e206e03601a00a0030f10388144063e208103880c7c4102071028f881c40d2051f103881b4063e20710368147c40e206f018f881c40de051f104081c40dfe207103781b7881bc09e02ffe07103780bff81c40de04fe206f033813ff81c40de067e206f035813ff81c40de06be206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da065,0x950093a0924090e08f808e208cc08b608a0088a0874085e0830080207d407a60778074a071c06ee06c006aa0694067e06680652063c060e05e005b2058405560540052a051404fe04e804d204bc04a60490042c03fd03ce039f03700341031202e302b402850256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x7d82f41760b3f906082e4153f20c105c82d7041720b5054fc83041720b7c105c82dc133820b905b82a7041720b705aff83dc17e0b7f705b82cc14f7e0b7059829fdc1720b7059df82e416e0b3f106082c4123e20c105882a7c41820b1056f882c415a0a9f105882bc123e20c105882bec415e0ab047f582ec15e0abbb05782ac117760af05682aee416e0a9053f382bc14e087e705b82bc14f5e0a9053821f9416a0ad052f08304142091e1060828413b820a104e8247841820a104fe0828413e091df04f826c11f3e09b04b823e8413e09b047df82ec13e09bbb04f82741376e09f04c825f44142091046d8828412208fbf057827c11f4209f048823f3c15e09f047e782bc12208fcf04f824411f5e09f048823fb419a0ad046e682b412208dcd04e824411b020710308106040f2071020c081e40e20618103e81c40830207d0388186040fe071020c081fc0e20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe14f,0xb430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08e008b108820853082407f507c6079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244021501e601b701880159012a00fb00cc009d006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0xf1074839c193010708374143c20dd06c8287841be0dd06cfe83841ba09de106e833413bfa0e106e8337841b20c904cfc83841b20c9f906c835c193c20d906b8267e41c20d906bf083641ae0c9f10708344123e20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41a20cf048f883841a20cff1068833c193e20d10678337bc19e0cb047f6837419a0cbeb0678334197b20c90638227a41b20c9063f3833c1920c7d7067832418f0006082f81780b80580283041620a1020c041820b9020e082e4142041c105c82c40830106082f4083820bd05081070417a0b1020e082f4172041c105e82e41430106082fc083820bf05081070417e0b1020e082fc172041c105f82f4083820bf05e82e7fc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bff41820bd056e082f416a0adfd05e82ec15bfa0c105e82ef0417a0bb04ee082f41760adc105e82ec16bfe0fb05f82efec1760b3055fd82fc17609b,0xbec0bbd0b8d0b5e0b2f0b000ad10aa20a730a440a1509e609b709880959092a08fb08cc089d086e083f081007e107b207830754072506f606c706980669061205e305b305840555052504f604c7049804690439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xab015d3809e840433e01f9b00dcb805e440231e00f8d006c041e20e1060c041f20f1060c041fa0f1060c041fa0f1070c041fa0f9078c041fe0f1060c041fe0f1070c041fe0f9078c041fe0fd078fe83b41ba0bdfd07a83b41bbfa0fb0768377f41f60f505efe83ec1ea0ddff07e83ec177fe0fd07d83afe41ee0f505cfc83dc1ea0d9ff07b835c16ffe0f7073835ffc1f20f705bff83e41ee0d7fd07c83d416bfa0f907a8396000f107703b01d00d00587883441620718083c41620718083c41a2071f107482c40e3e20e906881c6020f107481c7c41da0b1038f883b41a20718083c41da071f107683a40e3e20ef05881c7c41de0d1038c041e20ef038f883bc1d2071f107783b40e3e20ef06782bffc1e20ef057ff83c41de0cfff07883bc1cfe20ed06682b7f41e20ed056fe83c41da0cdf1076839415be20ed0728337f41e20ed072f883b41d60cdf10748324153f20f107482a7e41e20e9064f883a41ca0a9,0xb0c0af70ae20acd0ab80aa30a8e0a790a640a4f0a1f09ef09bf098f095f092f08ff08cf089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05870558052804f804c9049a046a043b040c03dc03ad037e034f031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x1c00a30305181573814604ecc051813320146048ba05180ead8146036ae05180bab014602ca805180a3e013c07800f4f01cc03d9809e026007ad813c03600f56027805801ea804f00a003d4609e00f518240021fc08503f7e02140f9f008503c4281cf8010a0608502ae7021409d980850265b021406d5c085017560214059500850145182167810a01e900428043c41820b30388104067b30596cc065a50527f81fff40fbf607bf903cfb81dfbc0dfda06de9034f28197840c3be05fdd02eec81675c0afa2051cf027e681372c09792049c7023df80fef407b72039b701bd880c6bc05f5a02d,0x731070f06fa06d806b6069406720650062e060c05ea05bb0599056a053b050c04dd04bb0499047704550433041e03fc03e703c503a30381035f033d031b030602e402c202790263024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x6c826412f6a085b504ece8216d4133320859d04cd5826c1171e08d045e282169410b1a08589042d1822e8c10f1608587042f7033809f4819c04fd40d2065d6067d6065ce065f605b00ddb025806fd816c097740b601bf605d02ddf02e816fb815c02f5c08e017ee057023f702f815ef815c08f640ae017ee05902bd902b811ef81640afd406a025ba02100edd00e806f900c8026c806402fc806402fa8077500cf40332c05600b9601b005d601b005d600d005ec01a00b8e027003ce017003c7004801e7004801ee009003f16381f02377eb034eff028c0fdf80a303e7c028c0f146073,0x71b06f906e406cf06ba06a50690067b065906370622060d05f805e305ce05b905a4058f056e054d052c0518050404f004cf04ae048d046c044b042a040903e803c703a60385036403430322030102e002bf029e027e025d023d022a0217020501e401c301a30183016401430123010200e200c300ab0093007b0059003700150000) else (0x3c41da0e6056828a020e10608107fc1e20ef072028bc41de0e4067828b04082031008f883241600a90530290111820b005181c40da04dec06082c014607c0164b00d803001680a804800ce406a033019004400a0037603301820b004e023411408601d00b3f81dc0d406402d8088030017005001a000e106e035c1a00a0cc056024011c04400a0035c010007103701940a004d01800a6000f7070835c1a00a0df06b82f81700b70596cc076037ea07303901450007c83d01e20d805c02a7a01700b00548290111ac0b604c025c10d4408a0430212f81600af055029811d6004001840b60580280083660bb05bf4238b83a81cc07f03881bebc1440910478213ac1960abfb07582afec1d60cbef075832fb41d60cbe7063829fdc1ce0a7f7073831fd41ca0c5eb051f3828fac1cfca0a3eb072f38397dc1ae0c7df06b825f7c1ae0c7d906b825fdc1b20d7d906b831f7c1b20d7f505c82d7d416a0b3b3051d5828e9c1474a0a3dd05e82777413a08da104e82377413a09bd904c8226e4132089d9050826684132089,0xc3e0c020bd20b960b5a0b2b0ad50a8c0a4309ec0997091a089e085407ff078e074406fb06d806a90652060905cd059e055504fe04db048204460424040203e003be039c037a03580336031402ff02ea02d502c002ab0296027402520230020e01ec01ca01a801860164014f013a0125011000ee00cc00aa00880066004400220000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x1e20cf058028010a0108803c41780b00428140060029010004401de20c9058028010a010f105e02c010a011006802eaa013c02200fafe085d0058028010a010f106782f01600ad04281c4091f80fb07503741757c0bc05d82c815409ad0058028012208e0465602a00e2041018d7f05d00eb8014209e0480217a41ca0c9e8058028c0f00288003e41ec0e806c02e3a11c5c1ca06a0335f80fe07102b813c082037ddc6b19e040807bf41d80e1068033418808cc461a40708284122084b802000e206e0360134092030014fa83c40ea071f1076839819a0a2afe0ae0177b832018e086c461b305ac001c20d006082f816809f0427083741b20cd05a0212aa013c03e00fe80703fa05f02f01760b204d7883841820850085380e206102f013c08c02f0076702b814208f045021bfc1be09fafe0cc0266403141475fc14409104502240680280114001fe0ee06f032c18e0bee106f833f841be09fdf067827ed4027013002100f8046000e106f03341920a0fc07c03d41c8074fc07a8390168074ff06f833ffc1c20dfb404e0260109c20c105a0284109820b40508244109f80f807a82d00e9f00f507202d00e955005e011007d5400f804401f550014006f207203881a80d202200c002400d0007d03d01d80bc04f01f003db30788304083d00b00548298148088f107503a41920a2,0xf6d0f240e990e500dfa0dc80db00d740d110cd50c8c0c430c070be20ba60b840b480afe0abf0a680a500a2e09d8098c091b08ec08b0088b085c083707d3078a0758074006f706bb0657060e05ec05c705a5053f04e804c604a40482043603ec03b0037403520330030102c50289024d021101df01ad0188011900b50085003c0000) else (0x47c1ac07602f01600ae04600b5841ac07602f01600ae04600b76a3a081cba181cba11c5c1d40e6035019ba11c0c1d40e40350193a11c0c1cc0e40330193b583f80fd748b4e0a204f008803d6a414409e011007ae8028813c02200f5d22d48288045740b4e0a20115ab051008ad515fc13809800e0062d4027013001c00c5aa2b5827003969813801cb5456b04c0062d30260031bb8d8a0d602b65f06601334e197f4d19cf1182e8075978c47978c420ba01d672310dfb05a00d31117ef1117e4168034bf45d3bf45d105600b2fc1746e916aee816a6d415af480f0d201c37783800c1ac41ac05602a69d067013b2f832009188c16c036afc0900086c83480c0d8869b02a57e2aad6a045021810800a0035d02d81680b3b605a02cc0655fc190048afe0ce02772033018b6982800c004000f806e030016808300081d80dc066832818808cf907882dc1600a90530222d814607f01fe94138098b4056011002800d3c0900308104043820b904281fc0c2041ec05e02c010a02c,0xbc30b5f0afb0ad60abe0a720a2609da09b50969092a08eb08b908870862081607d707a50780074e072906f706d206ba06a2067d06650633061b05f605de05ac05940562054a0532051a050204ec04d604b1047f045a0435041003eb03c803a3038b033f031002e102bc02970275020201ed01a4014e011f00fc00c10085003c0000)) else (if page < 12 then (0x7d02f01760b2055026a000ff07d03d81bc0be8003f41f40f407602f2000fd07d03d01b80bc8003f41f40f407603730014209e04e0260121c00c00508270130090f407603a01ca0c40526002fc1740b6057027be817c0bb05902a8135f40be05e02ec1640aa8002f81780b80580102000be05e02c0140040bc05802b41540a40467602f015a0aa0520233b01780b005682a8149f00c005c82d8168098f805c82d81680a804c6082fc1680b304fff830417e0b4059ff82fc1680b3057f502e815c0ab0457c03dc1cc0d605b7f03dc1cc0d605b7c03641ac0c804c7c03801b20d604c73035819c0c70436b02781300970436402a01300890437303581900c70436082fc1680b3057ee827813608fe406a03301900b405602a008b901a80cc06402a00d004401c00c7203501980c8022005001aea07203501980c8022b781c80d4066032008ad207203501980c8022ae81c80d4066032008a6607203501980c80229581c80d4066032008aa00d004401c00c002800d2102a00d0038018bd8088014006ba8088014006b78088014006ae8088014006ac8088014006a58088014006a38088014006a280880140069f80880140069c80880140069980880140069580880140069380880140069280880140068d80880140068b8088014006878088014006868088014006848088014006be83a80f406e03601ac09402a8883580ec05e02c015c08c016,0x102f0fe60f9c0f520f080ebe0e750e2c0de30d9a0d510d080cbe0c740c2b0be20b990b500b070acb0a8f0a530a1709db099f0963092708eb08af0873083707fb07cc076a06fb06a6065c061205c8057e053404ea04950458042803f803c8039803680338030802d802a802780248021801e801b801880158012800f800c800640000) else (if page < 13 then (0x3781a00cf065031811ddc0de067832818c08eee06f034019e0ca0637703781a00cf065023ba01b00d00648318189f40ee07603ac1940aade050027c1340960477602c015a0aa0520232000ff07d03d81dc0deff07d03d81dc0de05f4001fe0fa077037817d7c0b805b82c814c096f605c02dc1640a604b6802c01400910470223401600a00488230111ec0be05c02dc1640a6f405e02e016a0b205240017c0b80580280081700b00548298148088e805c02a414c0a40447402e01600a90530293b01a00cd0650310119d80dc06803341940c4d8068032418c0c40447403601920c60620223b81bc0d0067831811dd00d00648318188088ec05e02c015a0aa04666027012008d0450032c01400910470230111dc0be05802bc15408eee05802bc1540a60476702b812008f045021ab813c090047822810d9c0ae04f023c114086ce04f024011e08a0437c03a41cc0e406402a3a01b00d00648310111b80d0066832818808cec06e034019a0ca0467603701a00cd0620233401600a00488238119a00b00488238118088ea05d02b815608a01570030014209e04e0263f81de0ea073033815d980ac04e023411400c8003e41e80e806c02e3f01da0ea0720330159dc0be05802bc14c08eee05f02c015e0aa0534001fe0fa07b03b817d0007f83d81dc0de05f6f02f814009f04d025ba01700b00548298111ec0be05b82c814c0969902c806c034019808a000e106e03601a00a08003841bc0d80680282000f907b03d01b00b88003e41ec0f407402e2000fd07d03b01b80bc8003841bc0dc06c0342000e106f03701a00a0,0x124e120511bc1173112a10e11098104f10060fbc0f730f290ee00e970e4e0e050dbc0d730d290ce00c970c4e0c050bbc0b730b2a0ae10a980a4f0a0609bd0974092b08e208990850080707be0775072c06e3069a0651060805bf0576052d04e4049a0451040803bf0375032b02e202990250020601bc0172012800de0094004a0000) else (0x14c06601c40b804d02500b40230007083781a00c905a0280109a00b0051028013e0910460042f008003c81d80d005802080dfb01d40d0067033418808c0455f80fe076038817809e04101bc001c20d006082f813e08e00f7c83841bc0d006082d01094803881940b004d024811ab011c06c02200c005c0150007c83d81e20e106482e3c41820ba05a02cc0e20418003841a00c105f027c11d0007f83b817c0a004f823a9c05e028013c0940460075701b806002e816809801c9401a007003001480980111002800c002200e0060022f808003e81d00d805c01e5e010007903b01d00d0058bc02000f2076034016007140060020007c038018008240060020008403c01c00c4a80d403a01700ac04400a9501a807402c015808801540060020007c03c0180082800c004000f00700300104b00d803c01800b4054024be02000fa07a03601700797c04001f40f407403600f2fc08003f81e80ec06e02f4b80dc03e01800bc05400e9701b807c03001780a804d2e03700c005e02a013003a5806c01e00c005a02a0064b80dc03e01800bc04c00e93019806c028013808800d4e03701780a004f023003afc08003f81e80ec06e01f5380dc05e028013c09400ea601b00b805002681280893a03d00f807803b015006a3c05e01f008003e01a0074400a0030010004401c008a401a00b005002481100114803401600a004902300223c05e01f008003e0160075f810007f03b01b80bc03ebf02000fe07a037017807d7e04001fc0f407602f00fac008003081780b805001058010006102f01700b0050b002000c205e02e01600416004001840bc05802800829806c02e014009a04a0064400a0030010004401c00cb002000c205c02c01400413603b00f8070037013005a5006801c00c00520240045e010007903a01a00b0038ff07b03c41dc0e105f7f83c41c20cf05f023bfc1f40f607883b81c3fe0e106e03401820a0,0x15dd1579151514b2144e13eb1387132312cd1276122111ca1174111d10c6106f10180fc10f6a0f130ebc0e650e0e0db70d600d090cb20c5b0c040bad0b560aff0aa80a5109fa09a3094c08f5089e084707f00799074206eb0694063d05e6058f053804e1048a043303dc0385032e02d70280022901d2017b012400db009200490000)))) else (if page < 16 then (if page < 15 then (0x3b81c80de068033c14a08ece057007c01f9c02f00f803fe01900a803881a6000fe076037017807c02000f805801dfa0e106082f81600ad0500103e41c20c105f02c01520a00205a02b00bc04401f007e7007c02200f8003f41f40ec0708334179bb8d8a06102f807e000ff07203781a00cf051023bf41d60bb05802b4119bb8d8a07f02f813f771b140fe06102feee36285fc1ac07f02f016009e04901b805b771b140fe05f00ff403901b00c906302233813c08e0280110060014009aa812e03700dc06002f016807c01da741c00ce0388146000ff07c839019e0be05174238183900fe0710378193a11c0c1c8071037819009f6004001f40c205b028008003fac42e208003701840a8050027808001d0007f83901bc0d006782f81458008003700f806e03001780a404000ed6206102f815009f69828011006002000a003e018008002200eaa8171037014007c030017808002200efe06701c40de02fd6217e08f02000fe06e02a00f804001f00771707f01c80e206f017eb102f815009e01fddc6c502f813c03f0007c83841bc0d005a02801090007e83841bc0d005a02801095c0ac0388104063100388124060029010004401dd041f807ce820f803c74238183900e206f03200bfdc16c0ae053823ed3050018008003e80f806e0300105a82aa027813809804001fc0dc05e02d80f804001f00d803bc412007103780f005a02a010004401c00caa811f04801b80a003e01800bc0400110075702000fe07a037017808202f01680a801d5806c02680f807802f01680a804c0110074e825c0ae03d01b807c03c01d80c005e00ba703380e406e02f015009e04d024808801d0007f03701840b605002780f804000e8003f81b80c2057028013c07c0200077f83f41f20f707703841680b305101faaa04b80dc03e01d80c005e0290075a62aa04400a0049018008002200e8f01780ae03e01b80bc04001f008f8834019e0c1057828013e04e00f55409701b807c030017803801a009fe07703501900b4054011002800d0007703841a00cf05002380c004e8002f81660b0055829c1440a00207f83c41c80e105d82bc14407e,0x1862180c17dd17ae177216f51692162f15e715b81561152214be1475143613f7136a132b12e21280120d11ce1177111e10c510610fe10f7d0f000ec10e340db40d780ceb0c9f0c600c210bbd0b590b1d0ab90a940a6f0a1609da096708a6081c078f0705067b05f0056504e8046b03ee037b03080297022701b4014500d400630000) else (0x1f60d604deb016f5817609f04df5835819e0cbe106e835813bfa0e106e835b841ba0d6066fe83741ac0cddd06b026f741ac0cbdf06e835bec1ba0d6d705d027013608ad704f027013608afc07003741ae09cea06b833019608aea06b833819608ad60678334197be0d6065f003741ae0cc04e7e03741ae0cc04e7f83f41f60d6fc07d83a81ae0bafe07d83a81ae0bafe07e03ec1d40d7fb06b032fec1be0d6ff07d83ac1adfe0fb06b02eeaa053813c06e02f01540a004f026812404588c36607f01f807fa11ac42e20e404001fc0dc06402f01500a004f00765f07e03300e206dd3a0ce03f817c0a9e0020d983fc1dc0ea073033c1680b005782b015008eff07e83ec1ee0ee07082f81680b3c465540d984780bc05401f008003e00ee846b12aa05381ca06e02f01500a004f0076230d980fc05e01f8003fc1f20ee06f02f81680b3c461b301d00db5881840be05400fff83901c20c105b82bc145ac4aa811e02f015007c037010007c01d5f812004f007eb12aa04780bc05401f00ec04001f0075b02b813c04101fdd02b813c04101fff83f41f60e4067831c145f00f706382db5881fc0be05400fd3019807102f816c09a02d008eb10b882000fe06e030814007c020d6216104001fc0dc05401f008003e00ebe02000fe07d03601840b603cd6205a02b0153380aa02200f803f5885fc10006e03081500a004f010003ad015809e02200f803f771b140b4056d6212f04001fc0dc05401f008003e00ea701c80dc05e02d01500a004f011006c02e00ebf02000fe07d037016c07c01f,0x11e511c311ae117f1150112110f210c3109410721050102e100c0fd00f940f580f1c0ee00eb10e8f0e530e170de80dac0d700d340d120cf00cc10c920c050bc60b1f0ae00aa10a8c09f4098409040877083807d407a20763070d068d065b05db059f0563050d04de049f043b03c8034802e402b2027601f601ae017c00fc00640000)) else (if page < 17 then (0x34810007f83f41f40ee07603781b80b6cbe0e006601740ad88815c0a2017008bfc1dc0d7067822810007c02e8082000ff07e03d81dc0ea06f035e000ff07b03b81bc0bbd984001fe0fc07703a81bc0d705bc001fe0ee06f035c1820b7d9069017a0b1ec06e034019a085c400a2e006b833014408a0430177fc1dc0cf06482000f805d0106c83480bf05ef883a015a0a90530290111ac410007203701840a805002780f804402000f803ac208003901b80c205e02a014009e03e011008003e00eafe0cc06401c40a35ac1680a201155409701b807c030017806c02e00ed98214074036a081780a003e018008003e019008803abf86cc1440350115c00fe07103601a00a004f02080c31115fc14403401178833414608c0165181a80cc064c400a201171707f01c40de02fc4057faa80a3d6255408f02e816c05e02a00f804001f0075a804e02600c202100fc001e20e005f02f017009e04e0260081a407e82f416bac4aa816106b81e80bc05c02a00f807602000fc001fe0fd07b03d01e20ee06f030416a0a4020c001fe0fd07b03b81d60ded625540a701b80bc054028013c09200ee8471707281c40de02f8003fc1f40ee06e82faaa05fc19c06e02f014009e0300100046000ff072034019e0be0516230d981fc08203fd985001800b104f00f804001eb4c12f06002000a003e018008002200e8003fc1e20ee07083401820be0507f83c41c80e105f02d01660a2d2827803dac4aa814e037019c0bc054028013c01d88813c01ed405a026012c04400a0036230d980d70014746040bf835c0f405e02e016c09401addc6c506b816b58835c0b40548003841ac0d0050026e000ff07b03b81ac0be8003ec1c20d60680282000ff07883ac1bc0d605f4001c20de06b03401820b404c02137c1ac09b,0x146e13f013b113721302129e125411e3118c115c1120110810b2104f101f0fc90f220e700e310dff0d8c0d5c0cde0c9f0c2e0bef0bb30b840b5f0b200b080af00a630a170999096908cf083707e00760071406ca064a05f305b4055004d0045f03fc03d90359033402df02ba02a50290022c01fa01c8017e013400ea009300220000) else (if page < 18 then (0xb50085020808402340072038419e09104281bf6608502080f4072029a7038010a050027812405f1e0428178082037010007c01dca0bb05802bc15a085d9847810a06101f008003e00e8802a410a05002000c0040018008802e140c2021008fc03a01c00d00648217b01a008503e81840bb97caa814e074034018808803701780a8050027803ad402e813008503f81c4092040014807c023ce0d0067832015e08503f81c4081e20e705802bc152085c440a2042f5834019e0cd06202f815e040ff07d03c419e0c105a02cef808003e81b00d406602b812c07801c00c0034014006d901032f06cc0740368f6413c0970434001fe0ee06f030417c0bb05bc001fe0f6077030413f1e02f010407c02f00f80680231e030817808203e00f806801dbb8d8a17e04001fc0dc05e01f00ec06f0006f035c1820b705a82c014009f04e0258115e20e106e035c1820918003f41d80eb06e02f01778881d00b8058029005e027003eb107f03800be054c440a20480104068022010e5e31086cc16b2e03881b808203b01780b401d0007f83c41dc0ec07403781880be05a02901440a004f827013008a04301c7dc1ae0be05d028013e09c0454001fe0fb07b83c41d80e806202ec1680a4051027c0e3ac41c005f02a013fec1d80e106b034019a08cd6216004001840b8050010007e000fb07883841bc0d806803341880ba04655409781b80c204f01f008003e0110077f83f41e20e406f02f81454e03701ac0bc0500278038017d00e106b83401920c40444b80e206e01f00bc05a02a00765f0b003801980c804001780a0020d6211e02f01740b205401f008003e00ec461b303f80fc05fb307f01f808203f00feee36281840be04f8003fc1e20e406782bc1450007f83b81c80de05a02cc15e0a28003fc1dc0e406f02f81680b30516b12d404780bc05401f00ec04001f0074001fe0f1077038417c0bd05a02cc15809ce820fc07c02040e310028013405e02d010004401dd08d625540a701b80c8054028013c03e00e8003f41f40f406e0304177fe0fd07b03c41dc0de06b7f83b81ae0cf04001f00ba020,0x180417c5176e172416cd1669162015bc153e150f14c6147d13d6134912d91290126b120811b2110010ea10b810b21083101f0fd50f710f0d0e8d0df50dac0d550cef0cb00c570c250bc10ace0a6b09b9097a092408be083307b3075d06f906a3063f05cc054c050d04c30484042d03bc034b02cb02400201019d011000b900630000) else (0x16007f83c41dc0e406f033c1760b4059828813e08504001c40c20500248083fc1dc0e106783201760a0042e7830010a021ee060028010a06e0340140092020fd07703841bc0d006782ec140085036fe033c18008503701a00a0037017dc4180085037014005e0200077e038019e085036f703001400850340140092036b0030010a061028012403ffe0fd07883b81bc0be05bd801fe0e406f034019e0be04282000c20500248083f01800ba05502140dbc20dd06b02140db9c0c004281a00a0049ff07703841bc0ce05b02cc13e085ff05f82d016609fc005782140d0049a7038419c08503f8126800c004001c407c0370148083f41f20e5042c001fe0ee073037817c0b4059827c11d800850308086d4058010a08003081780a004901058410a068024d3829811e070030415e09104281640939e0af04882170415e09f0488216c012208500f803f1180fc05e01faf04280c40232e08803e410a06e028012405e020008803bc41c20d8067830413fc20cf04f824410b1006082bc10a049018008002200ee104280bc01f0007f83b81c80b304f82169c0ce04281fc09200ea703bc19c0af042812401d4e07083381820ae0428127041600af05682a410b0a02100f8047fc1e20e1067830417c0a0d984b81c20cf06082140dc02f010ecc25c10006082f814008503700f806002f0076cc25c0c104281b807c03601800bc01db3042810407e02fd0057824411c085e1067830415e08500f72038419e0c104281bc08203f,0x111910260fc30f940f240ea70e370dd30d970d340cdd0c870be20b990b5d0b140aa40a680a2c09e2097e094f08d108a2082f07ff07810752071606da06a8067905ee05a5056904f804c90472042803d1037a0331030202ac023b01a3012500e800ac00630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1202 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3923 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank) i else 0x10000000000000000000000008002401040008000081800048000002100020002000102000000000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3924 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3924 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3924 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3924 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3924 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3924 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3924 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3924 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3924 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3924 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3924 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3924 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3924 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3924 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3924 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3924 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3924 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3924 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 50, refAt (1152+i.val)<3924 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1202) : refAt i<3924 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3924, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1202) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3924, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1202
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd81a1803f611c200fd82a6803f60aa600fd81c4803f609b200fd81c5803f6097e00fd8299803f607fa00fd807e806ae0356020f80818083e032a020f80cc8083e077a020f83978083e0e5a020f81688083e1276020f821f81472035703f500d5c0fe40357050900d5c14940357033b00d5c14440357053300d5c14d4035703e900d5c0f9c035703fd00d5c0d4c035705f300d5c189c0357019b00d5c25340357094300d5c06ac041f042b0107c24e4041f02b903154077e11aa01df84a38077e12be01df84a08077e068601df81fe8077e11c201df81fa8077e07f201df82848077e0a4a01df840b8077e0a8e01df82a08077e0ad201df82888077e126601df82a68077e0aa601df81c48077e0a6601df81a88077e06b601df80c88077e020601df81a98077e117e09348081c257c020705110081c0fd4020703f90081c1424020705330081c0d24020700590081c1494020703430081c2384020703ed0081c0fa4020703e10081c2474020709570081c04bc020703290081c040c03bf065500efc135403bf024d00efc256403bf052900efc113403bf05d504a54040e0652010382888040e07ea010381fc8040e0a12010382928040e120e010382998040e00b20103829a8040e0686010384708040e0a9a010381a68040e0f7e010380858040e068e010380818077e05fe01df83608077e013e01df83668077e0daa01df81858077e11f601df82808077e03be03448081c1444020703f50081c0fe4020705090081c1494020709070081c14cc020700590081c14d4020704f50081c1484020703430081c2384020703e90081c0fac020705e30081c19c40207030b0081c083c020701df0081c1b340207054f0081c0d140207009f0388403f6126600fd84a0803f6128e00fd84a8803f6015600fd84af803f60a2200fd81fa803f607f200fd8284803f60a6600fd81a4803f600b200fd8188803f6068600fd8470803f60a9a00fd82a9803f6071200fd826c803f6071600fd829a803f606aa00fd82bc803f6058e00fd83e6803f60ff200fd83ee803f60fda00fd81a6803f6077a00fd8336803f60e2600fd848e803f612ae00fd8097803f6065200fd83df803f6020600fd807e80b9e05ce072b82fb81cae0aea072b830181cae057e05ce8389c0d0c0e2708e10389c15340e2705530389c0e240e2703510389c22fc113d066d8163819b60f9a066d81fa819b607f2066d8284819b60a4a066d819d819b60a6a066d81fe819b60e26066d8341819b60cda072b84a18189a0e2702c70389c1f340e2703bd0389c1fb40e2707dd0389c257c0e2705110389c0fd40e2703f90389c14240e2705330389c01640e2705350389c0d0c0e2708e10389c15340e2703df0389c13240e27064d0389c0bc40e2709570389c04bc0e2703290389c1efc0e2702dd0389c21fc0e2701ef033540ef607ea03bd81fc80ef60a1203bd829280ef6067603bd828880ef606aa03bd81a180ef611c203bd82a680ef60aa603bd81c480ef609b203bd81c580ef6097e03bd82bd80ef60a6603bd829a80ef607fa03bd80c880ef6033603bd80ca80ef6033203bd82b880ef60a6203bd839780ef60e5a03bd838981a0a058f095f0163c1444058f03f50163c0fe4058f05090163c14cc058f00590163c0d54058f03430163c2384058f054d0163c154c058f03890163c1364058f038b0163c12fc058f057b0163c14d4058f03df0163c19ec058f06790163c1324058f05c50163c0bc4058f042b0163c10c4058f09570163c0b1c077b012f01dec0644077b019501dec15c4077b0883039740b1e068602c7847080b1e0a9a02c782a980b1e071202c7826c80b1e071602c781fa80b1e07f202c7828480b1e0a6602c781aa80b1e0af202c781f680b1e07d202c7819480b1e0caa02c781a680b1e020602c7807e815d20157095f0055c1444015703f50055c0fe4015705090055c1494015703490055c241c0157033b0055c0d0c015708e10055c1534015705530055c0e24015704d90055c0e2c0157038d0055c14cc015705350055c13d4015705210055c0d54015705790055c0fb4015703e90055c0ff4015703510055c04740157073d0055c20c40157049d0055c1cac0157094d0055c14c40157091d0055c095c015702e10055c20840157091b0055c1da4015703410055c17d4015708fd0055c06bc015700ab0163c0274058f07b50163c0b1c077b05ef01dec07bc077b066f01dec10fc077b052f01dec1f34077b07e901dec0ed4077b03bd03cec18cc0f3b06ef01a6410fe093a043f81fa810fe07f2043f8284810fe0a6a043f8170810fe0686043f819d810fe07fa043f8410810fe03de043f8337810fe04ae043f81f6810fe07d2043f821f81e760cf6079d820f81e760f3a095383018254e115607d6821fc0fd4087f03f9021fc1424087f0535021fc0b84087f03ed021fc0fa4087f03e1021fc110c087f07e1021fc21cc087f0291026a40b1e093a02c781a180b1e0ed202c781fa80b1e07f202c7828480b1e0a4a02c7818880b1e0a6a02c781f380b1e07be02c781fe80b1e07d602c7822680b1e10ea02c7839480b1e099202c7833d80b1e12a602c7816180b1e058e043f82ef810fe08b6043f832d810fe087e095d831b80af212a7034304a9c238412a7054d04a9c154c12a7038904a9c0fd412a703f904a9c142412a7053304a9c0d4412a7052f04a9c1f7412a703b504a9c0ef412a706ef01a642536093a094d84af8253607ea094d81fc825360a12094d8292825360676094d829a8253607fa094d8191825360be6094d83138253604b2094d84a18253212a3094704a8c257c12a3094104a8c0d2412a303f504a8c0fe412a3050904a8c149412a3033b04a8c24cc12a3031104a8c0d0c12a308e104a8c153412a3055304a8c0e2412a304d904a8c0e2c12a3038d04a8c14cc12a3053504a8c0d5412a3057904a8c0ff412a3095304a8c0c1c12a3051d04a8c257412a3011d04a8c1cf412a3083104a8c127412a3096104a8c0d4c12a3095104b1c258c0681) (ReplayFast.packedGroup 3 0x1ab82a9806ae071201ab8406806ae068201ab827a806ae0a4201ab81fa806ae07f201ab83cc806ae02b601ab83c0806ae0e4a0810807ec0fd401fb03f9007ec142401fb0533007ec14d401fb03ed007ec0fa401fb03e7007ec0a9c01fb029f007ec18ac01fb0251032a402ae07ea00ab81fc802ae0a1200ab8299802ae0a6a00ab84a3802ae015600fd8195803f6053200fd81528077a015709470055c0fd4015703f90055c1424015705350055c2544015700ab007ec095c01fb025902f9402ae126600ab84a0802ae128e00ab84a8802ae015600fd80ef803f6093a00fd8499803f6128200fd84a3803f612a200fd8055803f603be00fd81fa803f607f200fd8284803f60a4a00fd819d803f60a22))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38900efc136403bf038b00efc12fc03bf057b00efc0fb403bf03e900efc0f9c03bf03eb00efc135403bf065500efc21b403bf035900efc0c4c03bf07dd00efc093403bf031f00efc09f403bf01ab00efc15c403bf087700efc21cc03bf02c300efc0d2c03bf072900efc177c03bf074900efc196c068901ab81a8806ae068601ab8470806ae0a9a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f900efc142403bf052500efc241c03bf053300efc016403bf034300efc0ff403bf08e100efc205c03bf054700efc150403bf056900efc0d5403bf054d00efc154c03bf) (ReplayFast.packedGroup 0 0xefc235403bf04ab00efc0d2403bf091d00efc257c03bf051100efc0fd403bf))))))
def a0 : List (Nat × Nat) := [(85,0xc004281a00a0049), (126,0x1de0d00678334122085), (129,0x1c20d0067830015c08504001b80d0050), (213,0x5a806b827810a08003f81f40dc05c02500f804000e), (239,0x3b81d80e1068033c19a0c005802b814209e047821410006e), (905,0x16007f03801980c804282000a0020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10181c48040609b2010181c580406071a010182998040606aa010182bc8040607da010181fe8040611b20101819d804060202012981ad804a6108e01298086804a60222012981a4804a609ba012982e1804a611be012984728116a020308d90080c0cec020303f50080c0fe4020305090080c14d4020302570080c03ec020304ab0080c12ec020302f30080c0bb4020303430080c0fa4020303e10080c0f7c020303fd0080c1764020308230080c2084020308dd0080c1a1c020306850080c1ebc020301c10080c10b40203028d0080c22bc020307d30080c07fc020302c90080c18f4020301db0080c0af4020305e90080c0a040bb900fd81ac803f606aa00fd81a1803f611c200fd82a6803f60aa600fd81c4803f609b200fd81c5803f6097e00fd82bd803f607ea00fd81fc803f60a1200fd8299803f60a6a00fd81fe803f6032a00fd80c5803f6111600fd846c803f60ae200fd819d803f6053200fd82ec81eba01f703f5007dc0fe401f70509007dc14d401f703ed007dc0fa401f70291026a401c607ea007181fc801c60a120071829a801c604ae00718255801c601560071825d801c605da00718063801c6068600718470801c60a9a007182a9801c6071200718299801c609ea00718290801c607da007181f4801c607d6007181a8801c606b20071807d801c611b20071823b801c601fa007181a0801c6091a00718488801c60202007181a4801c603b60071814e801c6123e00718038804a6026201298097804a6065201298084804a60caa012981a3804a60a02012983ee804a6049a01298338804a6061601298104804a6046e01298406804a608c20129843b804a605fe012982a7804a606b601298040804a602c60129801781ab2020309110080c13d4020305210080c1234020300ab0080c031c020303f50080c0fe4020305090080c14cc020303430080c2384020303030080c24a4020301010094c1d0c025d00fd807d803f611b200fd81fa803f607f200fd8284803f60a6a00fd812b803f6095600fd8055803f6097600fd8176803f6062200fd81aa803f6068600fd8470803f60a9a00fd82a9803f6071200fd826c803f6071600fd825f803f60af600fd81a8803f605f200fd80e0803f6120600fd8300803f6069200fd818f803f60fe600fd848e803f6101a00fd8080803f6025200fd807e8056e02c6015b80ad806ae0a9e01ab82b8806ae053209608094c0be4025309030094c0d24025301c10094c0d54025303430094c23840253054d0094c154c025303890094c13640253038b0094c12fc0253057b0094c0fd4025303f90094c1424025305350094c0c34025300850094c243c0ae1010181fa8040607f201018284804060a660101829a8040607da010181f48040607c2010181f580406065201018084804060caa010181a380406049a010180f0804060a020101833880406041205d4807ec02ac01fb0477007ec031c01fb03f5007ec0fe401fb0509007ec14cc01fb04f5007ec148401fb012f007ec05d401fb0743007ec02440d8d00fb81fa803ee07f200fb8284803ee0a6a00fb812b803ee095600fb8055803ee097600fb8176803ee068600fb8470803ee0a9a00fb82a9803ee071200fb8299803ee07c200fb81fe803ee06a200fb819d803ee01f600fd817c803f6124600fd80e0803f60bb600fd8481803f6121e00fd8300803f60dce00fd81a4803f606b600fd83f9803f605e200fd802d803f6113600fd8406803f604d200fd8211803f6121600fd80ad803f606ae00fd830a803f602fa00fd8359803f60fce00fd80a4803f6089a0528807dc235401f70343007dc0ff401f708e1007dc205c01f70547007dc150401f70569007dc0fd401f703f9007dc142401f70535007dc02ac01f70485007dc0cec01f70257007dc12ac01f704bb007dc0bb401f700c7007dc0d5401f7054d007dc154c01f70389007dc136401f7038b007dc12fc01f7057b007dc14cc01f704f5007dc148401f70579007dc0fb401f703e9007dc0d0401f704a5007dc123401f700cf007dc0d2401f701db007dc249c01f7029d007dc170c01f7091f007dc237c01f70131007dc04bc01f70329007dc042401f70101007dc03ec01fb0655007ec0d1c01fb0575007ec1f7401fb0913007ec23d401fb0345007ec239c01fb051d007ec21c40ae100cf846a8033e07ea00cf81fc8033e0a1200cf829a8033e097600cf827a8033e0a4200cf81a08033e091a00cf81a18033e07fa00cf84708033e102e00cf82a38033e0a8200cf82b48033e094a00cf819d8033e05e600cf81aa8033e0a9a00cf82a98033e071200cf826c8033e071600cf825f8033e0af600cf82998033e07c200cf81ef8033e06a200cf81818033e0f6200cf802d8033e0c7a00cf83908033e0f6a00cf83cc8033e0ae200cf82ec81a12018f03430063c2384018f054d0063c154c018f03890063c1364018f03f50063c0fe4018f05090063c14cc018f05350063c0334018f00cf0063c12ec0a6100ab846a802ae062200ab81aa802ae068600ab8470802ae0a9a00ab82a9802ae071200ab826c802ae071600ab825f802ae0af600ab81fa802ae07f200ab8284802ae0a6600ab829a802ae07da00ab81f4802ae07be00ab81fe802ae0a2200ab8292802ae102e00ab82a3802ae0a8200ab82b4802ae128200ab81a4802ae120e00ab80558031e063200c7808f8031e018200c780668031e019e00c780948031e018e00fd8296803f60a6200fd819f803f60aaa00fd84af803f6123a00fd8255803f6124200fd81a0803f601fa01ab8107806ae09aa01ab832a806ae10da01ab81ac806ae062601ab83ee806ae049a01ab818f806ae035601af82b8806be05c201af843b806be099201af8230806be0c9a01af80d78077a041f05110107c0fd4041f03f90107c1424041f05250107c241c041f05330107c0164041f05350107c13d4041f05210107c0d0c041f08e10107c0a54041f02910107c0d1c041f03590107c01f4041f06cd0107c027c041f07590107c22e40f59) (ReplayFast.packedGroup 3 0x3d825d800f60686003d8470800f60a9a003d82a9800f60712003d826c800f60716003d81c6800f609ea003d8290800f606aa003d82bc800f607da003d81f4800f606a2003d808b800f6021a003d8088800f60692003d826e800f603b6003d8481800f61202003d83a9800f6091a003d8488800f60f32003d848f800f60062003d8027800f611ee003d83d1800f60a52003d82a7800f60436003d801e804a608b601298266804a6049a0654801ec0fd4007b03f9001ec1424007b0535001ec238c007b01cd001ec0d14007b061b001ec0bfc007b01d3001ec0d1c007b007d001ec00f40d91010181958040607ea010181fc804060a120101829a8040604ae010181a18040611c2010182a6804060aa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3df0027c243c009f066b0027c1a14009f082b0027c0bec009f01c10027c0904009f02370027c0cc4009f02f10027c18f4009f028d0027c247c009f05010027c21b4009f016b0027c01f4009f031f0363400f60622003d8080800f607ea003d81fc800f60a12003d8299800f60a6a003d8090800f60236003d8195800f604ae003d807d800f606b2) (ReplayFast.packedGroup 1 0x9f03f50027c0fe4009f05090027c14d4009f02ed0027c12ac009f02570027c03ec009f00fd0027c0d64009f04bb0027c0bcc009f03430027c0f84009f))))
def a1 : List (Nat × Nat) := [(30,0x70833c19a0c104281fc0de049), (39,0x7f83b81c20cf066830417c0850360124082030), (56,0xfc070833c19a08504001b80d0049), (85,0x6002140d0049), (99,0x6082140a2049), (103,0x1b3070833c18209e04281b80a002f), (125,0xfd070834019a085), (126,0x4001f80de067830410a081), (128,0x70833c19a0c806082140de040)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91846a8024607fa009181a18024607ea009181fc802460a120091829a8024601560091825d802460152009180288024611b20091801e80246014200918059802460692009180428024608ee0091827a802460a4200918063802460a66009180c8802460dd200918067802460682009180e080246025200918097802460e860091847f802460ad2009182a0802460a8e0091809c802460d720091817e802460d820091817f80246012201358049804d6030a0135809a8054602ea0151809e8054609560151812b8054605da0151830080546063e0151849180546067a0151828d805460622015181f38054602a2015b81ac8056e0fae015b836d8056e0b9e015b81d98056e0a1a015b81a28056e000e068a80a8c0c7c02a3034d00a8c0fd402a303f900a8c142402a3053500a8c12ec02a3034300a8c238402a3054d00a8c154c02a3038900a8c14cc02a303e900a8c0fac02a3035100a8c083402a307f500a8c179402a3080d00a8c0d1c02a306ff00a8c1e5c02a303cd034f404a6069a012981fa804a607f201298284804a60a6a0129812b804a6095601298299804a6068601298470804a60a9a01298194804a60f7e01298085804a612b601298106804a6054e05008067c0214019f03f50067c0fe4019f05090067c14cc019f01910067c0bcc019f03430067c2384019f054d0067c154c019f03890067c13d4019f05210067c0d44019f09110067c1e64019f07850067c1c84019f08cd0067c21640d4500b381fa802ce07f200b38284802ce0a6600b380c8802ce0a6a00b3825d802ce08ee00b38054802ce068600b38470802ce0a9a00b382a9802ce071200b381a8802ce120600b38488802ce010e00b3848f802ce006200b380bc81cfa015303f50054c0fe4015305090054c14d4015304bb0054c13d4015305210054c24740153048d0054c240c06910051846a801460686005181fe8014611c20051840b801460a8e005182a0801460ad2005181fa8014607f200518284801460a6a0051805580146090a0051801e801460142005181a68014604ae0051825580146097600518176801460a66005180678014605f600518252801460c16005181a08014612060051818e801460bb6005181a48014600b6005184868014602a2005180548014600a200b3809c802ce016601298003804a6068a012980f1804a60ee60129832e804a606ae01298184804a603e6012980c6804a60dae012980a480d2a016704ab0059c02ac016703f50059c0fe4016705090059c14d4016702ed0059c095c0167060b0059c0c740167003d0059c02840167034d0059c12ec016700c70059c14cc016706dd0059c1a9c0167000f0059c02cc025303470094c04bc025301e10094c1dd401f900cf846a8033e068600cf81fe8033e11c200cf840b8033e0a8e00cf82a08033e0ad200cf81fa8033e07f200cf82848033e0a6a00cf825d8033e018e00cf82a68033e0aa600cf81c48033e09ea00cf82908033e06a200cf80948033e020200cf80288033e019e015b81a48056e1206015b83e18056e0f3207b48067c0fd4019f03f90067c1424019f05350067c12ec019f02ed0067c14cc019f03430067c2384019f03fd0067c016c019f00cf00adc226c02b701c100adc176c1215010180638040607ea010181fc804060a1201018299804060202015b81a48056e00b6015b83488056e0d52015b80068056e000a05608094c0bcc025300c70094c0fd4025303f90094c1424025305330094c13d4025305210094c0d0c025308e10094c00c4025301010094c0d240253005b0094c226c0e41010184938247a014303f50050c0fe4014305090050c14d4014304bb0050c0c44014303430050c23840143054d0050c154c014303890050c13640143038b0050c0e34014305330050c13d4014305210050c0cac014301210050c0284020308d90080c0cec0203011b0080c211c020303490080c240c0203048d0080c2444020301010094c00c4123d011b81fa8046e07f2011b82848046e0a6a011b812b8046e0956011b81f08046e07be011b81fe8046e0bb2011b846e8046e014e011b83438046e085a011b82648046e0cf6011b83f081f32020303430080c23840203054d0080c154c020303890080c13640203038b0080c0e34020303f50080c0fe4020305090080c14cc020304f50080c1484020303510080c0d6c020308470080c0d24020309030080c1e64020307c303da4029e07ea00a781fc8029e0a1200a7829a8029e068600a781fe8029e0bb208208050c0fd4014303f90050c1424014305330050c14d4014301210050c046c0143032b0050c0d34014304bb0050c031c014303110050c0d0c014308e10050c1534014305530050c0e24014304d90050c0e2c0143038d0050c13d4014305210050c0d54014305790050c0d440143004f0050c0d6c014308470050c0434014301110050c0d24014304dd0050c240c014309010050c1d4c0143048d0050c2444014307990050c0284014f091f0053c02d4014f00a70080c00c4020306ab0080c1a8c020300710080c1e3c020303bb0080c0f0c0ddd007181e5801c6079e06ae8027c0fd4009f03f90027c1424009f05350027c095c009f04ab0027c0bb4009f03430027c0f84009f03df0027c013c00e306870038c19ac00e3082b0038c132400e3042d0038c19ec00e307e103e64013e07ea004f81fc8013e0a12004f829a8013e04ae004f818b8013e0976004f81798013e05da004f81918013e07c2004f81ef8013e0442004f81118013e045a004f831e81c12007b03f5001ec0fe4007b0509001ec14d4007b0257001ec12ac007b0317001ec02ac007b04bb001ec0bcc007b02ed001ec0c8c007b0311001ec0d54007b0343001ec2384007b054d001ec154c007b0389001ec1364007b038b001ec12fc007b057b001ec14cc007b03e1001ec0f7c007b00fb001ec03f4007b0071001ec0cac007b011b001ec0484007b0101001ec00f4009f05710027c013c025302210094c088c0253022d0094c18f40e09) (ReplayFast.packedGroup 3 0x1f809c8007e0e86001f83608007e0d72001f80488007e0006001f800f804a60916012981d081a4a012306dd0048c1a940123000b0048c0e5c0915000780558001e018e000781fa8001e07f2000782848001e0a660007829a8001e03c2000780f18001e068e000781a28001e001e000780858001e000e0091809780246026206dc8028c02ac00a300a90028c00f400a300a10028c0d3400a303f50028c0fe400a305090028c14d400a304bb0028c031c00a305330028c0ff400a300510048c2364012304770048c0644012306e90048c02cc012303490048c033c012303410048c0704012301290048c04bc012301310048c0244026b01e1009ac078c026b0347009ac0d14026b000f009ac001c0db9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d9000fc11dc003f0191000fc02cc003f0349000fc0214003f00cf000fc0d04003f0923000fc0704003f031d000fc1804003f031f000fc001c003f001f0094c0ca4025307bf0094c042c025305010094c084c068d001f80558007e018e001f81fa8007e07f2001f82848007e0a66001f827a8007e0a42001f80978007e027a001f809d8007e0262) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x34d000fc0fd4003f03f9000fc1424003f0535000fc095c003f04ab000fc12ec003f02ed000fc031c003f0533000fc0d0c003f08e1000fc1534003f0051000fc0cec003f) (ReplayFast.packedGroup 0 0x3f00ab000fc02a4003f003d000fc0284003f))))))
def a2 : List (Nat × Nat) := [(3,0x16208504001b80d004d02480c002200e), (15,0x1c20cf04281fc0d0049), (30,0x1c20cf06682140d0049), (39,0xff077038419e0cc064030410a041), (56,0x5300d805b028013408801b), (72,0x5540a404400d00580280134092030013804401c008), (83,0x1fe0e40708304166085), (84,0xe1067830410a00f), (103,0x10a07f0370140082030017807c02200e), (128,0x5a8088030410a04d024808002200e), (141,0xff077038419e0cc0640304166085)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd81ac802f6014200bd825d802f6007a00bd81a7802f605da00bd8063802f606aa00bd81a1802f611c200bd82a6802f60aa600bd81c4802f609b200bd81c5802f6097e00bd82bd802f60a6600bd81f6802f607d200bd81f0802f60dee00bd832a802f6085a00bd8221802f6088200bd8059802f6025e00bd808a802f6023200bd82b8802f6069200bd824d802f60442066a8059c0d54016703430059c23840167054d0059c154c016703890059c13640167038b0059c12fc0167057b0059c0fd4016703f90059c1424016705330059c06540167018b0059c2364016705710059c029c067500a181fa8028607f200a18284802860a6600a1829a8028607da00a181f48028607c200a181f580286065200a18084802860dee00a1832a80286068e00a182238028603c206708003c0fd4000f03f90003c1424000f05350003c02ac000f04bb0003c00f4000f001f0003c0d3c000f00c70003c14cc000f00070050c0d6c0143093f0050c04540143013f0050c033c014300a10059c0d1c016701e1008040286015600a180638028607ea00a181fc802860a1200a1829a80286097600a1827a802860a4200a1800f80286069e00a1827b80286000e00a181ad8028606a200a181a18028611c200a182a6802860aa600a183de802860a6600a1808a80286127e00a1805c80286023600a181a480286014200b3809f802ce016e00b3805e802ce069a00b3801e802ce064600b38007802ce021600b38444802ce01660129836e804a610a2012981d8804a6000a0129846c804a60da60129840b816aa023700ab008dc031c023703f5008dc0fe402370509008dc14d4023704bb008dc00f402370007008dc0d6c02370533008dc007c0237034f008dc04540237093f008dc04fc023700cf008dc02dc023700bd008dc0d34023704f5008dc1484023704f7008dc0c8c02370343008dc238402370351008dc076c0237091f008dc244402370101008dc003c0237010b008dc02cc023706dd008dc2144023703b1008dc0014023708d9008dc1b4c0237081702d54040607ea010181fc804060a120101829a80406068e0101814980406042605008067c0fd4019f03f90067c1424019f05330067c0d0c019f08e10067c1534019f03590067c1efc019f018b0097402ce069a00b3801e802ce09ea00b38290802ce09ee00b381fa802ce07f200b38284802ce0a6600b38007802ce0dfe00b3836e802ce016200b380018122a0143003d0050c13d4014305210050c0d0c014308e10050c0d44014309110050c24a4014300cf0050c1ed411b1000781fa8001e07f2000782848001e0a6a000780558001e09760007827a8001e0a420007800f8001e069e0007827b8001e05e6000781768001e0686000784708001e0a9a000782a98001e0712000782998001e07c2000781ef8001e06a20007800380286065600a1814d80286054a00a181a480286122a00a1831f80286017200a1805d8028600b600a181a0802860e7600a1848880286125200a18050802ce0f6a08d8802dc088c0dcd0007800f8001e069e000781fa8001e07f2000782848001e0a6a000780558001e0976000781798001e05da000781f08001e07be000780038016e009e005b802d802ce069200b3848a802ce0c7e00b3805c802ce017600b38050802ce068200b380e0802ce044606e48050c00f4014304f50050c1484014304f70050c0d0c014308e10050c1534014305530050c0e24014303510050c1cec014309110050c24a4014308cd0050c21640d45005b81fa8016e07f2005b82848016e0a6a005b825d8016e007a005b827a8016e0a42005b827b8016e018e005b81a18016e11c2005b82a68016e0aa6005b81c48016e06a2005b81108016e00a2005b81a08016e0e76005b84888016e1066005b805b8247a00a3049b0028c0fd400a303f90028c142400a305350028c0bb400a305330028c0d0c00a303ed0028c0f8400a303df0028c0ff400a303eb0028c070400a308230028c0acc00a302ad045b4013e0936004f819a8013e07ea004f81fc8013e0a12004f829a8013e0976004f81768013e0686004f84708013e0a9a004f82a98013e0712004f826c8013e0716004f81c68013e0a66004f81aa8013e0af2004f81f08013e07be004f80898013e021e004f808c8013e09ba004f81a48013e0e02004f81108013e0f52004f83438013e0cd6004f81a58013e009e005181a08014603820051845a801460ffe0051822a81852009f003d0027c13d4009f05210027c13dc009f03430027c2384009f054d0027c154c009f03890027c0d44009f073b0027c2444009f08f70027c00c4123d0007824d8001e069a000781fa8001e07f2000782848001e0a6a000780558001e09760007801e8001e003e000781a78001e05da000781a18001e11c2000782a68001e0aa6000781c48001e09b2000781c58001e071a000782998001e06aa000782bc8001e07fa0007846c8001e0676000782ec8001e014e000783438001e0cd6000783db8001e0f7e000780038013e0226004f808781372007b03f5001ec0fe4007b0509001ec14cc007b005b001ec249c06910007846a8001e07fa0007846c8001e0676000780558001e07ea000781fc8001e0a120007829a8001e05da0007824d8001e0bb2000783d78001e0a66000781a18001e11c2000782a68001e0aa6000781c48001e09b2000781c58001e097e000783438001e0cd6000783db8001e11160007840b8001e0a8e000782a08001e0ad2000780538001e064a0007825d8001e09ea000782908001e003e000781a78001e09ee000780638001e06aa000782bc8001e06a2000780978001e000e003d8098800f6027e003d8080800f6110e003d817d800f60682003d832e800f603d20944800fc02ac003f0311000fc0d54003f0343000fc2384003f054d000fc154c003f0389000fc1364003f038b000fc12fc003f057b000fc0fd4003f03f9000fc1424003f0535000fc00f4003f001f0027c15c4009f02990027c013c00a3011b0028c0cec11b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4f80998013e027a004f81a98013e018e004f81a18013e11c2004f82a68013e0aa6004f81c48013e07ea004f81fc8013e0a12004f829a8013e06a2004f847c8013e1162004f81a48013e03b6004f800f8013e067e004f84988013e04be004f819f8013e0686004f84708013e0a9a004f82a98013e0712004f81fa8013e07f2004f82848013e0a66004f829a8013e09ea004f82908013e06a2004f82798013e120a004f817d8013e05e2004f834a8013e023a0832800fc13d4003f0521000fc23bc003f04f7048f4001e0156000781aa8001e0686000784708001e0a9a000782a98001e07120007826c8001e07160007825f8001e0af6000781fa8001e07f2000782848001e0a6a0007827a8001e0a42000781768001e09760007800f8001e069e0007827b8001e007a000780038013e04ba004f8027802ce026200b3809f802ce123200b3848a802ce0ae200b38110802ce122e00b3848f802ce05f608228027c02ac009f001f0027c001c009f03f50027c0fe4009f05090027c14d4009f025d0027c03ec009f03590027c0284009f04bb0027c00f4009f034f0027c031c009f03550027c0d0c009f08e10027c1534009f05530027c0e24009f04d90027c0e2c009f04bf0027c15ec009f05330027c02f4009f029f0027c0a34009f00b30027c04bc009f01150027c15c4009f00a70027c013c0237033b046c402f6015600bd800f802f6000e00bd81fa802f607f200bd8284802f60a6a00bd812e802f601f6) (ReplayFast.packedGroup 0 0x4f809f8013e0262))))
def a3 : List (Nat × Nat) := [(3,0x7082140d0049), (15,0x11006082bc10a0610278124060011), (30,0x214062011), (39,0x1710b0038019a0c1042813c092030), (40,0x3fc1dc0e106082f813e085), (45,0x4001fe0e1068030413e08e), (80,0x34019c0cd06082140fa06d), (103,0x17007e033010a07f03701a00a0030), (128,0xfd06082c010a02c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb382bc802ce07da00b381f4802ce06a200b38080802ce114e00b38418802ce127600b38145802ce025e00b381ab802ce021600b3806c802ce0aaa00b3834a802ce0d1e00b38227802ce0e8e00b3818f802ce101a00b38296802ce0fba050e8051c0d0c014708e10051c1534014705530051c0e24014704d90051c0e2c014704bf0051c0fd4014703f90051c1424014705330051c14d4014701930051c065c0147072f0051c1cb40147093b04534007e0692001f80038007e06a6001f80558007e018e001f84998007e0686001f84708007e0a9a001f82a98007e0712001f826c8007e0716001f825f8007e07ea001f81fc8007e0a12001f82998007e0a6a001f827a8007e0a42001f819f8007e03ca001f800f8028e009e00a3817d8028e037e00a381a08028e125200a384958028e011a00a380cd8028e032600a3808e8028e11b200a383978028e11e600a380808028e00a600a383ac82422011b03430046c2384011b054d0046c154c011b03890046c0d4c011b03510046c1eac011b02fb0046c0c44011b03f50046c0fe4011b05090046c14cc011b05350046c0fb4011b03e90046c0f9c011b03e10046c0f7c011b08ad0046c227c011b06950046c0c7c011b025f0046c034c011b062f0046c18ac011b078f0046c14bc011b029f0046c12dc011b00df04404013e07ea004f81fc8013e0a12004f829a8013e05c6004f819f8013e03ca004f82998013e0686004f81f68013e07d2004f81f38013e07c2004f81ef8013e07fa004f81f58013e09fe004f82798013e0c8a004f81528013e0566004f81568013e0c76004f81118013e096a08b6800fc0fd4003f03f9000fc1424003f0535000fc02ac003f033f000fc0794003f0933000fc001c003f0003000fc0d4c003f00c7000fc0c44003f0343000fc2384003f054d000fc154c003f0389000fc1364003f038b000fc0e34003f0533000fc0d54003f035b000fc1cf4003f018f000fc04bc003f0329000fc0014003f02fb000fc13cc003f025f000fc0d34003f00cf000fc042c0201000581a98001607ea000581fc800160a12000582998001606b6000580c780016068600058470800160a9a000582a9800160712000581a880016117e0005829a800160e260005834d8001604be0005818f821b2000703530001c031c000703430001c23840007054d0001c154c000703890001c0fd4000703f90001c1424000705330001c14d4000703e90001c0f9c000703510001c04c4000701390001c04fc000700050001c0d6c000708bf0001c063c0007001f0001c0d24000701170001c23e4000700030027c14b4009f02530027c013c011b033f0046c0794011b06630046c0bec011b01bf0046c1e54011b008d01a04013e09ea004f82908013e11de004f82478013e124a004f834a8013e01b20356800fc0d4c003f03f5000fc0fe4003f0509000fc14cc003f0005000fc0d6c003f018f000fc0d0c003f08e1000fc1534003f0553000fc0e24003f0351000fc22fc003f013f000fc04c4003f00c7000fc0c44003f04d9000fc0e2c003f04bf000fc14d4003f03ed000fc0fa4003f004f000fc0cfc003f08ef000fc007c014707130051c1a540147069b0051c14b4014700d30051c0c7c014702530051c1e3c0147062f0051c037c0147029103974013e09ea004f82908013e125e004f84968013e069e004f848c8013e098203408002c04fc000b01310002c04cc000b013b0002c04f4000b03530002c031c000b03430002c2384000b054d0002c154c000b03890002c1364000b038b0002c0e34000b03f50002c0fe4000b05090002c14cc000b05350002c13d4000b05210002c0d54000b05790002c0d44000b00050027c0d34009f00030027c0d24009f004f0051c0cfc0147092f0051c24c40147092d0051c0d3c014703410051c22c4014704c10051c20cc0147011d0051c044c0147010f0051c1a64014704dd0051c21f4014707510051c028c0ddd004f81fa8013e07f2004f82848013e0a6a004f814d8013e0442004f81718013e0622004f81a18013e11c2004f82a68013e0aa6004f81f08013e07be004f84778013e003e004f848f8013e0a5a004f81788013e093a004f844a8013e0c2e004f83358013e085a004f82648013e0cfa004f83f081f320007034d0001c04fc000701310001c04cc000703530001c031c000703110001c0d0c000708e10001c1534000705530001c13d4000705210001c23e40007052d0001c013c0007033f0001c23bc0007048f0001c1a44000706a90001c002c0007000302454013e06a6004f81a18013e11c2004f82a68013e0aa6004f81c48013e07ea004f81fc8013e0a12004f82998013e0a6a004f827a8013e0a42004f81f48013e07ce004f81a88013e04b2004f80f28013e0cc6004f83158013e05f6004f80df8013e05e2004f81a08013e0f56004f84948013e113e004f83da8013e033608d88002c0fd4000b03f90002c1424000b05350002c0b8c000b01310002c04cc000b03530002c0d0c000b08e10002c1534000b05530002c0e24000b04f50002c1484000b03e90002c0f9c000b03510002c013c000b052d0002c1274000b02990002c094c000b00b30002c0d24000b0005005ec0cfc017b01e5005ec198c017b062b005ec0bec017b01bf005ec0bc4017b0341005ec1eac017b0929005ec1ed4017b07a7005ec1e8c017b08d9005ec14a4017b054f005ec08b411a1000581a48001607ea000581fc800160a120005829a8001605c600058063800160a660005827a800160a42000581f48001607c2000581f58001611de00058247800160e6200058348800160d52000581a280016000600058002802f603c600bd8245802f6073600bd8004802f611e200bd827c802f6068e00bd8113802f6041200bd814a802f60ce200bd8335802f6088a06288059c0fd4016703f90059c1424016705350059c0a640167049d0059c0b8c016703110059c0f7c016702210059c24bc016706170059c0cfc016704c90059c23bc0167064d0059c0bc4123d) (ReplayFast.packedGroup 3 0xb380598043e06b2010f805e8043e01b2010f80698043e0e5a010f83c78043e0a5e010f806f8043e0586010f834d8043e119e010f83a38043e0532052c805ec028c017b0343005ec2384017b054d005ec154c017b0389005ec0fd4017b03f9005ec1424017b0535005ec0fb4017b03e9005ec0d44017b0695005ec1a3c017b0747005ec0c7c017b00e1005ec14b4017b0555005ec094c017b074b005ec0a340c5d00b38003802ce06a600b38055802ce044600b3825a802ce014600b3800f802ce11de00b381a4802ce126600b38001802ce018e00b381a1802ce11c200b382a6802ce0aa600b381c4802ce09b200b381c5802ce071a00b381fa802ce07f200b38284802ce0a6600b3829a802ce06aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb3800f802ce11de00b38063802ce126600b381a1802ce11c200b382a6802ce0aa600b381c4802ce09b200b381c5802ce097e00b381a8802ce044600b3825a802ce0146) (ReplayFast.packedGroup 0 0xb381fa802ce07f200b38284802ce0a6a00b38055802ce05c600b38003802ce06a6))))
def a4 : List (Nat × Nat) := [(1,0x5c42c00e00608214092030), (2,0x16007f03b01c00c804882140a0020), (15,0x15c0850340124060010), (39,0x1fe0c1057028010a010), (70,0xb003fc1c00b00570284122085040014009201f), (81,0x1fe0de05f0214102061), (89,0x7f82c015c09f04281a0092030), (94,0x5802000ff06f02f810a07d03081600a0020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33f000fc031c003f0129000fc013c003f01bf000fc023406810003846a8000e000e000381a98000e0156000380638000e1266000381a18000e11c2000382a68000e0aa6000381c48000e07ea000381fc8000e0a120003829a8000e07fa000381a88000e003e000380ed8000e0006007f8171801fe0442007f814d801fe0166007f803f8036611b200d9819d80366102e00d982a3803660a8200d982b48036601b2011b81a08046e0f56011a806cc0fd401b303f9006cc142401b30535006cc0a6c01b30343006cc238401b3054d006cc154c01b30389006cc0ff401b30351006cc12d401b3091b006cc028c01b3042b006cc24d401b30939006cc1d1c01b301a90296401fe06a6007f8059801fe07ea007f81fc801fe0a12007f829a801fe0536007f8110801fe05c6007f8063801fe0686007f8470801fe0a9a007f82a9801fe0712007f826c801fe0716007f825f801fe0a66007f81a8801fe0336007f803f80366096a00d98467803660cd600d9806c804d6089e0135805e804d6101a013583ea81cba01b30343006cc238401b3054d006cc154c01b30389006cc136401b3038b006cc12fc01b30351006cc0364026b00d3009ac1cb4026b02c30297401fe06a6007f81fa801fe07f2007f8284801fe0a66007f80cd801fe0252007f819f801fe0166007f829a801fe0536007f8110801fe05c6007f80ed801fe018e007f81a1801fe11c2007f82a6801fe0aa6007f81c4801fe09b2007f81c5801fe097e007f827a801fe0a42007f81a8801fe0682007f8272801fe091a007f83d5801fe115a007f848f801fe0d2a007f8018801fe01b2007f8069801fe11ee007f844e801fe0e5a007f8297801fe0a52007f803f804d6058601358438804d603ee013582a7804d60c3201358121804d603fe045e8094c0d4c025300b30094c0fd4025303f90094c1424025305350094c0a6c025302210094c076c025300c70094c0c44025303430094c23840253054d0094c154c025303890094c14cc025303ed0094c0fa4025303e10094c0d440253092f0094c24b40253034f0094c0d04025308b10094c046c0253019b0094c22b40253089f0094c1a540253031f0094c097c025306330094c034c0253062f0094c14bc0253028903ef4046e11aa011b81fa8046e07f2011b82848046e0a6a011b81718046e06a6011b80638046e0686011b84708046e0a9a011b82a98046e0712011b826c8046e0716011b825f8046e0a66011b81fe8046e11b2011b819d8046e102e011b82a38046e0a82011b82b48046e126a011b80c98046e032e011b80518046e0e5e011b83968046e021e011b808d804a60462012980fb804a60a3a01298168804a6105e0129830c804a6059a05f8808dc23640237033b008dc0fd4023703f9008dc142402370535008dc0b8c023703fd008dc20f40237020d008dc1474023702c5008dc202402370619008dc1074023702d503044043e11b2010f819d8043e0cba010f82f38043e03ee010f810681472016708d50059c0d0c016708e10059c0fd4016703fd0059c0fe4016708ef0059c0cfc0167092d0059c0d04016700390059c20fc016708d90059c15a4016708170059c151c0a81000381fa8000e07f2000382848000e0a6a000380558000e003e000380ed8000e1266000380038000e000600b381a9802ce018e00b38299802ce06b600b380c7802ce000a00b3817d802ce11de00b3827f802ce09e600b3819f802ce069e00b3812f802ce022a00b381a6802ce019e00b38097802ce021601008002c2354000b03530002c0fd4000b03f90002c1424000b05330002c0d6c000b018f0002c0d0c000b08e10002c1534000b05530002c0e24000b03510002c22fc000b00c70002c0c44000b04d90002c0e2c000b04bf0002c14d4000b04f50002c1484000b03fd0002c227c000b06950002c24d4000b069b0002c0c74000b00d90002c034c000b05690002c0c7c000b072d0002c1e3c000b05410002c0bac000b00df0002c0f24000b05470002c1cbc000b08170002c0a44000b08d90002c00140167086d0059c140c0167033f0059c0acc016702530059c137c0167034f0059c0cb4016704f70059c04540167078b03614007e11aa001f84998007e0156001f80038007e0006001f81a98007e018e001f81888007e0686001f84708007e0a9a001f82a98007e0712001f826c8007e0716001f81c68007e07ea001f81fc8007e0a12001f82998007e0a6a001f827a8007e0a42001f81aa8007e07fa001f81a88007e0692001f800f802ce11de00b38247802ce0166010f81ad8043e117e010f839e8043e031e010f844f8043e0d2a010f849a8043e0d36010f80978043e01a6010f82b48043e063e010f81948043e0f1e010f82a08043e10da010f82a38043e04a6010f840b8043e069e010f846c8043e010a07168059c0d24016704f50059c14840167001f0059c123c016700070059c0d4c016708ef0059c02ac016700c70059c24cc016703110059c0d0c016708e10059c1534016705530059c0fd4016703f90059c1424016705330059c14d4016703ed0059c0f84016703df0059c0ff4016703eb0059c0b8c0167010f0059c0d04016702230059c12d4016700b3008dc078c023702bb008dc0a9c023702af008dc0ad402370345008dc233c0237066b008dc22dc02370731008dc1324023708b3008dc0904023700b7008dc153c023708d9008dc23e40237045d008dc14b402370529008dc19ec0237087103e64043e09ea010f82908043e091e010f81a98043e11de010f81798043e07ea010f81fc8043e0a12010f82998043e0a6a010f81a18043e11c2010f84948043e021e011b80cd8046e023a011b846c8046e0e4208f28087c0d0c021f08e10087c24a4021f054d0087c154c021f03890087c0d4c021f03510087c1eac021f04f50087c1484021f048f0087c23bc021f02f30087c0f84021f08ad0087c1a54021f089d0087c034c021f00b90087c1c84021f078f0087c14bc021f08f90087c0cac021f00df0087c21e40a59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f50002c0fe4000b05090002c14cc000b05350002c0d0c000b08e10002c1534000b03ed0002c0f9c000b06950002c1a6c000b031d0002c0c7c000b06350002c0aa4000b02830002c21b4000b03570002c035410f9000381fa8000e07f2000382848000e0a660003829a8000e0686000381f48000e07ce000381f08000e07be000381fe8000e07d6000384998000e0156000380038000e06a60003800180016060a0005809580016007a0005819f80016003e000580028015605f60055804a8015601660055827f8015609e6005583228015611b2005581a480156056e0055815980156055a0055831d8015606760055802b8015600aa007f82ed801fe068a007f81a3801fe10c6007f8381819c2003f) (ReplayFast.packedGroup 2 0x781ad8001e0686000784708001e0a9a000782a98001e0712000781fa8001e07f2000782848001e0a660007829a8001e06a2000781828001e025a000780908001e02560007801e8001e09f60007825d8001e067e0007817d8001e037e0007845f8001e04c6000781a08001e1256000780028001e0f26000780478001e0f8608d88002c0d4c000b))))
def a5 : List (Nat × Nat) := [(1,0x2140d0049), (2,0x160070034019208504001780a0020), (3,0xfe064830410a031), (89,0xc105782140c2021), (135,0x10007e83e41820be05a02c0140040)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed8290803b606aa00ed82bc803b60c0600ed818e803b604de00ed81ab803b6031a00ed80a3803b60d4200ed834e803b6108e00ed8086803b6022200ed8198803b6069200ed826e803b603b600ed83a9803b6011e00ed80a6803b6006200ed836c803b60f4600ed8267803b6028600ed82a7803b6110a072e8047c0d0c011f08e10047c1534011f05530047c0e24011f03510047c0d6c011f07990047c000c011f052b0047c0154011f03f50047c0fe4011f05090047c14d4011f02ed0047c12ec011f00c70047c001c011f06910047c1aa4011f007f0047c04cc011d00d981a18036611c200d982a6803660aa600d981c48036606a200d983cc8036602f600d980bc801fa011b04ab0046c0fd4011b03f90046c1424011b05350046c0984011b03ed0046c0fa4011b008d006cc180c01b30633006cc099c0fb900c781fa8031e07f200c782848031e0a6a00c781308031e068600c784708031e0a9a00c782a98031e0a6600c781f68031e07d200c780628031e019600c782968031e0aaa00c782558031e094600c780468031e0c0600c783198031e04ce07dc8046c0fd4011b03f90046c1424011b05350046c0984011b03ed0046c0f9c011b07f30046c09ec011b0245032840156068600558470801560a9a00558001801560a56005580038015606b6005582a9801560712005581fa8015607f200558284801560a660055829a8015609ea005582908015607d2005581f38015607d6005581a88015606a60055845f80156031e0055802a80236011a00c7819f8031e04c600c780f28031e003e00c783318031e0c5600c7817d8031e037e00c781788031e000a00c781a08031e0eae00c7802b8031e125e00c783c28031e069200c7835c8031e0d8200c7817e8031e08ea00c781a28031e0e2200c7801f8031e008200c783d68031e091600c7846c8031e009600c7811b8031e09e203468046c0154011b035b0046c0fd4011b03f90046c1424011b05330046c0d4c011b018f0046c0d0c011b08e10046c1534011b05530046c0e24011b03510046c22fc011b00030046c14ac011b00070046c14d4011b04f50046c1484011b00d10046c23bc011b00050046c0aec011b02550046c096c011b034f0046c0d34011b04f70046c0454011b074d0046c04bc011b00cf0046c042c0201005581ad8015607ea005581fc801560a12005582998015606a6005580c780156068600558470801560a9a00558001801560a5600558003801560a6a005580748015602820055802a80236067e008d80688023611de008d80468031e0d2200c783548031e018e00d981a680366011e00d980078036603c203468063c0d0c018f08e10063c1534018f00030063c14ac018f03f50063c0fe4018f05090063c14d4018f025b0063c0234018f035b0063c0d0c018f08e10063c1534018f00030063c14ac018f00070063c154c018f03890063c0d44018f08bf0063c03a4018f00eb0063c0fd4018f03f90063c1424018f05330063c0d4c018f018f0063c0154018f033f0063c0344018f08ef0063c01fc018f03410063c0504018f00ef0063c14d4018f03ed0063c0fa4018f03e70063c02ac018f012f0063c0ca4018f00c7006cc18bc01b30655006cc1fc401b30313006cc1ac401b3052d006cc093401b30245006cc12040c9500c781ac8031e12aa00a08055c0d6c015703430055c23840157054d0055c154c015703890055c13640157038b0055c0e34015703f50055c0fe4015705090055c14cc0157032b0055c0454015708470055c14b4015703490055c129c015701a90055c19e40157064d0055c09140fb9008f81a18023e11c2008f82a68023e0006008f82958023e000e008f81ad8023e0aa6008f81c48023e09b2008f81c58023e071a008f81fa8023e07f2008f82848023e0a66008f827a8023e0a42008f81a68023e001e008f80058023e068e008f80808023e0916008f80678023e0002008f84238023e068a008f848980d22011b035b0046c0d0c011b08e10046c1534011b00030046c14ac011b00070046c154c011b03890046c0d44011b08bf0046c03a4011b00eb0046c0fd4011b03f90046c1424011b05330046c0d4c011b018f0046c0154011b033f0046c0344011b08ef0046c01fc011b03410046c0504011b04d90046c0e2c011b038d0046c14d4011b04f50046c1484011b03550046c15e4011b02f10046c1e94011b048f0046c14b4011b03490046c0a74011b04a70046c0954011b01db0046c087c011b06790046c1934011b06430046c1874011b04470046c10f4011b02450046c1204011b045b0046c112c011b07dd0046c23b4011b093b00674002606a6000981ad8002607ea000981fc800260a120009829980026031e0009802a80026067e000984778002601a2000980768002601d200098003800260a6a000981a18002611c2000982a68002609ea000982908002607da000981f4800260d220009835480026011a00098245800260012008f80058023e068e008f82aa8023e052a008f80f08023e04b6008f83178023e0caa008f80808023e0fc607ec8046c0fd4011b03f90046c1424011b05350046c0f9c011b03eb0046c0004011b03910046c0e3c011b03450046c0a1c011b01e30046c120c011b04570046c0744011b03090046c07f4011b034b0046c0d5c011b01490346401fe09ea007f8290801fe0686007f8470801fe091a007f8348801fe0d52007f802b801fe0d46007f8355801fe071e007f81cc8122a00af0087002bc1f0c11b1005581ad80156068600558470801560a9a005582a9801560712005581fa8015607f200558284801560a6a005581f48015607ce005581a88015605e6005581318015603ca0055827d801560c560055817d80156037e005581788015606820055800f801560f2600558043801560f8608d8800fc0d6c003f0343000fc2384003f054d000fc154c003f0389000fc1364003f038b000fc0e34003f03f5000fc0fe4003f0509000fc14cc003f0115000fc211c003f052d000fc24bc0691) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2fb0076c02a401db04ab0076c12ec01db02f30076c098401db05330076c13d401db05210076c0fb401db03e70076c0f8401db03df0076c14bc01db00ed008dc1fb4023707e9008dc09ec02370635008dc0a84023702b5008dc0aa402370481008dc19e402370675008dc023c0237063d008dc075c02370031008dc1e8c0a9d00ed81ad803b6068600ed8470803b60a9a00ed8001803b60a5600ed8003803b607ea00ed81fc803b60a1200ed829a803b600aa00ed825d803b605da00ed8063803b605f600ed80e0803b6068200ed806c803b6011a00ed802b803b60aa600ed81c4803b606a200ed83cc803b6015200ed8255803b604c200ed826c803b6071600ed825f803b6071a00ed8299803b609ea) (ReplayFast.packedGroup 2 0x11b81fa8046e07f2011b82848046e0a6a011b81308046e07da011b81f38046e048a011b81338194201db03430076c238401db054d0076c000c01db052b0076c015401db03f50076c0fe401db05090076c14d401db02ed0076c023401db035b0076c070401db03410076c015c01db05530076c0e2401db03510076c1e6401db))))
def a6 : List (Nat × Nat) := [(4,0xb083f81c00c9060821407c00e), (15,0x7f024410a06f), (42,0xfe070030410a068), (43,0x31181fc07e01f), (63,0x23c11004281fc0bc050018008003e011), (70,0x4001c20cf0668324142085), (71,0x2200fe0660304160085034008003e00e), (85,0x3f81a00cd064827c10a06f), (99,0x2000e106482140a2011), (108,0xbf82140fe050018008003e011), (118,0x3f81ac0cf060828410a068), (141,0xe106b833c192085)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a10006c1204001b04e30006c09fc001b00a70006c0cec001b08d90006c003400ab0047002ac1f2400ab02cf002ac099c00ab07d703014011e0936004781718011e0d06004783358011e043a004781168011e08c205d28006c138c001b00a70006c0cec001b08d90006c0fd4001b03f90006c1424001b05350006c0d0c001b04810006c14cc001b02a90006c0a84001b049b0006c0b8c001b03ed0006c0fa4001b04a30006c1954001b022d0006c110c0cd5000781a18001e11c2000782a68001e0006000782958001e0aa6000781fa8001e07f2000782848001e0a660007829a8001e09ea000782908001e07da000781f48001e07ce000781a88001e06b6000780038003600aa000d8176800360976000d813080036018e000d802380036069e000d83de8003609ee000d808a800360126000d81ab80036031a000d80068023e01f6008f81ac8023e0142008f80978023e027e008f84748023e0d62008f81548023e062606548006c0d0c001b08e10006c1534001b00030006c14ac001b00550006c024c001b03570006c0fd4001b03f90006c1424001b05350006c12ec001b04f50006c1484001b00470006c0d3c001b04f70006c0d44001b035b0006c154c001b07bd0006c0bb4001b00c70006c0984001b00070006c14cc001b03ed0006c0f9c001b034d0006c02d4001b008f0006c0034019f02b50067c0c740c6900b581fa802d607f200b58284802d60a6600b58049802d606ae00b580c6802d6022a00b5829a802d604c200b581a1802d611c200b582a6802d60aa600b581c4802d609b200b581c5802d606aa00b582bc802d607da00b581f3802d606a200b580a2802d6028e00b583c7802d60a5e00b58056802d6114600b58358802d6050e00b58271802d604fe00b5809f802d6068a00b58231815ca012703f50049c0fe4012705090049c14d4012702610049c0fb4012703e70049c0a0c0127026f031a4023e069a008f81fa8023e07f2008f82848023e0a66008f81ad8023e008e008f81a78023e022a008f829a8023e00aa008f825d8023e09ea008f82908023e09ee008f81a88023e0686008f84708023e0a9a008f82a98023e0f7a008f80018023e0a56008f81768023e018e008f81308023e000e008f81f68023e07ce008f80c68023e001a008f818e8023e0ca2008f81878023e0d6a008f809f8023e025e008f80678023e021601008006c0d6c001b03f50006c0fe4001b05090006c14cc001b018d0006c011c001b034f0006c0454001b05350006c0154001b04bb0006c13d4001b05210006c13dc001b03510006c0d0c001b08e10006c1534001b05530006c1ef4001b00030006c14ac001b02ed0006c031c001b02610006c001c001b03890006c0d54001b05790006c0034011f02fb0047c2444011f03410047c12a4011f060b0047c1804011f02670047c1fd4011f03590047c033c011f01570047c04fc011f06d90047c1ecc011f014303e04003606b6000d81fa8003607f2000d8284800360a66000d80c680036069a000d802380036069e000d808a800360a6a000d802a800360976000d827a800360a42000d827b8003606a2000d81a18003611c2000d82a6800360aa6000d83de800360006000d82958003605da000d80638003604c2000d8003800360712000d8416800360d86000d83508003600ae000d81a0800360952000d80e0800360c16000d83008003604ce000d83fa800361292000d82978003606b2000d80678003602b2000d80ab800360262000d80ba80036027e000d836c800360dae000d8348800360d52000d835a80036103a000d83588003602d2000d81d680036001a008f80058023e072608da8023c0d0c008f08e10023c1534008f00030023c14ac008f03f50023c0fe4008f05090023c14d4008f00550023c0984008f04bb0023c0bb4008f035b0023c154c008f03890023c14cc008f04f50023c1484008f03510023c12ac008f00a90023c046c008f052f0023c03b4008f060b0023c1804008f04a30023c0c74008f026f0023c0c7c008f07ed0023c0d34008f03570023c051c008f01290023c0c3c008f02470023c011c011f02af0047c11fc011f03470047c024c011f03490047c240c011f09110047c1e64011f00570047c023c016b00b5007ec00c401fb0581007ec1bfc01fb06ab007ec009401fb039f02454024e00aa009382558024e0686009384708024e0a9a009380018024e0a56009381fa8024e07f2009382848024e0a6a009381768024e0236009380768024e0946009381a68024e0976009381308024e0c02009383f68024e0252009381238024e008e0093823f8024e068e009380078024e06b6009381a88024e0aa6009381c48024e0a5e009383058024e04de009381ab8024e028e009383fa8024e01fa0093818e8024e0152009380638024e000e0093826c8024e0716009381c68024e0a66009381aa8024e0e7a009380678024e02ae009380988024e02720093836b8024e0d2200938049804b6121a08d88023c0d0c008f08e10023c1534008f00030023c14ac008f00550023c12ac008f03f50023c0fe4008f05090023c14d4008f02ed0023c0984008f011b0023c03b4008f060b0023c09bc008f06010023c1fd4008f012b0023c1fb4008f01290023c0924008f02470023c0d6c008f03510023c154c008f03890023c14bc008f03570023c051c008f00fd0023c128c008f034d0023c2524008f031d0023c201c008f00a90023c12ec008f00c70023c001c008f04d90023c0e2c008f038d0023c14cc008f03550023c0fb4008f03eb0023c17c4008f04790023c116c008f06790023c19d4008f02bd0023c0bfc008f01d90023c0784008f01e30023c0d24008f03470023c0d14008f073d0023c003c008f00cf0023c055c008f01390023c04dc008f06d70023c1af4008f00470237404ae07ea012b81fc804ae0a12012b8299804ae0a6a012b81fe804ae099e04928094c0fd4025303f90094c1424025305330094c14d4025303ed0094c0f9c0253064b0094c0a840cf5) (ReplayFast.packedGroup 3 0x52b002ac0fb400ab03e7002ac001c00ab032f002ac003400ab0635002ac0c7400ab064b002ac228c00ab03f5002ac0fe400ab0509002ac14d400ab02e3002ac0154011f08230047c201c011f021d0047c1e6c0d05005581fa8015607f200558284801560a66005580cc80156068600558470801560a9a00558001801560a560055829a80156000e005581718015609760055806380156007a0055827a801560a42005581f38015607d60055817d8015603820055812080156047a0055811680156046e005581a08015608ae0055840480156091a005581a280156065a0055827e8015600de005580a681b5a001b049b0006c0fd4001b03f90006c1424001b05350006c0b8c001b05330006c0d0c001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd002ac228c00ab064b002ac023c00ab00550050c23640143033b0050c1764014300a70050c20240143066b0050c10ac014305d30050c1f54014301e90050c04ac014305f10050c0abc0143028f0050c22340bd1008f81fa8023e07f2008f82848023e0a6a008f81ef8023e0532008f814b8172a00ab0343002ac238400ab054d002ac000c00ab) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f90006c1424001b05350006c001c001b02e30006c0d0c001b08e10006c1534001b00030006c14ac001b05330006c0fb4001b03e70006c0ff4001b03eb0006c126c001b) (ReplayFast.packedGroup 0 0x1b032f0006c0fd4001b))))))
def a7 : List (Nat × Nat) := [(3,0x7f030410a068), (6,0x1c20d006082140f2068), (35,0x1fe0fa07c03c41dc0e60708340182041), (71,0xff077835818e085), (73,0x7c8384192085), (149,0x7e03e01ea085)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1824e80386011e00e181a980386068600e184708038607da00e181f48038607fa00e183aa80386095a00e18335803860f5e00e1849d80386066200e183e3803860fd200e1819d8038606b200e184aa803860a9e00e183198038611b200e1803b80386069a00e1807081b1a01db03430076c238401db054d0076c154c01db03890076c13d401db05210076c0d4401db030d0076c086401db02230076c087401db084101a04033e011e00cf81878033e06a600cf81fa8033e07f200cf82848033e0a6a00cf81718033e068600cf84708033e0a9a00cf82a98033e071200cf82998033e09ea00cf82908033e07be00cf81a88033e069e00cf82e58033e116200cf827b8033e097200cf821c8033e069200cf8110820220163030f0058c023c016300b10067c00f4019f03530067c23bc019f03f50067c0fe4019f05090067c14cc019f00d10067c14d4019f02e30067c0d0c019f08e10067c1534019f05530067c0e24019f04f50067c1484019f03df0067c0d44019f00cf0076c0d3c01db05cb0076c22c401db04f70076c10e401db00050076c1a4401db06a90076c202401db08cf0076c047401db030d0076c088401db03410076c22a401db070901a4402c606a600b1827a802c60a4200b18074802c6019e00b181a7802c609ee00b08067c23bc019f03f50067c0fe4019f05090067c14cc019f00d10067c14d4019f02e30067c0d0c019f08e10067c1534019f05530067c0e24019f03510067c1274019f00a30067c1a54019f068f0067c1eac019f08670067c0d04019f0223005e4028e07ea00a381fc8028e0a1200a382998028e07fa00a380cd8028e014600cf846c8033e0bb2033a8058c02dc016300e90058c0d4c016308ef0058c0fd4016303f90058c1424016305330058c0344016303430058c23840163054d0058c154c016303890058c14d4016303510058c22c4016306b50058c0474000900a780498029e06a600a781fa8029e07f200a782848029e0a6a00a781418029e05c600a781a18029e11c200a782a68029e0aa600a781c48029e09b200a781c58029e071a00a782998029e09ea00a782908029e06aa00a782bc8029e07ce00a781ef8029e06a200a7818c8029e054a00a7815d8029e04aa00a7812d8029e04c600a781a78029e069a00a7819f8029e0f4a00a784588029e11de00a7801e8029e014e00b18297802c6015a00b1805a802c6068a00b18005802c601d200b18021802c6015e00b180588033e091600cf80528033e0d6a00cf825c8033e023a00cf80898033e069200cf834a8033e09ba00cf81108033e063a00cf83ae8033e101200cf821c8172a008705330021c14d4008706e30021c1ac4008703b70021c04740d29000180008010e008606de8005c1a44001706a90005c002c019f00010245402d607ce00b581f5802d603fa04568056c00f4015b08ef0056c0fd4015b03f90056c1424015b05330056c03bc015b00b70056c1a44015b000f0056c0404015b03590056c064c015b00e1034d4029e07ea00a781fc8029e0a1200a7829a8029e04c600a7819f8029e007a00a780498029e06a600a784778029e06a200a781a18029e11c200a782a68029e0aa600a781c48029e04aa00a781a78029e116200a7827a8029e0f4a00a7812d8029e069a00a782998029e057600a781528029e063200a781418029e05c600a781f68029e07ce00a784068029e04da00a781618029e015a00a783278029e09be00a781878029e084a00a780fe8029e0dc600a7830b8029e068a00a7805b8029e044a04fc8006c001c001b03430006c2384001b054d0006c000c001b052b0006c154c001b03890006c0fd4001b03f90006c1424001b05330006c14d4001b04f50006c1484001b03e10006c0f7c001b03510006c0034014f03190053c0a94014f02b30053c0954014f02610053c096c014f02630053c0d3c014f03530053c0d34014f033f0053c1e94014f08b10053c065c014f08ef0053c00f4014f00a7005ac2034016b0869005ac02b4016b069b005ac03a4016b00ef005ac1a44016b06a9005ac1b8c016b000b005ac0e4c091500a781fa8029e07f200a782848029e0a6600a781a98029e032e00a781a88029e068600a784708029e0a9a00a782a98029e071200a781a78029e116200a781978029e0a6a00a781718029e07da00a781f38029e07be00a782978029e0b9a00a7806a8029e0c9e00a7834a8029e061e00a782e58029e01de00a7821c8029e097200a784048029e044203488006c0cbc001b03f50006c0fe4001b05090006c14d4001b00070006c0b8c001b03430006c2384001b054d0006c000c001b052b0006c14cc001b000d0053c0d4c014f08ed0053c065c014f02a10053c0aa4014f04810053c138c014f027f0053c0284014f033b0053c2364014f00a7005ac1f24016b0055005ac1274016b082b005ac19bc016b021d02e94029e11aa00a781a98029e07ea00a781fc8029e0a1200a7829a8029e05c600a781a18029e11c200a782a68029e0aa600a781c48029e0a6600a7827a8029e0a4200a781aa8029e07da00a781f38029e06a200a78053802d60ca200b58122802d6084a00b58214802d6069e00b583ab802d6119e00b5830b802d6068200b58186802d6044200b5801c802d6098200b58430802d6023203488053c0fd4014f03f90053c1424014f05350053c0b8c014f03430053c2384014f054d0053c154c014f03890053c13d4014f05210053c0d44014f031d0053c1074014f04210053c233c014f06170053c19bc014f08350053c21d4014f03410053c0c34014f03310053c0d64014f054f0053c1eac014f00390053c23ac014f0839034b4028611da00a182718028607ea00a181fc802860a1200a1829a802860a6600a181508028605c600a181a18028607da00a181f38028607fa00a182ec80286112200a184158028600aa00a1821280286083a0650802ac0fd400ab03f9002ac142400ab0535002ac23b400ab027f002ac0fb400ab03e7002ac0f7c00ab05cd002ac172c0ca1) (ReplayFast.packedGroup 4 0x781a18001e11c2000782a68001e0006000782958001e0aa6000781c48001e09b2000781c58001e097e000781fa8001e07f2000782848001e0a6a000781f68001e07d2000781f38001e07c2000781ef8001e06a2000780038003605c6000d80068028e0e5a00a381418028e012600a381a98028e014e00a3831a8028e0c9600a3818e8028e04da00a381878028e011e00a380588028e067e00a380f28028e0cc600a383158028e057a00a3817d8028e037e00a381788028e068200a383d58028e019e00a3805180386048e00e1821c80386096e00e1811082022014703f50051c0fe4014705090051c14cc014705350051c0d0c014703df0051c172c014704cd0051c12740147034d0051c028c01c300c9034a4033e06a200cf81a18033e11c200cf82a68033e0aa600cf81c48033e0a5e00cf81fa8033e07f200cf82848033e0a6a00cf81718033e01d600cf80768033e101200cf81968033e058a00cf82be8033e004e034a8058c0d44016303430058c23840163054d0058c154c016303890058c0fd4016303f90058c1424016305350058c0a0c016303ed0058c0f9c016300a70058c18d40163026d0058c14bc0163031d0058c192c016300930058c0d4c016302e30058c23bc016300b10067c03ac019f00ef0067c05cc019f00cf0070c127401c300a30070c038401fb030d007ec088401fb0223007ec087401fb0349007ec0d0401fb034b007ec1eac0e19))
def a8 : List (Nat × Nat) := [(0,0x9401a007003701800a4022007), (3,0x30410a068), (5,0x554088014009a030014808002200e), (33,0x6902c014e03081780ae050027812804000e), (42,0x3e01c00d60680338192085), (80,0x7f83e01c00d00648304166085), (86,0x29e0c105802140c205e028013402200e), (88,0x1fe0f9064830410a011), (90,0x1f20e806082c0152085), (103,0x16107f83e41dc0d606082140bc058023008003e00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe381a88038e022600e380768038e0c6a00e383258038e063a00e38071803f601fa011d8343804761106011d843a80476061a011d82eb804761286011d81ac804760a9e011d81a4804760682011d803b8047600b2011d848e80476111e011d804e81b3201fb032d007e4038e07ea00e381fc8038e0a1200e3829a8038e05c200e381ef8038e05f600e384af8038e100e00e382e58038e087206828070c0fd401c303f90070c142401c305350070c0b8401c303430070c238401c3054d0070c000c01c3052b0070c098401c300070070c0fb401c303e70070c0f7c01c300e30070c044c01c300ed0070c0384023b064b008ec0bec023b095f008ec201c023b05cb008ec10e40d05011381fa8044e07f2011382848044e0a660113829a8044e07da011381f38044e0542011380478192a01c303510070c0d0c01c308e10070c153401c305530070c0e2401c300e30070c14bc01c303bf0070c000c01c3052b0070c0384022703f50089c0fe4022705090089c14cc022700070089c1444022700930089c0d5c022701990089c14d4022702e10089c126c022702610089c14940227033b0089c0fb4022703e70089c0ff4022703eb0089c03b40227064b0089c03f4022706870089c220c022708750089c0c34022705d70089c250c022703590089c153c022705ef0089c0d24022700770089c07ac022701e70089c0164022706cd0089c1964022701530089c0d140227006f036b403f607ea00fd81fc803f60a1200fd8299803f6000e00fd8288803f606ae00fd80cc803f60a4a00fd819d803f60a6a00fd81f3803f607d600fd821c803f60ba600fd80f6803f603d200fd8183803f603de00fd84a7803f60cb200fd842b803f606b200fd81a2803f600ee00fd802f803f600de00fd8365803f602a606d68077c0b8401df049b0077c10c401df07c90077c201401df06830077c07bc0ba500ed81fa803b607f200ed8284803b60a6a00ed8170803b6093600ed8049803b6068600ed8240803b604fe00ed83e4803b6100a00ed8341803b603de05d28071c0fd401c703f90071c142401c705350071c0b8401c703430071c238401c7054d0071c000c01c7052b0071c098401c700070071c149401c7033b0071c154c01c703890071c14cc01c703ed0071c0f9c01c703510071c228c01c7011b0071c0a8401c704e30071c0d3c01c7091b0071c1cec068100e181fa8038607f200e18284803860a6a00e1817080386093600e1813080386068600e18470803860a9a00e182a980386071200e182998038607da00e181f48038607ce00e181a880386063a00e181da803860ca200e1831a803860c0600e1829780386054200e1824080386085200e183378038610ea00e1841a80386115607d68006c0fd4001b03f90006c1424001b00070006c1494001b033b0006c1444001b03430006c2384001b054d0006c000c001b052b0006c154c001b03890006c14cc001b05350006c0fb4001b03e70006c0ff4001b03510006c24dc001b019b0006c003401c307ab0070c1d1c01c303410070c14b401c309430070c095401c300bd0070c203401c302450070c0f1c01c300e10071c194401c7031d0347402f607ea00bd81fc802f60a1200bd829a802f6068600bd8470802f60a9a00bd82a9802f606a200bd81c4802f60e8e00bd8296802f604aa00bd814c802f60f5600bd81a0802f6064200bd8299802f60a5e00bd81da802f6017a00e380688038e019200e3819f8038e0aaa00e380d28038e0fba0678805ec0fd4017b03f9005ec1424017b0535005ec0954017b0299005ec14cc017b068f005ec219c017b08eb005ec0aac0179000d8003800360a22000d81fa8003607f2000d8284800360a66000d80cd80036126e000d8191800360686000d8470800360a9a000d8001800360a56000d82a9800360712000d829a8003606a2000d80068038e01c200e380028038e0d2a00e380538038e056600e38051814ba01c303230070c0d0c01c308e10070c153401c305530070c0fd401c303f90070c142401c305330070c14d401c303ed0070c0f9c01c303190070c032401c307570070c192c01c305550070c127401c302990070c19ec01c3024d02404029e064600a781fa8029e07f200a782848029e0a6a00a781a18029e07c200a781ef8029e000a00a7834d8029e04b608688006c001c001b05110006c0fd4001b03f90006c1424001b05330006c066c001b09370006c0c8c001b03430006c2384001b054d0006c000c001b052b0006c154c001b05350006c0f84001b03df0006c0034014f02450053c1d5c014f00050053c1a6c014f025b043440036000e000d82888003607ea000d81fc800360a12000d8299800360336000d849b800360646000d81a18003611c2000d82a6800360006000d8295800360aa6000d81c4800360a6a000d81f68003607ce000d81a8800360a5e000d804780036001a00a781ab8029e0b9a00a7806a8029e0d2a00a7834b8029e063200a783ab8029e10ce00a7831a8029e055208ea8006c023c001b03510006c0d0c001b08e10006c1534001b05530006c0e24001b052f0006c001c001b05110006c0fd4001b03f90006c1424001b05330006c066c001b09370006c0c8c001b05250006c0cec001b00030006c14ac001b05350006c0ff4001b02830006c0b7c001b00a30006c1a54001b000d0053c1d5c014f05f30053c189c014f049d0053c091c014f09430053c0694127100a3846a8028e000e00a382888028e07ea00a381fc8028e0a1200a382998028e033600a3849b8028e068600a381fe8028e11c200a382928028e102e00a382a38028e0a8200a382b48028e0a9a00a380018028e0a5600a3829a8028e07da00a381f38028e063a00a3806b8028e0c6a00a382b08028e063200a3812d8028e0d3600a3807180d32001b03230006c0d0c001b08e10006c1534001b05530006c0fd4001b03f90006c1424001b05330006c14d4001b06950006c1a5c001b03190006c0344001b07570006c219c001b04f30006c0abc11d5) (ReplayFast.packedGroup 3 0x3430006c2384001b054d0006c000c001b052b0006c154c001b03890006c1364001b05330006c14d4001b03ed0006c0fa4001b03e70006c0f84001b03df0006c0ff4001b000d007ec14c401fb0261007ec126c01fb02e1007ec038c01fb08a3007ec099c01fb011b007ec0a8401fb02b5007ec138c01fb060b007ec246c01fb0893007ec17d401fb063b03154038e11aa00e380708038e07ea00e381fc8038e0a1200e382998038e000e00e382888038e068600e384708038e0a9a00e380018038e0a5600e380498038e06ae00e380cc8038e0a6a00e381708038e093600e381308038e07fa00e382928038e102e00e382a38038e0a8200e382b48038e067600e382a98038e071200e381f68038e07ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfd81f3803f604c200fd8049803f6114600fd8133803f6023600fd81ab803f6056200fd8143803f60ca200fd81a7803f60f7a00fd81a2803f6084a00fd808a803f600be00fd8037803f60c1600fd817d803f60daa00fd80bf803f60d4200fd834f803f6029200fd80b38215a001b03f50006c0fe4001b05090006c001c001b05250006c0cec001b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfd82a9803f6071200fd8406803f607ea00fd81fc803f60a1200fd8003803f60a4a00fd8288803f6105200fd8299803f6032200fd8001803f60a5600fd829a803f607da) (ReplayFast.packedGroup 0 0xfd81a8803f6068600fd8470803f60a9a))))))
def a9 : List (Nat × Nat) := [(6,0xb003fc10a068), (81,0xb003a010a06803081780b2057), (83,0x16006b832410a08003081780a0020), (94,0x2c00ff06b032417c08504001840be020), (112,0xff07082140d005f), (113,0xff070835810a068), (118,0x3fc1dc0e90708358192085), (119,0x3fc1f00f107703ac1c20d6), (126,0xe106b82140fe068)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3010142c0784050b05e10142c19c4050b030b0142c11ac050b016103634097e0822025f819b8097e0a66025f829a8097e1086025f82908097e1026025f81498097e06de025f802e8097e0fea025f81348097e04ce025f81c18097e06ee025f842e8097e01ee012e8101c1044040703370101c14d4040705330101c0a7c040702ad0101c0aac040704170101c0cec040708150101c204c040703430101c10cc0407066b0101c011c0407022d0101c08a4040708650101c1cdc040702c1032f403d6082200f5819b803d60a6600f5840a803d608e600f58097803d601ea020382318138201e304110078c0cdc01e305330078c03cc01e300f1027040776102a01dd84098077607ca01dd820a80776082201dd80e280776046e01dd80e380776039e05e480ebc104403af033700ebc14cc03af081500ebc11cc03af012f00ebc0f6c03af084b00ebc03d403af0463027040756082201d5819b807560a6601d5829a80756108601d5829080756102601d581f280756082a01d580e980756099601d5845c8075606de01d582f0807560bca01d5814a8075605de064680e9c104403a7033700e9c14d403a7041300e9c0f9403a703e300e9c105403a7061b00e9c114403a7029d031c4073e05de064680e5c0f940397041500e5c105c039704ed00e5c17ac039707e503ff403a6102600e9846c803a60a2200e982a6803a604f600e98470803a6117604968018c00c401d300e900e5c13640397079900e5c14c40397069500e5c2274115900e782a58039e06ea086a8045c02dc011700310045c039c011706b10045c1aac011706a30045c0f3c025900898043802260112008b80458072e11ae08d880d8c08dc0363022d00d8c20bc0c09015583448055602aa044e8082c0ccc020b06050082c121c020b04190082c12f4020b05eb0082c0fc4020b07e503f7403fe05a200ff84178181200d7081f0035c14d400d705330035c049400d703290035c0d9400d703690035c206c00d7054d0035c154c00d703890035c136400d7038b0035c12fc00d7057b0035c0d7c00d702450035c15e400d703410035c135c00d703390035c0cec00d704c70035c205c00d7051d0035c125400d705470035c144400d700630035c150400d7030b0035c091c00d7006b007fc0c3401ff0829007fc1e8401ff02cd007fc15c401ff01dd007fc112401ff0643007fc187401ff01d7007fc080c01ff01d3007fc075401ff053f007fc114c01ff010b007fc01ec01ff007d007fc041401ff00ff00d8c073c036301cb00d8c0d9c0363055d00d8c1cbc0363057500d8c1ee40363025f00d8c102c036302dd00d8c17ec03630437037b401ae06be006b840d801ae098e006b840b801ae0a8e006b82a0801ae048e006b826b801ae06ca006b819c801ae103e006b829a801ae0a66006b8092801ae0682006b824a801ae00c6006b8185801ae0a22006b819d801ae0a3a006b8194801ae09a6006b82a6801ae0aa6006b81c4801ae09b2006b81c5801ae097e006b836a801ae104e006b849e801ae0a26006b8393801ae0612006b8035806c600da01b181b0806c606c601b18397806c60ab201b181b5806c6050a01b181f9806c6080601b18200806c605ca01b1822c806c609be01b18309806c6057e01b1821d806c608b601b183b3806c6118601b180d880b3e033e02cf815e80b3e0fb202cf823d8174200cb048f0032c026c00cb08250032c1b5400cb0065035c4026e013e009b804d80b3e091e02cf834880b3e0e1206a88166c20a4059b07a10166c0a6c0ae101c98324807260bc201c98177807260c8e01c981f7807260392077e8031c1b3400c70063036540b260a4202c983dd80b2604ca02c9813080b260a4e02c983d280b260e1e052a8163c0bcc0df502b7842a80ade0e8a02b7836a80ade006202b781d481a8a056b0087044c40a5e11aa08bc8147c235410c1028d846a8217a051708d5042740a2611aa08188140c23540f89027f846a8214a04fb08d5042d409ee11aa08488136c235410f50263846a81e3204b708d503b84096611aa0788812ac23540eb50253846a815a204a308d502b24093611aa05668123c23540add0245846a815aa047b08d502b6408c611aa05a68112c23540b390213846a8162a041f08d502c24082611aa058880ffc23540b4901ef846a8168a03db08d502d0407ae11aa059e80f4c23540b3501e7846a8166203bf08d502cb4076611aa059280e8c23540b2101cd846a81632037f08d502c3406be11aa059480d5c23540b5101a9846a8163a032f08d502d64064e11aa05be80c7c23540b6d018d846a816d2031708d502d9405ce11aa05ae80b5c23540b710169846a816c202b708d502dd4054e11aa05bc80a8c23540a0d014d846a81222028b08d502364050611aa0468809ec23540dd9013b846a81192026b08d50383404ce11aa04ae8098c23540e31012d846a81e0a025308d503684047611aa06ce8089c23540d6d00a3846a8183a00ab0351002ac0d0c00ab08e1002ac153400ab0553002ac0e2400ab00a7002ac14bc00ab0007002ac144400ab03f5002ac0fe400ab0509002ac14cc00ab000d002ac0d6c00ab0191002ac000c00ab052b002ac0fb400ab03e9002ac0d4c00ab08bf002ac24dc00ab00550051c028c022706950089c1a5c022703190089c0324022707570089c0c7c022705550089c1f740c65005581a98015607ea005581fc801560a1200558299801560a6a005581a18015611c2005582a68015607da005581f4801560566005581548015609020055814180156000a0055802a8044e0ff2011380648044e0caa05548053c001c014f05110053c0fd4014f03f90053c1424014f05330053c0034014f035b0053c0644014f03430053c2384014f054d0053c000c014f052b0053c154c014f03890053c14d4014f03ed0053c0fa4014f03e70053c0d44014f00fd0053c0d4c014f08bf0053c24dc014f00a70089c0c64022700c90089c1d5c022705550089c09140227064b0089c0aa4022704810089c09340ca9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12f0079c118c01e700f304254057e0822015f819b8057e0a6a015f840a8057e06de015f80f0811c202b3031f00acc10bc02b3038100acc15e402b3043300acc0f5c02b303d500acc15cc02b3038b00acc0df402b3084300acc148402b3084500acc152402b3055100acc148c02b3081300acc105402b3041100acc0e1402b3015900afc203c02bf07d700afc057c050b040f0142c1034050b06c70142c178c050b007d01b740566063e0159840a8056610260159820a80566082e015983f4805660fde015983fb80566050a015981b78056600fa015983638056602c2015980ac80afe06ea02bf81c380afe043205ec8142c1044050b03370142c14d4050b08150142c0f94050b03e30142c1054050b) (ReplayFast.packedGroup 2 0x3ce082200f3819b803ce0a6600f38097803ce064e00f38078803ce01ea084a8065c2054019708130065c11f4019704110065c0cdc019705330065c14d4019708430065c1484019702a70065c0aec019701db0065c078c019702410065c07940197022b0065c208c019704cb0065c0db40197035d0065c0e1c019700cb0079c045c01e7))))
def a10 : List (Nat × Nat) := [(24,0x1ac42220e004001fc0a805001f008003e00e), (42,0xb0038010a068), (49,0xa0030010003c01b80cc060020), (50,0x5a62aa030010006e02800f806e03301800bc040011), (53,0x1b30a002d814209e04881b404001e), (68,0x32f01fc07e01f), (69,0x4440fe07203701500a004f01f008003e00e), (77,0x5540a081b80a003e01800bc040011), (81,0x13205900d8068033), (83,0xb0035c10a068), (101,0x17007082c414608003601a809a030), (115,0x197817403a), (116,0x32f0384142040), (120,0xe8058028c0d2067), (121,0x2e00b005182000dc06c035014009a030), (127,0x8003fc1fa0ee07602f81780bb), (130,0x4001fa0fa07602f81780bb05a827813801e), (137,0x24c06601b00a004e006), (142,0x25406a01d00b005600a), (148,0x25406a01d00b805600a), (150,0x5380e406e02f01680a8050027806c02e00e), (152,0x29c0ce03901b80bc054027813409200e), (153,0x15fc1440910450224068028), (154,0x3f81dc0d406402d0150014006), (157,0xcc056024011c014006), (158,0xac04701b006002e00a), (160,0x7f03b81a80c805b00c005c014006), (162,0xe406a0330190014006), (166,0x3c81c80e206a0348060012006), (168,0x2d0158014006), (169,0x3901a80cc06402a00d0038018), (170,0x10007903a01a00c205b02c0140070020), (172,0x2f80fc07603841ba0cc05182000d806b), (173,0xe406a0330190014006), (175,0x76028c0f802c), (180,0x13303901a80cc064), (181,0x17503901a80cc064), (185,0x12b03901a80cc064), (197,0x15d03901a80cc064), (198,0x16903901a80cc064), (199,0x16f03901a80cc064), (201,0x1c80d406603201680ac054), (203,0xa803400e0060014006), (212,0x494014006), (213,0x5ec014006), (215,0x4cc014006), (216,0x10007f83f41f40ee0760304142041), (223,0x434014006), (228,0xee07603781a00cf06602f016a0b005682a8138090), (229,0x17c0bc05d828c13c09c), (230,0x46c014006), (231,0xcc04e024011a08a), (232,0x49c014006), (233,0x17c0b0057828c13c090), (234,0x4b817c0bc058028c13c09c04801b807600e), (235,0x5c01d00b005182000dc06a0280134060027), (236,0x4ac014006), (238,0x1c20cc05802b41460a1), (239,0x4e4014006), (243,0x4fc014006), (244,0x514014006), (245,0x52c014006), (246,0x564014006), (247,0x574014006), (255,0x5bc014006), (257,0x3fc1fa0fa07683841bc0a3), (260,0x43c014006), (263,0x424014006), (265,0x45c014006), (274,0x51c014006), (280,0x5d4014006), (286,0x2d4828813c01e), (290,0x2e8028813c01e), (291,0x5d22d3828813c01e), (294,0x1740b4e0a2), (296,0xb560a2), (297,0x1748b520a2), (298,0x19c09e0470140060014009), (300,0x5a02b013c03e00f), (301,0x5a02b00bc03e00f), (303,0x5c01fa0ed07083741b20cc05182000dc06c), (305,0x67015403e00f), (310,0x31102b814402e), (317,0xc400a2), (318,0x15ac1680a2), (319,0x2bf86cc144035), (320,0xaa814e04f01b80bc055028013c09a049), (324,0xd405a026012c014006), (325,0x31115fc144034), (326,0x16104001c80dc06102f01500a004f01f008003e00e), (327,0x35882000e406e03081500a004f01f008003e00e), (331,0xc440a20480104068021), (346,0x1b307f010407e01f), (347,0x2d3030010005e02800f806002000f806402200e), (355,0x3401600a2050027c12208c), (356,0xcbe5a62bf04401c20d1028013c060020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1378169804de05ae0137824d804de02be013781bc804de0fce01378305804de0e6a0137802e804de02160137807a804de04d201378133804de08460137832f804de106e013781c1804de06ee01378114804de03f2013780f8804de06560137814d804de03320137807b804de0c2a013781b6804de06e6013783d0804de099601378097804de007e01378024804de027206be8007c1044001f03370007c14cc001f08430007c1484001f08150007c204c001f04350007c1054001f04170007c0694001f01370007c06dc001f03310007c07ec001f04ed0007c0c34001f022b0007c0814001f02150007c085c001f03870007c1f3c001f04cb0007c0d7c001f01910007c0ccc001f02730007c056c001f02d70007c0164001f01170007c057c001f03790007c05c4001f03210007c12ac001f00f50007c0d74001f069f0007c1dec001f000f0100c00dc040301790348407ee034a01fb80db807ee066201fb809b807ee063e01fb840a807ee102601fb823e807ee082201fb819b807ee0a6601fb829a807ee086a01fb81f2807ee082a01fb8204807ee0fca01fb8100807ee095201fb8305807ee04d201fb8133807ee070601fb81bb807ee033201fb807b807ee03f60249813980926070a024983e7809261046024984878092606560249814f80926054e0249814d8092606f6024982f0809260182024981b7809260e66024980848092600fa024980978092602ea06c680fdc204c03f7041700fdc205403f7047d00fdc069403f7013700fdc118403f7041300fdc06dc03f7020100fdc102403f703e500fdc1f9403f706e700fdc06ec03f7061100fdc0dcc03f704a900fdc182c03f7026900fdc0e0c03f7006d00fdc099c03f7037700fdc104403f7033700fdc14cc03f700f700fdc066403f7031d00fdc0d0c03f704c500fdc210c03f7052100fdc0de403f707d700fdc217403f7033300fdc0b4403f702d300fdc0b5c03f7015f00fdc0e1c03f7065f00fdc017403f7010b00fdc052403f7023b00fdc1b5c03f702bf00fdc055c025d01b7809b806de07ca01b7820a806de082e01b782f5806de0bfe01b780db807ee081207e480d2c2054034b081300d2c11f4034b041500d2c105c034b060100d2c119c034b07cb00d2c20040bfd0171840a805c610260171823e805c608220171819b805c60a6a0171820a805c6082e017180b880696118a01a58300806960f9601a58400817fa02e303e500b8c105402e3041700b8c04dc02e3017100d2c17ac034b05ff00d2c06dc034b040903f2405c6026e017180b880696102a01a584098069608fa01a5820880696066e01a5829a80696086a01a581f280696068601a5821780696082a01a5821980696082e01a580d2807ee048601fb8276807ee081201fb83f2807ee0fae01fb8373807ee095201fb8262807ee034601fb8168807ee05ae01fb8305807ee03f201fb80fd809260c4a0249815e8092604ce063680d2c04dc034b017100d2c2054034b043500d2c0f94034b03e300d2c1054034b041100d2c0814034b021500d2c085c034b07cf00d2c18ec034b027700d2c0b5c034b062d00d2c1784034b02ef0311405c6102a01718409805c608fa0171821a805c607ca0171820a805c6082e01718255805c60c0201718305805c6026e017183f0805c6083e0171833f805c6034a017182e0805c60bfe017180ad805c609da0171810281f3a02b7081500adc204c02b7047d00adc180402b7034300adc104402b7041700adc1cd402b7027700adc072c02b7022900adc0b4c0cbd0137820a804de082e013783f4804de0fde05fe802fc04e400bf0137002fc228400bf06bb002fc0bc400bf02ef031640106102a004184098010608fa00418255801060c160041818e801060c020041818f80106062e004180ee8010606460041820880106066e004182998010608e60041818a801060a6a00418421801060a42004181c080106086a004182098010607ca004181f18010606860041821780106082a0041821980106082e0041838280106023200418178801060fea004183f4801060fde004183f6801060fee004181c2801060cf6004182e28010604de0041837e801060492004181258010607060041802380106057a0041824180106070e0041830f8010606da004181088010600be0041807c8010600de004182f2801060bfe004180e78010609ce004180d38010601020041803b8010602ba00418265801060d8e004180bb8010602de004180b8801060d120041836b801060d720041838d801060286004181ee801060082015a80eec0c5403bb041100eec0cdc03bb053500eec210c03bb052100eec045403bb051700eec077405830257015f40776065601dd818a80776082201dd819b807760a6601dd829a80776108601dd829080776102a01dd840980776082601dd820a8077605f601dd80e280776046e01dd811680776038e01dd80e08077603ba02c1830d80b06039602c181ae80b0606be02c181b780b06099602c1827380b06001e02c1800880b0600ea02c1802481c8a057f0843015fc1484057f0115015fc145c057f0285015fc0cac057f0815015fc204c057f047d015fc0c8c057f0411015fc0cdc057f0533015fc14d4057f0435015fc0f94057f03e3015fc0d0c057f042f015fc1054057f0433015fc182c057f0601015fc1c14057f0119015fc1fd4057f07e9015fc1fb4057f07f7015fc19ec057f05c5015fc09bc057f06fd015fc0924057f0047015fc0af4057f0387015fc187c057f0117015fc0844057f0371015fc1794057f01a700e740466086a011981f2804660fc20119820f819ea022b032b008ac1044022b0337008ac14cc022b0815008ac104c022b0415008ac0464022b0115015fc0dc4057f0387015fc08840c350285820880a16066e0285829980a1609360285825580a16070e0285808a80dea01eb0815007ac204c01eb047d007ac0c5401eb0411007ac0cdc01eb0533007ac210c01eb0521007ac217401eb00bf007ac099c01eb0517007ac12ac0c15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf000ec139c003b0411000ec0cdc003b0533000ec14d4003b0413000ec0f94003b03e3000ec1054003b049b000ec1a0c003b060b000ec17f4003b0203000ec0a9c003b02a1000ec0a64003b029b000ec099c003b026b000ec0c34003b0229000ec0874003b0223000ec057c003b05e1000ec11cc003b0657000ec0dec003b063b000ec132c003b0373000ec0d7c003b0075000ec0db4003b05c7000ec007402b7066500adc012402b7003f00adc1c7406b901378421804de0a4201378007804de09ce0137840a804de10260137823e804de08220137819b804de0a660137829a804de086a013781f2804de06860137820b804de100e01378277804de08c2013783e8804de066601378139804de04ee) (ReplayFast.packedGroup 2 0x15b82088056e066e015b82998056e1026015b82098056e082e015b818e8056e04d2015b81338056e0846015b81c18056e06ee015b83338056e01ee015b81b98056e025e015b80368056e02ae0688800ec0ccc003b0815000ec204c003b047d000ec1184003b0843000ec1484003b))))
def a11 : List (Nat × Nat) := [(7,0x1c20d005e02ec1460a0), (14,0x1fe0fd07d03841ae0d005e028c14004d), (32,0x1dc0e1068033c1600a305002000d404d), (47,0x2e20d0058028012207103701b007c03c01800bc05a02a), (122,0x3841ae0d005182800a204d), (138,0x58028c0de04f), (140,0x7703781b20d7068033c1980a3), (155,0x3ec1c20dd06802f01460a0), (173,0x7b03841b20d705c028c10007403701b00a0030), (219,0xfa06e82f01760a3), (238,0xe1058028c0de04d), (322,0x70837c14606f), (351,0x3841a00cc058028c14006f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x329007ac042401eb036f007ac07840bc1006d8208801b6066e006d8299801b61026006d840a801b608fa006d8233801b6003a006d8139801b6070a006d80ca801b604ea006d818f801b608c2006d829a801b61086006d8290801b6086a006d8209801b607ca006d820a801b6082e006d8185801b6044e006d8119801b60cc2006d8036803d6064200f5824d803d6095200f58255803d6050a00f581c3803d60f9e00f581af803d60fca00f58285803d60bda00f58273803d602ba00f5834f803d602f200f580c4803d60d8e00f58092803d6024600f58084803d606de00f58426803d605de00f580cf803d606ba00f583b7803d6006e06908036c105c00db08150036c204c00db02270036c11f400db04610036c104c00db02330036c198400db03730036c0c2c00db04110036c0cdc00db05330036c119c00db001d0036c09cc00db03850036c065400db031f0036c210c00db05210036c10d400db03430036c182c00db04a30036c0c7400db04c30036c09a400db03770036c084400db02070036c0e0c00db036f0036c139c00db04ef0036c03dc00db006d007ac042401eb05fd007ac0e1c01eb015d007ac052401eb06c7007ac05dc0dad001d840a800761026001d823e8007608ce001d820880076066e001d81a18007602ae001d83058007604d6001d800e803d6081e00f583eb803d610760498800ec2054003b0813000ec11f4003b0157000ec182c003b0267000ec0ddc003b0411000ec0cdc003b0533000ec09a4003b0383000ec03dc003b0199000ec042c003b0379000ec03d4003b0461000ec119c003b0535000ec210c003b0521000ec10d4003b0415000ec003c003b001d008cc139c02330385008cc1f5c02330107008cc1034023305e3008cc0dbc0233005d008cc056402330175008cc04bc0233032b008cc077402330877008cc046402b701db00adc1d0409950159840980566070a0159803b8056608220159819b805660a66015981bc80566020e015980cc80566063e015981be8056610860159829080566108a015982a4805660aa201598291805660702015982bc80566086a01598217805660d8e0159836d8056602b2015b80b18056e0286015b84078056e0aea038a80abc042c02af037900abc03d402af081500abc204c02af047d00abc119c02af031f00abc118402af041100abc0cdc02af053300abc210c02af052100abc0c8402af049b00abc12a402af028500abc0e1c02af035f00abc064402af008700abc055c02b7000f00adc007402b704e700adc0e1402b7010700adc01dc02b7015d00adc1a7c02b7018903634055e0956015781bd8055e0952015781af8055e0936015781c38055e050a015782128055e084e0157813c8055e0642015782178055e0a2a015781bc8055e0636015782088055e066e015782998055e1086015782908055e082e0157819d8055e102a015784098055e0826015782078055e10de015781138055e0466015783eb8055e08e6015783088055e0666015781068055e06e6015780af8055e09ce0157802e8055e02e2015780fc81462021708150085c204c0217047d0085c119c0217010b00abc103c02af02db03eb4042e0822010b819b8042e0a6a010b82998042e055e010b840a8042e1026010b823e8042e08ce010b821a8042e085e010b820a8042e003a010b83eb8042e0c3e010b820681792003b0379000ec03d4003b042f000ec1454003b031b000ec04dc003b0843000ec1484003b000f000ec139c003b0411000ec0cdc003b0533000ec14d4003b001d0085c0e1c0217010b00abc0aa402af02af00abc0a4c02af02bf00abc0dbc02af015700adc0c8402b704a900adc12ac02b7027900adc109402b7035f00adc19dc02b7017101bb4055e08220157819b8055e0a6a015782998055e0216015781578055e057e0157816c8055e0652015784098055e026e015781bc8055e003a015781c38055e03220157840a8055e08fa015781a18055e082e015783058055e0e6a0157818e8055e04d2015781338055e04be0157832f8055e0706015781bb8055e02ae015b81848056e03e2015b807b8056e0dae015b80a480dca021708130085c1044021703370085c14cc021701370085c0de40217001d0085c0e1c021701910085c0ccc021700f50085c10bc021705150085c20540217047d0085c1184021708430085c14840217000f0085c139c021705350085c0d0c021705fb0085c057c021704cf0085c01740217010b00adc07ec02b701a500adc182c02b7073500adc106c02b7024300adc056c03c701db00f1c045c099501a5820880696066e01a5829980696021601a584098069600ba01a5818d806960a6a01a58421806960a4201a5820980696082e01a5819080696095201a582558069604f201a5821380696084a01a581428069606be01a581bd806960c2201a581b98069602e201a5828c806960cee01a583288069603f201a5814380696050601a5820280696083605dc80b8c104402e3033700b8c14cc02e3010b00b8c204c02e3005d00b8c064402e3053500b8c205402e3017100d2c069403c704d100f1c078c06d901fb8208807ee066e01fb8299807ee06f201fb8085807ee102601fb802e807ee032201fb807a807ee085e01fb828a807ee102a01fb823e807ee08c201fb818d807ee082601fb820b807ee045601fb8114807ee057e01fb80ad807ee0c1601fb8190807ee095601fb8213807ee084a01fb81bd807ee0cce01fb81b9807ee03f201fb8254807ee06ee01fb80d280d7a03f3081300fcc104403f3033700fcc14cc03f3019100fcc205403f3047d00fcc14d403f306eb00fcc19dc03f3038300fcc0c9c03f3014900fcc04bc03f30185037a40696082201a5819b806960a6601a5808580696102601a5802e80696032201a580b880696025e01a5826880696064e01a5807b8138202e3037b00b8c204c02e3008100b8c104402e3033700b8c14cc02e3019100b8c0e0402e3037d00b8c04fc02e3018500b8c04c402e3069f00b8c059c04b1) (ReplayFast.packedGroup 3 0x123802e8048e009a0123835d8048e05de012382308048e086a012382518048e09620123832a8048e0626012382c18048e0656012380868048e10ee0386808cc104402330337008cc14d402330815008cc1054023301e1008cc0a540bc1010b81c08042e0af2010b82178042e0866010b80858046607aa011981eb815ca0217038d0085c0e04021705790085c10d40217042f0085c10cc021705750085c0f4c0aed010981be8042610860109829080426108a010982a4804260aa201098291804260702010982bc80426086a01098217804260866010980b18042602c201098407804260716010981c6804260aea010981e9815da01eb0411007ac0cdc01eb0533007ac14d401eb0815007ac105401eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12382908048e00da012380078048e09ce0123803b8048e01ea012382088048e066e012382998048e032a0123818f8048e0212012383638048e02da0123808c8048e06de) (ReplayFast.packedGroup 0 0x123840a8048e10260123823e8048e08ce0123800e8048e04e6012381c28048e1086))))
def a12 : List (Nat × Nat) := [(14,0x1c20d706803301460a0), (54,0x1c20d706802f41460a0), (122,0x5e028c0fa06d), (132,0xd705181f40f603b), (133,0xe060a3), (140,0x6682f015a0a3), (145,0x7603841bc0d7068028c14006b)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60b00acc1bf402b307f500acc09bc02b3065f00acc133c09410157800e8055e102a015784098055e08fa015781428055e057e015783f981802008304110020c0cdc008305330020c204c008301430020c0dbc0083005d0020c210c008305210020c105c0083033b0020c21940083000f0020c139c008308150020c08ac0083030d0020c0134008303870020c0644008301890020c05d40083037d0020c2114008305490020c1544008305230020c00740083010b0020c0e2c008305570020c11f4008305350020c0524008302bd0020c0c9c008301250020c0de4008304730020c04bc0083085d0020c02fc008302830020c145c008303830020c010402af014700abc05940d6501258421804960a42012580078049609ce012584098049608220125819b804960a660125802680496070e012580c88049603120125840a8049608fa0125800e80496100e012583f9804960eda0125830080496070a012580ae804920293084300a4c14840293041100a4c0cdc0293041700a4c0cec0293086500a4c003c029304e700a4c204c0293053300a4c01340293038700a4c06440293018900a4c00740293081500a4c11f40293053500a4c052402af07f300abc0a4402af060100abc0e1402af015d00924052610260149840a805260456014982098052608220149811480526066e0149829a805260a6601498154805260cae014981b6805260652014980a18052606de0149802e80526061a0149802680526070e014980c8805260312014980ba8052606fa01498421805260a4201498422805260a92014982a8805260a460149800e805260216014981c5805260aae0149823e80526086a014982178052606f20149830f8052609a2014983fa805260a3201498300805260c1a01498137805260642014981c180526028e06a080a1c210c0287052100a1c10440287033700a1c105c0287033b00a1c21940287000f00a1c139c0287081300a1c20540287022b00a1c0c340287053300a1c01340287038700a1c06440287018900a1c0df40287084500a1c15240287055100a1c148c0287001d00a1c042c0287038b00a1c155c0287053500a1c10540287011900a1c1784028702bf00a1c0a4c0287038500a1c05740287069f00a1c0efc0d65004d80ba80136102a004d84098013608fa004d800e80136100e004d820880136066e004d829a80136082e004d819d801360686004d8219801360936004d830580136009a014381b78050e026e014384118050e0d06014380238050e0452014384328050e0e6e014381658197a026f0411009bc0cdc026f0535009bc2054026f01e1009bc204c026f047d009bc0074026f0807009bc126c026f060b009bc1a04026f07f3009bc0424026f006d009bc14cc026f0379009bc1fd4026f0385009bc041c026f0195009bc210c026f0521009bc104c026f0343009bc1054026f029f009bc0a84026f029b009bc1784026f04cb009bc08cc026f0211009bc0164026f0657009bc1bc4026f06fd009bc1de4025d004d8421801360a42004d840a801361026004d823e80136003a004d840580136100e004d80888013609ce004d824d801360c16004d8340801360fe6004d80848013600da004d820880136066e004d82998013606f2004d83fa80136070a004d808380136032a004d80ba8013602de004d829a80136086a004d8217801360602004d802e801360c3e004d809780136064e004d809180136121e004d84178013606f6004d81538013601e6004d80b080136009a013780578160a024704110091c0cdc024705330091c14d4024708430091c1484024708150091c204c0247022b0091c0884024702230091c0af4024704cb0091c0d7c024702990091c1df411710111840a80446082a0111820b80446043205ec8084c0de4021304110084c0cdc021305330084c14d4021308430084c1484021308150084c204c021304330084c2174021300bf0084c09bc021305170084c0a64008d006d800e801b6102a006d8340801b60fe6006d81bc801b61026006d823e801b60822006d819b801b60a6a006d8195801b603ba006d81158208a003b0815000ec204c003b047d000ec042c003b038b000ec0df4003b0843000ec1484003b0845000ec1524003b0551000ec148c003b0411000ec0cdc003b0533000ec14d4003b03e5000ec0d0c003b0467000ec1184003b031f000ec007400db02750036c09cc00db03850036c065400db006d0084c003c021301370084c139c021307e70084c01dc021300f50084c0424022306c70088c05bc022301750088c06240223080f0088c04640223036f0088c0174022301250088c182c022304a30088c130c022302690088c107c022304230088c0ddc022303830088c03dc022301490088c048c0223011100a1c0e1c0287068300a1c0cac0287029900a1c04bc028700c101bd4044608220111819b804460a66011181c18044601ee011184098044600ba011181c28044601ea011180ca804460216011181c58044609b2011181c4804460aa6011182a6804460102011180ab804460222014381958050e0f02014380ac8050e103601438178819ca022308430088c1484022305170088c0e0c022303850088c1044022303370088c14cc022305350088c2054022308130088c104c0223042f0088c1054022304170088c1934022302f10088c0564022301170088c04440287037100a1c212c028701db00a1c186c0287014300adc08a402b704a1032f40566108601598290805660a2e015984098056601020159820880566066e0159829980566032a015980858056607160159826c805660712015982a9805660a9a0159829a80566102a015983c08056611720159840d805660e16037080abc104402af033700abc14cc02af081300abc030410a10149820880526066e01498299805260a6a0149840980526086a0149814f80526049e0149843b805260cf6014981c38052606f60149806082142024b08130092c0c84024b049b0092c0a14024b03870092c02040d3d) (ReplayFast.packedGroup 3 0x4184098010608220041819b801060a660041802680106070e004180c8801060312004180ba801060216004181c58010606fa00418421801060a4200418422801060a92004182a8801060a460041829a80106082e0041819d80106102a0041821a8010608260041821980106061a004181158010604520041843280106001e00418273801060286004181b78010600ba004180ab8010602920041802080496024a015981508056606f20159832b8056608e6015981b68056609a20159828c8056602b2015b81908056e0956015b84648056e0c4a015b810d80dca02b3001d00acc205402b3081300acc11f402b3041100acc0cdc02b3053300acc14d402b3034300acc10bc02b3041700acc180402b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8070092c202c024b04150092c105c024b00410092c17b4024b04e70092c0204024b04110092c0cdc024b05330092c0644024b01890092c042c024b038b0092c0df4024b08450092c1524024b05510092c148c024b04130092c0f8c024b03210092c12a4024b07eb0092c0a14024b08c90092c1a84024b060d0092c0dcc024b032d0092c234c0c21) (ReplayFast.packedGroup 1 0x24b08130092c0134024b03870092c210c024b05210092c2054024b047d0092c0074024b))))
def a13 : List (Nat × Nat) := [(14,0xe106b83401460a0), (32,0x2fa0e106802fc1460a0), (38,0x2fa0ff07083401460a0), (54,0x1fe0e1068028c14006f), (132,0x7f83e81c20d90680330146051), (136,0xff07d02ec14609a), (145,0x4b82000ff07603a01a00bf05181b807602d), (146,0x2fa0e106f83401460a0), (155,0xb803fc1de0e106802b41460a0), (171,0x1c20d0058028c14006f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26f0248400d608220035819b800d60a660035829a800d6082e0035819d800d608260035820a800d605e2003583be800d6003600358228800d6053e0035843281812002f0411000bc0cdc002f0533000bc02fc002f0181000bc05ec002f0815000bc204c002f0017001ac1ad4006b0095001ac0f0c0d4500338409800ce08220033819b800ce0a66003380c8800ce102a00338209800ce082e00338350800ce09b600338196800ce028e003381b9800ce0706003380fb8199a002f0411000bc0cdc002f0533000bc02fc002f0185000bc0604002f00f3000bc02bc0d61000f80658003e1026000f82088003e066e000f82998003e0322000f80208003e102a000f823e8003e003a000f84038003e1016000f84218003e0a42000f800b8003e063e000f83f98003e06f2000f82398003e0066000f8007800d609ce0035803b800d602ba06c68019c204c006704110019c0cdc006705330019c0644006708430019c1484006708150019c1054006704170019c0c2c006702270019c1b1c006705ed0019c057409cd001780658005e1026001782088005e066e001782998005e0322001781be8005e1086001782908005e108a001782a48005e0aa2001782918005e003a001780858005e0716001782ab8005e102a0017823e8005e0826001781f18005e082e001783008005e0c1a001781908005e0952001782558005e063a001781af8005e11a6001781bd8005e002e00338113800ce046600338334800ce06e60033826d800ce004e003380a5800ce030e003383b0800ce0a3200338137800ce07060033837c800ce064e0033807c800ce0cae036c800bc204c002f0815000bc11f4002f0601000bc12a4002f035f000bc021c002f04ab000bc0dec002f060d000bc0c74002f0321000bc032c002f0411000bc0cdc002f0533000bc0644002f004d000bc0104002f001d000bc1ff4002f037d000bc210c002f0521000bc2114002f0549000bc1544002f0523000bc042c002f038b000bc155c002f0323000bc14d4002f03e5000bc0f8c002f000f000bc03d4002f04e7000bc01dc002f015d000bc1b1c002f0143000bc1b14002f0187000bc05f4002f0185000bc0604002f04cf000bc005c0067029f0019c0aa40067001b0019c04840067035d0019c00d4006704cb0019c18ec0067010d0019c0164006704eb0019c0dbc006700330052c0684014b00bf01bc400d6102600358208800d6066e00358299800d603220035819a800d606fa00358421800d60a4200358422800d60a92003582a8800d60a4600358085800d60716003582ab800d6102a00358209800d6082a00358219800d60c3600358114800d604360035832b800d606e6003582e8800d606da003580a5800d60c0e003581c1800d601f206f8800dc104c00370415000dc0bc40037064103be4005e02fe001780be8005e1086001782908005e001e001782738005e10260017840a8005e08fa001783008005e0952001781af8005e010e001782558005e06f6001783068005e0196001782088005e066e001782998005e0322001780268005e0216001781c58005e09b2001781c48005e0aa6001782a68005e0a8a001782a08005e0a760017829a8005e0826001781f28005e07c6001781a18005e082a001782f08005e06de0017802e8005e021a001780528005e05e2001783b78005e00360017800b800d60c8200358228800d606ba0035828f800d6054200358114800d6043600358332800d60cae003581b9800d6080e003581b6800d600d2003582ad800d6006a00988052c1044014b03370052c14cc014b08130052c1054014b00cb0052c1784014b036f0052c0174014b05350052c133c014b01810052c0614014b01870052c2054014b047d0052c1804014b04a90052c0d7c014b00870052c12ac014b037b0052c1834014b031d0052c0074014b07db0052c0c84014b01910052c0134014b07fd0052c0df4014b08430052c1484014b08450052c1524014b05510052c148c014b010b0052c0e2c014b05570052c0c8c014b03430052c105c014b01210052c0d74014b00330052c02fc014b01270052c0304014b04b30052c1464014b06310052c09bc014b02710052c0674014b03830052c1264014b01470052c1b5c014b0309032f400ce102600338043800ce08220033819b800ce0a66003380c8800ce025e00338358800ce0d6a00338193800ce01e2003381ec800ce014a003381e0800ce078600338425800ce0eee00338057800ce114a003380198049603de06e08090c06040243017b0090c1044024303370090c14cc024308130090c0e040243037d0090c00dc024300c50090c1a8c0243012d0355404360822010d819b804360a66010d8421804360a42010d8409804360996010d83be822e2019708130065c1044019703370065c14cc019701910065c0134019700410065c20540197047d0065c0074019708070065c0df4019708430065c1484019708450065c1524019705510065c148c0197010b0065c0e2c019705570065c14d4019702af0065c08d4019701e10065c076c019701e50065c003c0197036f0065c132c0197035d0065c139c019700750065c02140197006d0065c0e14019700f50065c0574019706c70065c050c0197031f0065c05f4019706010065c22e4019704a90065c004406bd006d83fa81812009b04110026c0cdc009b05330026c14d4009b08430026c1484009b08150026c01b4009b01570026c0e1c009b01db0026c045c09950041840a8010610260041823e80106003a00418403801061016004181be8010610860041829080106108a004182a4801060aa200418291801060216004181c5801060aae0041820880106066e00418299801060a6a0041820a80106082e004180ba8010603120041802680106070e004180c880106008200cb82f68032e09ce00cb80408032e024a00cb83008032e0fea00cb83f98032e070a00cb81bc8032e020e00cb80ae8032e028600cb80908032e03ba00cb80868032a0287069f00a1c0efc0d65) (ReplayFast.packedGroup 3 0x415000bc03cc002f005d000bc0164002f036f000bc0dc4002f0137000bc08840c35000f80268003e102a000f84098003e08fa000f800e8003e100e000f81be8003e1086000f82908003e108a000f82a48003e0aa2000f82918003e0216000f81c58003e0aae000f82088003e066e000f82998003e07c6000f80c88003e0196000f80078005e070a001783fa8005e0c02001783068005e0642001782548005e0956001783ed8005e06be001784698005e06f6001780438005e00660017801a8005e012a001781bc8005e08e60016804ac2054012b0813004ac11f4012b0411004ac0cdc012b0533004ac14d4012b042f004ac0a44012b0653004ac1db4012b05f7004ac12c4012b083b004ac133c012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d000bc2054002f000f000bc0e1c002f0681000bc1fd4002f0385000bc210c002f0521000bc204c002f047d000bc202c002f0807000bc0444002f04e7000bc0104002f0411000bc0cdc002f0533000bc0654002f031f000bc01dc002f07f3000bc0de4002f0107000bc1b1c002f0161000bc126c002f060b000bc0424002f004d000bc104c002f) (ReplayFast.packedGroup 0 0x2f))))
def a14 : List (Nat × Nat) := [(7,0xe1068028c14007f), (11,0x2e00e106802c01460a0), (13,0x1dc0ce058028c03e00f), (32,0x17d07083401460a0), (38,0xe1068028c14006f), (54,0x4001fa0fa07603841ac0bc), (134,0x97033815c0a303700ec05a01f), (161,0x5f810007f03d01b80ae03e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37b0008c0454002300130008c206c0023021f0008c186c002304510008c0a8c0023029b0008c0bc4002301a30008c0e1c0023035d0008c00ec00230011000bc0204002f050b000bc0dd4002f0017000dc13b400370233000dc082c00370207000dc19a4003701b3024c4005e102a001782098005e07ca001781a18005e082e001780da8005e0ff6001780dd8005e037a001780dc8005e118e001783348005e03ea04988009c1044002703370009c14d4002708150009c076c0027037b0009c04540027000f0009c0dfc002708130009c104c002704150009c00e400270013000bc186c002f0451000bc0a6c002f02f1000bc0e1c002f008700084004e001e001381bf8004e10260013801c8004e06fa001384218004e0a42001384228004e0a92001382a88004e0a46001380858004e0716001381bd8004e112e001382088004e066e0013829a8004e102a001380ed8004e022a001382998004e03360013820b8004e0676001382098004e082a001381868004e0452001384328004e04420013810d8004e042a001381c38004e06e6001382738004e1192001380bf8004e00220013800d8004e053e001381508004e0bc20013832b8004e06de001381b68004e09d20013803a8004e00d200988008c1044002303370008c14cc0023000f0008c0dfc002300c30008c204c0023019b0008c042c0023038b0008c0df4002308430008c1484002308450008c1524002305510008c148c002307170008c1c540f0d000f82088003e066e000f82998003e0a6a000f82098003e07ca000f81f18003e082a000f80088003e001e001381328004e04ae001381528004e0576001380098005e06e20017830d8005e0c82001780d6818e2002704110009c0cdc002705350009c14cc002700110009c003c002702bb0009c095c0027037b0009c0454002702610009c0ddc0027025d0009c0de4002702650009c0d74002702a50009c2054002708130009c11f40027010b0009c0e2c002704d90009c0e24002705530009c15340027037d0009c210c002705210009c2114002705490009c1544002705230009c0e04002703e50009c0f8c002703030009c004c002f063f000bc005c003b081b000ec0074006701310019c1d94006703870019c088c0dc9001d820880076066e001d829980076102a001d829a800760022001d8007800760576001d812e8007606f2001d82398007604ae001d81bd80076022a001d84098007604ca001d81ae8007600c2001d81308007606ee001d8159800760632001d805b80076027e001d800e800ce012e00338268800ce025e0033807b81382003b0411000ec0cdc003b0535000ec0044003b000f000ec095c003b037b000ec0994003b035d000ec004c003b0533000ec204c003b0061000ec0974003b0379000ec0aec003b02ad000ec0c64003b0415000ec1a44003b0889000ec0bbc003b067101b74005e08220017819b8005e0a6a001780088005e001e0017812b8005e06f6001781328005e06ba001780098005e0a660017815d8005e022a001784098005e00c2001781308005e06ee0017812e8005e06f2001781568005e0632001780858005e0716001781be8005e1086001782908005e108a001782a48005e0aa2001782918005e07020017820a8005e006e0017839c8005e02620017805b8005e0d22001784448005e05de0017833880dba002304110008c0cdc002305330008c14d4002308430008c1484002308150008c204c002303e50008c0f8c002302410008c08b4002301c70008c0704002301d30008c18f4002304cb0008c0044002f0115000bc045c002f0517000bc1a14070d0011840a80046038e001181ae800460382001181af8004610860011829080046102600118116800460482001180e9800460996001180088005e038a0017811b8005e0396001782738005e0f3e001781f28005e07c60017831e8005e05f6001780858005e0716001781be8005e108a001782a48005e0aa2001782918005e08220017819b8005e0a660017829a8005e08260017820b8005e03aa001780298005e0176001780be8005e002e001d828b800760d0a001d81c3800760322001d83af800761192001d8350800760d46001d81b980076065a001d817a81842002f0011000bc042c002f038b000bc0df4002f0843000bc1484002f0845000bc1524002f0551000bc148c002f0411000bc0cdc002f0533000bc204c002f0381000bc0314002f0739000bc2334002f06a3000bc00bc0259000f82088003e066e000f82998003e0a6a000f80198003e054e000f82088003e066e000f829a8003e0a66000f80198003e0542000f814f8003e1086000f82908003e102a000f84098003e08fa000f800e8003e1016000f84038003e001e001781c38005e0222001782738005e0936001783058005e009a001782098005e06860017820a8005e08660017820b8005e002e0035809c800d6006a004182fe801060082005d81b7801760bc2005d8119801760422005d8401801760de2005d81ff801760cd205d28020c2054008308130020c11f40083004d0020c003c008303870020c210c008305210020c00740083080b0020c201c008301110020c139c008304110020c0cdc008305350020c14cc008300330020c0a7c008302a10020c005c008301390020c00d40083029b0020c132c008302990020c042c0083038b0020c1364008303890020c154c0083054d0020c0434008308b90020c206c008302f10379400d608220035819b800d6082e0035819d800d6082a00358432800d60246003582f080dba006704110019c0cdc006705330019c14d4006708150019c003c006703870019c1a040067031f0019c204c0067001d0019c1fd4006703850019c0654006700410019c1fcc006703790019c041c006708430019c14840067047d0019c202c006708070019c0444006704e70019c01dc006706db0019c133c0067049b0019c105c0067033b0019c0d0c006704330019c208c006700470019c08a4006708650019c197c0e6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4110008c0cdc002305330008c003c0023037f0008c066c0023010b0008c0e2c0023037d0008c210c002305210008c2114002305490008c1544002305230008c14d4002308150008c104c002304150008c10cc002301db0008c00440027029d0009c186c002706410009c0c34002702290009c08bc002702210009c086c002701ad0009c0bc4002701a70009c0e1c002703730009c0d7c002705050009c0d740027075f0009c034400270013000bc155c002f05d1000bc009c002f06a3000bc03ac002f0695000bc0c74002f00d3000bc0354002f0519000bc0e0c002f0283026f4004e08220013819b8004e0a66001380078004e06fe001380088004e08260013820a8004e0a6a0013840a8004e03b60013814e8004e0c82001380d38004e06ba001380688004e0216001381c58004e06fa001384218004e0a42001384228004e0a92001382a88004e0a460013830d8004e035a001381af8004e0442001381c38004e0ebe001384098004e0a0a0013810a8004e09ce001381788004e045e0013820b8004e0676001384328004e061a001380cd8004e086a001384078004e0fa2001380178004e1196001380758004e0d36001383a78004e063e0013806e8004e070a001382598004e052206048008c1044002303370008c14d4002308150008c076c0023000f0008c0dfc0023010b0008c0e2c002304d90008c0e24002305530008c1534002305330008c204c002304130008c0d0c002304150008c105c0023) (ReplayFast.packedGroup 0 0x8c204c0023))))
def a15 : List (Nat × Nat) := [(7,0x1c20a3), (8,0x15e0a3)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25801f8009603fa036c8011c004c004703870011c005c0047001d0011c0dcc004700b90011c014c004700eb0011c003c0047037f0011c042c0047038b0011c0df4004708430011c1484004708450011c1524004705510011c148c0047076b0011c204c004700390011c0044004704cb0011c020c004704110011c0cdc004705330011c066c004704d90011c0e24004705530011c1534004705450011c15040047053b0011c14d40047042f0011c0084004706950011c1a6c0047031d0011c034c004703b70011c0354004700d70011c1464004704b90011c0e0c004705170011c0a0c004706210011c0a64004708670011c133c004703330011c03940047049f0011c0fec004703f702b14008610260021820880086066e0021829980086108600218290800860022002182658008600b2002180078008606fe0021829a80086102a0021820980086023e002180668008601a20021835c800860a32002181ae80086007e002180f28008606da002181438195a003b014f000ec03ac003b001b000ec0c6c003b000f000ec0dfc003b010b000ec0e2c003b037d000ec210c003b0521000ec2114003b0549000ec1544003b0523000ec1dac003b0813000ec00e4003b02f9000ec1044003b0337000ec14cc003b019b000ec14d4003b0815000ec104c003b0417000ec0874003b001d0010c19840043032d0010c0b14004303830010c0354004306950010c15fc004303190010c030c004300c90010c0c3c004305170010c12cc0043049d0010c0a64004307dd033d400760636001d8409800760822001d819b800760a66001d80078007606fe001d80cd80076102a001d82098007607c6001d820b800760612001d80f98007603ee001d80fa8007606da001d81c1800760b92001d806a8007601f2001d830880076065a06d6800dc003c0037037f000dc042c0037038b000dc0df400370843000dc148400370845000dc152400370551000dc148c0037076b000dc204c00370039000dc104400370337000dc14cc0037019b000dc14d400370815000dc104c00370417000dc0bd400370027000dc0eec003703c5000dc0dcc00370695000dc087400370611000dc19a400370127000dc0b1400370309000dc1b5c0705001780078005e06fe001780858005e0716001781be8005e1086001782908005e108a001782a48005e0aa2001782918005e0ed6001784098005e0072001780088005e0996001780418005e09b2001781c48005e0aa6001782a68005e0a8a001782a08005e0a760017840a8005e0826001781f28005e07c6001781a18005e082a0017820b8005e1196001783518005e05ee0017817a8005e002e001b83c38006e004a001b80138006e0042001b81b98006e043a001b83348006e0466001b80fa8006e09da001b82ad8006e09ce001b80158147a002f02f5000bc0bdc002f010b000bc0e2c002f04d9000bc0e24002f0553000bc1534002f0545000bc1504002f053b000bc2054002f0813000bc104c002f03e5000bc0f8c002f0343000bc1054002f0417000bc00bc002f002d000bc00a4002f0375000bc0864002f04ed000bc08cc002f020b000bc19a4002f055f000bc0dcc002f0023028f4004e001e001381bf8004e0216001381c58004e06fa001384218004e0a42001384228004e0a92001382a88004e0a46001383b58004e10260013801c8004e0022001382658004e0106001382088004e066e001382998004e00b2001380cd8004e09b2001381c48004e0aa6001382a68004e0a8a001382a08004e0a76001381f28004e07c6001381a18004e022e001380098005e0f0e0017800b8006e1196001b83518006e0796001b81e88006e005a001b80148006e0d3e001b80c18006e02fa001b834b8006e0d72001b81d58006e072a001b828f8006e0abe001b81f98156a002f0411000bc0cdc002f0533000bc210c002f0521000bc0044002f04cb000bc045c002f000f000bc0dfc002f010b000bc0e2c002f037d000bc2114002f0549000bc1544002f0523000bc1dac002f0813000bc00e4002f0083000bc066c002f0535000bc2054002f00eb000bc05ec002f069f000bc1e04002f0331000bc059c002f03c9000bc0e14002f0375000bc1a6c002f020d000bc06dc002f00c9000bc1814002f029102594004e08220013819b8004e0a66001384218004e0a42001380088004e09960013808b8004e001e001381bf8004e0216001381c58004e06fa001384228004e0a92001382a88004e0a46001383b58004e1026001380418004e05f2001380cd8004e0a6a0013840a8004e0826001381f18004e082e001380098005e019a0017828c8005e002e001b80bd8006e0d42001b81968006e0296001b80a38006e06e6001b81c18006e0506001b80fb8006e0cce001b84698137a002f0411000bc0cdc002f0533000bc210c002f0521000bc0044002f04cb000bc045c002f000f000bc0dfc002f010b000bc0e2c002f037d000bc2114002f0549000bc1544002f0523000bc1dac002f0813000bc00e4002f0083000bc0164002f019b000bc1364002f0389000bc154c002f054d000bc1514002f0541000bc14ec002f03e5000bc0f8c002f0343000bc232c002f06a3000bc0094002f03bb000bc0f14002f0021000bc1a84002f0183000bc05f4002f0697000bc1b04002f03af000bc0e74002f051f000bc157c002f03f302ad4004e08220013819b8004e0a66001384218004e0a42001380088004e09960013808b8004e001e001381bf8004e0216001381c58004e06fa001384228004e0a92001382a88004e0a46001383b58004e10260013801c8004e0106001380cd8004e0026001783518005e0776001781e28005e0d2a001780c181a82002704110009c0cdc002705330009c210c002705210009c0044002704cb0009c045c0027000f0009c0dfc0027010b0009c0e2c0027037d0009c2114002705490009c1544002705230009c1dac002708130009c00e4002700830009c066c002700eb0009c05ec002706950009c0ee40d41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x878800dc004c00370387000dc005c0037009d000dc019c003700eb000dc053c0037000f000dc0dfc0037010b000dc0e2c0037037d000dc210c00370521000dc211400370549000dc154400370523000dc1dac00370813000dc00e400370011000dc132c00370083000dc104400370337000dc14cc00370059000dc066c00370535000dc20540037001b000ec0074004703730011c008c004b03090012c08cc004b00990012c0094004f06970013c1a54004f00c30013c0334004f00c90013c145c004f05190013c12cc004f02990013c219c004f01190013c01f406dd00258184800961086002582908009600220025826580096001e002581bf80096102a002581dc8009601aa00258346800960706) (ReplayFast.packedGroup 2 0x1d80078007606fe001d8085800760716001d81be800761086001d829080076108a001d82a4800760aa2001d8291800760ed6001d8409800760072001d820880076066e001d8299800760336001d829a8007607ca001d8227800760d2e001d80618007601be001d828b800760532))))
def a16 : List (Nat × Nat) := [(9,0x10005181fc03e00e), (11,0x11e07f828c03e00e), (13,0x100051815c03e00e), (14,0x5801fe0d7051816c0b001f), (16,0x4b81700a302880f806e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2181c18008606de0021808b8008606da0021835c8008600fa0021803780086013e0098800ac003c002b037f000ac204c002b0039000ac210c002b0521000ac0044002b04cb000ac020c002b0411000ac0cdc002b0533000ac0164002b019b000ac14d4002b0815000ac104c002b0415000ac0054004300130010c0aac0043023f0010c0ba4004302e30010c0ae4004302b10010c0bac004302390010c1784004303850010c0e1c004306570010c0e0c0043036f0010c045c0043036d0010c01f40043004b0010c01bc004308a10010c027c0131001d82a2800760a82001d829d800760a6e001d829c800760a7a001d800e800860abe002181f98008607f6002182ad80086074a0542800ec14dc003b0539000ec14f4003b0545000ec1504003b053b000ec0e8c003b03a7000ec156c003b03f702a14006e0386001b80ce813aa002f0815000bc0834002f01b703024004e1026001384218004e0a42001380088004e0996001380418004e001e001381bf8004e0216001381c58004e06fa001384228004e0a92001382a88004e0a46001382088004e066e001382998004e0a6a0013840a8004e0026001781c38005e002e001b80298006e0036001d82ab80076003a00218011800860186002180108009e0a2e002781b98009e093a0027814c821c20047037d0011c210c004705210011c2114004705490011c1544004705230011c042c0047038b0011c006c004707870011c004c004703870011c005c004700730011c03ac0047000f0011c0dfc0047076b0011c204c004700390011c0044004704cb0011c020c004704110011c0cdc004705330011c066c004705350011c2054004704150011c105c0047069b0011c1d3c0047031f0011c0374004703c90011c0f2c004703850011c12cc004702910011c057c004700230013c0094004f03750013c0864004f02d10013c08340bd50025802481ab2004708130011c0c2c004700750011c1814004702d101ba400760026001d81c380076002e001d80758007606fa001d8421800760a42001d8422800760a92001d82a8800760a46001d8085800760716001d800d800760aae001d83c380076003a0023804e8008e00a6002380078008e06fe002383b58008e10260023801c8008e0022002382658008e0106002382088008e066e002382998008e00b2002380cd8008e0a6a0023840a8008e06120023811d8008e0466002381148008e013200238011800960d36002583a780096063e0025806e80096070a00258259800960522002583028009608e2002581688009600ea04e68011c204c004704110011c0cdc004705330011c210c004705210011c0044004704cb0011c01640047000f0011c0dfc004705350011c20540047037d0011c047c004700c30011c0324004706c10011c1ae4004705170011c12cc0047049d0011c0a64004701190011c21c4004706170011c0dbc004703730011c0b0c0047004b0011c01e40047007b0011c0114004703830011c036c032d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d90010c0e24004305530010c1534004300130010c206c004308150010c1054004304170010c01f40043071f0010c0124004307910010c0dd40043080f0010c085c004307fb0276400660216001981c58006609b2001981c4800660aa6001982a68006600260019840d80066102a0019820a80066082e001981988006602ba001981ba80066042e05ea800ac204c002b0411000ac0cdc002b0533000ac210c002b0521000ac0044002b04cb000ac0164002b000f000ac0dfc002b019b000ac042c002b038b000ac1364002b0389000ac154c002b054d000ac0df4002b0845000ac1524002b0551000ac148c002b0535000ac2054002b0415000ac0aac002b023f000ac0ba4002b02e3000ac0ac4002b02eb000ac08e4002b05e1000ac0e14002b0387000ac2304002b0383000ac03d4002b036f000ac045c002b0085000ac1d8c002b06b9000ac01f4002b016f000ac05f4002b0791000ac1a84002b014703c34004e0216001381c58004e09b2001381c48004e0aa6001382a68004e003a001384098004e08220013819b8004e0a66001384218004e0a42001380088004e09960013802c8004e001e001381bf8004e03360013829a8004e102a001382098004e07ca001381f18004e06860013820a8004e01060013801c8004e002a0013828f8004e0032001380098008605560021811f8008605d200218171800860572002181588008605d60021811c800860bc2002181c280086070e0021832b800861182) (ReplayFast.packedGroup 0 0x4300190010c1a7c004301890010c03d40043))))
def a17 : List (Nat × Nat) := [(9,0x14601f), (10,0x101058028c01c007), (11,0x2000fd07d03b01760a3), (12,0xbc05181fc0fa07b), (13,0x34019a0c1058027412208e), (14,0xc4456b), (16,0x3771b141780ae05182000fe07d03701840bc04101f00bc05a00e), (18,0x9d01e807c03c01d80bc05a01a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1202 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1202 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1202 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1202 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1202 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1202 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1202 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1202 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1202 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1202 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1202 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1202 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1202 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1202 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1202 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1202 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1202 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1202 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1202 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1202 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1202 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1202 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1202 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1202 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1202 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1202 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1202 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1202 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1202 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1202 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1202 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1202 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1202 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1202 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1202 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1202 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1202 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1202 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1202 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1202 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1202 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1202 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1202 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1202 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1202 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1202 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1202 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1202 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1202 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1202 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1202 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1202 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1202 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1202 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1202 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1202 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1202 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1202 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1202 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1202 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1202 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 25, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1202 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3929) : outRef i%2≠0 → outRef i/2<1202 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
  · by_cases he0_15 : i<960
    · by_cases he0_7 : i<448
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
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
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
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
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
      · by_cases he23_27 : i<1728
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
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
  · by_cases he31_46 : i<2944
    · by_cases he31_38 : i<2432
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
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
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
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
    · by_cases he46_54 : i<3456
      · by_cases he46_50 : i<3200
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
        · by_cases he50_52 : i<3328
          · by_cases he50_51 : i<3264
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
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
      · by_cases he54_58 : i<3712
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
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
        · by_cases he58_60 : i<3840
          · by_cases he58_59 : i<3776
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3929 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3929 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3929 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3929 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3929 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3929 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3929 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3929 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3929 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3929 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3929 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3929 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3929 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3929 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3929 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3929 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3929 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3929 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 50, newAt (1152+i.val)<3929 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1202) : newAt i<3929 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
