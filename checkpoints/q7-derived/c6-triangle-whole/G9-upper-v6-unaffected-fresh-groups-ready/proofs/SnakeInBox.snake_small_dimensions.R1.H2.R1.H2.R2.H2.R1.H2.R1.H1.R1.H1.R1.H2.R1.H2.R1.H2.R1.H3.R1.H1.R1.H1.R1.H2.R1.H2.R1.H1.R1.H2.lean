import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x40c5fd04045fc04005fb40180b8150c54102d853a14e453801c057d01b806d15d406c15d054c0b542d40b702db0df82d30f1c2d9401434403f83ae03ec3a703e43a403e0065018c062018433d0c000ac04d4134029425509580ee04d813304c80e203840af02b40ab02a80430108041 else 0x41250204039048223c820207c10b21b410a21b086b411d00c217881a20d007401cc82c01c882b20a9052411902d407500b13303d1190c3cc0f4063f411438b176438517603840e1d044160463a0c5030818b830c40e102a4069008401c1411524140152054704fc54615141060410601) else (if page < 3 then 0x40a100428cd07b41d9070419905d412d04040408d71ad86b11acc6b226a86941a7069e2700648191c64e226464d26b45dd177086721985e021949a141bd04a40fd021403c4ea22fc8c10f5089622548940e3c863218085f0ca83230c883280c9c3212168324223088b215d07441b905b else 0x2fb4de53780b7a3778ddb3764dd83810b313470d162ea4cca2c98b932dbc9741ff89ff280108a4225087421107e41c9069418104e40950132570a37421908341a094f271494e28d0a4e1dec77d251877c1df89bd421475c1d7893d26c493c26c0a3128d87451d1c7441d20931269d061)) else (if page < 6 then (if page < 5 then 0x3990e683e3ce673fb8e3138d8f7538d0fe33e64fc4351cd4b3518f8c3ef4d093414f723410d073eb8f7032f4cb732d8f6e32e4f873da8f6932ecf903db0f6b3e10f832fd0f7a3de0b3a2cd8eeb35a0d693b60d7235b0edb35cce783c0cd7539e8d433984d3d3bf4d0238b4cfb3b54de9 else 0x3a70dd614dca722994a59293ca4d28e49d327189be26cc9a82604960255093e24c88f1234889c21e083c1e4c75f1d246c91aa065118245e716204f60f683bd0e543590cbc292052c10f02fc0783cd4f173c60f193f14f1b3fd4f1a3fd0ffd3bbcef23bd4fc03fb0ee227e49f727d49f4) else (if page < 7 then 0x2940a4025a8969259c91d22948a4228c89f227488021ec879213484c211c8441dac7671d8c7621d8472a1c8c71b1c6871919bc667197c65c196c655195061e18606151850613183860c18285b316b859b0af82bd0af02bb0ae02b50ac42b00abc2aa0aa42a60a902a30b382a00b0c54f else (if page < 8 then 0x3f94faf3d7cdc73510bea34f0d3a346cd182ddccf833d8ccb33c4baf2eb4b2c2ca8b202c74aec2c4860726ec87526dc83b161883a268055b0eec94421cc9400d5c92d20dc929246850f0f2c3c904ec3a60e0c38102c40b00cfc0fd03d40e603900df0190056014c047011004042950a0 else 0xbb4b51352018d1db8eb636a05c2171436f2b8cee842889de27a4296370467b2b50a1c2b8426d429cceb2a888880920f9235f8d7d2af4ac02b4cab33af025800a0ab436fc6af3880dc22050127026cd900db8dc40c546fb3124a733b24a9f392cf803fc4fef3858f633f9cfe43f88df6)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x26149b6260c99f2904a62263050c142c3c50f1837a0ded0a8428c8432158889427909f1cbc770427476f42706521b9d09918910984250a4a25bc970241c8ac22b48551cc06e918982cf0b40912424403003480003ff0e181b2885422acf463d2c13931c47e52ab0acf3ae40a70c10649 else 0x2d60b5a2d64bd104acb3d027409e3874f672f505f536945f6394012c37f8e513310b522d18d92364cd973650f113e60d952f2cd0c15b8d4f1f70ce92bf4ed333b8e7331b4c4e13fc012140c35c23dc00a0d74361004c5ef17cc5f115a05660ce4119022c08c036c0d800f0a20287ca21) else (if page < 12 then 0x2b68ab81228ab92b6cee5025807b17ac74e122c6e30ef848f1aa878412201fd0870562047c20208f88271eac23d09048171e8c1ff0e60198062807a02040792054097026818f1e907a71ea88d4049411201f03330f0cb551f68c3a3d4ce383020d0e34bccc23444d300308bd514ec005 else (if page < 13 then 0x16582a10a7c4f511ac6a707745d1138821226750000cb44e128c84e313501c31fd06a01e684df1078225088844a28a8ad11398a57292458d05c855824cc7c7053c9630c180e9023856300f41fa0bd48a601fc0830124ab100cc0ea04500a32a30ac32be064b17a82401d003121570a88 else 0x9248cd262089212d03e624148dc19a8925044ceae1f306c807788ee307429b2704650102c5a22740e8e22f41560698f3327f06641b0022409c85a7117c6ab3bec9fa05fc1fc05b0219087c68206e81ca0b745ec0218d77363415e1a981612d58ecf23109591ce877517185940818232))) else (if page < 16 then (if page < 15 then 0x243821708584ca0a201c10c1c8310a0840e06dc1b6076c64116684632344e8118a02f60a541ad0a3458e121859521f0e3a29ac65615b495d0a7429415940c511b0c1e35e02de33d4cf4163c2a208e81cb19a063011c845209dc4772618572162c6330c449551e8473418dc64216782b6 else 0x1a544a12ae80ae1e809db0c5c7d1059c9d815509e8279caca2b2c640089c99618a89b42764eb71e645e927742f3233d08b0e7c3a324fc90c2c68d282eb09493474d173e94f8a2e28bbe3ddcf7d34ccef91790c1f1e7012429a098931b828c0a042071e584f2243c29008dc6651998911) else (if page < 17 then 0x3f805b9060c1633a3417038e4fcd366479812b44bc1c38fa719d84f82b5c884224cfdf37d0a7a14281910b34703059431e0bbc16d118045b27b4c621a6480105641c211d44ed1c504391fc829306a44fe23387fc2b1c70d1380d871248318305c4ac320036913ec50e1370408088c681 else (if page < 18 then 0x3a30e86395c95b25781d43a14c7313c482e1cdc4bd074c1d205ec8c60bb86b539f495f07401cc3a401f71ee48ae19846fe296c3dd07682e8112049f08e449e0a4422f079c4820bf422b05e047c0be447f2b30c260b982e50b901580cb8f850e007fb32b0f34287416e25d41b0055ca71 else 0x10ab1dc49c8)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x424ce76424d093053d09305c42ec0cc5093424c30135290933c80195424d093424c0ac00f8692062c166093063308fc965178c303424c111424c3340b49093424c9030899093424cf1c424c2ed424d093085109325f1093424c694424c00004482f50bc865e0c7818211b83380ce4336 else 0x424d093424d09317790931905093424d09324c1093424d0930a95093424d093424d093424d093424d093424d093424d0930208472424d093424d093424d093424d093424d093424d0930c3c219424d0932e55093424d093424d093424d093424d093424d093424d093424d093424c300) else (if page < 3 then 0x56d093424c14d424d093424d093424d093424c38c424d093424d093424c67e424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d0932525093424c31122b9093424d093 else 0x424ce77424d093424cd77424d093092d093424d093424d093424c8b111e5093424d093424d093424d093424d093197d0930909093424d093424d093424d093424cd38424cd7b424d093424d093424ce3c424d093424d093424d093424d093424d093424d093117029e424cc5f424d093)) else (if page < 6 then (if page < 5 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093255d093424d093424d093424d093424d093424d093424d093424d093424c29d424c29f0ad90930539093424d093424d093424d093424d093 else 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093) else (if page < 7 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093 else (if page < 8 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093 else 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093 else 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093) else (if page < 12 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093 else (if page < 13 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093 else 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d0932701093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093))) else (if page < 16 then (if page < 15 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093 else 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093) else (if page < 17 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093 else (if page < 18 then 0x424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093 else 0x1093424d093)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x7602f015802f580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015ca4223a4052025004e901c80a404ba4062029012e20290128027480a404e025e4052027012e20290138097380dc04e007ce037017809f7017809c00fb80a404e007ce02f014809ef014809c00fb80bc052027a503280b404b84042019008c101080640238404201d008c101080740230404201f00cc201f00c80460808403e01d8403e01d008c7c2230807c036017b603b00d802ed80ec03e01bec03e01b005db01d8074037d807403600bec03e01d00dfc03a01b005d701b805c00f5c03e017003ee01f00b801f700c805c00fb807c032017a203101080471010804401344042011006e20210088036100880340138808402200fc405e011007de011007802e680b402200d9a01d0088036d00e804401b3402200d005da011006802e8812402200992029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xb2f0b020ad40aa70a790a4c0a1f0a0909db09ad097f0952092408f708ca089c086e0841081407e607b9078c075d072f070106d306a50677064a061c05ef05d905ac057e0550052304f504c8049b046f0441041303e603b9038c035e0331030302d602a9027c024f022201f401c60199016b013e011000e200b400870059002c0000) else (0x53c25f4f08fd3c2234d097f1036814409bb409a04b022dd026812c08b6c09a04b005eb02d81340973c09a04b005eb02781340976c09e04d025d2425f49088f10348144093a4092047022e702b813c08f9c092047003d7024811c00f9c0ae049023cf024811c00f9c09e049023d7027812408f4109bd0425f41094d0423f41088c101e80c4043f408203d00efd02080f405b0407a02d00efd01e80ec03bf407a03b016cec25fe408203900cf902080e40530407202900cf901c80dc053c80dc0520198203901b80666e12fee037019809f8810406202d820310178047101780a4023c406202f016e202f01680465e12d9784a65e11f9784465a111f405a025006ed01880b404b880b404a00df406202d012ed01680ac04b680ac04a00df405a02b012e202d0158097580ec05600bd602f015802f580ec05e02b,0x9c709b1099b0985096f0941091308e508b70889085b082d07ff07e907d307a507770749071b06ed06bf069106630635061f060905f305dd05c70599056b053d050f04e104b3049d046f0441041303e503b8038a03740346031802ea02bd028f0262024c02360220020a01f401c70199016c013f011100e400b7008a005c002e0000)) else (if page < 3 then (0x2ea125ba8437d40fa07903adc429f710a6dc4293710a0dc427771097dc425b71088dc01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500184081c40da069fe06f02780bff81bc0ce02ffe06f03580be040fa071036fd036813405bc40da04d016fd03881b405bf40da06b026f103681ac05b0207903881a7c81a4092029e206902480a7c81c40d2049f20690338127881a40ce029e20690338127c81c40d2067b08526c212fb084b6c211fb08447081740a2021fe05f02b813ff817c0b604fc205d0268077e81840ba04dfa05d02d8137081740b604dc20590248067c81840b2049f205902b8127081640ae049e2061028804788144092011c205102480478814409e011c205102780468813c092011c205102781268813c09a011e205102781370814409e04da204f02681269e14da785269e13b,0xae20acc0ab60a870a710a5b0a450a2f0a190a0309ed09d70973090f08ab084707e307b407860758072a06fb06cd069f06710643061505e605b8058a055c052e050004d204a4048e04780462044c0436040803da03ac037e0350032202f402c60298026a023c020e01e001b201840156012800fa00cc009e00700042002c00160000) else (0x5882b414a08ded05682ac14bd20b10548296c41520a5044dc82c41520a5e9054829c14b720a90538296c41520a7052f382dc1520a7b7054829c10f7e0bb04f826eec13e09d04dcf827413608bd704f826412f3e09904b821e7412208d045e482a41220898103f81c40c30207f03c8106040fe079038c081fc0fa071bf85f6fe179bf85c6fe161bf853efe149bf8506fe13bbf84befe11fbf8447f81ec0ee05f8103f81ec0ef7d0b8df42c37d0a0c081f40ea05d8103e81d40dbf40f607502ec081f40f60758103f81f40f7fc0f605b01dff03d81ac077fc0f606b02dfd03d81ac077fc0fa07b01dff03e81ec0d7790b8f903a81a40730207903a80e6040f207502cc081e40ea069f207703a8167c81dc0ea0698103c81dc0eb0207f03c81dff81dc0ae037fe07703380dfc81dc0ae037fe07903b80dff81e40ee057fe07903b819eea13d,0xa1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644062e0618060205ec05d605c005aa0594057e05680552052404f504df04c904b304840455042703f803c9039b036d033f031102e302b5029f02710242021301e401b601880159012a00fc00ce00a00072004400160000))) else (if page < 6 then (if page < 5 then (0x3c41da0cd056fe83c41da0adfd07883b419be20ed07582b7f41e20ed075f883a41920a9f907883a4153f20f10748327c41d20e7054fc83c41d20e7e106e83641a30107e83841bbfa0dd0668277f41c20dd04ef0837419a09dfd070837419b0107c83841b3f20e106c8267841b20c904cfc83841b20c9d906b8324133c20d906b8267e41c20d906bf083641ae0c9f10708344123e20d10648247841a20c9048f883841a20c9e10688334123e20e10688337c41a20cd064f0834419a0c9e1068833c123e20e1068833fc41a20cf064f0834419e0c9f1068833c19bc20d106783377419a0c5046f6837419a0cbeb0678334197ce0cf063821f3c1920c7043e082fc17a0b9bf05b82bc13f7e0bb057827ffc17e0bb05bdf82ec16e09fc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057fe830417a09dfd06082f415b820bd05682770417e0bd05dfc8304172099f906082e4153820b905482670417e0b905bf682c415a0a5,0xbc20b930b640b350b060ad70aa80a790a4a0a1b09ec09bd098d095e092f090008d108a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1b3059694149a5012404103fe07ffd03efd81efe40f3ee077ef037f681b7ac0d7d2069e7033f081877c0bfba05dd902ceb815f440a39e04fcd026e5812f1c08f7a03db901cdb80dec40635e02fad016d580aea40534e027a1010ce80766c037320199700bc880463c01f1a00d8b005c480261c00f010788384183fa0ed06e82f7f41ea0dd05efe83d41da0bdfd07a83b41bb0107e83d417b0107e83d41dbfa0fb07a82f7f41f60f5076c041fa0fb07afc83d41b20b9f907a83a41730107c83d4173f20f707a8367e41ee0f5074fc83dc1ce0b78003c41dc0ec07403400e10007883b81d80e805801c2000f107703a01a00b00384001e20ec0740340160070,0x7f107db07c507af07990784076f075a07450730071b070606f106dc06c706b2069d06880673065e06490634061f060a05f505e005cb05b605a1058c05770562054d05380523050e04f904e404cf04ba04a50490047b04660451042103f203c3039403650335030502d602a702770248021901e901ba018b015c010500ae00570000)) else (if page < 7 then (0x7f03f00fc07cfe07c01f80f1fc0e003f0183f01c007c0307c03800f0060fe03f0157f819c07e0277e03380f804ef806701e009dc00ce030013b380aa04efe06601f8099c00cc03001333819804e0267f03200fc048fc06401f0091c00c803001233819004e0247f02e80fc03ae005d01800759c0ba02700eb3017404c01d6402e809003afe05b01f806dc00b603000db3816c04e01b6602d8098036c805b012006dfc0ae03f00bb8015c0600176702b809c02ecc057013005d900ae02400bae815c03a0175b02b806c02efe05601f8059c00ac03000b33815804e0166602b009802cc80560120059740ac01d00b2d81580360165702b005c02ce00540180051980a802600a2b815002e0147f02400fc010fc04801f0021f009003c0042400e6010e004801800212005500867024009c010cc0480130021900900240042e812003a0085b024006c010ae04800b8021580900160042a012002800851824002120023008480214021ea0b305281d4066025,0xb7f0b500b210af20ac30a940a720a430a1409e509b6099409650936090708d808a9087a084b081c07ed07be078f07600731070206d306a406750646061705e805b9058a055b052c04fd04ce049f04700441041203e303b403850356032702f802c9029a02780249022701f801c9019a016b013c010d00de00af008d006b00490000) else (if page < 8 then (0xeb073fb83641afb20d7063d2828f7417a09dbd04e82377414209dbd05082777413a09ba104e826f64132089d90508266e4142099a104c825e741339609b045d5826c1178e097043d3825c10f4e08f043cb823c10f4a0858b043ef03580afd81bc0d7b40d604bde06d035f7033811f7819c04fbc0ce047de069033f50328096f816c037ec0be05bbe05b025df02e816ef815c02fdc0be057be057023df02c815fa81565011dd0108077d0108076100e8036100e806ec8084033c808403308064013900b8026100c805eb00d802e5803c01758034017b006802fc01a00b9c02e0079c01e007b803c00f3802400f7004801fc012007e046efd6069d,0x7d007bb0799077707620740071e06fc06da06b80696067406520630060e05f905d705b505930571054f052d0518050304e204c104a0047f045e043d041c03fb03da03b90398037703560335031402f302d202be02ab028a026a024a022a020901e901c901aa018a016a01490129010a00ec00cc00ac008d006d004e003000180000) else (0x5a6010807c023f20f105b82c01520a60444001c20de06c034013b1e02f00f803e01a00b003abf82e80750107a83901c20c105a6941c80c105882bc145888150028d280b4053698038018c4610007083781b80d806082fc1090007c83d81d00d805c6ee358c001fa0f107703901a00b005102100e10007883b81d00e606082b4144070c005401a008403c01c00c0043c41da0e6066828abf82b805da507883a41920ac05102134a0f1038f083741b20cd05a0212aa013c03e00fe80703d903e01800b905a02b41319e0a204f823c1095fc19804ca7033019006e02f016c0a004f00770837c19fc20df04fef833c13f6809c04c0213041680a104f8213841820b40508213041680a10488213f01f00f507202d2aa00bc02200faa800a0037082d01420910427883a81d20c90515c01e008003f81c40d605002680c34a0ad054f883bc1c80cf051694182041a601ec0d805b028013c09a00ca401dc0d0057028013c0920088003841b80d70680282d415fc038018ea07303901455406202f008e9406bac09e04c025c11f4408a04302134a0b5af051024411e084ef07582afbc1d60cbfb07783afec1da0ebf7073829fbc1ce0c7f7077839fdc1d20e7ef074839fb41ca0a5,0xe1b0de90d930d490cf20ccd0c830c390c140bf10bcc0b590b0f0af70a790a0809a6096a094508ee08cb08820850083807e107a50780070f06ed06cb06a9067a063e060205c6058a0558053304f704bb044a042703eb03c80364030002b6028402550227021101d501a6019001540132011000ee00cc00aa00880066004400220000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x3a11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb483f81f007e03c76b07f01fb8b1bb41c8064ba45a9051008ae8169c144022b5057f04e0072d302700396a0afe09800c5a604c00639f1c5f761b1739833019004c02469c339832009197c19804cd3865fd34673cbc62105b00db1182e8075978c47978c420ba01d672310df905a02b806802ec445f905a00d2fd174efd174415802cbf05d1b4c57fed60f803c70237683800c1bbc1c0060d620d602b0153581a6c19c04ed3a0ce02765f06401231182d806d880168034bf00ac01656a2aa82400215f8120010d8869b02a57e2aad54043021000d5501140840056c834a074d906941e95fc34a0ac0545b02d0166032afe0c802457f067013b901900c5e40660317f81980ac03f004401be00c005882b812180040d005a02c01520a204f82441090007a83901c20de06802d01400848083d41e20e407082d2d315500920110068026d30184042011b803c010007103701a00a002d,0xb9e0b520b200ad40aa20a630a3e0a0c09da09a809760951091f08fa08e208ca088b08590834081c080407d207ad07950763074b070c06da06c2069006780660063b060905e405b20580055b0536051104ec04c704950470044b0433040103cf03ac038903570328030302de02bc029a025102150200019d012c00e2009600640000) else (0xd8068032418c0c40447403601920c60620223a01a00c90630310111d80bc05802b415408ccc04e024011a08a00658028012208e0460222a0130090044821801190098048022410c008f807483981c80c80547c03c01d20e60720323701a00cd0650310119740ae05602ac11402ae405a02b01500a50517502b81580ab04500abc01da0ea0720330159980ac048023411400cf607703a01ce0c60537e03b41d40e406602b3d817c0b805b829812dd00b805802a414c088d805c02801320960447083781b80d80680282000e106e03601a00a08003841bc0dc06c0282000e106f03601a00a08003f41f40ec06e02f2000e106f03701b00d08003841bc0dc0680283701780a004e8268119f40bc05d82c815409ab605702a014e0860137f02fc1740b6057027a000bc05c02c0140040f805c82d81680a804c7302b81500a70437f03e01ee0d605b7c03641ac0c804c6082fc1680b3057f0030014209e0486e827813608fe406a03301900b405602a008b901a80cc064011002800d5d03901a80cc0640117202d01580a803400e00624a07202d01580a95006802200e006001400684815006801c00c4940a803400e006212022005001a9e0ea03d01b80d806b02500aafe0ea03d01b80d806b02500aae20ea03d01b80d806b02500aa9e0e603b01b80d0067023009a5e0e603b01b80d0067023009a9e0d603b01780b0057023005ac209c02e00f004001d00d00328209802c00e004001900b0022c209802c00e004001900b00229e08a02500a803400e006002e5e08a02500a803400e006002e9e086023009802c00e004001fb51d040e5da0e7e072e86072,0x12b8126f122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c280bde0b940b4a0b000ab60a6d0a2409db0992094808ff08c30887084b080f07d307a4074206ed06a3064e061105bc057f0542051204ae044a03e60382031e02ba025601f2018e012a00c60062003d00180000)) else (if page < 12 then (0x3c41c80b405882bc14a084e405a02c415e0a50488212800c003e80f80700300107883901680b10528244109e20e406082d01620a50424001f20f607883841920b89401a007003001480980111002800c002200e00600227407a01f00f00760320155e010007903b01a00b0038a0030010003e01c00c00417403e01e00ea07203200d27807c02000f406802c00e50018008001f00f0060020a0030010003e01e00e00617c04001f40f406c02e00f2800c001f00f00700300104b807c03001780a804c00e9701b807c03001780a801d2e03700f806002f015009a5806c01e00c005a02a0064b80dc03e01800bc04c00ea701b80bc050027811801d4e03701780a004f025011afc08003f81e80ec06e01f5380dc05e027812808c00ea701b80bc050027812801d4c03601700a004d0250112fc07f03d01d80dc05e01f4b80dc03e01780a804c00e9d01e807c03c01d80a80351e02f00f804001f00d003a3c03e010007c0340160074400a00200088038018008880140060020008803801110018008002200e00600229006802c01400920460225200b00500248118088008a401a00b005002481180111e02f00f804001f00b003afc08003f81d80dc05e01f5f810007f03d01b80bc03ebf02000fe07a03b017807d6004001840bc05c02c01429806c02e014009a04a0064400a0030010004401c00c88014006002000880300113603b00f8070037013005ab80dc03e01800ba05a00e77839c1700b00548222000bc05b82c0140040de068033c1940c60477703781a00cf065031be81dc0ec0758328155bc0a004f826812c08efa05f02f01760aa04d7e02f41740b40560273d81700b7059029812df40be05e02ec16409afc06002f41680ac04e43009802c00e0034015d80d0066832818808c92019006802c0140096100480140060012006,0x14ee1498144213eb1395133f12e81291123a11e3118c113510de108710300fd90f820f2b0ed40e7d0e260dcf0d780d210cca0c730c1c0bc50b6e0b170ac00a690a1209bb0964090d08b6085f080807b1075a070306ac065505fe05a7055004f904a2044b040203b8036f032602dd0294024b020201b90170012700dd0094004a0000) else (if page < 13 then (0x188834a02c01469412002c0140042d402781200610108042e8069413c090010da60a0030010007d01f00c0052020f006002b811e071017da6060024010006e01f00c005e029012808001dc0c2e00f5078039010007503881b80a0030014da82aa8240082021e847032aa04b81c806e03200f806002f014803ba01c5c0d4066d906941fa0f9e006701c40a2011d28380120041010f4107a81f00f0075b4c09002080874a0ba0480104074021d6217e08f02000fe06e02a00f804001f0077f03d410207503881078b83f80e407103780bf5885f810007f03b01b80a804f01f69413c0900208086d4024008202100ff4038b955025c06e01f00c005e02d0077032aa069425c08403881b807c03001780b401dac40be054027807f4a0738003f41c20de06802d0140084ba01a504f0104043d041f807ce820f803c6940e406a0330190058028b4c554088014006002d010004401d0007f03f41f40f807603981c80e106e03401740b805b82d014c0a505002640f80760300096000f807883b41c20de06e035818c0c405882a414a0980300162000fd07c83901b80bc05a02c014a0a2050027410807c02055405702400dc05e01f00c005e02d012807c0320110077e83e01e20e407083401820b9051026410807003055405702a00dc06802480f807002f01480980235c06e02800f806002f016806402200e005d5404581b80bc04f026812406e02600f8022aa03a80f406c035813c09a03e01780a804d9c06e02f013c09a049013005801c008003d3819c07203701780a804f026812404400eaa816105701b80a003e01800bc040011d283b819e0be05a028814009f042013ad3155022005001800a403a0110070022d3155022006102800c00520110070023380dc05e028013c07c030017802400fe20d006483101600a90510280122084dc04601f00c005e02600b0038010007dc05e027813405401a0088038017ec0dc06c02d814009e04d0070032aa04b80dc03e01800bc01c00d004f7034019e0a2050027c11c084f1077038419e0b4051027c109bc0d6050027c134098047021ba11c0c1680a504201a80cc02d9701c40ce03e01b80c005e02aa701fc0dc061027813409400ebc02000f20760340160082037b803c0100071037013405a011f505b02d01660a503a80978416e0b404f826811c084,0x1a7d1a4b1a0e19c21983191018c7182d1793175416ba16881658161c15df15a0156e15241497144e1402138f13521313129311f911ba11a41140110110dc10b710600fed0ec60dfa0d3b0c870be30b490abf0a3209a5091b0890081007920712069206150598051c04ad043e03cb0368030502a2023c01d80174011000ac00560000) else (0x74038b9b14aa814e03701b40bc050027803ba01c5c0e206f027f8039015c07f03781935896980c205d02c815009bac4b5057f0b002000fa06102f01500a0020d2839019e0c105f00b803dac40b405602a6702400e2061028e082f415c07f03d81ac05dbb8d8a05a02b6220d282b812006e02800f806002a0100038019b20d282e8167a505f02ec16e0b0054827c122040f00570240063bb834a0ae04801fc0dc05002780f8060028010003b5803c019c090028e941c20be04f823b4a0e105f024011c01e0086602b00fa071036f0307803a81c806d016eee0d2830012008003f80c005002000fe2207802b8062028f007203380fe06fd283f41c80e106082f8161ac40fe05f02a013f771b14b4c06e02f00f805e029012808003e01100774036286941c806e02f00f806002f016808003e00ed283f41c20de0680307a083d410207f03a81c74a0ae02d015805de00ae02080c7a01bb434a12e07201b807c03001780b401d5a815c09000f803f2f069417404101e80a34a0fe067017c03f7007803301900a904001fc0dc05001e80c3f81f60ef06f82ebc00e188834a11002800c004001100774038b869425c12807202e809203e01d80e006002f014809801d69822005001800a404001100774038b955025c12c02680f807803701800bc05a02a00774038b955025c04f01f00c005e02d0076220d2810406202fddc6c52d3047809e03e010007c01dbb8d8a5a608f017807c02000f803ad306941c80ba037014009203e01780a403a0119783a810207d03d01d40dc06b02d80f807602ae807172aa01b80a004d01f00bc05a01100469419e0c105f027f4a0f507203841bc0d00608282aa047c0dc03e01780a404a020008803ba01c5c0fe06f017da60a0044018008001f00c005a025010004401d0007f03e41c80d806482e016c0a90447f03dc18e0b6ddc6c503f817c09fbb8d8a07f030817fa01c5cd8a17e04001fc0dc05e01f00dfa01c5cd8a17e04001fc0dc05e01f00ee500e006402d812006803000e006002f014dd10d280b005155034a14e03701900bc054028013c0580280075540a782e815807903701a00ce04f01f00dc05e00e,0x189b180e17cf1786172d16a01649161715db1585155314b91489141813e91342130312c6126f123311e71167112810ec109510560faf0f080ebe0e720e350e060d790d3a0cee0cb10c260bea0bd50b6f0aa10a3b0987090708c8085507e2074806b0062305e60582050204c3042903ab037c033d02fe027e01fe0173014100a70000)))) else (if page < 16 then (if page < 15 then (0xd620fe03901840be054cbc1a509703901820bf03700c005e0290076230d284b81c80c105f81b806002f014803bc004155029814803601a00b8058028013409200fc465540d984780bc05401f008003e00e9401a009204101b80c0052026008eee36295500d604f025811eb5033812002f007eee0d283380dc05001f00c005e02000feb10d2853823c06e02a014009e03e010007c01da50a704780dc05e02a014009e03e010007c01dac4cbe1a50a703381980c8037015003e00ebe02000fa06c035818409a03b016ec82e00f005702000dc05001800b8051a508802b813c09002800c005c0280105d107803900de04fd283fc1c80e106082bf8184b81e006d01f00dc06002f016e222aa069422005001800bc040011d601a5067027801fac4aa811e02f015007c037010007c01d5a815c090027803fc01980c803681a40c802c0145f82d306942800c004000f806e0300105f80d280b0051f00cc06401c40d204ccb05702b0157e00e4070834017e09f040e942000e407082c015c0ad03e01e008002eddc6c5097833c1920c703701a00ce05f0136941fc0ce04f01fc0bfa507202b813c09004001fc0dc03e01800a4040010d2833815c09e007dc40fe06e034019c08c03701369415c05400e006002200f0057690d285001fc0c004001f807c03001480834a0e1068033c19a0c905f827c11da507203841a00c105f827e5806c01d80c005a02a00e8047f81e00e106f03401920c406002a4140099d283841a00cd06482e015209f04ce941c20c105f82bc12208003f81b8058028d284001820b004801f00f0060014004358069419c0cc06402e816c08003f81d40dc06402f00f801dbb8b4c1a508f01fc07c02000f803b4a17e067030417e0ae04f82000fe06e03200bb64170078034412208003701800a0030016da608802400a003001780b4041ac40fe05f02a007ed304b0220090036014009a04901d80c005a020007dd00d2844013c09002800c005a020ddc1a50bf030417e0af04001fc0dc064b803c010006e02800c005802b014009f4a0ae01700b0051d00e2e17007802000f206e02800c005b4c06601c40be05b02680b402388c34a17e06082fc13e08003f81b80c805ee8217e07a82000fe07503701a40bc05d01f6942fc08003f81d40dc06402f00f8076037e061b20b803c010006e02800c005b7c04001fc0fa06c030813407602de0617e0b803c010007f03701780a003e01800a34a09003f81840be010,0x1bf81bac1b1f1a921a7d19f0197018ff18a6186717e7174d16b5162815b7153914bb147c143213bf134c130d128d124e11eb116b113910f010c1106b0fe00f530f090e640e270dc30d5f0cd20c610c0a0ba60b1c0aab0a2009a208e1086e07d6074b06e506a605ff058c050c048e045103d1036d02e0025301c8015500e4004a0000) else (0x1d08e065d10d2839010806f02780bf58850410007f03701840a003e0106941e20e407082bc122084b4c0d006783241880a104200a4022009e846b12e886942fc0e404202000fe07d03701780a803e8003c41c80cf06682c01440840385d10d280c405e0118003f01d20e406e82fc1680b305802b014a0a20500103a11c0cb4c0e403701900a003e01780a40400110074001ea0f107703901a00c105a02941440840384001f20f507883901820bf05c82d01660a50510210080025fc07c83d41e20ef07203841a00c105e82c015a0a505102800e1fa0f807a83c41de0e407083401820b905802a414a0a205001c34a0fd07c03c41c80e1068030415a0a20500212e886942000e4070830417c0b00510280109d08e0617f07202d014a08403f81b80cc064027813407602de846b12aa05381680a504201b80bc054028013c05a00eba21a5032f4238195502fe0b405282100dc05002780f806002f016f42381974434a0e707202100d50007a83c41dc0e406802d01600a905102100e10107a83c41c80c105a74235885f41c808003f81b80c8054028013c07d88c34a0f507803901c20d105d02d816009104001fc0ea06e036014007c02d0154001e20ee072038419a0b005102100e174034a11004f02400a00410168080023a6c1fc0ae05401f80de04fbf61a5a7835c0f405e02e016c09401abf835c0f405e02e016c09401addc6c506b816b58835c0b4054ee07503781ae0cf047021f5819609bd604f826c117ac05bd605d827c137ac09f04e826ff41c20dd06b7e83741ac0cdd705d027013608ad6067832c117ac0cf066832f7c1ac0cbfc06e835c19809cfe07e03ec1ae0baf007202b815008003700a7c01d80e1068033c19a0ca062027c11dd08d3a171072033810007f03701900a805001f5300e206b02e014009a04a006780304150080f0072030415a0900378193c01c009e04869419c09e048013c01fa5057027812002f007e9425c06e01f00ec06e03001780a001dd08d6217e0a7039010007f03701900bc054028013c07d698120061010f802400fe06102f815311069415c04f007e942fc14e04001fc0dc06402f01500a004f01f003afc14e078034419c0c105f827812208003f81b80c806002f00ba9c0fe078039019c09e04881f80dc06001769d06701fc0be054,0x1a4519d2195f1908188817d417631724167215cb1533147413a912de124611b910f81044101f0f6b0f050e6d0e230d890c870c090b890b300b180ab40a500a1e09ec0996097409450930090108d208a308740838080907da07b8077c074006ea066d05d3056f054004ea04bb0471042703a902f502c3027a023b019600ca003f0000)) else (if page < 17 then (0x2e886941cbb20d285c01fc0f005f024010207e0146ee3629698aa8111077033c17c0bb05b82d014409f04d02100c205f024808002200ec441a502800f805e02a013008002200eba21a508003901c20c105d82dc16110028013405e02d010004401dda0ba05702b0157fc0fc07d83b41bff80c005e82d01580a1e846b10bf05381c808003f81900bc054028013c07d97cb5057f0b0033010006102f014009a020d385a60d285801980c804001840bc05001065e0d284001c80c10580280074036ff07e83d81e20ee06f035b1102b814402ec440ae05100b804588834a10007a83c41dc0d00608288109a701980a20266b107001740ac04dd906941cbe20ee06f033c19a0c9052e683241680ad0510234112084ad60b4051008aaa04b80dc03e01800bc0360170076220510240021a502880e806dc5c3641a507f03f41e20e106782b40fc05102080c005e029010004401da70ce60fe07a83c41c20cf05f02d01520a504781f80e005101b00474e19ccb4c11008003f81f20f5078837819e0be05b82d014a0a104781f80e005102080e406002901000474e19ccb4c11007f039019e0cc05082100fc05101800a40400110076c50d283f81c005f00fe941c007f02f807e000f907a83c41dc0d005a02c014a070d906941fc0f1070834019e0c005f823f8183f81c8072037819005fbb43641a507f0380102041d8a6220d283f81c80c004001900bc03e01800bc05a02000f804401dac4b4c11e02f015007c02000f803ba096a0afe14007a830015808003a810407c03001680834a0f5067830417c0a004801c40a2021d283d41e20bb05002400a204f02000db1186942fc0e404001fc0f206e03201780a803e00fec834a0fe0408184083a507883901a00ce057024401fc0cc441a507202000dc06402f010407c02f010007c01dc5c1fc0e405a02b8144072037819009e022e2e0fe05701f80e406f027f4107a82040fe075020c001ea0e4070834016809f0426230d284001c80c10580280074036d283d41e20d00480104043a508003901820bb05b82c0141888b4c1a50a0030010007d01f00c004188834a0310178047c41c80d0067829413e08ed625a60b002000c205e02a014009a020d005a02c01520a204f824711030006801c00c6222bf8288068022c400a201170237695f81e20ee06782d01440900420104043a504f007ba11c0caa812e05a029410806e01f00c005e02d0075d10d2810406202f,0x1bba1b951b171a081988191518b11875183917f0174916bc162f15bc1566153414f514751443140413e1138b132812f61283125112211139105e0f0e0e330de70daa0d2c0cae0c550bfc0b210aae09fa097c08fe0857080d07a906f50668060f05c3055f04ec0495043103b10372031c029c0246020701c801a3010900e6003f0000) else (if page < 18 then (0x6c834a0ff057ec834a0e0057ec834a0af056ec507f038019c07202fec507003380fe05fddc6c50d284781f20c104882280bc03b01b808403e00ed906941a00afd9069415e090d28278120061010eee362955009e04d025811f5886c834a17e078833c15408003f81f00de05e01d80df2f85801c00cc06402000bc0500106b10d2847817405e02a008003e00ed621a508f02d80bc054010007c01da508801500a004d02480c004001100770307f03900e406f032013f771b1434a0c0040018409e03e01800a0040011ba21b20d285c01e00800370140061b20d282f815fa507f033817c09102feb10d906941fc0e002f014009e02000f803b641a507f033012005e028013c08202000f803b641a508003c41dc0d00586b12e806c834a09e04001840bc050010003b4a03fd625540d285381fc0e405702400c805e02a014009f9c0ae04801840a202ed906942000ff07882f815c09002000e806dfc0f007002400fdb20d283c01820be05702400fe030017008403dd08d625540a703900fe06402a014009e01f0075a60b081780a003e018008003e011e066230d285f82020f107203040c805e02a013c03fac434a17f072030413e09003f81840a204f01f00835886942fe0f1072030415a09f04802000fe061028813c07c00ed625540d2847819c09e04801780a805102780f8041a50bf03381820bf05702000fe06e032017801fc0cc445540d284b81c806e03200f806002f00770331106942000fe060827c10007f030817805e0200076220d2830417c09f03f018405e020ddc6c52d304440c205c02c813409203c01d8080023a5097039017406e01f00ec06e030017803b11069417406e02800f8076037017808002200ec441a508003f81f80cf058028013e080030817c07c03b017808381988834a0fe02800f805e020008e220d284001fc0d106782c013e08003a81840bc03e01780834a100072030417c0b00510280109e20ee072038419e0a504770331106941fc0c103700f805e02000f80471106941fc0cf066832415006e01f00bc04001f008e220d283f815006e030814407c02f010007c023ac4c441a507f00f805e029010007c02200ed381a506603200a2011c441a507e83c41c20de0678337a01c5cd8a1b20d284001fc0fd07d03901c20c005d827812005001f0080033d041fc0f504081d40e4041d284001ea0c105f02c0123a508003d41e20eb0740340183bbc1fc0f507002040ea072cbe5a808803c41a2030014808002200ee820f504081fc0ea061d625a808f01780a803e01d808003e00eddc6c531106942000f5078839018206101f00bc05202000f804401da5070830417c081,0x1e2f1dff1dcf1d9f1d531d141c601c301c001bc31b6a1ab61a4319d0195d18df188617ec1779174916ff167215da158314f614e0143913f013651329129111f7118410dd10360f680ec10e290d8f0cdb0c680bc10b360a9c09ce095b089a082907d30746069f06050578052c04c603d10378032102bd026401e401980118003d0000) else (0x6c834a0f007203841680af052824410806e02080d005a02100c7410be03f81ea08003c01d40e406c02e00f0077a743641a50b882bc10006e,0x1bf00f300590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1155 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4267 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x4002000000000000000000000000000000000000000000001001200000000001080200002001000004000000000020010200201000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4268 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4268 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4268 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4268 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4268 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4268 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4268 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4268 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4268 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4268 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4268 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4268 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4268 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4268 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4268 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4268 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4268 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4268 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 3, refAt (1152+i.val)<4268 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1155) : refAt i<4268 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4268, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1155) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4268, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1155
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db0079c192c01e708590079c0bec01e704a10079c0f0401e704170079c107401e704b10079c133c01e704d90079c0ebc01e704a90079c138c01e704f30079c0bf401e703d50079c23f401e707fb0079c23cc01e7023f0079c23fc01e706d30079c02a401e7048d0079c0fe401e708fb0079c159c01e702c10079c1cac01e700c70079c1ad401e702270079c04fc01e702250079c087c01e708050079c127c01e704750079c084c01e702190079c1de401e702470079c10d401e702e30079c0b6401e705fd0079c105401e708cf0079c140401e703ad0079c072c01e701d50079c074401e701c70079c1c8401e7008f0079c021c01e700930079c1f4401e704cb0079c202c01e704c50079c129c01e704ef0079c0cb401e704b90079c0d9401e703570079c0dbc01e704670079c19a401e702070079c0e0c01e703710079c14fc01e704530079c183401e701a30079c163c01e703f50079c240c01e702e90079c170c01e703e30079c15d401e701270079c146c01e7003b0079c139c01e702ab0079c1bcc01e700f30197c10dc065f03a30197c036c0b69032d817d80cb6075a032d820e80cb605fa032d81fc80cb607aa032d847880cb610b2032d847e80cb60ff6032d825080cb6093e032d820b80cb60bfa032d832580cb60782032d825880cb6099e032d826c80cb6075e032d825480cb609c6032d827980cb611e6032d811f80cb611fe032d836980cb611b6032d805480cb6091a032d810c80cb60426032d847d80cb60ace032d816080cb60e56032d816c80cb605c6032d80e880cb60e42032d804380cb6119e032d804980cb60fa2032d840580cb6094e032d80e680cb6043e032d840280cb60d76032d812580cb6048e032d828080cb608aa032d846181c9a044f08ff0113c23c4044f08f30113c23f4044f023f0113c236c044f00a90113c1234044f021f0113c2014044f06bb0113c084c044f02190113c192c044f08590113c0bec044f04a10113c0f04044f04170113c1074044f04b10113c133c044f04d90113c0ebc044f04a90113c138c044f04f30113c0bf4044f03d50113c1fec044f06d30113c092c044f02d90113c233c044f05010113c0d74044f04df0113c1264044f03630113c0d4c044f03490113c0e04044f04a70113c1c24044f04550113c07341185022580638089611fe022584788089611e60225847e80896047e0225846d8089601520225824680896043e02258402808960d7602258109808960c960225842c8089605f6022582508089607820225820b80896083a0225825880896099e0225826c80896075e022582548089609c6022582798089605fa022581ea808960ff602258369808960d6a0225812580896048e0225847d80896119e022582808089605e2022580a28089603260225809e808960e96022581ae8089609be022581b1808960662022581a9808960b5e022583f0808960702022581c18119a018f08ff0063c23c4018f08f30063c23f4018f023f0063c236c018f00a90063c1234018f021f0063c2014018f06bb0063c192c018f08590063c0bec018f04a10063c0f04018f04170063c1074018f04b10063c133c018f04d90063c0ebc018f04a90063c138c018f04f30063c0bf4018f03d50063c1fec018f06d30063c1ad4018f02e30063c0fe4018f08fb0063c159c018f02c10063c0b64018f02c70063c031c044b03390112c1e0c044b017902404031e043e00c7835a8031e047e00c781718031e05b200c781638031e0e5600c782408031e02f200c780e881e120153064b0054c2164015302fb0054c1284015303c10054c105c0153041d0054c12c4015304cf0054c1364015303af0054c12a4015304e30054c13cc015302fd0054c0f54015308f10054c23f4015307fb0054c23cc0153023f0054c23fc015306d30054c1de4015306b50054c092c015302470054c0fe4015308fb0054c159c015302c10054c236c0153049f0054c233c015307c90054c196c015300a90063c0ce4018f03350063c131c018f03330063c0cc4018f067f0063c160c018f06470063c134c018f02250063c089c018f04db0063c0cbc018f032d0063c0e04018f07810063c1c24018f01d30063c031c0a4301870290c05140a4301690290c181c0a4305210293c047c0a4f03a50293c0eac0a4f04bb0293c1bcc0a4f01ab0293c03a40f89016981d1805a6074205ec8063c23cc018f02d90063c0bf4018f08590063c105c018f03f90063c23ec018f05670063c0f54018f08f10063c23f4018f07fb0063c091c018f024b0063c192c018f02fb0063c1284018f03c10063c1074018f04b10063c133c018f04d90063c0ebc018f04a90063c138c018f04f30063c08fc018f08ff0063c1b4c018f06b50063c127c018f065b0063c02a4018f03390063c233c018f05010063c0b04018f067f0063c134c018f04db0063c1e7c018f00c700b4c0e0402d3046700b4c0e0c02d3045300b4c236c02d3077900b4c1f2402d304c700b4c191c02d3022700b4c0cb402d3022500b4c0cbc02d3078100b4c1c2402d301cd00b4c0cd402d307d300b4c160c02d3017f00b4c0cc402d3033300b4c17a402d306db00b4c05a40a4f09030293c04fc0a4f01270293c19040a4f0527035cc03ac0d7300d302e84031e0ef200c7806381ae2015302fd0054c0f54015308f10054c2164015308fd0054c1fec015306b50054c23fc015304a10054c127c0153065b0054c10ac0153064b0054c0bec015303c10054c105c0153041d0054c12c4015304cf0054c1364015303af0054c12a4015304e30054c13cc015308f30054c08fc015306d30054c1de4015302e30054c0fe4015308fb0054c159c015302c10054c0b64015308db0054c233c015300a9037ec24140dfb0721037ec012c0dfb03a1037ec05cc0dfb0901037ec20140dfb05e3037ec136c0dfb0225035e41b4e0d6a06d3836981bf609ea06fd81b981bf60a0a06fc8482c0bf4120b03d50482c105c120b08f10482c2164120b08fd0482c1fec120b07790482c10741209) (ReplayFast.packedGroup 3 0x37300d2c0d6c034b078300d2c13dc034b050500d2c054c034b066900d2c19ac034b037f00d2c0ba4034b007d00d2c03ac034b01a5028e403ce018e00f3817e803ce07aa00f38478803ce10b200f3847e803ce0ff600f3835a803ce044e00f3809f803ce044a00f3847f803ce11e600f3811f803ce11b600f38054803ce091a00f3810f803ce100a00f3835d803ce0c9600f3817d803ce094200f381e0803ce082e00f3820e803ce096200f38267803ce09b200f381d7803ce095200f38271803ce09e600f38369803ce07f200f3847d803ce0ace00f38160803ce093e00f38467803ce0a0200f38395803ce01e601c7838b8071e0b5a01c781c18071e08a601c783068071e034206628079c23c401e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41d0063c12c4018f04cf0063c1364018f03af0063c12a4018f04e30063c13cc018f02fd0063c0f54018f08f10063c23f4018f07fb0063c23cc018f023f0063c23fc018f06d30063c1ad4018f02470063c0b8c018f08fb0063c0b1c018f04e50063c140c018f00c70079c089401e702270079c04fc01e700f300d2c13d4034b033900d2c0da4034b) (ReplayFast.packedGroup 1 0x63c236c018f00a90063c1234018f02130063c087c018f064b0063c2164018f02fb0063c1284018f03c10063c105c018f))))
def a0 : List (Nat × Nat) := [(84,0xd9069415e041), (99,0xd9069415e080), (180,0x5e010007903b01a0042019), (873,0x1c5c1fc0f007203380e406f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b009fc1234027f0435009fc093c027f07d7009fc0a04027f07e7009fc0a840a7d00f3842c803ce082e00f3817e803ce07aa00f38063803ce0bf200f380e6803ce01fe00f3807e803ce020a00f3816a803ce092600f381fc803ce058a00f382b3803ce00fa00f3817d803ce094200f381e0803ce083a00f38258803ce099e00f3826c803ce075e00f38254803ce09c600f38279803ce093e00f38467803ce0c9600f38280803ce075a00f3826d803ce09a600f38430803ce0f1200f382ed803ce0d5200f38048803ce091a00f3821e803ce0faa00f3809f803ce0c1a00f38335803ce0a5600f38079805fe05b2017f8083805fe0c3a04de8079c105c01e7041d0079c12c401e704cf0079c136401e704a10079c0ebc01e704a90079c0e0c01e7068f0079c169c01e702df0079c0e0c01e7049f0079c216401e704170079c1f5401e702fd0079c0f5401e7043d0079c0fe401e702fb0079c0eb401e7041d0079c134c01e704cb0079c131401e704ef0079c01f401e707890079c17e401e704b10079c133c01e704d90079c128401e703af0079c12a401e704e30079c233c01e700f300bfc06d402ff088700bfc198c02ff04bf00bfc064402ff024f00bfc171c02ff048b00bfc10a402ff080500bfc167c02ff03ab0352404fe05fa013f81ea804fe10b2013f81fc804fe00fa013f817d804fe075a013f8269804fe10c2013f8467804fe01fe013f82ed804fe0d52013f8246804fe1146013f82e2804fe083a013f8405804fe094e013f8250804fe093e013f820b804fe0962013f8174804fe0a3a013f80d4804fe05e6013f8268804fe10ce013f840c804fe0416013f802f804fe0c06013f8252804fe086e013f81e9804fe0a16013f82b2804fe057205448079c0bec01e704a10079c0f0401e708590079c105c01e7041d0079c12c401e704cf0079c136401e703af0079c12a401e704e30079c13cc01e7049f0079c233c01e705ad0079c16bc01e704290079c06c401e700f3009fc198c027f068b009fc1a2410cd00f3817d803ce094200f381e0803ce075e00f3842c803ce075a00f38325803ce030e00f380c2803ce10ce00f380d4814ba01d703af0075c119c01d706f30075c0e0c01d701850075c198c08a500c7807f8031e05ae00c782378031e00fa00c784678031e05fa00c781fc8031e05f600c781d68031e0d6a00c780858031e018e00eb826d803ae09a600eb8430803ae0daa00eb83c48176a018f06b50063c0734018f01790063c0414018f04a10063c0ebc018f049f0063c233c018f064b0063c1404018f02fd0063c0f54018f04170063c0bec018f03810063c1e04018f04670063c0e0c018f04530063c1834018f06c70063c10c4018f04810063c0244018f070b02d3402a6014605da803ec0bec00fb04a1003ec0f0400fb0859003ec105c00fb041d003ec12c400fb04cf003ec136400fb03af003ec12a400fb04e3003ec13cc00fb049f003ec0bf400fb03f9003ec0f5400fb03ad003ec192c00fb08db003ec23c400fb08f3003ec0b6400fb08fb003ec159c00fb02c1003ec23f400fb07fb003ec08fc00fb0247003ec092c00fb06b5003ec23fc00fb06d3003ec02a400fb048d003ec087c00fb0219003ec084c00fb0805003ec1aec00fb00c7003ec03cc00fb06c7003ec076400fb01d7003ec114c00fb05e9003ec0e0c00fb017f003ec119c00fb0583003ec0e0400fb04b9003ec1d5c00fb04db003ec137c00fb085d003ec134c00fb04d1003ec135c00fb0153003ec18a400fb080b003ec129c00fb013f003ec19ac00fb02e9003ec01f401d701a90075c03ac0a39013f80bc804fe0d6a013f80a9804fe05fa013f81ea804fe05f6013f8172804fe027e01a580c58069601aa01a5828b8069602ca01a5803180696010e01a5804880696094a01a5821b8069607a601a5801d8069601da050a8079c031c01e708db0079c02a401e7048d0079c087c01e708050079c23f401e704170079c216401e7049f0079c11d401e702130079c086401e7064b0079c0bec01e704a10079c0f0401e7041d0079c12c401e704cf0079c136401e703af0079c12a401e704e30079c13cc01e702fd0079c0f5401e708f10079c1fec01e708f30079c08fc01e708ff0079c1b4c01e706b50079c092c01e702470079c0b8c01e708fb0079c0b6401e702c70079c0fe401e703ad0079c13d401e703510079c0ce401e703690079c0d8c01e703730079c0d6c01e707830079c141401e701530079c05e401e704530079c0e0c01e704670079c0e0401e707570079c136c01e704d30079c132c01e7080b0079c131401e704a70079c13bc01e700f300d2c10ec034b037d00d2c0644034b019700d2c0594034b008700d2c0244034b01a500e3c19ac038f02e500e3c0354038f051700e3c018c038f04a500e3c10dc038f03d300e3c00ec038f00ed028540696020a01a583bc806960d6a01a581748069601d601a582b1806960f3a01a5828e8069605be01a581d58069605e601a58275806960422054c8079c0bec01e703ad0079c107401e702fd0079c0fe401e7064b0079c23fc01e704f50079c141401e704530079c0e0c01e704670079c0e0401e704db0079c134c01e7080b0079c129c01e708f10079c23cc01e708fd0079c08fc01e708db0079c02a401e7048d0079c087c01e707570079c0f5401e708590079c1fec01e702c70079c0b8c01e704a10079c0f0401e704170079c12c401e704cf0079c136401e703af0079c12a401e704e30079c13cc01e706d30079c1e0c01e700fd0079c23ec01e703390079c1ad401e702470079c0da401e701530079c084c01e7035b0079c0dcc01e7024b0079c0d8c01e702190079c0d4401e700c70079c201401e706bb0079c127c01e704750079c1de401e704350079c159c01e705fd0079c105401e706690079c081c01e708f50079c0dfc01e7053f0079c0ab401e701af0079c163c01e703f50079c10dc01e705750079c0aac01e7062f0079c018c01e7066b0079c0ba401e7007d0079c03ac0a39) (ReplayFast.packedGroup 3 0xf3820b803ce0faa00f3817e803ce07aa00f3821e803ce085600f382fc803ce08b200f3816a803ce05ae00f381fc803ce0ace00f3803e803ce0fae00f38414803ce050200f38304803ce0aba00f38150803ce097a00f38334803ce0fce053e8063c0b5c018f02fd0063c2164018f04170063c0fe4018f02c50063c159c018f02f70063c0bec018f04a10063c0f04018f03af0063c127c018f08cf0063c192c018f05010063c0f54018f01cd0063c031c01e704590079c17e401e700f3009fc0e04027f0781009fc119c027f0383009fc114c027f060d009fc13ec027f02e9009fc1474027f01a1009fc09bc027f01a7009fc198c027f0645009fc03ac027f02f1009fc16bc027f02f9009fc2244027f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2fb0079c128401e703c10079c0e0401e704670079c0e0c01e704fb0079c09bc01e703d50079c183401e702e90079c0b5c01e703af0079c1e0401e705f90079c0bdc01e7007d0079c127c01e707d50079c223c01e700f3009fc0b64027f024f009fc172c027f088b009fc1cf4027f0789009fc22dc027f0215009fc1f8409a900f3824f803ce10b2) (ReplayFast.packedGroup 1 0x1e702fd0079c216401e704170079c0fe401e702c50079c159c01e7064b0079c140401e7))))
def a1 : List (Nat × Nat) := [(62,0x6c834a0af), (84,0x9701c40dc03e01780b405400e), (99,0x1b20d2853c12207f03701b00cc04f026812805a02a), (117,0x1ac41ea07f03e01dc0ea05a), (121,0xd3a1b20d285381e20c104881fc0dc066027813409402d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c900e3c192c038f04c700e3c0ccc038f033100e3c19fc038f04ef00e3c19e4038f062900e3c134c038f00fd00e3c136c038f083501c0405760646015d805080ce200ab0417002ac107400ab04b1002ac133c00ab04d9002ac192c00ab02fd002ac0bec00ab015d002ac0ce400ab0823002ac0dd400ab005500e3c12a4038f04f30271406d6082e01b5817e806d607aa01b5821f806d6085601b58200806d607f201b5817a806d604ee01b58210806d6036a01c782a88071e038e01cb82218072e042201cb829f8072e0c7201cb80f98072e0a6e01cb81fd8072e07fa055e80e3c0814038f03eb00e3c0954038f053f00e3c1564038f020b00e3c07bc038f040b00e3c21940a8101b5820b806d605fa01b581ea806d6087e01b58215806d6054a01b58132806d60a7e01b581028110a0363044900d8c0bf4036303d500d8c105c0363023500d8c153c0363045702a44069605fa01a581ea80696082e01a5821f80696054e01a581fc806960bee01a584518069608b201a5821580696089201a5811e80696085a01a58324806960a9201a581418069611a601a583f880bfa030b041700c2c23c4030b0535017f405fe05fa017f81fc805fe05f6017f81d6805fe082e017f820e805fe096e017f826d805fe09a6017f8265805fe098a017f8277805fe092e017f8253805fe0962017f8267805fe09b2017f825c805fe06d6017f8200805fe05d6017f8467805fe0d66017f8021805fe012e017f841a805fe0d76017f83ae805fe043a017f810b805fe0686017f81a6805fe06ae017f803a805fe0e62017f843c805fe08da017f802f805fe0052017f821b805fe007605be809fc0084027f0025009fc105c027f02fd009fc0fe4027f02fb009fc0eb4027f0853009fc1d4c027f064b009fc0ebc027f0629009fc040c027f0105009fc119c027f0383009fc114c027f0505009fc1074027f04cd009fc1174027f032b009fc1314027f04a7009fc021c027f04ef009fc139c027f03a3009fc0e6c027f013f00bfc10dc02ff00ed00bfc186402ff05a700bfc00fc02ff01b500bfc1f0402ff06f300bfc03ac02ff00d30289404fe0552013f806b804fe0c56013f82b8804fe0b66013f815f804fe032e013f82ac804fe040e04c08097c233c025f02fd0097c0fe4025f02fb0097c0eb4025f041d0097c105c025f08ad0097c1334025f032b0097c1314025f00170097c13bc025f05f10097c0e7c09cd012d820b804b605fa012d81fc804b605f6012d81d6804b610a6012d83a9804b6119e012d8325804b60a02012d81ea804b6062a012d81a0804b606d2012d81a5804b606aa012d842e804b6089a012d8199804b60142012d83c8804b60702012d83c0804b6094e012d807f81f7a021706b50085c1e6402c900c783bc8031e0b7a00c7813e8031e002e04ae8051c0bf4014703d50051c105c014704350051c07840a8d0047842c8011e05aa004782498011e05fa0047820b8011e07f2004781628011e0ace0047803e8011e083a004782588011e099e0047826c8011e0942004781d78011e0952004781ea8011e018e004780518011e0bf2004780238042e08a6010b81c18042e08ce010b83478042e0702010b826d8042e09a6010b83c48042e0b96010b816c8012a014700c70051c0b5c014702fd0051c2164014704170051c0fe4014702c50051c159c014702f70051c01f40147041d0051c12c4014704cf0051c1364014704a10051c0ebc014704a90051c0bec014703c10051c233c014703ad0051c192c014706b50051c042c014700a30096c172c025b013f0096c2364025b08f70096c1d04025b012d0097c04bc02ff080f00bfc1d1c02ff06c500bfc14bc02ff02c900bfc02a402ff016f02184028e0d6a00a380858028e018e00a3816b8028e05fa00a3842c8028e082e00a381fc8028e058a00a382b38028e00fa00a3817d8028e094200a381e08028e075e00a3824f8028e119e00a383258028e0a0200a381ea8028e0e7a00a383c48028e09a600a3826d8028e070200a383c08028e08ce00a381c18028e08a600a383068028e0d8e00a381748028e0f3e00a383c78028e02c600a383f08028e0a3600a381648028e0d8600a38051805fe09aa017f8179805fe034e017f8246805fe0dde017f83e0805fe042a017f83db805fe0b16017f8373805fe0602049a809fc1ad4027f010b009fc01f4027f0417009fc1074027f04b1009fc133c027f04d9009fc1284027f03af009fc12a4027f049f009fc233c027f0609009fc172c027f068f009fc04b4027f012f009fc0e0c027f06c5009fc114c027f00a3009fc02a4027f06c7009fc05bc0e41004780638011e10b20047816a8011e09260047816b8011e05fa0047820b8011e07f2004781628011e0ace0047803e8011e083a004782588011e099e0047826c8011e0942004781d78011e0952004781ea8011e0bf200478023804fe09b6013f8269804fe0f12013f8025804fe05b2013f8127804fe11ee05ca8025c0b5c009702f70025c105c0097041d0025c12c4009704cf0025c0bf4009703f90025c0f54009702fb0025c0eb40097064b0025c122c009707410025c18a4009705cd0025c137c009702d10025c09d4009701df02bd4011e10b20047820b8011e05fa004781ea8011e0bf2004780638011e05aa004782498011e05ae004781fc8011e058a004782b38011e05ee0047803e8011e05f6004782508011e0782004781d78011e093e004784678011e0c96004782808011e075a0047820e8011e0702004783c08011e08ce004781c18011e0c1a004780798011e091a004784488011e027e004782458011e1052004784028011e0c12004783148011e097a0047821a8011e0c3a004783b38011e067e004782698011e104e004780238012e0096080c809fc0ba4027f007d009fc0bec027f04a1009fc0f04027f03af009fc2164027f08cf009fc192c027f0501009fc0b64027f024d009fc172c027f05d1009fc21b4027f0789009fc146c027f04d3009fc069c027f04b5009fc034c0de5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41700e3c1074038f04b100e3c133c038f02fd00e3c0fe4038f02fb00e3c0eb4038f064b00e3c112c038f06f300e3c0e04038f085d00e3c18a409bd018f84678063e05f6018f81d68063e083a018f807d8063e01fe018f82ed8063e0116018f803b8063e0b4a018f82f88063e0092018f80228063e0c3e05248082c0414031f041f018c40416119e0105817e8041607f20105817d80416075a0105832580416038e0105805080416109e0105818980416062a01058269804160c520105826d80416020a018f80e68063e0702018f83798063e0122018f830b8063e01d2018f82e38063e0b5a018f82d38063e031e01cb809381ca2038f080500e3c233c038f02fd00e3c0fe4038f02fb00e3c0eb4038f) (ReplayFast.packedGroup 2 0xefc0bf403bf03f900efc0bec03bf03ad00efc13bc03bf071900efc130c03bf00a102554072e082e01cb817e8072e07f201cb817d8072e075a01cb84298072e100a01cb835f8072e119e01cb820e8072e10c601cb82668072e09a601cb82628072e09b601cb82778072e0cf201cb841a80e02038f))))
def a2 : List (Nat × Nat) := [(35,0xd9069412207f03701b00cc04f026812805a02a), (37,0x34e069429c0f106803101600a904881fc0dc054027813409400e), (42,0xd283f81c80ae05601bc09e02f), (81,0xd283841b80bc04e826812208b), (99,0xbf011007e83b40a004d010004401c008), (130,0x34a10006703301900c105802b013c09003f81b80d806002f01580a004f01880bc05000e), (133,0x5c01e00e406082b412006c03401900a0030), (150,0x6941fc0ce06602e816c0ae05602400dc054028013c098028), (151,0x1a509704401c80ba05702b013006e0280134076037018008402200e), (159,0x35886941ea0e806703201820b005702b015209804802040fe07503701b00bc050027813409203b01880b8042011), (174,0x1fc0ac04801f806202f), (191,0x34a0ed07083381820bf028013806002d010007c02200e), (194,0x1a506082fc15e090), (199,0x34a14f06701b80bc054028013c06002f016807c02200e), (210,0x6941e20e4070833c1820ac), (216,0x34a100070833c19a0a0), (218,0xd284001fa0f107703b41d00e106f03201820bf05802b815209e), (227,0xd2853819c0cc06401b80bc05602a014009e00e), (229,0xd2847815c09e04801780a802e), (239,0x5d00d2844013c09002800bc05a020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21f82d78087e0fee021f80d5803aa043b01cd010ec0c1c043b0305010ec12ac043b04c3010ec13bc043b087f010ec213c043b04d3010ec136c043b0381010ec0c64043b0805010ec1934043b07dd010ec119c043b0383010ec1234043b08bf010ec03f4043b02d7010ec1e54043b07c9010ec1324043b04f1010ec105c043b0853010ec12b4043b08cf010ec2394043b08e7010ec1d54043b0885010ec1dd4043b0189010ec088c11910217816b8085e0f2a021781838085e060a021782558085e0986021782778085e10fe0217820b8085e05fa021784278085e09a60217826d8085e0702021782338085e07060217818e8085e0a02021781818085e05920217810b808760bfe021d8186808760ffe0178810bc0b5c042f0795010bc0c1c042f0305010bc12ac042f04c3010bc13bc042f087f010bc1de4042f075f010bc1954042f0213010bc11cc0919021381868084e0dca017880c4c03f40313030700c4c213c031304d300c4c136c0313038100c4c0c640313080500c4c1934031302d700c4c1e540313030500c4c105c0313085300c4c12b4031308cf00c4c12ac031304c300c4c13bc0313030300c4c22e4042d01798182805e6060e0179820b805e610a601798256805e6095601798261805e609de0179843f805e60fba01798467805e605fa01798427805e609a60179826d805e6070201798233805e607060179818e805e60a0201798181805e6100601798336819f2020b00fd0082c084c020b048d0082c0c74020b03070082c0c14020b04ab0082c130c020b04ef0082c21fc020b084f0082c134c020b04db0082c0e04020b04670082c0e0c020b07dd0082c2384020b03230082c05e4020b04170082c0bf4020b03030082c047c020b05f700824047e00fa011f82508047e093e011f81838047e109e011f82698047e09b6011f81c08047e08ce011f81c18047e08a6011f81828047e0956011f82618047e09de011f835a8047e0dca011f836382372020b03030082c0c1c020b03050082c12ac020b04c30082c13bc020b087f0082c0c64020b084f0082c105c020b08530082c12b4020b08050082c0b5c020b07950082c03f4020b02130082c1234020b02170082c0af4020b07c90082c1324020b04f10082c19ec020b031b0082c127c020b04750082c228c020b007d0082c0c34020b031d0082c134c020b04db0082c0e04020b04670082c0e0c020b07dd0082c2384020b03230082c03fc020b064d0082c233c020b02fd0082c0bec020b05010082c0c54020b003b0082c1504020b030f0082c082c020b053f0082c0864020b03090082c19f4020b042f0082c081c020b02050082c200c020b031f0082c13a4020b00930082c0414023f011f00c4c0624043b039b010ec0b6c043b00d302894086601fe0219807e80866060e021984278086609a60219826d8086607020219818c80866100a021983268086605ae021983ca80866060a021983e48086609920219827880866082e0219842980866095a02198255808660986021982778086610fe021983ee80866119e0219817e8086605f6021982338086607060219818e808660a020219818a80866060602198160808660ef60219802b808660ace02198035808660b8a021983178086605860219825180866072a021981cc8086601060219823c8086609fe021981cd8086604f202198274808660af2021981f1815da00770303001dc0c1c00770305001dc12ac007704c3001dc13bc0077087f001dc0c640077084f001dc105c00770853001dc12b400770805001dc0b5c00770795001dc03f400770213001dc123400770217001dc0af4007707c9001dc1324007704f1001dc19ec0077031b001dc127c00770475001dc228c0077007d001dc0c3400770323001dc0734007700ff001dc134c007704db001dc0e040077064d001dc233c007702fd001dc0bec00770467001dc0e0c0077031d001dc1404007702cb001dc20640077059b001dc080c0077081d001dc1ba40077003b010cc0b040433077b010cc159c04330065010cc08340433020f010cc1714043304ed010cc0c840433007f010cc0204043303a5010cc068c04330437010cc1f6404330479010cc171c043302a9010cc0ad4043302ef010cc14ec0b19003b807e800ee0426003b8246800ee060e003b8182800ee0956003b8261800ee09de003b843f800ee109e003b818c800ee0606003b820b800ee10a6003b8256800ee100a003b816b800ee0f2a003b810b800ee057a003b83e4800ee0992003b8278800ee0cf6003b818d800ee093e003b823a800ee0596003b840e800ee0b36003b803e800ee061a003b8191800ee01fe003b8269800ee09b6003b81c0800ee0c9a003b8467800ee05fa003b817d800ee08ce003b81c1800ee063a003b8280800ee0612003b833e800ee085e003b8401800ee00ea003b8049800ee020a003b8048800ee0b8a003b8020800ee057e003b823c800ee074a003b801d8086609da0219821180866086e021981f1808660422021981cf808660552021982b88086608fa043a810bc0734042f00fd010bc134c042f04db010bc0e04042f064d010bc21fc042f07dd010bc233c042f0417010bc0bf4042f0467010bc0e0c042f0779010bc2394042f08e7010bc1dd4042f08bf010bc17dc042f0877046b4084e060e021384278084e09a60213826d8084e07020213818c8084e100a021383268084e05ae021383ca8084e060a0213820b8084e10a6021382568084e119e0213832a8084e0eea08d48083c07cc020f03130083c041c062901f38086807ce022204e080f7c0b5c03df041700f7c107403df04b100f7c133c03df02fd00f7c0fe403df02fb00f7c0eb403df064b00f7c217403df0629026f4078605ae01e183ca80786100a01e184678078605fa01e181fc8078605f601e181d680786083a01e1820b8078608ce01e183b380786070601e1826980786099601e184278078610c201e1844f80786098a06788020c010403c3002f00f0c10dc03c302ad00f0c03b40a15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c30112c13bc044b087f0112c1f74044b02230112c0b64044b02490112c2334044b010501894088e082e0223824f8088e08760223835a8088e05fa022384698088e0fd20223824e8088e04e6022381408088e111a055c80fac0c1c03eb030300fac116403eb030500fac12ac03eb04c300fac13bc03eb087f00fac0c6c03eb07cf00fac127c03eb024500fac1a6c03eb06b700fac128403eb08a300fac080c03eb041700fac0bf403eb02fb00fac213c03eb04d300fac136c03eb038100fac119c03eb038300fac114c03eb032100fac198c03eb027b00fac098403eb066900fac083c03eb019100fac0a0403eb049d00fac07d40447026f031e4087e0942021f824f8087e10fe021f84678087e0b5a) (ReplayFast.packedGroup 2 0x44b03070112c213c044b04d30112c136c044b03810112c119c044b03830112c114c044b03230112c127c044b04a10112c1b1c044b06b50112c0c74044b088b0112c01f4044b02d70112c0c64044b07810112c0c14044b04170112c214c044b04ad0112c12ac044b))))
def a3 : List (Nat × Nat) := [(29,0xd9069429e0fe07883301900b7058027812006e028013c09a010), (32,0x155029e057027813405402100f805c01c00c), (130,0xd9069429e0fe066032013c090028013c092010), (131,0xce60cc06402400a204f), (143,0x1b20d285c01e009003f81b80a0010), (188,0xd284b812006e01800bc02000e), (196,0x1a50a783f818209e048013c040010), (240,0x6b10d285381fc0cc064030415c09e04801b80a804f), (247,0xd381a50a7033019006e02f015009e00e), (249,0xce60cc064014409e011), (250,0x3641a508003f81e20cd06082f41740b7058028013209004081f00c0010), (265,0xd284b81e00ae04801b802000e), (267,0x69425c0b104f024009e010), (268,0x34a14f07883301820bf05e02c013c090037013c09203701780a4042010), (270,0x34a14f07882b813c0900278100040010), (271,0x74235897443641a50bf021010007f03701780a803b), (273,0x15fc3641a508003f01c80e106803301820bd0580288140070), (274,0x6c834a10007f03f01980c105e82c014009e048020409e010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82d03314041606460105818380416109e010582698041609b6010581c0804160632010583678041605ae0105801d80416063a01058182804160956010582618041609de010583ee8041610fe010582338041607060105803e80416061a0105841d8041609420105824f80416082e0105842980416095a010584678041605fa01058229804160a020105818180416119a010583cf80416039a0105808f80416043e010583fb804160cae010582fb80416103a010580c38198a0077031d001dc0c1c00770305001dc12ac007704c3001dc13bc007707dd001dc21fc0077084f001dc134c007704db001dc0e0400770467001dc0e0c0077007d001dc0c340077083b001dc12840077049f001dc0c8c00770417001dc214c007704ad001dc233c007702fd001dc114c00770501001dc0c0c00770319001dc1b1c0077088b001dc1ad40077043f001dc2204007705f7001dc00ec020b02f50082c06b4020b043b0082c04140317020b00c5c08a4031701f500c5c0c5c0317078100c5c08940317021b00c5c1ccc0317030f00c5c0b64031708cd00c5c0734031705c700c5c0bbc0317018b0113c0634044f04fb0113c12ec044f026d0113c094c08d101f58224807d6047a069a8082c105c020b049f0082c0c1c020b03050082c12ac020b04c30082c13bc020b087f0082c0c0c020b02fd0082c213c020b04d30082c136c020b03810082c119c020b03830082c114c020b03230082c1284020b06c70082c1ad4020b05f70082c0c74020b088b0082c10fc020b003b0082c0bd4020b043b0082c10ac020b053f0082c0a4c020b010500fac12dc03eb044900fac08f40a9d0105820b8041606060105818e8041609420105824f80416060e010584278041609a60105826d804160702010582338041611160105821f8041605fa01058182804160956010582618041609de0105843f8041607060105822980416064601058363804160d6a010582fb804160856010582cd80416061e0105803e80416061a0105801d8041605ea0105821d804160a7e010581038041606120105802b80416035a01058440804160fba0105841d8041610a60105825680416119e0105828080416063201058367804160ea601058082807d6042a01f58399807d6062201f5816c807d6119a01f5807f807d6039a01f582e2807d60b8e01f58040807d6031601f583ec813ea020b03030082c105c020b049f0082c0c1c020b03050082c12ac020b04c30082c13bc020b087f0082c0bf4020b084f0082c134c020b04db0082c0e04020b04670082c0e0c020b04530082c0c8c020b04a10082c1b1c020b06b50082c17dc020b031d0082c222c020b043f0082c00ec020b02f50082c10ec020b042b0082c14fc020b02090082c110c020b02070082c159c020b02910082c0a4c020b08810082c0bec020b07eb0082c166c020b007d0082c1504020b010500fac1a6c03eb055300fac0a0403eb087100fac0fbc03eb01fd02a2400ee060e003b8427800ee09a6003b826d800ee0702003b8233800ee0706003b8229800ee0646003b824f800ee0942003b8363800ee0d6a003b818e800ee1116003b8443800ee0606003b8182800ee0956003b8261800ee09de003b843f800ee1146003b803e800ee0856003b8190800ee0cc6003b80c8800ee032e003b801d807d603ea0227829f8089e047e0227811e8089e062e0227811380412047f0669011fc1ad4047f049f011fc105c047f02fd011fc234c047f0635011fc1f9c0a790105819180416060e010584278041609a60105826d8041607020105818c804160d9e010582338041607060105822980416093e01058250804160d8e0105835a80416063a010584458041600fa0105818280416082e0105842980416095a01058255804160986010582778041610fe010583ee8041605b2010581228041604920105846680416020a03128113c0c8c044f03070113c213c044f04d30113c136c044f03810113c0c64044f06cf0113c0c74044f03050113c12ac044f04c30113c13bc044f07dd0113c21fc044f04670113c0e0c044f030d0113c20ec044f04170113c214c044f04ad0113c233c044f05010113c0854044f07330113c0c44044f02d90113c2334044f01cd0113c171c044f02f30113c06ac044f01a90113c1f04044f04ff0113c1ecc044f027702a6407d6061e01f5818e807d6060e01f58182807d6095601f58261807d609de01f583ee807d610fe01f58427807d609a601f5826d807d6070201f58233807d6070601f58186807d6107601f58191807d6082e01f58429807d6095a01f58467807d605fa01f58280807d6060601f5818c807d6041601f58107807d60a8201f58188807d6061601f580d2807d60e6601f5818b807d60f0201f583b7807d605b201f58466807d6039a01f58340807d60b8e01f580d48183200770321001dc0c1c0077084f001dc134c007704db001dc0e0400770467001dc0e0c00770453001dc0c8c0077049f001dc1284007706c7001dc1ad40077031d001dc222c00770887001dc0c0c00770305001dc12ac007704c3001dc13bc0077087f001dc228c0077042b001dc105c00770819001dc166c0077021b001dc0844007702a1001dc083c00770443001dc0694007701f5001dc0c5c0077003b0113c0924044f045b0140400ee062a003b818e800ee060e003b8182800ee0956003b8261800ee09de003b83ee800ee10fe003b8427800ee09a6003b826d800ee0702003b8233800ee0706003b803e800ee061a003b841d800ee1012003b8267800ee0632003b8083800ee007601e08112c0c1c044b084f0112c134c044b04db0112c0e04044b04670112c0e0c044b04530112c0c8c044b049f0112c1284044b06c70112c1ad4044b031d0112c222c044b03050112c12ac044b04c30112c13bc044b087f0112c105c044b02fd0112c0c0c044b043b0112c0894044f02450113c1f3c044f069b0113c1fa4044f058f0113c098c044f03f50113c1094044f05530113c1ea4044f02590113c12540ad5) (ReplayFast.packedGroup 3 0x1fd8148807f60ace01fd82a9807f6088601fd8140807f603fa022581f78089610e205448101c105c0407049f0101c21640407043b0101c0bf4040703d50101c11d40407043f0101c0fe4040705f70101c228c040708d30101c11640407069b0101c10ac040704b30101c20bc0407059b0101c080c044b02230112c1fa4044b05f50112c163c044b04950112c0fdc044b03f50112c1094044b07a902b5406b608ce01ad81c1806b608a601ad8190806b60cc601ad8075806b6030e01ad83dc806b6096601ad8212806b60546059a80c5c119c0317038300c5c114c031702fb00c5c1284031703c100c5c0ebc0317049f00c5c21640317064b00c5c1404031702fd00c5c0f54031708cf00c5c1fdc0317))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fd8451807f608b201fd834d807f6103e01fd8215807f6087601fd803e807f6094201fd817d807f60c0601fd82a0807f6041601fd829f807f6040e01fd8149807f60412) (ReplayFast.packedGroup 0 0x1fd817e807f607aa01fd842c807f6082e01fd824f807f608ea01fd821f807f607f2))))
def a4 : List (Nat × Nat) := [(29,0xd906942000fe0608240102010), (130,0x3641a508003f81820a0048014009e010), (197,0x1ac4c465d10d906942fc08003f81b80bc01f), (214,0x1ac4c4610007a83841a00b005002400fe07c03b81d4080010), (250,0xd283d41e20e4070833c1820a0), (254,0x3641a507f03f01e20e1068030416c0b0), (257,0xc4657f0d906941f80f607883841a00c1048014409e036), (287,0xd906942000fd07203841a00c105c82d81600a205002100e0060)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab833a802ae0caa00ab8329802ae0cca00ab836e802ae05c600ab8071802ae058a00ab80a8802ae018600ab805580346023e00d180b980346037600d180b6803460bc600d181d08034608c200d1815d80346075600d181d3803460b1200d182f080346120600d182eb8034605e600d1832f80346058600d180f580346044200d18301815120157008f0055c12340157064b0055c0bec015704a10055c0f04015708590055c01f40157030d0055c0bf4015703f90055c213c015704d30055c136c015703810055c119c015703830055c20ec015704530055c127c015703230055c2084015700e30055c030c015706b50055c0544015707790055c1994015706550055c111c015702bd0055c0eb4015704ab0055c130c015704ef0055c2004015704170055c0bd40157043b0055c05ec015703af0055c1404015703d50055c233c015702d90055c207c0157025f0055c0a3c015705550055c0b7c015701290055c059c015700ab0068c178c01a300d10098c06dc026301c90098c1784026309030098c1fdc026303bd0098c06fc026301a10098c2134026306f30098c1834026303b70098c01840b410129816c804a6011e01298246804a60ef201298332804a60caa01298223804a6057a0129820b804a6093e0129842c804a605ea0129821d804a605fa012981ea804a6103e0129812f804a60aaa0129816f804a6051e01298325804a605f601298250804a607820129803e804a6061a012981fc804a6109e01298269804a609b6012981c0804a608ce012981c1804a6107601298229804a6064601298410804a601c601298061804a60d6a012980a8804a6075a01298255804a6098601298277804a61002012980bd804a6075e01298280804a6119e012980b9804a60376012980e8804a60bc6012982f0804a61206012983fb804a60156012981de804a6034201298426804a60de601298306804a607660129803081cea01c702fd0071c0fe401c702fb0071c0eb401c704ab0071c130c01c704ef0071c01f401c708590071c1f2401c704c70071c19f401c7042f03d1402ae095600ab817d802ae075a00ab817e802ae07f200ab83e4802ae099200ab8278802ae0ef200ab81d0802ae09d200ab816c802ae091a00ab8332802ae0caa00ab8223802ae057a00ab835a802ae01c600ab8037802ae062600ab8184802ae0e5a00ab824981cba011f04a10047c127c011f017b0047c192c011f02fb0047c0f04011f08590047c01f4011f030d0047c0bf4011f03f90047c213c011f04d30047c136c011f03810047c119c011f03830047c20ec011f04530047c0eb4011f04ab0047c130c011f04ef0047c0c8c011f03af0047c1404011f03d50047c233c011f00ab0047c0c6c011f088b0047c1dfc011f07f70047c0754011f01d10047c023c025306b50094c1de4025307970094c047c0253079b0094c0af4025301310094c1bc4025308310094c0b04025302150094c19f4025303110094c0544025300bd04814023e0252008f817e8023e07aa008f83258023e0942008f824f8023e07f2008f84278023e09a6008f826d8023e0702008f82338023e0156008f84458023e05f6008f81e08023e10b2008f803e8023e061a008f81c18023e1076008f84678023e0a02008f81918023e075e008f81d68023e0956008f82618023e09de008f818d8023e0efe008f83fb8023e039a008f80ea8023e038a008f80e18023e082e008f817a8023e0876008f84298023e095a008f822c8023e0bee008f83ea8023e107e008f82168023e062e008f83b78023e119a008f80bc8023e021e008f80848023e0626008f818a8023e04e2008f81408023e111a008f81758023e04fe008f827f8023e0616008f80d08023e011e017182f0805c602620171845e822e2025302fd0094c0f540253064b0094c12840253049f0094c0fe40253084f0094c134c025304db0094c0e04025304670094c02ac0253088b0094c0bec025303c10094c21640253007d0094c0c34025303830094c20ec025308cf0094c1404025303230094c0ebc025303ad0094c12ac025304c30094c13bc0253031b0094c1dfc025307f70094c0734025301d10094c0754025301cf0094c05ec025302f50094c114c025304170094c214c025304ad0094c1f24025304c90094c13c4025302d90094c1bdc0253011f0094c2334025302bd0094c19ec025304590094c17dc025307d50094c12dc0253044f0094c1a74025304450094c1fd40253042d0094c08ec025302150094c0c54025303130094c0c440253012900b8c16a402e303a300b8c047402e304e900b8c108c02e304bb00b8c0f8c02e301e500b8c0ea402e307a500b8c164c02e3090300b8c1ebc02e303df00b8c0f8402e302eb00b8c053c02e30595027f402ae05ea00ab8325802ae05f600ab8250802ae078200ab842c802ae00fa00ab8186802ae05fa00ab81fc802ae109e00ab8269802ae09b600ab81c0802ae08ce00ab81c1802ae107600ab8191802ae093e00ab81d6802ae082e00ab8429802ae07aa00ab8467802ae087e00ab823a802ae007600ab8101802ae05b200ab8082802ae096e00ab811e802ae023e00ab8372802ae0f3600ab80b7802ae02e200ab80e8802ae058200ab8109802ae0cfa00ab8158802ae0d7e00ab83c9802ae0dba00ab810d802ae042a00ab8187802ae062200ab80d1802ae00ea00ab805e802ae0b9e00ab82ec802ae015605ee8101c105c040708590101c127c040704750101c00ec040702fd0101c0f540407043f0101c10ac0407043b0101c192c040702fb0101c1284040703c10101c01f40407030d0101c0fe40407084f0101c134c040704db0101c0e04040704670101c0e0c0407083b0101c0eb4040704ab0101c130c040704ef0101c0c8c0407081f0101c1a6c040708050101c1e4c040702e10101c11240407018b0101c0c5c040701c50101c0414040702130101c085c040704590101c234c040701fd0101c0b2c0407059b0101c080c041302230104c101c0413028b0104c117c0501) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4170068c214c01a304ad0068c0ebc01a308590068c1f2401a304c90068c13c401a3064b0068c140401a303d50068c233c01a305e30068c20cc01a302cd0068c0e8401a306650068c206c01a304e90068c121c01a3023d0068c097401a304690068c0c5c01a302ef0068c1f6c0cad00ab817e802ae07f200ab8427802ae09a600ab826d802ae070200ab8233802ae070600ab8229802ae094200ab824f802ae064600ab8047802ae091a00ab8410802ae05f600ab81d6802ae095600ab8261802ae09de00ab803e802ae061a00ab8400802ae02f600ab817a802ae0c9600ab81e0802ae10b200ab841d802ae075e00ab83e4802ae099200ab8278802ae119e00ab820e802ae082e00ab835a802ae0ef2) (ReplayFast.packedGroup 2 0x1a304ab0068c0b1401a3049d0068c09cc01a302fd0068c0fe401a3084f0068c134c01a304db0068c0e0401a304670068c0e0c01a304530068c128401a3049f0068c123401a308210068c0bec01a303ad0068c130c01a304ef0068c01f401a3030d0068c200401a3))))
def a5 : List (Nat × Nat) := [(71,0x6c834a0fe06082400fa010), (85,0x6c834a0fe07802400fa010), (104,0x1b20d285001f20f106002400fe06e02800f005a010), (113,0xd906941e009004001b8058010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d50087c233c021f05af0087c16b4021f00eb0087c060c021f01a70087c1f6409f50109817d80426075a0109817e8042607f20109820b8042610a60109803e80426061a010983b780426062e01098325804260942010981d780426109e010982698042609b6010981c080426020a0109818d804260efe0109824f8042610b2010983ea8042607aa010982fb8042608b2010980478042606420109819180426095a010981e0804260f92010982648042609e201098467804260386010980e680426119a0109816c804260212010f808780496062a012581898049604f6012581408049608b60125845d804960cf608b88082c0494020b049f0082c2164020b04170082c1f54020b02fd0082c0f54020b05f70082c10ac020b04590082c023c020b03210082c19a4020b064b0082c0bec020b04a10082c0f04020b007d0082c0c34020b03f90082c213c020b04d30082c136c020b03810082c119c020b03830082c20ec020b03230082c12ac020b03af0082c0eb4020b08530082c233c020b02e30082c10fc020b01f50082c1b44020b03170082c1dbc020b01050094c0b64025307330094c1194025307e50094c06b40253030b0094c1274025306570094c021c025307e70094c0714025305c50094c14fc025302bf0094c082c025302110094c0a84025302a30094c0a64025305410094c110c025302810094c09bc0c790125824f8049610b20125820b804960faa0125817e8049607aa012582fb80496085601258047804960c960125817d804960942012581e08049600fa012581868049607f2012584278049609a60125826d804960702012582338049607060125841d804960646012581d780496075a0125842980496119e01258092804a6087e012980fa804a6062e012983c0804a60ede01298082804a602f20129816c804a6038a012980d6816ba024b04a10092c0bf4024b03f90092c213c024b04d30092c136c024b03810092c119c024b03830092c114c024b049f0092c023c024b06630092c192c024b02fb0092c0f04024b08590092c01f4024b030d0092c20ec024b03ad0092c12ac024b04c30092c13bc024b03230092c105c024b08530092c12b4024b03af0092c1404024b03d50092c233c024b031b0092c1dfc024b01250094c0c5c0253076f0094c05e4025300ff0094c0714025308cd0094c16bc0253021f0094c061c109901258325804960942012581d78049605fa012581fc80496109e012582698049609b6012581c0804960636012583bf80496093e0125842c80496082e012583ea8049607aa012582fb8049608b2012582338049607060125822980496011e012583318049606420125817d8049607820125803e80496061a0125841d8049606460125846780496085a012583fa8049608ca0125818a8049605b20125811d80496062601258090804960252012580bc804960272012580e2804960b52012582d780496024a00ea8094c0c6c025304a10094c0bf4025303f90094c213c025304d30094c136c025303810094c119c025303830094c114c0253049f0094c023c025306630094c0484025303150094c192c025303af0094c1dfc025303210094c19a4025302fb0094c0f04025308590094c01f40253030d0094c20ec025303230094c12ac025303ad0094c1f24025304c90094c13c4025305010094c0f54025304170094c0ac4025307930094c1104025304450094c1a740253070d0094c086c025301d30094c073c0253030f0094c21ac025305a90094c061c0253085b0094c04ac025302db0094c13b4025304230094c1ed4025305390094c0f8c025301690094c164c0253060f0094c0b9c025301430094c0f74025303db0094c157c09f500d1817e8034607f200d184278034609a600d1826d80346070200d1817d80346075a00d1825580346098600d182778034600fa00d181868034610b200d1820b8034610a600d181ea80346119e00d1824680346100200d1805b80346015600d1839f803460bd600d180678034602f200d18158803460ede00d1821680346102600d183088034605b200d183fe80c6a015702fd0055c0fe4015702fb0055c0eb4015704ab0055c130c015704ef0055c01f40157030d0055c20040157084f0055c134c015704db0055c1284015703af0055c127c015704170055c214c0157064b0055c19940157081b0055c0914015702490055c08f4015703150055c0c4c015703170055c1e040157076f0055c18a4015700ff00bc4023e0c96008f817d8023e0942008f81e08023e10b2008f803e8023e061a008f817e8023e07f2008f84278023e09a6008f826d8023e0702008f82338023e0706008f841d8023e08a6008f81d68023e0956008f82618023e09de008f81918023e075e008f824f8023e0a02008f820b8023e10a6008f81ea8023e119e008f8047802ae091a00ab8400802ae104200ab805580346025200d18068804c60cfa01318062804c60cca0131840d804c6048a01318124804c6047a0131818a804c606260131818b804c60f02013183b7804c60c52013180e681fda018b048d0062c0bec018b03ad0062c0bf4018b03f90062c1f24018b04c90062c13c4018b08cf0062c17ec018b05e50062c02d4018b00c502114034605fa00d181fc8034605f600d181d680346095600d182618034609de00d1803e80346061a00d1824680346100200d184278034609a600d1826d80346070200d1823380346070600d1822980346094200d1824f80346104200d1809480346082e00d1842c8034605ea00d1821d803460f9200d182648034609e200d1846780346058a00d1806180346106600d18068804c605b2081a8094c0bf4025303f90094c213c025304d30094c136c025303810094c0bec025303ad0094c12ac025304c30094c13bc0253007d0094c0c34025304a10094c0ebc025308590094c192c025305010094c105c025308530094c0f54025308cf0094c033c025301c90094c05e4025307f70094c1e4c0253076f0094c1c040253042d0094c18440635) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10581d7804160f92010582648041609e2010582808041607aa0105820b804160bee010583ea80416020a0109818d804260efe010980878042603a6010980e78042602120125816b80496085a012583fa8049608ca0125818a8049605b20125811d8049610d60125818980496057a0125833d8049602420125831280496088a01258227804960436012582d480496061e0125842d804960256012580c38049605b601258276804960846012583da804960a72012581f18049602d2012582c9804960c1e01258173804960286012581ee8049607b6012582af813ea021f04a10087c119c021f03830087c114c021f049f0087c198c021f02fb0087c0f04021f08590087c192c021f05010087c0bf4021f) (ReplayFast.packedGroup 2 0x105822c80416011e01058190804160cd2010582508041605fa010581fc80416109e010582698041609b6010581c08041608ce010581c18041608a60105824f804160cc6010583258041605f6010581e08041610b20105803e80416061a0105841d80416075a0105825580416098601058277804160646))))
def a6 : List (Nat × Nat) := [(71,0x3641a507f02400fa010), (85,0x1b20d283c412007f0370104042010), (98,0x57f0d2850018008003e80c0052020), (104,0x6c834a0f1060024010007f03c81b8052010), (130,0xd906941fc0f10608240100010), (135,0xd625d10d906942fc08003f81f00dc05e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d50047c01d40e61003b817d800ee0942003b81e0800ee00fa003b824f800ee10b2003b817e800ee07f2003b81d6800ee0c96003b8427800ee0956003b8191800ee061a003b8269800ee0986003b826d800ee09de003b81c0800ee08ce003b81c1800ee1076003b8047800ee007600ab8055803460ef200d1807180346057a00d1807b80346020a00d180878034605c200d1838080346063600d1806881a6a020b07790082c0af4020b007d0082c1b94020b06b50082c0bf4020b03f90082c213c020b04d30082c136c020b03810082c119c020b03830082c0c34020b02fb0082c0eb4020b04170082c214c020b04ad0082c1284020b03c10082c127c020b08590082c192c020b05010082c0f54020b08cf0082c0714020b01d10082c05e4020b011f0082c1e4c020b076f0082c20c4020b021b0082c0854020b030f0082c0c44020b075b0082c01d4020b060b0082c1764020b04fb0082c1834020b038d0082c0ffc020b01a90082c10dc020b0397028d403de01c600f78162803de0ef200f7815e803de00fa00f78372803de0d6a00f78250803de05fa00f781fc803de109e00f78269803de09b600f781c0803de08ce00f781c1803de08a600f7824f803de0cc600f78190803de061a00f78255803de05f600f781e0803de10b200f781d6803de0f9200f78264803de09e200f78325803de0a0200f7820b803de10a600f781ea803de119e00f78246803de0cea00f7832a803de0ca600f78332803de088e00f7836e803de020a00f7814d803de04d200f7814e803de024a00f780e2803de039200f780e8803de02f200f7808f803de0ede00f7816c803de0c2600f782aa803de01ee0129809e804a6033a012980a2804a609f6012982f1804a6062601298204804a6012a01298060804a60e6a01298128804a60b3201298276804a60f5a012983de804a60ac205468092c127c024b03210092c1234024b01050092c0a54024b029d0092c1de4024b06650092c09a4024b029b0092c0bec024b03ad0092c0bf4024b03f90092c1f24024b04c90092c13c4024b06530092c1ad4024b007d0092c0c34024b06750092c1b74024b06550092c111c024b048f0092c038c024b02c50092c0af4024b06e50092c19a4024b04a10092c213c024b04d30092c136c024b03810092c119c024b03830092c114c024b06630092c12ac024b04c30092c13bc024b03c10092c0ebc024b08590092c192c024b05010092c0f54024b08cf0092c105c024b010f0092c1e04024b00d10092c184c024b05550092c0424024b05cf0092c0ef4024b07c10092c04940253013d0094c13ec0253060d0094c1024025301a90094c1664025303110094c1d24025307bd0094c08840253060302a24049605ba012583bc804960caa0125817e8049607aa012581fc80496057a012583098049605f6012581d6804960f92012582648049609e201258329804960cca0125836e8049609560125807180496058a0125824e80496109e0125842c80496082e0125807b80496033e01258303804960bda012580b4804960966012581668049609d2012583008049604b6012581f5804960f76012582ce804960832012582b68049603da0558807bc0bf401ef03d5007bc0fe401ef0779007bc0af401ef0613007bc038c01ef007d007bc1b9401ef06b5007bc213c01ef04d3007bc136c01ef0381007bc119c01ef0383007bc216401ef011f007bc059c01ef00f70092c1b64024b03150092c1044024b07350092c12540f410109835a804260942010982338042607060109822980426093e010983318042605f6010981e08042610b201098325804260a020109817e8042607aa0109820b80426037e01098075804260326010980c18042607760109827d804260c1a010981ff80426029a0109803c804260a3201668068c128401a303af0068c0bf401a303f90068c213c01a304d30068c136c01a302fb0068c0eb401a304ab0068c130c01a304ef0068c0e0401a3010f0068c1e0401a300e30068c01f401a306e50068c1de401a306b50068c119c01a303830068c114c01a3049f0068c198c01a3030d0068c105c01a308530068c12b401a302d90068c08e401a302350068c047c01a303130068c0c5401a3019f0068c05dc01a301750068c05bc01a301450068c054c01a301790068c0344021300eb0084c0654021303b903bb404160ef201058332804160caa0105815e8041601c60105803e804160dca0105835a8041609420105817e8041607f2010584278041609a60105826d804160702010582338041607060105822980416093e010583318041605f6010581d6804160956010582618041609de0105818680416082e0105842980416095a010581e080416075e0105842c804160c96010582808041607aa0105846780416103e0105816c80416023e010580cf8041602ee010580ba8041602de010580e8804160f3e010580bc80416021e010580d88041604720105818a804160626010580a980416028a010580688041601d6010580ca80416077207768068c0bec01a303ad0068c0bf401a303f90068c1f2401a304c90068c13c401a308cf0068c173c01a301690068c0ef401a304230068c1bcc01a303ab0068c0ec40eed003b8250800ee05fa003b81fc800ee109e003b8269800ee09b6003b81c0800ee08ce003b81c1800ee08a6003b824f800ee011e003b8331800ee0646003b817c800ee03b6003b801d81232015704a10055c0bf4015703f90055c213c015704d30055c136c015703810055c119c015703830055c114c0157049f0055c023c015706630055c192c015702fb0055c0f04015708590055c01f40157030d0055c20ec015703ad0055c12ac015704c30055c13bc015703230055c1f24015704c90055c13c4015704170055c214c015708cf0055c04140157048d0055c0344015708010055c02ac021303090084c19f40213042f0084c20cc021300cf0084c0724021301790084c043c021302b10084c1e4c0213076f0084c1c04021308130084c08f40635) (ReplayFast.packedGroup 3 0x41d0047c0b64011f07070047c05bc011f00ab0047c129c011f04c30047c202c011f008f0068c13bc01a304d30068c136c01a303810068c119c01a3010f0068c1dfc097900ab817e802ae07aa00ab8467802ae0872064e8047c05b4011f019f0047c0b64011f02fb0047c1284011f03c10047c2164011f007d0047c1bec011f07790047c1ad4011f03af0047c0eb4011f02fd0047c0fe4011f07c90047c1324011f04f10047c192c011f05010047c233c011f041d0047c130c011f080b0047c13bc011f04d30047c136c011f03810047c1e7c011f010f0047c08e4011f02350047c1c74011f01090047c1264011f044d0047c2014011f01450047c054c011f069d0047c05a4011f02150047c108c011f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd181fc8034605f600d181d6803460c9600d1820e80346098600d184058034609de00d182698034609b600d181c08034608ce00d180878034605c200d183bf803460d9204bc8047c1284011f049f0047c114c011f06630047c0bec011f03c10047c2164011f007d0047c1bec011f06b50047c0ebc011f02fd0047c0fe4011f03ad0047c192c011f) (ReplayFast.packedGroup 0 0x346094200d181d78034605fa))))
def a7 : List (Nat × Nat) := [(29,0x1b20d283f8120010), (71,0x1c0c3641a50bf03f81e00d106082000fe07c01800bc05a011), (85,0xe065540d284b80e206e01800bc05a011), (104,0x2bf86c834a17e07f03f41a00c104001fc0f806e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e50085c1de4021706b50085c0bec021703ad0085c0bf4021703f90085c1f24021704c90085c13c4021701050085c1234021706750085c19bc021706df0085c02ac0217016f0085c1c1c021706050085c0464021701150085c1374021704b50085c1cd4096d010981598042600fa01098372804260ef20109835a8042605f6010981d68042605fa010981fc804260f92010982648042609e20109808d8042600a601098027804260e0e010982118042602de01098253802aa020b049f0082c2164020b02fd0082c0f54020b04170082c11d4103d00d1824f8034610b200d1817e8034607f200d181ea8034605f600d181d680346082e00d18277803460cf200d18330803460f1a00d1824680346097a00d1823a8207a00e302fb0038c128400e303c10038c216400e3007d0038c1bec00e307790038c1ad400e302b30038c127c00e302fd0038c0fe400e303d50038c0eb400e304170038c01c401a304530068c1b1c01a300f70068c1a1401a3067f0068c0344020b04ef0082c19e4020b04d30082c1984020b078d0082c136c020b048d0082c0e04020b04670082c12f4020b0475040f403de058207a28068c134c01a304db0068c0acc01a300710068c034401ef02d9007bc1ad401ef049f007bc128401ef0453007bc1b1c01ef02fb007bc0f0401ef0859007bc01f401ef06fb007bc1b9401ef0779007bc0ebc01ef064b007bc140401ef02fd007bc0fe401ef03ad007bc233c01ef0685007bc13bc01ef0679007bc130c01ef0661007bc129c01ef048d007bc10e401ef05db007bc175401ef0715007bc1e7c01ef069d007bc086c01ef0215007bc12cc01ef08ad026a4034605b200d1835a80346093e00d182508034608a600d183638034605f600d181e08034610b200d1803e803460df600d1837280346075e00d184678034602de00d180e28034602c600d180b0803460ce200d18381803460cfe00d183c58034609a600d1826d80346070200d183c08034608ce00d1825e80346047200d1811a81d4200e302fb0038c128400e303c10038c216400e3007d0038c1bec00e302b30038c1b9400e307790038c1ad400e304170038c107400e304b10038c133c00e304d90038c0ebc00e304a90038c138c00e304f30038c127c00e302fd0038c0fe400e303d50038c0eb400e3064b0038c0e0c00e304670038c0e0400e304db0038c134c00e304cb0038c202c00e3067f0038c131400e304af0038c129c00e302c10038c13bc00e306790038c10e400e307a30038c198400e3078d0038c0be400e306c70038c076400e301d70038c123400e304bf0038c207c00e305e90038c220400e3077d0038c0b6400e3017d0038c060400e3021b0038c085400e300990038c027400e300ad0038c02ec00e300ff0038c05bc00e304d70038c134400e300570038c023c00e300d10038c03dc00e3000b0038c01c4020b04df0082c042c020b02390082c12e4020b068f037f403de056600f78330803de119e00f7820e803de0be200f78311803de072600f78236803de0bce00f782e1803de074200f781cd803de037a05a08068c0b6401a302b30068c198401a3048d0068c10e401a302c10068c0af401a302fd0068c0f5401a308cf0068c10dc01a304a30068c0aa401a300030068c17c401a306230068c0abc01a305870068c13ac01a3046d0068c0b5401a303e30068c083401a301e70068c0e8401a3039b0068c124c01a305730068c151c01a305f30068c186c01a3026b0068c099401a302e70068c051c01a302d10068c15f406c1008f821c8023e00fe008f80408023e086e008f83358023e0006008f80a08023e0c46008f82f98023e0742046c8026c0bec009b04a10026c0f04009b08590026c01f4009b06fb0026c1b94009b07790026c00ec009b04170026c1074009b04b10026c133c009b04d90026c0ebc009b04a90026c138c009b049f0026c0bf4009b03f90026c0f54009b03ad0026c233c009b004d0047c0e0c011f04670047c0e04011f04db0047c134c011f04cb0047c202c011f04c50047c129c011f04ef0047c19e4011f04390047c1984011f078d0047c1234011f04bf0047c11d4011f081f0047c0b64011f00510047c05ac011f016f0047c176c011f05d50047c022c011f00770047c17c4011f0389021b4014605b20051817d80146075a0051820e8014605fa005181fc8014608ce005181c08014609b600518269801461016005182538014608720051835a80146082e0051825880146099e0051826c80146075e00518254801460782005184678014602c60051830280146011a0051842e8014601520051811a8014601fe0051825c801460d1e07868026c0bec009b04a10026c0f04009b08590026c01f4009b06fb0026c1b94009b07790026c1ad4009b003b0026c0eb4009b02fd0026c0fe4009b07c90026c1324009b04f10026c1074009b008f0026c1234009b06750026c19bc009b06550026c1994009b00510026c013401a306df0068c02ac01a3080d0068c05bc01a304d30068c1c1c01a306050068c136c01a304dd0068c0b6401a301190068c045401a304b70068c1cd40969008f82508023e093e008f82298023e0cc6008f83228023e05f6008f81e08023e10b2008f803e8023e0df6008f83bc8023e057a008f83728023e0d6a008f801d8023e05fa008f81ea8023e082e008f80478034601a200f78253803de015600f780b7803de0e0e00f7807b8041608ea0105834d80416103e010581708041608920105833c80416021e06e0807bc1ad401ef0119007bc046c01ef016f007bc181401ef0417007bc107401ef04b1007bc133c01ef04d9007bc0ebc01ef04a9007bc0bec01ef03c1007bc192c01ef0501007bc0bf401ef03f9007bc0f5401ef08cf007bc1e5c01ef04bd007bc199c01ef0367007bc0d7c01ef0445007bc113c01ef069d007bc086c01ef0215007bc0d3c01ef0359007bc061c01ef0709007bc173c01ef03bd007bc06a401ef07c3007bc183401ef07ab007bc018401ef013d007bc1d0c0b31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6790011c0344004706610011c1e34004704670011c1234004701050011c12fc004700ab0011c027c0047016f0011c0714004707070011c013400470023005ec1b84017b0151005ec1a74017b0215005ec0d64017b0075005ec02f40bad010b80388042e05f6010b82508042e0782010b842c8042e00fa010b837d8042e0566010b83728042e0ef2010b835a8042e075e010b81d68042e05fa010b81fc8042e0f92010b82648042e09e2010b82698042e09b6010b81c08042e08ce010b81c18042e01a2010b808580456100a0115838e804560092011580228045603160115821180456038a01158253802aa021704db0085c0e04021704670085c0e0c021701090085c12f4021702b30085c01f40217) (ReplayFast.packedGroup 2 0x4700710011c0bec004704a10011c0f04004708590011c01f4004706fb0011c0acc004706e50011c1de4004706b50011c105c0047041d0011c12c4004704cf0011c1364004703af0011c12a4004704e30011c0bf4004703f90011c0eb40047010b0011c132c0047080b0011c1314004704a70011c13bc0047))))
def a8 : List (Nat × Nat) := [(17,0x1b20d283f81e00d004001fc05e011), (38,0x6c834a17e07f03c012008003f81f005e02d), (40,0x1bb834a17e0b803c01c20d104001fc0ea06e01800bc05a011), (56,0x6c834a0f003f80bc058011), (71,0x3a01c5cb4c55409404400e205001d80c005e02b0148098042011), (104,0x1bbcba01b20d28340120021), (123,0x1e00e405702000dc029), (130,0x3641a5070834018209f), (132,0xe061b20d283c010006e03080bc05a011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f0001c015c0007008f0001c018c000701570001c057c0007037f0001c19a40007037d0001c02cc000705f30001c18cc000700030003c001c003f001f0038c0d8c00e304370038c11b400e302390038c090400e302ad0038c0e9400e303730038c217400e300ed02844018e10b20063803e8018e05f6006382508018e07820063820b8018e083a006382588018e099e0063826c8018e075e006382548018e09c6006382798018e0d6a006383258018e068e0063832c8018e01ee0063816c8018e075a0063817e8018e07f20063827a8018e0a0a006382298018e0706006382338018e07020063826d8018e09a6006384058018e094e006382728018e0a06006384678018e02ca006380a58018e028e006380a08018e09ee006381b18018e0cd6006383348018e0472006381208018e05d2006381bf8018e06e60063842e8018e035e062c8028c0acc00a307790028c0bf400a303f90028c0bec00a303ad0028c105c00a3041d0028c192c00a300230028c13d400a305050028c114c00a303830028c119c00a303810028c136c00a304d30028c132c00a304c50028c13bc00a306610028c123400a3049f0028c231c00a308590028c0af400a306790028c111c00a3069b0028c0b6400a3007d0028c0d1c00a3080b0028c129c00a304390028c128400a303c10028c12c400a304cf0028c136400a303af0028c12a400a304e30028c13cc00a306b50028c196400a306e50028c233c00a302c50028c11bc00a306510028c026400a3009f0028c05bc00a3004d0028c21f400a3021b0028c085400a303510028c0d6c00a300750028c014400c707310031c11b400c7039f0031c0e6c00c706310031c17c400c704370031c124400c7005f0031c186c00c702350031c090400c703730031c035c09bd005183258014609ea005182828014608a6005181c18014608ce005181c08014605f6005182508014607820051842c80146082e0051820e801460962005182678014609b2005181d7801460952005182718014609e60051803e80146068e0051832c8014602ae005180a980146029a005180af8014606fe005181b48014609fa00518335801460cd20051811a801460482005181ff8014600c2005181be8014606e60051826f8014603220051806a81452009b064b0026c13d4009b05050026c0bec009b04a10026c0f04009b08590026c105c009b041d0026c12c4009b04cf0026c1364009b03af0026c12a4009b04e30026c13cc009b06b50026c01f4009b03470026c1964009b04e50026c140c009b01630026c1c44009b01510026c13dc009b066901bf4008e05660023803e8008e0dca002383bc8008e0d6a0023817d8008e0942002381e08008e075e0023824f8008e10b2002383258008e0a020023817e8008e07f2002381ea8008e075a002384678008e083a0023820b8008e0df6002380118013610c6004d82668013608ba004d826980136098a004d82538013609b6004d8277801360cf2004d81c0801360cc2004d823f801360f1a004d823380136091a004d81a2801360706004d806880136118a004d82298013605b2004d810d80136042a004d8363801360966004d826a8013601ee004d8389801360ec6004d80cf8013602ee004d80b68013603a2004d83cf801360e1a004d811c80136046a004d825a8013609ba004d80a9801360e1e004d837980136076a004d81d9801360b9e004d80d1801360352004d8331801360c1a004d80a2801360e76004d80b48013600c6004d823680136086e004d803d81cc2004702fb0011c1284004703c10011c21640047007d0011c1bec004702b30011c1b94004707790011c1ad4004704170011c1074004704b10011c133c004704d90011c0ebc004704a90011c138c004704f30011c127c004702fd0011c0fe4004703ad0011c233c004700710011c008c009b065b0026c1b1c009b01dd0026c1234009b04530026c12fc009b08810026c0e0c009b04670026c0e04009b04db0026c134c009b04cb0026c202c009b04c50026c129c009b04ef0026c19e4009b04390026c1944009b01050026c086c009b02150026c027c009b00ff0026c0b64009b04d70026c1344009b00750026c013400a307310028c11b400a3039f0028c0e6c00a306310028c1a7c00a304370028c217400a3005f0028c186c00a302350028c090400a304b90028c035c09bd004d816c8013605f6004d81d680136083a004d817e8013607f2004d8229801360706004d8233801360702004d826d8013609a6004d840580136094e004d8250801360782004d842c80136082e004d825880136099e004d826c80136075e004d82548013609c6004d82798013602a6004d842e80136046a004d825c801360d1e06fe8011c01c4004702fb0011c1284004703c10011c21640047007d0011c1bec004702b30011c1b94004707790011c105c0047041d0011c12c4004704cf0011c1364004703af0011c12a4004704e30011c0bf4004703f90011c0eb4004700230026c0b64009b004d0028c0e0c00a304670028c0e0400a304db0028c134c00a304cb0028c202c00a304c50028c129c00a304ef0028c1e3400a304bf0028c02ac00a3016f0028c071400a100ab821c802ae0d6a00ab8467802ae05f600ab82ed802ae0baa00ab8046802ae011600ab803b802ae02c600ab821b802ae02d600ab81c4817c2009b00230026c0b64009b00710026c0bec009b04a10026c0f04009b08590026c01f4009b06fb0026c0acc009b06e50026c1de4009b06b50026c0ebc009b03ad0026c0bf4009b03f90026c1f24009b04c90026c13c4009b064b0026c1404009b03d50026c233c009b041d0026c0424009b07070026c05dc009b016f0026c0744009b00ab0026c0134017b04a7005ec19bc017b04c3005ec202c017b048d005ec13bc017b04d3005ec136c017b0381005ec1e7c017b0467005ec1fdc017b04bd005ec1c74017b0235005ec2014017b044d005ec1a74017b070f005ec0854017b06f3005ec1354017b03b5005ec068c0b9d) (ReplayFast.packedGroup 3 0x7802b818ca000702b30001c0bec000704a10001c0f04000708590001c105c0007041d0001c12c4000704cf0001c1364000703af0001c12a4000704e30001c13cc0007007d0001c127c000702fd0001c0fe4000703ad0001c233c0007064b0001c1ad4000707790001c1b94000702bd0001c008c000703470001c13d4000708c70001c1964000705050001c114c000703830001c119c000703810001c136c000704d30001c132c0007080b0001c1314000704a70001c13bc000706790001c10e4000706610001c111c0007048d0001c1a6c000702d90001c0144000703390001c1d340007042f0001c03dc000708810001c086c000702150001c1df4000703510001c0d6c000700990001c02740007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x782828001e08a6000781c18001e08ce000781c08001e09b6000782698001e0996000783a68001e05fa000781fc8001e05f6000781d68001e098a000782778001e1016000782538001e068e000781598001e0962000782678001e119e0007833c8001e0cc2000783c68001e091a000781bd8001e1102000781248001e04360007826f8001e06a2) (ReplayFast.packedGroup 0 0x7819c8001e085e0007820b8001e083a000783258001e09ea))))
def a9 : List (Nat × Nat) := [(1,0x1b20d283f81e0011), (3,0x1a507f03c41a20ae04081f80dc06801c00b0042011), (38,0x3641a50b803f81e008003f014006002d), (85,0x155034a12e07802000dc05001800bc05a011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698258801a6099e0069826c801a60942006981d7801a6095200698271801a6000e00698176801a6093e0069817c801a600060069817e801a607aa006981fc801a600fa0069819c801a6085e006983e5801a6097200698031801a600ce0069842f801a6091a0069841c801a610b200698224801a6091200698450801a6107a0069822c801a611a600698100801a6050e00698173801a6013200698039801a6068e0069817d801a6075a00698405801a6094e0069821c801a6098a00698277801a6102a006981e0801a609e600698272801a60a0600698467801a60bba006982f9801a60ee6006981e8801a6059a0069805b801a6016a0069826b801a609fa0069827b801a609ce006981ff801a60516006981f2801a60ab6006981ec814ea00cf00990033c01cc00cf00e50033c0be400cf007d0033c0d1c00cf02fb0033c0eb400cf041d0033c0bf400cf03f90033c192c00cf04f50033c141400cf04530033c0e0c00cf04670033c0e0400cf04db0033c134c00cf080b0033c129c00cf04390033c105c00cf04cb0033c131400cf04ef0033c205400cf00030033c128400cf03c10033c216400cf04b10033c133c00cf04d90033c0ebc00cf04a90033c138c00cf04f30033c127c00cf03d50033c233c00cf02d90033c08f400cf023b0033c08dc00cf04bf0033c20e400cf04df0033c217400cf04830033c123400cf000b0033c17dc00cf08830033c201400cf04410033c1a7400cf021b0033c085400cf03510033c0d6c00cf00570033c177400cf06b10033c020400cf02cd0033c02c400cf006f0033c19ac00cf053f0033c11b400cf03c50033c0b3c00cf012b0033c22bc0b650063820b8018e083a006382588018e099e0063826c8018e0c960063827a8018e0a0a006382298018e0706006382338018e00fa0063819c8018e085e006380038018e0f960063825c8018e068e0063817d8018e075a0063817e8018e07f2006381c08018e09b6006382698018e1016006382538018e0872006382658018e098a006382778018e102a006380018018e0566006382508018e075e006382548018e09c6006380318019e05b20067811e8019e0d66006783c6812fa00c704170031c107400c704b10031c133c00c704d90031c192c00c704f50031c141400c704530031c0e0c00c704670031c01f400c703390031c10bc00c700070031c1f2c00c704b90031c0bb400c702f90031c0e0400c704db0031c134c00c704cb0031c1d3400c703470031c0bec00c703ad0031c0bf400c703f90031c202c00c704a70031c10e400c704c50031c13bc00c708150031c000c00c704590031c0acc00c704a10031c0f0400c708590031c0ebc00c704a90031c138c00c704f30031c127c00c703d50031c007c00c7085f0031c234c00c707590031c123400c702010031c07fc00c708390031c212c00c702870031c112400c7043b0031c122400c702710031c09b400c708450031c125400c704210031c08bc0b090007817c8001e0672000782178001e082e0007820e8001e0c960007827a8001e0a0a000782298001e0706000782338001e07020007826d8001e09a6000782658001e0e9a0007803e8001e068e0007817d8001e075a0007817e8001e07f2000784058001e094e0007821c8001e102a000780018001e0566000782508001e07820007842c8001e0962000782678001e09b2000781d78001e0952000782718001e09e6000781ea8001e119e000780038018e003e006380118018e0132006383ac8018e00a20063825f8018e1136006380898018e100a0063825c8018e089e08128028c0acc00a3001f0028c0bec00a303ad0028c107400a302fd0028c0fe400a3064b0028c13d400a305050028c114c00a303830028c119c00a303810028c136c00a304d30028c202c00a304a70028c01f400a303470028c205400a308cf0028c128400a303c10028c216400a304170028c12c400a304cf0028c136400a303af0028c12a400a304e30028c13cc00a304390028c132c00a3074d0028c008c00a300990028c1d6400a306990028c0ce400a3042f0028c131400a304ef0028c000c00a304590028c127c00a303d50028c207c00a308050028c1a9c00a306cd0028c12e400a302e10028c10b400a304890028c234c00a308450028c080400a301ff0028c227400a308950028c0a1c00a304950028c10ec00a305850028c09b400a3022f02104008e0bb6002382ea8008e00b60023802c8008e0cd600238041810da003f02fd000fc0fe4003f02fb000fc0eb4003f0417000fc1074003f064b000fc13d4003f0505000fc114c003f0383000fc119c003f0381000fc136c003f04d3000fc132c003f04c5000fc13bc003f049f000fc2164003f03d5000fc19e4003f078d000fc207c06f50007820b8001e083a000783258001e09ea000782828001e08a6000781c18001e08ce000781c08001e09b6000782698001e0996000783a68001e00fa000781a38001e05f6000781d68001e05fa000781fc8001e1016000782538001e0872000782628001e09de0007840a8001e0006000781598001e093e0007842c8001e0962000782678001e119e0007816c8001e000e001f82ea8007e0132001f83ac8007e057a001f833c8007e0cc2001f83c68007e091a001f81bd8007e1102001f80fa8007e048a001f81248007e042a001f81b98007e10ba001f826f8007e0016001f83518007e0be2001f82368007e0022001f81cd8007e086e001f806b8186a000f02d90003c105c000f041d0003c192c000f04f50003c1414000f04530003c0e0c000f04670003c0e04000f04db0003c134c000f04cb0003c1d34000f007d0003c0d1c000f02fb0003c0eb4000f02fd0003c0fe4000f080b0003c129c000f04390003c2054000f00030003c1284000f03c10003c2164000f04b10003c133c000f04d90003c0ebc000f04a90003c138c000f04f30003c233c000f005b0003c0164000f00670003c01a4000f066b0003c10dc000f0007000fc020c003f06b3000fc02640bb5) (ReplayFast.packedGroup 3 0x698173801a6107a00698244801a600de00698034801c606c60071842b801c604e200718249801c606fa007183fc801c6033605f28037c0bec00df03ad0037c107400df02fd0037c0fe400df04530037c0e0c00df04670037c0e0400df04db0037c134c00df080b0037c129c00df04a10037c0f0400df08590037c105c00df04b10037c133c00df04d90037c0ebc00df04a90037c138c00df04f30037c0f5400df02bf0037c0f1c00df00570037c016400df04f90037c135c00df04a50037c101400df026d0037c0f5c00df055b0037c0f9c08a10069820b801a6083a00698325801a609ea00698282801a608a6006981c1801a608ce006981c0801a609b600698269801a60996006983a6801a60016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x782778001e00fa000781a38001e102a000780018001e08b2000782588001e099e0007826c8001e0942000781d78001e0952000782718001e093e0007842c8001e07aa0007817c8001e000e006381768018e0f960063825c8018e00c6006780398019e00ce0069842f801a611a600698246801a604020069841c801a6050e00698450801a60892) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x783258001e09ea000782828001e08a6000781c18001e08ce000781c08001e09b6000782698001e0996000783a68001e05fa000781fc8001e05f6000781d68001e098a) (ReplayFast.packedGroup 0 0x7819c8001e085e0007820b8001e083a))))))
def a10 : List (Nat × Nat) := [(3,0x6c834a0fe04081f8058011), (15,0xd906942000fe06802400fc021), (17,0xe807172aa04b80dc03e01800bc05200e), (40,0x3641a508003f81c20d003f01b8058011), (55,0xe801b20d283c41d20c005f02b414208f03780bc052027)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69f0028c001400a3039f0028c10dc00a3046d0028c0ab400a300770028c03b400a303a502844001e00fa000781a38001e05f6000781d68001e083a0007817e8001e07f2000783258001e09ea000782828001e08a6000781c18001e08ce000781c08001e09b6000782698001e1016000782538001e08720007820b8001e0996000782628001e09de0007840a8001e0006000782508001e07820007842c8001e0962000782678001e09b2000781d78001e0952000782718001e09e6000784678001e0e9a000780038014600a20059816c80166047a00598122801660492005981b98016610ba0059826f80166104a005980058016600460059804c801660eb2005982f8801660c46005980088016608da0059821b8016607360059802c801a601ae061a8028c105c00a308590028c127c00a300030028c001c00a304870028c01a400a303390028c10bc00a3064b0028c13d400a305050028c114c00a303830028c119c00a3007d0028c107400a304b10028c133c00a304d90028c0bf400a303d50028c014400e304890038c1f2c00e30449025c4001e000e0071820b801c6083a00718325801c609ea00718282801c608a6007181c1801c608ce007181c0801c609b600718269801c60996007183a6801c600fa007181a3801c605f6007181d6801c605fa007181fc801c6101600718253801c6087200718262801c609de0071840a801c6000600718250801c607820071842c801c6096200718267801c609b2007181d7801c6095200718271801c609e600718272801c60a0600718467801c6097e00718241801c600e20073839b801ce019600738064801ce0eb200738037801ce100a0073842181a9200e302fd0038c0fe400e302fb0038c0eb400e304170038c107400e3064b0038c13d400e305050038c114c00e303830038c119c00e303810038c136c00e304d30038c132c00e304c50038c13bc00e304830038c01a400e300070038c0ce400e3042f0038c1d3400e3007d0038c0d1c00e3080b0038c129c00e304390038c000c00e304590038c128400e303c10038c216400e304b10038c133c00e304d90038c0ebc00e304a90038c138c00e304f30038c127c00e303d50038c233c00e305f70038c1f5400e308a30038c220c00e308050038c086c00e302150038c0d4400e3035b0038c015c00e3006f0038c21e400e308ab0038c0f4400e302ed0038c1f2c00e304fd0038c018c00e304b90038c0ffc00e3023b0038c229400e304630038c15bc00e306690454401be082e006f820e801be0962006f8267801be09b2006f817e801be05b2006f8089801be00ce04b88034c001c00d303390034c10bc00d304170034c107400d3064b0034c13d400d305050034c114c00d303830034c119c00d303810034c136c00d304d30034c132c00d3074d0034c01f400d303470034c0bec00d303ad0034c0bf400d303f90034c202c00d304a70034c10e400d304c50034c13bc00d308150034c0acc00d304a10034c0f0400d308590034c12c400d304cf0034c136400d303af0034c12a400d304e30034c13cc00d303d50034c233c00d302bd0034c01a400df06730037c008c00df043f0037c110400df00990037c12fc00df08050037c226c0eb10069819c801a6085e0069820b801a6083a00698325801a609ea00698282801a608a6006981c1801a608ce006981c0801a609b600698269801a60996006983a6801a600fa006981a3801a600060069822c801a6093e0069842c801a6096200698267801a609b20069817e801a607aa00698176801a60f960069825c801a600d2006f826f801be00e6006f81bd801be090e006f811e801be1142006f821f801be00e2006f8469801be107a006f8100801be00de02868039c105c00e7041d0039c192c00e704f50039c141400e704530039c0e0c00e704670039c0e0400e704db0039c134c00e704cb0039c1d3400e7000b0039c0af400e700070039c01f400e703470039c0bec00e703ad0039c0bf400e703f90039c202c00e704a70039c10e400e704c50039c13bc00e708150039c000c00e704a10039c0f0400e708590039c12c400e704cf0039c136400e703af0039c12a400e704e30039c13cc00e704e50039c140c00e7049f0039c0f5400e708cf0039c045c00e706210039c032400e707370039c1f5400e704410039c220c10090071820b801c6083a00718325801c609ea00718282801c608a6007181c1801c608ce007181c0801c609b600718269801c60996007183a6801c6096200718267801c600d20071826f801c600160071826c801c600fa0071819c801c6085e007183e5801c6097200718176801c6057a00718003801c6068e0071817d801c6075a0071817e801c607f200718405801c6094e0071821c801c6098a00718277801c6102a00718001801c608b200718250801c607820071842c801c6075e00718254801c609c600718279801c609ca00718281801c6093e007181ea801c6119e00718243801c6047a00718450801c608920071821f801c611a60071841e801c6091a0071839b801c6040200718064801c6019a00718143801c60eb200718173801c61096007182f9801c60ee60071821d801c6108e04d68034c105c00d3041d0034c12c400d304cf0034c136400d3064b0034c13d400d305050034c114c00d303830034c119c00d3007d0034c0ce400d3042f0034c1f2c00d304b90034c0bb400d302bd0034c001c00d303810034c136c00d304d30034c132c00d3074d0034c0d1c00d302fb0034c0eb400d302fd0034c0fe400d3080b0034c129c00d304390034c131400d304ef0034c205400d300030034c0acc00d304a10034c0f0400d308590034c0ebc00d304a90034c138c00d304f30034c139400d305030034c0f5400d308cf0034c08ec00d300630034c1cdc00d300670034c032400d305330034c1d6400d304490034c215c1089006781fc8019e07aa006782278204a00c704590031c127c00c708590031c0bf400c703f90031c0f5400c704170031c1f540fd9) (ReplayFast.packedGroup 3 0xc10034c0dfc00d3046d0034c0a5c11250059800480166090a005980028016608da0059821b8016601820059803b8175a00a304170028c216400a3049f0028c000c00a304870028c001c00a302c50028c01f400a303470028c0bec00a303ad0028c107400a302fd0028c0fe400a3064b0028c13d400a305050028c114c00a303830028c119c00a303810028c136c00a304d30028c202c00a304a70028c10e400a304cb0028c131400a304ef0028c205400a302b30028c128400a303c10028c12c400a304cf0028c136400a303af0028c12a400a304e30028c13cc00a308cf0028c194400a300990028c1d6400a3001f0028c08f400a302450028c092400a303730028c217400a304910028c137c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2fd0034c0fe400d302fb0034c0eb400d304170034c107400d3064b0034c13d400d305050034c114c00d303830034c119c00d303810034c136c00d304d30034c132c00d304c50034c13bc00d304a10034c0f0400d308590034c12c400d304cf0034c136400d303af0034c12a400d304e30034c13cc00d3049f0034c233c00d306bd0034c030c00d3) (ReplayFast.packedGroup 0 0xd3048d0034c11bc00d3))))
def a11 : List (Nat × Nat) := [(3,0x3641a507f01f8058011), (40,0xd906941fc0e103f01b80a0011), (44,0x1698aa812c036012408203001780b4022009), (49,0x3641a507883b81a00c1), (51,0x1e20e4068033c14a09f), (52,0x3641a508003f81da0e1060027812007e02800f405a020), (55,0x35806941e20e404f81840a2011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1820b80006083a0001825880006099e0001826c800060942000181d7800060952000182718000600fa0001842c8000605fa000181fc8000605f6000181d680006119e0001832580006068e0001827a800060a0a00018229800060706000182338000607020001826d8000609a6000182658000610160001840a80006098a000182538000609de0001821c80006000e000180008004e097e001382418004e0026001f800f800a6100a00298421800a600d200298352800a6085a00298021800a600c60029816c81d62003f049f000fc000c003f0859000fc105c003f0013000fc1f54003f02fd000fc0f54003f05f7000fc10ac003f03f9000fc0bec003f03ad000fc1074003f064b000fc13d4003f0505000fc114c003f0383000fc119c003f0381000fc136c003f04d3000fc132c003f04c5000fc13bc003f04b1000fc133c003f04d9000fc1284003f03af000fc12a4003f04e3000fc0004003f04bf000fc120c003f0007000fc0b14003f0567000fc01f4003f0347000fc202c003f04a7000fc10e4003f0815000fc1164003f03c1000fc13cc003f08cf000fc1104003f006f000fc22c4003f063f000fc086c003f0215000fc025c003f0099000fc0d44003f035b000fc1b04003f06ab000fc01d4003f02ed000fc12e4003f0879000fc1fd4003f0445000fc113c003f02bf000fc0f1c003f005f000fc2174003f066b000fc13e4003f04a5000fc1ab4003f02e9000fc09bc003f022d000fc157c003f02cf000fc1efc003f053f000fc081c0a710013817e8004e07f20013817d8004e075a0013820b8004e083a001383258004e09ea001382828004e08a6001381c18004e08ce001381c08004e09b6001382698004e0996001382628004e09de001382588004e099e0013826c8004e0942001381d78004e0952001382718004e00020013825f8004e0906001380038004e08de0013803e8004e068e001384058004e094e0013821c8004e102a001380018004e10b2001381ea8004e119e001382468004e10560013846f8004e0972001382168004e0026001f84028007e00de001f80338007e0c7e001f811d8007e046e001f80998007e0192001f826f8007e10d2001f82f28007e0e9e001f835e8007e0182001f826b8007e09d6001f81108007e03d2087a8009c192c002704f50009c1414002704530009c105c0027041d0009c12c4002704cf0009c1364002704a10009c0ebc002704a90009c138c002700010009c12fc0027048d0009c20ac002702fd0009c0fe4002702fb0009c0eb4002703830009c119c002703810009c136c002704d30009c132c002704c50009c13bc002704830009c001c0027007d0009c0d1c0027080b0009c129c002704390009c2054002703c10009c2164002708cf0009c210c106d0001817e8000610b20001820b8000607f20001800380006058a000182b38000608de0001803e80006068e0001817d80006075a0001820e800060c960001827a800060a0a00018229800060706000182338000607020001826d8000609a60001840580006094e0001821c800060996000182628000609de0001840a8000600060001822c8000605660001825880006099e0001826c800060942000181d78000609520001824f8000607aa000184678000605c6000182438000600260001816c80006003e0001840f80006100a0001803480006085a000180d2800060892000184508000600a2000183eb80006091a0001824480006107a000182218000609ce000180fd8000610920001823d8000607e2000181f98000607da000181438000605960001801480006015e0001816e800060c060001803880006019600018287800060d4a000182df80006001a00018000801ce077e007381b1801ce094a007383e1801ce10ae0073812c801ce045600738249818ea00e3048d0038c192c00e304f50038c141400e304530038c0e0c00e304670038c0e0400e304db0038c233c00e305df0038c17ec00e306bd0038c0dfc00e3029702c5401a60c960069827a801a60a0a0069803e801a6068e0069817d801a60942006981e0801a610b20069820b801a6083a00698258801a6099e0069826c801a6075e00698254801a609c600698279801a605fa006981fc801a6075a00698467801a606e60069835d801a6104a06ca8028c004c00a302d90028c105c00a308590028c127c00a300030028c121c00a302fd0028c0fe400a300070028c0b1400a305670028c192c00a304f50028c141400a304530028c0e0c00a304670028c0e0400a304590028c107400a304b10028c133c00a303d50028c10b400a304490028c228400a307d70028c122400a3083d0028c07e400a301fb0028c07dc00a303e90028c212400a302870028c152c00a302cb0028c0a7c00a3043b0028c1a4c00a304690028c225c00a306910028c08c40b2d0013820b8004e10b20013824f8004e0006001382438004e05fa001381fc8004e000e001381628004e0ace0013817d8004e075a0013820e8004e0c960013827a8004e0a0a001382298004e0706001382338004e07020013826d8004e09a6001382658004e098a001382778004e00fa001381a38004e102a0013822c8004e0566001382508004e0782001382588004e099e0013826c8004e075e001382548004e09c6001382798004e09ca001382818004e07aa001384678004e00a2001381768004e00aa0013825c8004e034a0013811e8004e0892001383088004e1142001382468004e003e001383eb8004e09120013841e8004e0f9a001380f88004e03f6001380fb8004e012e001380648004e050e001381758004e00d2001382f28004e0bbe001380cd8004e09ee001383348004e10de001380388004e09ce001382368004e07d200138009801ce0a96007382eb801ce0a6200738161801ce00ea0073803c801ce06b60073827e801ce081a05908038c105c00e3041d0038c12c400e302fd0038c0f5400e302b70038c02bc00e304430038c135c00e3047b0038c094c00e3028d0038c106c0ab5) (ReplayFast.packedGroup 3 0x3d50003c17dc000f00010003c1164000f042d0003c0694000f07f50003c018c000f08410003c0b64000f023b0003c004c000f04c50003c13bc000f04c30003c129c000d0013803e8004e09420013824f8004e0c960013820e8004e082e001382658004e099a001382698004e09b60013826e8004e07020013843a8004e08ce001380998004e111608e88003c0acc000f02fb0003c0eb4000f02fd0003c0fe4000f04170003c214c000f007d0003c2014000f06bf0003c1074000f04b10003c133c000f04d90003c1284000f03af0003c12a4000f03c10003c2164000f08cf0003c192c000f063f0003c010c000f00990003c1a94000f01cb0003c1704000f05b10003c0e0c000f083b0428400060006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51817e8014607f2005181d680146119e005183258014608ce0051825c80146104a06e28014c233c005303430014c12dc0053089f0014c136c09a5001f84708007e107603428003c0acc000f02fb0003c0eb4000f02fd0003c0fe4000f04170003c214c000f007d0003c2014000f06bf0003c0b14000f049f0003c000c000f08590003c1f54000f) (ReplayFast.packedGroup 1 0x5180008014605660051817d801460942005181e08014610b20051820b80146083a0051825880146099e0051826c80146075e005182548014609c6005182798014600fa))))
def a12 : List (Nat × Nat) := [(0,0x1b20d283f80fc011), (3,0x3641a507f033c18209e01800b4040011), (9,0x5f90d906941fc0e006603200bc050016808002200e), (15,0x38183f81c80ce05701c80de064), (20,0x1c0c34a0fe067030415c06e027008003e011), (40,0x1bb83641a507f03380a0030014008002200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4170003c1074000f04cd0003c1314000f04ef0003c1174000f04a70003c001c005f03d50017c2164005f049f0017c000c005f07d50017c17dc005f04410017c228c005f02150017c0cf4005f021b0017c0cec005f002d0017c0b14005f00010017c1164005f02b30017c1284005f03c10017c0ebc005f064b0017c0694005f07f50017c019c005f03450017c00d4005f088b0017c0d04005f023b0017c2044005f00170017c0cfc005f01330017c04dc005f01cf0017c1694005f05a30017c1c6c005f070d0017c0e14005f01550017c0234005f04370017c23ac005f02ad02b44004e005a001380038004e05fa001381ea8004e10b20013824f8004e00060013820b8004e0faa001382fb8004e07f2001382208004e11460013810a8004e0436001381628004e00020013822c8004e083a001382588004e099e0013826c8004e0942001381d78004e0952001382718004e119e001383258004e005e001380d28004e0fea001380338004e047600138009800f6006a003d81c0800f609b6003d8269800f6114e003d81c1800f60d1a04be801ac119c006b077f025e4004e00020013817d8004e0942001381e08004e093e0013842c8004e05fa001381fc8004e075a001384678004e0c960013820e8004e00260035821c800d6094e00358405800d608ee00358269800d609660035826d800d6070200358233800d6070600358445800d6107600358474800d6039e07088009c0004002702b30009c0bec002704a10009c0f04002708590009c105c0027041d0009c12c4002704cf0009c1364002703af0009c12a4002704e30009c13cc0027049f0009c0bf4002703f90009c0eb4002708cf0009c004c006b04c5001ac13bc006b04c3001ac1c7c006b04a7001ac04cc006b0099001ac00cc006b0383001ac12fc006b0467001ac0e04006b04db001ac21a4006b04d3001ac1344006b04d7001ac221c006b06970455400ce05f600338250800ce07820033842c800ce0c9600338280800ce05fa003381ea800ce119e0033820b800ce107608028017c11bc005f02c50017c0004005f00030017c0acc005f02fb0017c1284005f03c10017c0ebc005f007d0017c127c005f08590017c192c005f05010017c0eb4005f02fd0017c0fe4005f04170017c214c005f03d50017c233c005f076f0017c0144005f03830017c007c005f00690017c134c005f04b30017c1354005f04db0017c1e44005f03810017c12dc005f07810017c0264005f00ff0017c0714005f086d0017c21d4005f088b0017c04b4005f0245040f400b6000e002d817e800b607aa002d842c800b6093e002d8001800b6082e002d83ea800b60bee002d81fc800b60882002d8451800b6042a002d810d800b60002002d8159800b6083a002d8258800b6099e002d826c800b60942002d81d7800b60952002d803e800b605f6002d81d6800b610a6002d8325800b605b2002d840f800b600ce002d847c800b6001a002d83b7800b6001e002d8089800b600de002d825b800b608ce002d826d800b60706002d8445800b609a608b28007c0bec001f03ad0007c0bf4001f03f90007c105c001f08530007c0acc001f007d0007c0034001f076f0007c0f54001f08590007c127c001f07d50007c1164001f02d90007c1fb4001f02ed0007c0b14001f05670007c11bc001f05f70007c1074001f04b10007c133c001f04d90007c1284001f03af0007c12a4001f04e30007c0f04001f064b0007c1404001f08cf0007c0d3c001f03590007c0db4001f04bf0007c12f4001f00750007c1e44001f010d0007c0444001f01c50007c0d9c001f035f0007c1c24001f02750007c0a04001f088d0007c09ec001f04ff0007c0de4001f01a10007c171c001f06a10007c06340dd9000d846580d12000f02fd0003c2164000f04170003c0fe4000f02c50003c159c000f049f0003c000c000f07d50003c0f54000f05f70003c0004000f04590003c0acc000f007d0003c2014000f00070006c1d04001b00710006c0b64001b07ed0006c0bb4001b000d0007c218c001f03430007c232c001f04d30007c0434001f01110007c0d14001f04b50007c1374001f02750007c0a04001f027b0007c117c001f043b0007c07f4001f02890007c081c001f02590234400360566000d817d80036075a000d817e8003607f2000d820b8003610a6000d803e800360d7e000d8237800360942000d81e080036075e000d846780036083a000d8039800360b82000d82d88003600c2000d803c80036094e000d831b80036001e000d804c80032001f064b0007c1074001f002d0007c00bc001f084d0007c00d4001f003d029440036086e000d8007800360066000d82dc800360a46000d80068160200f302b3003cc0bec00f303ad003cc0bf400f303f9003cc105c00f30853003cc01f400f306bf003cc128400f303af003cc216400f3041d003cc130c00f3080b003cc125c00f304ef003cc134c00f30113003cc136c00f30381003cc119c00f308e7003cc239400f30877025e401de075a00778045801de00ee007982dc801e6001a007981ce801e6070e0079828f8160200c302fb0030c0eb400c308cf0030c192c00c305db0030c175400c300770030c01d400c300790030c0e3c00c3084d0030c01840a590073817d801ce075a00738467801ce0c9600738021801ce0136007382ed801ce0baa00738045801ce00ee0073803a801ce00f2007382dc801ce109a007381c4801ce00c2052c8038c000400e300070038c1d0400e302b30038c0bec00e303ad0038c0bf400e303f90038c105c00e308530038c01f400e308050038c1afc00e3046f0038c128400e303c10038c0ebc00e308590038c233c00e3064b0038c014400e303830038c007c00e300290038c01a400e304d30038c136c00e303810038c01c400e7018f0039c1dac00e700430039c026c00e705a50039c022c0bb500718250801c6075e0071803e801c60ec2007180218072a00d302fd0034c0fe400d302fb0034c0eb400d308cf0034c229c10c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x13826d8004e0702001382338004e05f6001381d68004e082e0013820e8004e099a001382628004e09de0013822e8004e094e001380038004e0e260013824f8004e00060013842c8004e0faa001381ea8004e0bee0013822c8004e0566001382508004e075e001384678004e0c9600138009800b6085a002d83fa800b600c6002d81a0800b6047a002d811d800b6068a002d801a800b61116002d819f800b61022002d8005800b60266002d809a800b61182002d8357800b60b46002d80e5800b60dea002d81c8800b6002a002d810d800b6086e002d8236800b60676002d81c5800b6056e002d8091800b60162050c8009c0bf4002703f90009c01f4002708630009c134c002704db0009c0e04002702fb0009c0eb4002704170009c1074002704cd0009c1314002704ef0009c1174002704a70009c0004002702b30009c1284002703c10009c0ebc002708590009c214c002703430009c1e04002707530009c2334002700fb03574001e0002000781598001e05f6000782508001e0782000781d78001e00fa0007842c8001e075a0007817e8001e07f20007820b8001e10a60007820e8001e005a000780098001e10c6000782668001e08ba000782698001e098a000782538001e09b6000782778001e070200078003800be0686002f83c0800be0ea6002f8466800be01f6063e8003c0bf4000f03f90003c01f4000f00130003c218c000f04d30003c136c000f03810003c119c000f02fb0003c0eb4000f) (ReplayFast.packedGroup 0 0x4e05fa001381fc8004e00fa001384318004e09a6))))
def a13 : List (Nat × Nat) := [(3,0xd906941fc0c101800b4040011), (6,0x1c00ce05702400a202e), (7,0x6c834a0f107003381820ba05b01fc0c005e02880c005a011), (9,0x1b20d283f818205001800b8040011), (25,0xe065540d9069425c0fe01800bc05a00e), (26,0xd620fe07001c80be054), (48,0x34a12e03701900a203001780b402e00e), (52,0x381988834a0fe0570140040011), (57,0x69423e06e032014406002f016808002200e), (59,0x88014406002f01680ac050025010005c02200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76f0046c127c011b00030046c1f54011b03d50046c17dc011b05010046c233c011b07ef0046c13bc011b008d0047c2014011f08d70047c10fc011f07e30047c1dec011f009b0047c03fc0ed1008d8000802360942008d81d7802360106008d803e8023600f2008d8045802360706008d80348023609a6008d826d802360f02008d820b802360c96008d817d80236075a008d817e8023607f2008d81e08023610b2008d820e802360962008d82678023609b2008d82548023609c6008d8279802360102008d84128023610a6008d8159802360026008d83b780236093e008d8001802360faa008d81ea802360bee008d83e4802360992008d827880236119e008d8220802361146008d810d80236042a008d83bd802360966008d826a802360132008d80e2802360e12008d844480236103e088a8045c105c0117064b0045c0bec011703ad0045c0bf4011703f90045c1284011703c10045c21640117041d0045c12c4011704cf0045c1364011703af0045c12a4011704e30045c13cc0117007d0045c01e4011700830045c0204011708250045c214c011702b30045c004c0117076f0045c127c011700030045c1f54011703d50045c17dc011708cf0045c119c011700510045c1db4011703810045c2014011704db0045c1104011704d30045c228c011706b30045c02640ef9008380098020e000e0083824f8020e00060083842c8020e082e008383ea8020e05fa008381ea8020e0bee008380008020e05660083817d8020e0942008381e08020e083a008382588020e099e0083826c8020e075e008382548020e09c6008382798020e00fa008381fc8020e119e008383258020e085a008380318020e047a008380418022e1076008b834b8022e02b6008b80ac8022e0706008b825f8022e110e008b83208022e08ce008b83468022e0702008b826d8022e09a6008b84528022e100a008b83c98220a010700030041c2164010702fd0041c0fe40107042d0041c018c0107023b0041c0f54010704590041c127c010704170041c1f54010705f70041c1fd4010700790041c004c010700070041c0004010702fb0041c1284010703c10041c1074010704b10041c133c010704d90041c0ebc010704a90041c138c010704f30041c01f4010703ad0041c233c010700830045c132c0117080b0045c229c0117067f0045c1314011704a70045c0e0c011704bf0045c13bc011704390045c189c011707590045c119c0117068d0045c0264011703810045c008c0117088704344020e00060083842c8020e05fa008381fc8020e085a008380318020e0476008381ea8020e08b20083824f8020e082e008383ea8020e0bee008383fa8020e00f2008380098020e0002008381598020e05f6008382508020e0782008381d78020e00fa008383258020e09a60083826d8020e096a0083826e8020e0702008382338020e006a008384458020e11d2008380998020e039e008384718020e0f260083838681a72010304170040c1074010304b10040c133c010304d90040c12e4010304b70040c119c010304db0040c0e0c010304d30034401e6002600798003801e6093e00798001801e610b20079820b801e60faa00798000801e608b200798159801e6083a00798258801e6099e0079826c801e60942007981d7801e609520079803e801e605f6007981d6801e605fa007981fc801e610a6007981ea801e60c960079816c801e60fda00798176801e6085a007983b7801e6005e0079847c801e600b60079825c801e6096e007981b6801e600e200798233801e609b600798402801e6070600798445801e609a608b2802dc0bec00b703ad002dc0bf400b703f9002dc105c00b70853002dc0acc00b70859002dc0f5400b7049f002dc1f5400b70459002dc0b6400b707ed002dc10b400b7076f002dc0bb400b705f7002dc107400b704b1002dc133c00b704d9002dc128400b703af002dc12a400b704e3002dc0f0400b7064b002dc140400b708cf002dc044c00b7010d002dc044400b704bf002dc0cdc00b70367002dc0d7c00b7042f002dc09fc00b70329002dc0a0400b702e7002dc100c00b70433002dc09c400b704fb002dc104c00b7040f002dc10ec00b70377002dc016c00f30183003cc083c00f3054d003cc175400f30515003cc15e400f30267003cc1ec400f302d1003cc215400f30233003cc110c00f3025702bf400be05f6002f81d6800be05fa002f81fc800be082e002f8429800be0566002f8001800be10b2002f81ea800be093e002f83ea800be08b2002f816c800be0fda002f8216800be0ede002f8176800be00fa002f8467800be103e002f8402800be005e00798038801e6021a00798199801e609ba0079842e801e6085e00798269801e607020079844c80c9a00e304170038c107400e304b10038c133c00e304d90038c12e400e300290038c0e0c08cd003d820b800f6083a003d8258800f6099e003d80f9800f6096e08968017c105c005f02fd0017c0f54005f043f0017c000c005f08590017c0fe4005f049f0017c1f54005f04590017c0b64005f07ed0017c10b4005f05f70017c10ac005f002d0017c00bc007b042f001ec09fc007b0281001ec100c007b056f001ec19a4007b0291001ec1fa40a7d002f819a800be022203308016c127c005b08590016c105c005b07d50016c0bf4005b03d50016c17dc005b04590016c0fe4005b002d0017c159c005f045b0017c0a04005f027b0017c117c005f043b0017c07f4005f02890017c081c0be9002d820b800b605fa002d81ea800b6087e002d824f800b610b2002d83ea800b60bee002d822c800b607f2002d813f800b60502002d8138800b60fca043a8009c001c0027049f0009c000c002708590009c105c002707d50009c0bf4002703d50009c17dc002704590009c0acc0027007d0009c0fe40027032b0009c004c005b02d90016c1fb4005b042d0016c0034005b03430016c10fc005b010d0016c0444005b03410016c0cfc005b027f0016c0a04005b02710016c1f940875) (ReplayFast.packedGroup 3 0x7803e8001e075a0007817e8001e07f2000784298001e119e000783258001e000e00138009801e600f2008380418022e0ede008b80408022e104a008b8045802360706008d80348023609a6008d826d802360f02008d80468023e0d0a008f82778023e0986008f82538023e0d06008f807d8023e01fe008f82dd8023e0c2a05a48046c0004011b04a10046c0ebc011b00830046c01f4011b00790046c022c011b03830046c01a4011b04d30046c136c011b07810046c0e04011b04170046c192c011b02fb0046c0eb4011b02fd0046c0fe4011b03c10046c2164011b041d0046c12c4011b04cf0046c1364011b04a90046c138c011b04f30046c0204011b08250046c214c011b02b30046c004c011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1383e48004e0992001382788004e002600798402801e60cf200798024801e6008a00798342801e6084600798253800ca002708cf0009c086c002702150009c12cc002708ad026a4001e0002000781598001e05f6000782508001e07820007842c8001e082e0007820e8001e0962000782678001e09b2000781d78001e0952000782718001e09e6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1381c18004e05fa001381ea8004e10b20013824f8004e00060013820b8004e0faa001382fb8004e07f2001380038004e057a001384518004e05660013817d8004e075a) (ReplayFast.packedGroup 0 0x1382698004e09b6001381c08004e08ce))))))
def a14 : List (Nat × Nat) := [(3,0x6c834a0fe06080c0040011), (9,0x31186c834a12e07f03040dc03001780a002200e), (22,0x1b20d283f81e20e106803341920c1), (23,0x3641a507f038418205101780b0040011), (30,0x34a0ce06603200a2011), (45,0xd906941e20e006081fc0a204f01800bc058011), (56,0x34a0fe067030415c06e027008003e011), (64,0xd283f819c0ae0280138040011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x453002ec10e400bb02b3002ec131400bb0679002ec0bf400bb03f9002ec0bec00bb03ad002ec13bc00bb04a1002ec0f0400bb03af002ec01f400bb049f002ec216400bb064b002ec140400bb08cf002ec017400f3074d003cc0b0400f30057003cc002c00f306a3003cc17c400f3046d003cc004400f303a1003cc0e6c00f30437003cc18cc00f3061b003cc036c00f300dd003cc065c00f300e1003cc1bcc00f304fb003cc198c00f30127003cc0ffc00f301b3003cc172400f300ef027f40176013e005d804c8017601ce005d8229801760872005d815e801760942005d81d780176093e005d842c801760c96005d82808017605fa005d81fc8017607aa005d820b80176058a005d803a80176002e005d82b3801760be2005d815580176073e005d80028017609ce005d823680176086e005d825280176040a005d81d2801760e62005d81568017603c6005d82848017602aa005d81e68017601ea005d82ab8017601e2005d8331801760c1a005d816e801760de6005d80cb8017601b205b6802dc000400b702b3002dc0bec00b704a1002dc0f0400b703af002dc01f400b70859002dc1b3c11990045804c8011605f6004581d680116083a0045817e8011607f20045840580116094e0045821c80116082e0045826580116098a00458277801160962004582678011609b2004581c08011609720045826d8011610ba0045826f8011609ae0045826880116008a005b833f8016e00ea005b800b8016e0be2005b81cf8016e000a005b82368016e086e005b81d28016e055a005b807681422008b04390022c233c008b00570022c002c008b06a30022c17c4008b046d0022c0044008b039b0022c10dc008b00d7030d4003e0872000f824f8003e10b2000f820b8003e0faa000f820e8003e0962000f82678003e09b2000f82508003e075e000f82548003e09c6000f84678003e08ce000f81c08003e0972000f826d8003e0d1e000f826b8003e09a2000f84568003e01fe000f80e28003e008a000f825f8003e00ba000f80078016a00bb0417002ec107400bb04b1002ec133c00bb04d9002ec128400bb03af002ec12a400bb068f002ec0bec00bb03c1002ec216400bb064b002ec140400bb08cf002ec172c00bb05d3002ec1dc400bb04ff002ec0ffc00bb04fb002ec0f2400bb00df002ec171c00bb01ab03764014e0222005382e58014e0ba6005383b88014e01aa0053827f8014e07fe04fa8027c105c009f041d0027c12c4009f04cf0027c1364009f04a10027c0ebc009f04a90027c138c009f04bf0027c119c009f03810027c0bec009f03c10027c2164009f064b0027c1404009f02d90027c172c009f05d30027c23b4009f07710027c0d9c009f04ff0027c090c009f03ff0027c137c009f00d5027d401160942004581d780116093e0045842c8011605fa004581ea80116082e0045840f80116048a00458124807ba003302fb000cc1284003303c1000cc216400330417000cc1074003304b1000cc133c003304d9000cc0ebc003304a9000cc138c003304f3000cc01f40033049f000cc0bf4003303f9000cc0eb40033064b000cc20ec00330825000cc0e0c003304bf000cc119c003301f5025c4004e000e0013815e8004e00060013817d8004e0942001381e08004e00fa0013824f8004e10b20013817e8004e07f2001381d68004e0c960013820e8004e082e001382698004e09b6001381c08004e08ce001381c18004e00260019841d80066003e001982668006603ea0019826280066068a001982778120a002704d30009c136c002703810009c119c002702fd0009c0f54002708590009c127c002700030009c105c002707d50009c17dc002703f90009c001c002702bd0009c228c002700010009c0acc002702fb0009c1284002703c10009c0ebc0027007d0009c0eb4002708530009c107400270013000cc13340033045d000cc1314003304a7000cc13bc003300d1000cc19e40033078d000cc0b640033021b000cc085400330345000cc0cec0033033d000cc07d400330245000cc092400330343000cc1e0400330341000cc0cfc00330753000cc233400330045000cc03ec003300190027c11b4009f02b70027c0e7c009f039b0027c04bc009f05f10027c0b14009f00110027c1d34009f04370027c0aa4009f005d0027c035c0a0d0019817d80066075a0019817e8006607f20019820b8006610a600198159800660ea60019822e80066094e001981d280066074e001982f880066001600198002800660e260019821b8006600f606188009c134c002704db0009c0e04002704670009c001c002702bd0009c000c002702b30009c1284002703af0009c01f40027049f0009c2164002702fb0009c0eb4002702fd0009c0fe4002704170009c214c00270013000cc1dbc003300190027c07d4009f04bd0027c014c009f004f039c4004e05fa001381ea8004e10b20013824f8004e00060013820b8004e0faa001382fb8004e07f2001380038004e057a001384518004e008a001383bd8004a008b04d30022c136c008b03810022c119c008b02fd0022c0f54008b08590022c127c008b00030022c105c008b07d50022c17dc008b03f90022c0af4008b08a30022c0004008b04a10022c0ebc008b00ff0022c0714008b0045003cc012400f304bd003cc07d400f3081f003cc12dc00f30781003cc0b6400f30245003cc092400f305d3003cc12d400f300d300e34012609a60049826d80126070200498233801260706004982298012605f600498250801260782004981d780126093e00498325801260efe0049844381c32008b04db0022c0e04008b04670022c0af4008b00010022c000c008b02b30022c0bec008b04a10022c0f04008b03af0022c01f4008b049f0022c2164008b03ad0022c0bf4008b03f90022c1f24008b04c90022c13c4008b08050022c23bc008b00490022c011400f3071d003cc12f400f30423003cc07d400f304a7003cc12dc00f308cd003cc0b6400f3010d003cc044400f304dd003cc00b40969) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x70007c0af4001f02fd0007c0fe4001f007d0007c0bec001f03ad0007c004c001f08610007c0acc001f04170007c1074001f04cb0007c1314001f04ef0007c1e34001f00190007c0f54001f08590007c127c001f07d50007c17dc001f08a30007c19e4001f02150007c086c001f080b0007c129c001f04390007c0004001f04a10007c0f04001f03af0007c192c001f05010007c233c001f000f002ec0e0c00bb00d1002ec12f400bb0453002ec22d400bb02d9002ec091400bb0249002ec03e400bb00e7002ec026400bb009f002ec03fc00bb01c5002ec011400bb005b002ec0d3400bb0357002ec0d9400bb035d002ec017400f30709003cc01e400f7067f003dc11c400f70075003dc005c00f705f1003dc0aac00f7039f003dc001400f704e7003dc11b400f70437003dc129400f70205003dc0e9400f70731003dc0ab400f701e3003dc142400f70155003dc0f3400f700f5003dc155c00f703bb003dc198c00f7060d003dc0b7400f706f3003dc050c00f700d902db401e608a60079821c801e605f600798250801e60782007981d7801e600fa0079824f801e610b200798325801e60a0200798467801e605820079802b801e6001600798351801e60be200798236801e60022007981d0801e607360079821b801e60c660079830d801e601b60079806e801e6029200798070801e60de60079827d801e60cc6007981dc801e60776007981ff801e60b92007980a7813fa00bb0099002ec03e400bb) (ReplayFast.packedGroup 0 0x7c000c001f))))
def a15 : List (Nat × Nat) := [(7,0x6c834a0fe0670304060011), (9,0x188c3641a507f0304060011), (12,0x1b20d283f81e20c105001bc0c002f), (34,0x358188834a12f07203381980c805d02d80dc05001800bc042011), (36,0x188c3641a50bf03f81820bf04f81fc0dc061), (39,0x6ee2aa06c834a14e07883801a206e030017809e00e), (41,0xe847033771b14aa814e07201b80c805e027812402200e), (45,0x6b12aa06c834a14e07f014009e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c5000bc024c002f013f000bc19a4002f0207000bc0f8c002f058f029f4004e05fa001381fc8004e00fa001384318004e09a60013826d8004e0702001382338004e07060013822e8004e094e0013817d8004e0942001381e08004e10b2001383258004e0a020013806b8004e01a60013806a8004e086e001383628004e09f6001381568004e01da0013801f8004e07fe001382858004e010a04fe8008c0bf4002303d50008c2164002303f90008c0af4002308a30008c01f4002308630008c134c002304db0008c0e04002304670008c0e0c002304530008c0bec002303ad0008c105c0023041d0008c1334002304c50008c13bc0023042b0008c1284002303af0008c233c002302dd0008c0e8c002301990008c11ac002304e70008c190c002307450008c0f8c002306690008c068c002307a70008c171c00230427025d4002605fa000981fc8002600fa000980078002610c6000982698002609b6000981c08002608ce0009817d80026075a0009820b80026083a0009826680026098a0009827780026093e000980018002610b2000983ea8002607aa000982fb8002600020009822c8002605660009825080026075e00098325800260012001181a180046085a001183fa8004600c6001181a08004605b20011811e80046068a0011844580046006a0011840880046026a001180e78004603960011802481a72001302fd0004c0fe40013007d0004c003c001308630004c134c001304db0004c0e04001302fb0004c0eb4001304170004c1074001304cd0004c1314001304ef0004c1174001304a70004c001c0013049f0004c000c001308590004c1f54001303d50004c17dc001300010004c0acc001304a10004c0f04001303af0004c214c001307530004c1b3c001300130004c2334001300fd0004c03ec001301cd0004c072c001304410004c228c0013021b0004c0854001300490004c0cec0013033d0004c0d140013081f0004c0914001302490004c0d040013033f0004c0044001307130004c021c001300910004c16f4001300050004c0024002f0437000bc11b4002f0037030c4004605ae001180358004600ca001182de80046002a001180088005e08da0017821b8005e0056062a8009c0b5c002700030009c0acc0027007d0009c0b640027010d0009c04440027000d0009c0d040027002d019f4003e000e000f80508003e102a000f82698003e09b6000f81c08003e08ce000f80078004e096e001380098005e004e001780178005e022604bc8009c0004002704a10009c0ebc002700070009c2054002704d30009c136c0027000f0009c1e04002704b70009c0e04002704670009c0bf4002703f90009c0bec002703ad0009c1fcc002704ef0009c130c002704a70009c0294002700a10009c006c0027049f0009c000c002708590009c105c002707d50009c0f54002705f70009c0acc002703c10009c1a0c00270013000bc0af4002f0025000bc19e4002f078d000bc0344002f08a3000bc12f4002f021b000bc0854002f0245000bc0924002f04b3000bc1354002f04dd000bc12d4002f0031000bc11b4002f03a3000bc0e6c002f0057000bc10dc002f0017002ec00fc00bb06f3002ec1f0400bb00d3002ec06340a250057802f818aa006303a50018c0eac006300170018c10dc0063005f0018c18ac00630031002bc12ec00af06f3002bc06ac00af00e903e34005e00fe06188009c001c0027001b0009c0284002700010009c1284002703af0009c2054002704d30009c136c0027000f0009c1e04002704b70009c0bec002703c10009c0bf4002703f90009c0eb4002707f30009c13bc002704c30009c129c002700a50009c1a0c002701cd0009c03ec002700fd0009c0e04002704670009c127c002700030009c2164002704170009c1f54002703d50009c17dc002708cf0009c20d4002708050009c1104002708a30009c086c002702150009c0124002704b30009c1354002704bd0009c207c002702450009c0924002704dd0009c12d400270013000bc11b4002f0015000bc16f4002f0005000bc10dc002f007f000bc00dc0c310013807d8004e0012001382de8004e00220013821b8004e0552001380158004e00be0013806b8141a001f00070007c2054001f04d30007c136c001f03810007c119c001f02fd0007c0fe4001f02fb0007c0eb4001f07f30007c13bc001f001b0007c127c001f00030007c2164001f04170007c1f54001f03d50007c17dc001f00010007c1164001f04a10007c0ebc001f064b0007c10b4001f07f50007c018c001f04dd0007c0b64001f023d0007c12f4001f088b0007c00d4001f04830007c2344001f08110007c1a74001f01cf00244001e093e000780018001e10b20007820b8001e0faa0007817e8001e07aa000782fb8001e08b2000781598001e083a000782588001e099e0007826c8001e0942000781d78001e0952000782718001e05f6000781e08001e00fa000783258001e0a02000781fc8001e075a000784678001e000e000f815e8003e1146000f80098003e0996000f84058003e10c2000f82628003e094e000f82778003e0cf2000f821c8003e0f1a000f810d8003e042a000f800c8003e001e001782168005e0fea001780fa8005e00ce0017811d8005e06ce0017825f8005e069e001781ac8005e05b2001781af8005e116a0017804c8005e013a001780568005e002e005783a68015e05820057802b801760016005d8351801760be2005d8236801760022005d81d0801760736005d821b801760d0e005d82d0801760552005d830d8017601ba005d81738017605de005d82a18017605a2005d82af813ea002f00bb000bc027c002f0099000bc10e4002f02fb000bc1284002f03c1000bc01f4002f0859000bc192c002f0501000bc233c002f02c5000bc01d4002f0017002ec17c400bb039f002ec001400bb046d002ec10dc00bb03a9002ec0e9400bb0731002ec0ab400bb0509002ec170c00bb02eb002ec0f3400bb0569002ec0b4c00bb02f3002ec165409fd) (ReplayFast.packedGroup 3 0x11822380046048a0011812480046067a001181a1800460f02001181a080046067e0011802d800460206001180e6800460202001183918004600260011800b800460b66001181d1800460332001180088006e08da001b83318006e0656001b81d48006e074a001b80d18006e010e05c2800bc01f4002f033f000bc1284002f03af000bc0bf4002f03f9000bc218c002f04d3000bc136c002f0781000bc0d0c002f02b3000bc105c002f041d000bc1334002f04c5000bc19e4002f03d5000bc2164002f02bd000bc228c002f0215000bc0cf4002f0027000bc0e04002f0467000bc0e0c002f0453000bc10ac002f049f000bc0bec002f02e7000bc01b4002f0197000bc1c4c002f0325000bc190c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x981d78002600fa000981fc80026075a0009846780026083a000980078002610c6000982668002608ba0009826980026098a000982538002609b60009827780026070200098233800260706000982298002600120011815e80046004e0011800e80046004a00118010800460cf2001183c68004601a20011845180046068a0011810a8004603ea) (ReplayFast.packedGroup 1 0x9800380026093e000980018002610b20009820b800260faa0009817e8002607aa000982fb800260002000981598002605f600098250800260782))))
def a16 : List (Nat × Nat) := [(3,0x3641a507f0304060011), (4,0x3641a507f03040dc011), (9,0x6c834a14f027813409204701d80b801c00c), (43,0x6701b80bc04f026812406e02f00b0038010007)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb81fc8002e07aa000b81d68002e119e000b83258002e05da000b84128002e1076000b834b8002e0706000b84108002e08ce000b81c08002e0972000b826d8002e09a6000b82658002e1016000b82628002e094e000b84038002e09de000b821c8002e0012000b82f28002e102e000b82f58002e000e000b83318002e0cfe000b805c8002e0182046c8004c0bf4001303f90004c0bec001303ad0004c105c0013041d0004c119c001303810004c136c001304d30004c132c001304c50004c13bc001308cf0004c032c001300c90004c1c94001306b30004c2014001302d900334001e091a0007833b8001e0bd60007805b8198a000b00010002c0bec000b04a10002c0f04000b064b0002c001c000b00090002c0014001700a10005c02940017015b0005c05640c8100058001800160012000581768001600c60005816c80016082e000583258001605f6000581d68001605fa000581fc800160942000581e08001610b20005820e800160962000582678001609b2000581d7800160952000582718001609e60005803e80016104a0005800380016093e000583ea8001607aa000582fb8001600020005822c8001605660005843180016099a0005822e8001606860005826980016098a00058253800160fea0005811e8001604760005826d8001609de000581a080016068a0005819f80016070200058241800160efe000582338001611160005840880016026a0005809d800160372000580e78001603960005834e80016088a000582278001604360005810a8001606760005819e80016001e0005800880016002a000582d9800160016000580028005e0e260017821b8005e058a001780438005e0126001783828005e055a001782b4823aa002b007d000ac0cec002b02fd000ac0fe4002b0863000ac134c002b04db000ac0e04002b0467000ac0e0c002b0453000ac0bb4002b02fb000ac1284002b03c1000ac0ebc002b049f000ac2164002b064b000ac1404002b08cf000ac0b44002b03c5000ac13ec002b03ff000ac13fc002b03cb000ac0f3c002b05ab000ac0bbc002b0187000ac0634002b0643000ac198c002b04bb000ac09b4002b0765000ac1efc002b055f000ac0cac002b02bf000ac10bc0a850011803e80046067a0011817e8004607f2001184318004609a60011826d80046070200118233800460706001181ea8004608b20011842c800460fea001181a08004605da00118325800460a020011820b8004605f6001181738004600da001181e180046050a00118389800460c1a0011817580046058a001183b28004610e608ea8007c0bf4001f03f90007c01f4001f08630007c134c001f04db0007c0e04001f04670007c0e0c001f04530007c0bec001f03ad0007c105c001f041d0007c1334001f04c50007c13bc001f04830007c1284001f03af0007c127c001f01230007c0484001f011d0007c1be4001f04e70007c11b4001f06630007c1b14001f03e30007c0054001f00390007c02fc0a21) (ReplayFast.packedGroup 3 0x4c30008c129c002304390008c00140023048d0008c029c002308cf0008c0bec002300330008c02640d29000f82618003e094e000f821c8003e091a000f80538003e05f6000f82508003e0782000f842c8003e119e000f833f8003e001e001181c180046116a0011804c80046019e06948007c19fc001f02b30007c01f4001f08590007c233c001f02fd0007c0bec001f06d70007c0024001f08050007c1794001f00670007c0224001f00950007c0b640dd5000b80028002e091a000b80538002e0002000b80018002e0566000b817d8002e0942000b81e08002e10b2000b820b8002e083a000b82588002e099e000b826c8002e075e000b82548002e09c6000b82798002e00fa000b824f8002e05fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1581ea80056119e0015832580056082e00158099800560086001580e0800560cba001584028005600ce001583088005605b20015811b8005604760015801a823a20023) (ReplayFast.packedGroup 0 0x15817e8005607f2001582168005600020015825080056075e))))
def a17 : List (Nat × Nat) := [(2,0x1b20d283f8182011), (3,0x1d04b4c14007a830010007501f00c0052020), (4,0x1bb834a141078839019e07f018008002200e), (5,0x3641a507f01bc05e011), (7,0xc445a60d906941e20cf06002000fe06e01780a0040011), (8,0x1c0cb4c1b20d285001fc08001780b4040011), (10,0xd6265f0d906942220fe078839019e080037008002200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1155 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1155 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1155 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1155 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1155 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1155 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1155 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1155 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1155 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1155 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1155 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1155 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1155 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1155 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1155 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1155 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1155 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1155 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1155 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1155 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1155 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1155 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1155 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1155 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1155 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1155 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1155 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1155 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1155 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1155 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1155 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1155 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1155 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1155 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1155 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1155 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1155 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1155 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1155 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1155 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1155 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1155 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1155 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1155 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1155 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1155 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1155 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1155 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1155 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1155 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1155 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1155 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1155 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1155 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1155 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1155 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1155 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1155 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1155 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1155 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1155 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1155 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1155 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1155 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1155 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1155 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 19, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1155 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4243) : outRef i%2≠0 → outRef i/2<1155 ∧ newAt (outRef i/2)=i := by
  by_cases he0_33 : i<2112
  · by_cases he0_16 : i<1024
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
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
        · by_cases he16_18 : i<1152
          · by_cases he16_17 : i<1088
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
          · by_cases he18_19 : i<1216
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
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
      · by_cases he24_28 : i<1792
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
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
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
  · by_cases he33_50 : i<3200
    · by_cases he33_41 : i<2624
      · by_cases he33_37 : i<2368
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
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
      · by_cases he41_45 : i<2880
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
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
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
    · by_cases he50_58 : i<3712
      · by_cases he50_54 : i<3456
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
      · by_cases he58_62 : i<3968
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4243 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4243 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4243 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4243 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4243 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4243 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4243 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4243 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4243 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4243 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4243 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4243 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4243 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4243 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4243 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4243 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4243 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4243 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 3, newAt (1152+i.val)<4243 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1155) : newAt i<4243 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
