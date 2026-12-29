import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3e4c2de0b305ea0b442d918bc2d715d02cf1778f763d905e904fc4ee04005b303fc5ad3d8857f02d04e8138406c147806a14743e60d0838c3d843e40dc437303dc36a0da40f40c2830b01840600c0005d0b10226014c05203b821d013c04e04d813404c00de02b40b002ac0440108040 else (if page < 2 then 0x1fd42ed0bb084a0b987f81fdc2e920a08271fd0fc53e9cf7c212c8483e98f6920a480704288092020fc33da07f91f2407401ccfba3e90f993e28f793d9c4460fd83f20fcc3fd101463b0fd06db0e585f30e4439417b8fa33e6037716d06fb0d385850d205821b6034a160c6981a5cf65 else 0x252cfe33f20f6d234470323106eb2318f8526e466e19cc87621cc95b24e86431900641192464b17e45f820c85fe20108033f6cfd63f40fc63df4f6b10704131078414107c4150e6482f0e6039c235482d3ec08cd0d4c352200035522fc7fc3ebc2ee0ba02e71fe82eb0ba882a0b947f6)) else (if page < 4 then 0x3560b6c355cd55354cda9369cda53644afd3548afc3540afb3538d4b2be8d4935d0ab535b8ab435b0d6b1418d4d2aa8ae52d6cae42a8caa12a78b682d84b5f2d78b1b2c58af12bb8aed2a48a902a3ca8d2a307921e4c79a1e507a024187a1241cfe53f28fac3e04fc91cd88e21c7871f else (if page < 5 then 0x2c0cb012af4eba2aecaba3ad0eb33a94cfc1e907a91eac7a51ea87ac1eb8d1237d4e4c3380ce83788de438ecce63780ced3798e3d339ce6338e8e7332e0cbc3724cb73718cb63978dc53990e5d3844d9831d0d9638e0d9538f8c5635e0e09382c68d3084d903704d8b3764dc22db8b6d else 0x2648996264c9982678dfb26509992680dfc2670dfa3d10995268499d267cf4337a8ef63d38dcc3740eed3ba8f38373ceeb3d24f45366cd9a367ced13cd4d9d3b40f3d3450f1632fcee931fcc7e3b38c813b34c803b30c2b30b8ec630c0eef3b20ee22f8ceb82dccb3e2cf0b3a3b50ecb))) else (if page < 9 then (if page < 7 then 0x1d847381c14676180c5bb1658531134049c109839f0d6431a0bc4001052410c02f40763a4ce943a54e983cb8e993cbcf553d58e8b39d8f2239e4f2539e0f4f3d64e6939acf4d3948f1a3954f1d3d1cf1c3d18f583900e423c44e41390cf143d08e293ce8df2261098325fc9822604980 else (if page < 8 then 0x1c486d418984bb174c5660f183c10edc3b60ea83a60f342870a182840a0827f09f427c09ec27809dc27509cc29709b826a27748f9207c711188ca6d133c28d37fc67a351c4df27ec9f227949da27609c0258c954253094124d892224388ee23908d2231c885218c83520548061f6c7c5 else 0x22cc83e20f483c20e081d207081b20608161fac7ea1f987e11f7c7101c3c70c1c207071c186d11b406ce1b246c31b046c01afc6ba1884620187c61e1860613184460e1834608181c5cf17385c917185c517005bc158c5621574557153c54e150c9df13349cf132c8fb131482113087ef)) else (if page < 10 then 0x2a88a9f2a28a7029b8a69299cb302ac8a9529a0a661a2c9a716e8814204c52f14084c9131c4c60dfc8d623507d70c5c8c022c08ac22ac8a919fc67e12f04b912dc4b60e5c36e0db43040e6c3930d5034903ec0f90380064018804a01180694025008400c9db272c9c923e08f723d48f2 else (if page < 11 then 0x36ccedc3d28d7d3b04ebf3cf8f3c3580d633abcd613ab4f363500d3f3cfcd3e3cdcf343168c573af8c593c38ebd3160f0d3af0f0b3898e223820e0634ecd3a34e4d3832f4b6932d4cb32d9cc9131f0af931c4c6f2bd8c433100a6f29b0c7729acc692cbcb262c8cb222c74b132ae4aa5 else 0x8ec6c44028a28289c82434f4e7b3bc4cf133c0d023bc8f29290ca452950a3938789b10880a46009c87d28e8bbb2b3cd3025ecd1a25dc97434806ef3630d3634ccdce347c2df1ecc06717343342bd033222e4e6e34d46a93890a9405d0bc927f046938f0e2b3a74a253b78db43b74f4c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2c94aa417d83371e30a302940a14386ce1c25bc96d2904baf3874a102d0423725b0d2525c8d242b4ccc13170925280000e1204e5a19a462710243ed1c4c84d0fdce18346c8232d00ecf158056b15b8333015ce4924a10052d5c9712968a262620d3228a86292a14a49288ca562688a63 else (if page < 14 then 0x24644b312c84b40cc43890e2c33d0cfd00b401d0061f807f3209500120990021b5471540007143ffc60418a86953ff86051a505683ff056a1754ffb3fd8ff73d4c98623f48fe227084521187f21b58696175c2980a64e901e348a83fd002f03389b63d5ce001fc48443a8cea93aa869f else 0x3c7c7772fa8f153324cc71e287852d34d443188f2b3184ce33774b0d2a007c01ef0e333c1cec33198c682a18ccd29f0c6729c8a842efcbed2a04da32f3c4a40c7001012a04a50c74896223888a0ca03260c8431f0c94017022008602240d000d49a4268c9a524a8929244891024b49ee)) else (if page < 16 then 0x2ef0eb02ef80c72c48adf36840be3ca0e83321cc3732a4ac43328bef1e08acd2b40d422d50e9f138cada2b70bbd2b6cb392d3c12819eca882ea409a29ccd872b74b532d60b562d0cac22b0cd1816a8bf204acd6836e8d653a18e822e2cc392b50aca341ce4a39bcef73424b493214e70 else (if page < 17 then 0x30c844928fc9d01deca5d030ce461fb809309e46f31bd844a03207e41a4044e1160729111c1d107c050a04741d50bcc20d08302101d181d30d7418005cc07e01dc096025c1780bc87471d2846e11cc46d11a811f048010f27f82f41af46f22b98f2c2b5cee82b00bae3994a971e04c3b else 0x123466a123c8ba2d4415e343c16c28a4a55278c9d428ac5362f38aa6053028809e810d259817d1b3428c060c2b82888a030a28a37346405c1f7083a2824a0c0a54a21286404d0c1cb0930f097e2b8834c3298a4f2874a13281ca012a245fc0acc59925e46e528d4e13334ccd53830a5c))) else (if page < 21 then (if page < 19 then 0x120842018c419e06a82e13080ceb34041572d40b9b194c15a2e54b7a215c42407a01e714f477f14fc27021f887c125426d126c991063043121b41b506281c606381b9079848706941be27206c21238f5c0bc048926e048b11f04351e6018912203e7191419507d8412105c9af213044d else (if page < 20 then 0x33383bd0e1c46008c06b022ecb8710d811037941a405e48fc1010e1007708822e7c2692ec86332490b850f4874921e8c1d337823919d027616f44231084154064493d06c46b3261c22e185066c110019406483d70640240109424109acdc839b04102614c2305b4d2b34dcdb6307c161 else 0x8543f93cec61a2df824f22046bc06cc4190f6c4293868ae139f04660f7c263065825a1d6018d306c755113c44514f84081d58d2d38c0ce527e4c2506e043009b019809888a6057c4321568c002ffcc0a33b0bc72b141a6106843e14d04680a003d3100c25011741a7119cc0322686b2)) else (if page < 22 then 0x296c2b728f4e2e0fa849e16409ae1da89b03fb0fed3fb84c01344d3c1e24dc00d948d32284a9c237cca232488dd2d94ed83b98f033c14c8c32b8b103b68cac3998f0a3958f123b6cf063c24e681644918220c9f5128c9f62fb840e096424e1cec7e21d3075e097890d229c47409541a2 else (if page < 23 then 0x2ff46ad0cb44a212841b412d43f81104ff83a88e2f3178e273c9cc5f2870651282043f2808a590b0c1652ee09902868d29287c2a905a83d00f3ca5707dc6301910a4004d40ac1d0cb442e0c965296096e25a49752934a4c08509232890213293864825a8e193488d2721649700f44f1e else 0x100e1ab02e41abc19306a445210601f10b6c1711ab83e11ad06340f8879012686b82e646b12e00b821d48cd41188a3c06c06b5)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1be848d0b44c5806241a2126cc8a3d0432220843002728e881c442cd1b8c6f13b84eb606946f802a8a831b94eaa059805a14082920abc24b095c7ce3b709c92e8c32610b8aa50fe800006dc2da0cac3fb1b806e706ac3ff0628b9c22582e205b817039c84a01b9823f059cf8312884a1 else (if page < 2 then 0x1edc7e136d83aa09d4e61234487412e866e131c89a363819a2ab4c68271c17124d489d119c9b72ef83dc0204c781beca641be46581340448128c9362a60e1112a49333e3108b19588cb3e500c62aa04612a00e073754eb43ea8d7619704e419544553bb0453071804e2af4174122c77a else 0x120108b422d08b2ab01cf121d08b10801cb422cafc422c83220ad08b37344d631e4674422d08b1108b2e3cacf01422d08b422d08b422d08b422d08b2a281510664432111108b422d08b422d08b003d08b3c6908b242d08b422d08b422d08b0a0c8bc422d08b1ed4e6721d49e727a0a5e)) else (if page < 4 then 0x422d08b422cc3e422cc38422d08b422d08b422d08b422d08b422c9d2422d08b3120a5b422c28d208108b422d08b073508b422d08b422d08b422cda219f46f00680b6b1bcd08b277108b0690ad421a0877422cfbc39ecd64422c7e5422c459057508b05909cb219c9341f5c486422d08b else (if page < 5 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422c8ae422d08b422d08b422c426422d08b422d08b422d08b422c0ca422c9c8422c9d1422d08b422d08b422d08b422d08b422d08b422d08b else 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b27acc700a7108b422d08b422d08b422d08b422d08b422d08b09dd08b422d08b422d08b422d08b06c508b422d08b422c1a3422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b))) else (if page < 9 then (if page < 7 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else (if page < 8 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422c6f4422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b)) else (if page < 10 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else (if page < 11 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else (if page < 14 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b)) else (if page < 16 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else (if page < 17 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b))) else (if page < 21 then (if page < 19 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else (if page < 20 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b)) else (if page < 22 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else (if page < 23 then 0x422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422d08b else 0x422d08b1b8908b422d08b422d08b422d08b422d08b422d08b422d08b422d08b422c6e1422d08b422d08b422d08b422d08b422d08b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x133095f102080c402304062029008f102080c405b0406202d008f101880bc023c4082031017c101880bc0230406202f014e202f0168046080c405e02d97847e5e1118203d01880b7d016809401be80b4056025d602f015802f580ec05e02bec05e02b005f602f01680ae521118203901880a710148094013c80c4052025e4052027012ee02f013801f380bc052027bc052027003ee02f014809f0810404201f8202100f80660808403e01d8f8446080fc04201ffc07601f00ddb01d807c037d807c03600bb601f00e806fb00f8074037f00e806c017f80dc03e017ae03700f805eb807c02e007dc03e017003d700f806402ff00c805c00f840a2021008d1027804401f3c03e00f003de01f007801e7807c01e00bbc03e011007de011007801fe011007801e8813402200d9a02d00880366807402200d9a011006802e881240220099202900c8026480a402200992019004801e48044012007c8044012007,0xaed0ad70aa90a7b0a4d0a1f09f109c309950967093a090c08f608e008b208850858082a07fc07cf07a2078c075e0731070406d706aa067c064f062205f405c6059805820554052704f904cc049e04710445041803ea03bc038f03610335030702d902ab027e0250022301f601ca019c016e0140011200e400b60088005a002c0000) else (if page < 2 then (0x30814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781368813c09a049a785069e12fa7847f881bc0a204fc205f028813e9a12fa68447081740a204da204f026812f5813c09600bd604f026812ed813c09a04ba4850692111c205902881268813c092047ce04f023801eb813c08e007a084ee8212fa084b682129a0847e82111a0020008203e01e00e0060020fe03f017807ff01b80bc03ff80ec05e01ffc07603700fff02080fc03ffc08203f017c101f80bc03f0407e03b01bfd02080f403bf408203d016c101e80b403b0407a03b00ec101e80ec05b3b097cec25bd80cc05601bf4076033015c081e4082039f204101c8067c8104072029820390148066080e406a029f204101c80de080e406e0198203901b80a7c80e406e0358203901b80d66e111,0xa320a0409d609a8097a094c091e08f008c20894086608380822080c07f607c8079a0784076e0740071206e406b606880672065c062e060005d205a4058e05780562054c0536052004bc048e04610434040703d903ab037d034f032102f302c5029702690253023d021001e301b401860158012a00fc00ce00a00072004400160000) else (0x1fc0fa07b035de42c3790a0de42230207903b8167c81dc0ea039fe077033815fc81dc0ce037fe07903b815eea125f503e81e40ebe207102880c7c4102071018f882040e2051f103881bc0a3e208103881bfc40e206f034ff037813c05fbc0ce04f017ef035813c05fc40de067017f103781ac05ff40da04d016f1036813405bf40da06b026f103681ac05be40e2069024f9034819c093610a7d8429b610a4d842836108fd84223fc0be05700fdf02b813c03ffc0be05b00fdf02d813c03ffc0c205f00fe102f813c03f840ba04d00efd030817409b740b604d00ee102e816c03bf40c205d02de102e816c09b59099c081e40c2059f2059024806708164092019f206102c8127081640ae019f206102c815f081640ae049a884cf881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204da204d02480478814409a049,0xa690a3b0a250a0f09f909ca099c096e0940091208fc08cd089e086f0840081107e207b307850757072906fb06cd069f06710643061505e705b905a3058d05770561054b0535050704d904ab047d044f042103f303c503970369033b030d02f702c8029a026c023e021001e201b4019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x7682c415a0a5b1056829411b7a0b10568297b415a0ab052d882b41560a5bf05d82bc157d60bb05682afac15e0ad055f883a41620a9e90548294113d20b90548296e41520a5044f482c41520a5b10548294113720b10548297a41520a7052d4829c14a089b1054829c14b7e0b7057829f9c1520a7043f382dc1520a7b7054829c10fce0af054829edc15e0a9053f282a414a025e505682a414b6e09904b821e8412208d044d0824411e08d9104782341139e0af047821f3c13e08f043e7824411e087cd056827411b9a0ad04882373413a091046d6827412208dcd05682341179a091046822f24152091044e48264122089a904c8244113920a9044821f24132089043d48264112087c9048822410f52091044821e040f2061020c081f40c20418103e81c40830207f0308106040fe079020c081fc0f20618103f81f40830207f03e8186fe161bf8506fe12fbf847efa141fa07b03a80f7e81ec0ea05df606b02d80efe81ec0b603b,0xb3f0b100ae10ab20a830a540a2509f609c709980969093a090b08dc08ad087e084f082007f107c2079307640735070606d706a80679064a061b05ec05bd058e055f0530050104d204a304740445041603e703b80389035a032b02fc02cd029e026f0240021101e201b3018401550126011000fa00e400ce00b8008a005c002e0000) else (if page < 5 then (0x1d20c906282272418e0c5044eb833c18e087e706b833c18fae0c9063821f3c1920c7043f3833c1920c7d7067832418fca0cd0648316000c105f02f01700b00506082f4142041c105e82c4083820bd05c81070417e0a1020e082fc162041c105f82e4083820bf05e81070417e0bd050e082fc17a0b1c105f82f4173fe0bf057827ffc17e0b704fff82fc16e0afff05f82ec15ffe0bf05d82defc1760b704fdf82ec16e0afff06082fc13ffe0c105f82bffc1820bf05be082fc16e09fff06082fc177820bf05d82de020fd06082f7f417a0ad04efe830417a09dfd06082f415b820bd0568277f417a0bb056de82ec15a09dfd06082f4177820bd05d82b7fc1f60bf05de082fc17a0bbbf05e82ec167f20c105c82a7041720a904cfc82e416e0a9f906082e416f820b905b82a7fc1ee0bf05bfb82fc16e097bf05b82cc14f7e0b905b82cefc1760b7059db82d4166033f106082c4123e20c105882a7c41820b1056f882c415a0a9f106082c415fe20ed05882b7b415a0a5046de82b414a08d,0xbe90bba0b8b0b5c0b2d0afe0acf0aa00a710a4209eb09bc098d095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1e20d105881c6020f105881c7c41d20b1038f883a41a20718083c41d20718083c41d20b1f107682c40e3e20ed06881c6020f107681c6020f107682c7c41da0e9038f883b41d20b18083c41da0e9f107782c40e30107883bc0e3e20ef07481c7c41de0ed038f883bc1da0e9f1077833c15ffe0f1077833e020fd07883b7c41da0cd056fe83c41da0adfd07883b419be20ed0728337f41e20ed072f883b41d60adf107683ac19bfa0f107683ae020f907883a7e41d20c9054f883a41920a9f907883a4153f20f10748327e41e20e9072f883a41ce0a9f1074839c193f20f1074839f841ba0d9050f0837c1ba0d9e106e833413bfa0e106e8337e41b20c904cf08364192099f90708364193f20d906b8267e41b20d7064f083641ae099e106c835c193e20d10648247c41a20cd048f8834419a0c9f1068833c123e20e1068833fc41a20cf064f8834419e0cdcf065831c11fbe0cf065831f7419a0c5046f5833c19608beb066832c1179e0cd065822fac19e0cd065f883a41a20c9,0xbc90b9a0b6a0b3b0b0c0adc0aac0a7d0a4e0a1e09ee09bf099009600931090108d208a308740845081607e607b707880759072a06fb06cc069d066e063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x5f80fef407b72039b1018d680b6ac05752029a7013d1808e840433e01f9d00ecc80665c02f220118f007c680362c0171200987003c041e20e1060c041f20e1060c041fa0e1060c041fa0f1060c041fa0f1070c041fe0f1060c041fe0f1070c041fe0f9078c041fe0fd078ff83ec1ee0bffd07a83b417bfa0f50768376020fd07a82f6020fd07a8377f41f60f505efe83ec1ea0ed8083f41f60f5fd07d83ac177fe0fd07d82effc1fa0fb075fc83d41d20b9f907a83a41b30107c83d41730107c83d41b30107c83d41d3f20f707a8367e41ee0f5074c041f20f707afb839c1ae0b7ff07b835c16ffe0f7073835fe41ee0d705bfc83dc1ce0b7ff07c83dc1affe0f907b839ff41ea0e505afe83e41ea0e58003c41dc0ec07403401610007883b81d80e806801c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070,0xadf0aca0ab50aa00a8b0a760a610a4c0a370a220a0d09f809e309ce09b909a4098f097a09650950093b090b08db08ab087b084b081b07eb07bb078b075c072d06fe06ce069e066f0640061005e105b205830554052504f504c5049504660437040703d803a9037a034b031c02ed02be028f0260020901b2015b010500ae00570000) else (if page < 8 then (0xba05180ead8146036ae05180bab805c023ac05180b2a0146028fc04f01f003dc009e030007b3013c04c00f64027809001eae04f00b803d5009e014007a8c13c01efe04801f8021f809003e0042400e6010e004801800212005500867024009c010cc0480130021900900240042e812003a0085b024006c010ae04800b80215809001600428c1200109001180427812001e0087e02140f9c00850306602140997408501d57021405d4608585011c80214021b30596cc065a505269404901040ff81fff40fbf607bf903cfb81dfbc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb2059d702be881473c09f9a04dcb025e481271c08f8a045,0x7dc07ba0798077607540732071006e106b206830654062505f605d405a5057605540525050304d404a504760447041803e903ba0398037603470325030302e102bf029d028802730251023b0225020f01f901e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1fc07e02aff03380fc04efc06701f009df00ce03c013b8019c0600277f03300fc04cfc06601f0099f00cc03c01338019806002667033009c04cfe06401f8091f80c803e01238019006002467032009c048cc0640130091fc0ba03f00ebf017407c01d7002e80c003ace05d0138075980ba02600eb2017404801d7f02d80fc036fc05b01f006df00b603c00db8016c06001b5b015406d9c0b602700db3016c04c01b6402d8090036ba05b00e806dfc0ae03f00bbf015c07c0177c02b80f002eae03980bb8015c06001757015405d9c0ae02700bb3015c04c0176402b809002eba05700e805d6c0ae01b00bbf815807e0167e02b00f802ce005601800599c0ac02700b33015804c0165d02b007402cae05600b8059fc0a803f00a3f015007c0147002a00c0028c80540120051740a801d00a2d81500360145702a005c028fc05181f3f00f8023f805181e39808f80146060e0030008f3014604ccc026008f20146048,0xb090ae70ab80a890a5a0a2b09fc09cd099e096f0940091108e208b308840855082607f707c80799076a073b070c06dd06ae067f065d062e05ff05d005a105720543051404f204c304a104720443041403e503b603870358032902fa02cb029c026d023e020f01e001b1018201530124010200e000be00aa00880066004400220000))) else (if page < 10 then (0xa7047821e5c11e0878f044821f1410b4a0858d042c482168c117460878b043c582161c10bcc067dc0e7ec0d602bf606b025ef035812f7819c04fd40ca025d6023ce023ca023ba05b00dfb02e816ef81740b7dc0ae047b205700bf702c815fa8156e8156d8156b8157d01a80cf901a80cf3011d60239c0472808ee80f403b7403a01bf403a01bb201900bd500eea01daa019d40332c03600bac03600bd80340171c02e0079c02e0078e009003ce009003c6007e2c703e046efd6069dfe07e01f80f9fc0f803f01e3f01f007c03c7f03800fc060fc07001f00c1f00e003c0183800e6060,0x71806f606d406b2069d06880673065e06490634061f060a05f505e105cd05ac058b056a054905280514050004ec04cb04aa0489046804470426041203fe03ea03d603b6039603830370035d034a0329030802e802c702b302a0028c027902580238021901f801d801b701970184016c0154013c010d00de00af0080005100220000) else (if page < 11 then (0x1da0eb055f683ac197f60ed075f3831c14fee0e7063f4839c18fee0e9073f783a41cfca0c5052fa839414bea0e5062f4839414bd20e5062fa83a41cbd60a3e7051f5839f94147d60e5e7072fb835c12fae0c704bfb835c18fbe0d704bfb837c1afbe0d7063ec835c12fee0d906bec835c18fbe0d906bfa82f416bea0b905afa82d41677a0b5059d9828eac1474e0a3a5051ee82f413b7a09d046ee828413b7a0a104ed0827411b4209d04dec82e4133b2099044ec8284133720a104cd08264113b209904bd0826412f6a0859d042da82666410b3a099cb04d822f2c11e08bab047822e6c11e08bcb046822e3c11a08bc7053821f1c11e087,0x7bd079b077907570735071306f106cf06ad068b066906470625060305e105cc05b705a2058d057805630541051f04fd04db04b90497047504530431040f03ed03cb03a903870372035d03480333031102ef02cd02ab0289026702450223020101df01bd019b01790164014f013a0125011000ee00cc00aa00880066004400220000) else (0xaa804f00f803ed80b405601b740381e7828813e08f04257828813e08f04257f06601332018a0a38003fc1dc0de065831c17dc20df067f0837c13fbe0cf04fc001c20de0668324141fe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488213f01f00f507202d3e01ea0e405a01d2aa007c02200fe105a028413e084aa800a003700338198071028f082d014209104277034019e0ca063023ba01600a90530290111e20ea07483241450007883b81d80c105c82a40e1e20ed07302b41450007e83c41dc0e406802c01520a20384001fa0f1077034015a0910387f83bc1c80af0515e010007903b01a00c204901c69415a0a9ff07883bc1c80a2f1077839019e0a2d2839415be20ef07202bc1458204101880474a0c1020d380dc05e028013c09201f003f603041600a303e00b27007801c80d806802800c6b027812e089b5057f00e0062bf8156000fd07a03b01b80bcea0730390145a501aecc1760b5ee068033c194089043c780bc02000f806802c00ed604f026012e08fa204502181096004001840b60580280083660bb05be9416bd00d8068032418c0c4af051024411e084fb075832fbc1d60abef075832fec1de0eb,0xdfc0dca0d9b0d830d470d0b0ce60cc40c6d0c4b0c290c070bbd0b9b0b790b4a0b0e0ad20a960a5a0a1e09ec09b0098b094f091308ca0881084507e107a5072706c306870623060005c405880565052904fa04d70473042a03d303a40372035a031002e102cb02a8025f020801cc019d01460123010d00c400880066004400220000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x3e81780bb059023c117ec0b805b82c811e087d283401940a8051023010804c016da82bf830015803d00c600102d014209f0488212000f507203841bc0d005a0280109c20be05d82d014409f0470212020f507883901c20b48083fc1ea0e407082d2000f107703901a00cd05802881080708003c41dc0d006482c01440840387f83c41c20c905a0244109dc0b705802bc15408e8083fc1ea0f107202d37817c0b705a028814009f0470213401520a5050024411c08caa802f00f803ffc1ea0f107203401680b00568288108070ff07883901c20be05b828bfc1fa0f107203401600a204201c2000ff07703901bc0be05b828be41e20b705802a414c0888003841bc0d806802774a09c04c74238b828c0d4066d806803301920c60440212d015804400a0034f02400c2041010fe03ec1d40dd05d5602a00e2041018e9415c0ac05400bb1186cc08203f00fda6030808403f5fc17403ae004801c40a204ffe05d00fc05e01f8083d41c80e106082d34a0e406082c415e0a2d2839419804cf106482c01320910470233a41ca0c9e8058028c0f0028c440a801469405a029b4c01c00c5200d0058028012401e0078003e41ec0e806c02e3a11c5c1ca06a0336ee358fe83b01c20d006683101190007e83c41dc0e406802c014408403867832c1920c705102133c1440910478213d41e2075038f883b41cc0cd0516782bc14408f04257f05700bbdc1900c70434001c20d006082f816809f04251027c12208f0426941e20e906482b0144084d283c40e3c20dd06c8334168084,0x11b21169112010af1063104e10120fa10f3e0ef40eaa0e2c0dbb0d650d1c0cd20c620c0c0bda0b500afa0a8a0a2609d009860963092408ce08930857081b07df07a207630731070c06d00694064a060005d0057a0558051c04f704d404af0458040e03cf03b7036102e3029a025e022f01f301b70192016300ff00c3006c00490000) else (if page < 14 then (0x38b1bb41c8064ba45a9051008ae8169c144022b560a20115a804e0260038018b5456b04e0072d302700396a8ad609800c5a604c00639f1c5f8a1bb7761b1739833019004c02469c339832009197c19804cd3865fd3867306601334d19cf2f188416c036c460ba01d65e311e5e31082e80759c8c437e41680ae01a00bb1117e415c02ebf60b401a6222fde2205a02b806802ec445f905a00d2fd1744150028bf45d3bf00a80145fa2e882b00597e0ba36a0ad7698affa40786900e1c08dda0e00306ef07001835883580ac054d6069b067013b4e833809d97c190048c460b601b62005a00d2fc02b00595a8aaa09000857e0480043641a40606c8348040d8869b02a57e2aad54043021000d5501140840056c834a074d906941e9740b605a02cebf83200915fc19c04ee40640317901980c5ed0660316cc076035,0x9ce099c096a0938091308d408a2087d084b0826080e07f607de079f076d0748073006fe06e606b4068f06770645062d05ee05bc0597057f0540050e04dc04c4049f046d0455043d0425040f03f903c703a20370033e031902f402cf02aa02850253022e020b01e801c301ab017901470124010100d200ad00880066004400220000) else (0x4001fa0fa07a03b01b90005f02e016009d02060028413c09c04c0242000f907b03d01d00d8fe06002fc16c0ae04f6002fc1740b6057027a000be05e02e01600408002f81780b00500103b01780ad0550290119d80bc05802b41540a4f806002e41680a804c4041fc0fc07c03c01c1f00b905b02d0150098c105f82d016609fff05f82d01660afea05d02b815608ae605702a014e086a203100c804c022d101880640240117e01ee0e606b02dbf81f00f7073035be01c00d906b0323e01b20d60640263e01c00d906b0263981ac0ce063821bf81c00df067027b5813c09804b821be01c00d9064026320150098044821b981ac0c8063821b3815c09e048023f801800a104f02439816c0ae053821b2c1740ac055ee827813608fe406a03301900b405602a008b901a80cc06402a00d004401c00c7203501980c8022005001a6607203501980c80228d81c80d4066032008b901680ac05401a00700317503901680ac0549981c80b405602a46c0e405a02b0152a205401a00700314502a00d00380188d815006801c00c4340a803400e00627205401a007003125011002800d4104c016007002000c80580111f04c016007002000c80580116104c016007002000c805801111045012805401a00700300171f043011804c016007002000fda8e82072ed073f03974303974238b83a81cc06a03374038a83a81cc06a03374238183a81c806a03274238183981c806603274038b83980cddac1fc07e,0x10cf1085103b0ff20fa80f5f0f160ecc0e820e390df00da70d5d0d140cd80c9c0c600c240be70baa0b6e0b320af60aba0a7e0a420a0609ca098e0952091608da089e08620833080407a2073306de0694064a05f505b8057b053e050104c40487044a040d03dd0379031502b1024d01e901c4019f0187013b00ef00a3005700250000))) else (if page < 16 then (0x3b81bc0cf065031811ddc0de068033c1940c6ee06f034019e0ca0474680b403a00e006c015940aa04d023811808be806c03401920c60447d03b81d80eb06502aa1802c00e004001a00a8003fc1f40f6077037a000ff07d03b81bc0befa05f02f01760aa04d7b02e016e0b2053025bf01800bd05a02b0139a00b00500244118088fe06002fc1740ae04f6002c415c0ac0540242f81780b80580280081700b00548298148088e805c02a414c0a40447402e01600a90530293b01a00cd0650310119d80dc06803341940c492019006802c0140097601a00c90630310111d00d80648318188088ee06f034019e0c60477403401920c60620223b81bc0d00678318117d80bc05802b415408cac04e024011a08a0064c80e403a01b00d00678c0a604b0238110087ee05802bc1540a60475402601200890430022b813c090047822810df00e907303901900a8e806c03401920c40446e034019a0ca0620233b01b80d00668328119d80dc068033418808cd0058028012208e04668028012208e0460223401600910470230111c80b405602a014a0a2ea05d02b81580ab01570034419c0cc06402433015809c0468228019ec0ee074039c18c0a6fc07683a81c80cc0567702f81600af055029a000ff07d03d81dc0be8003fc1ec0ee06f02fb7817c09f04d025811dec0be05c02dc14c096e805c02c01520a60446c02e014009904b0222000e106e03601a00a08003e41ec0f406c02e2000fd07d03b01b80bc8003841bc0dc06c0342000e106f03701a00a0dc05e028013a09a0467d02f01760b2055026a000fd07d03d01b80bc,0x124e120511bc1173112910e01097104e10040fba0f700f270ede0e950e4c0e030dba0d710d280cdf0c960c4d0c040bba0b710b280adf0a960a4d0a0409bb0971092808df0896084d080407bb0772072906e00697064e060505bc0573052a04e10498044f040603bc0372032902e00297024e020401ba0170012600dc0093004a0000) else (if page < 17 then (0x3841920b80548280132096a003000fa03e01c00c0041e20e405a02c414a0910424001f20e706c02dc1520788002f81780a90528280081e20e406082d01620a50425602380d804401800b802a000f907b03c41c20c905c74033c1920c4048821c0912803400e00600290130022a007003001440980480085e010007903b01a00b0038bc02000f207603a01a007140060020007c03801800825406a01d00b00560220055601b007803001640ac048ba01f00f0075039019006940060020007c03c0180082800c004000f80780380105f010007d03d01b00b803ca0030007c03c01c00c00412e01f00c005e02a013003a5c06e01f00c005e02a0074b80dc03e01800bc0540269601b007803001680a80192e03700f806002f013003a6c03e01c00dc06402600b5380dc05e028013c08c00ea701b80bc04f025011801d4e03701780a004f025003afc07f03d01d80dc05e01f4b80dc03e01780a804c00e9d01e807c03c01d80a80351e02f00f804001f00d003a3c03e010007c0340160074400a0030010004401c0088800c004001100700300114803401600a004902200229006802c01400920460044780bc03e010007c02c00e8f017807c02000f806802d7e04001fc0ec06e02f00fafc08003f81e80dc05e01f58010006102f01700a0020b002000c205e02e01600416004001840bc0580280082c006102f01700b00500105300d8050026812808800ca601b00b804d02501100191002800c00400110070033b817c0b0057829810c0849b01d807c037019009802d0005e02e01600a002000daf008003c81d00d005801c6482d01440910468227fc1f40f607883b81c3de0e705c02c0152088fd07883841bc0d8066e802c01400910458223c41ce0af05502a411dfe0fd07b03781820bbd0058028012208c043c001780b70580280081ec0de06c035c18c096,0x152e14d81481142b13d4137d132712d2127b122511ce1177112010c91072101b0fc40f6d0f160ebf0e680e110dba0d630d0c0cb50c5e0c070bb00b590b020aab0a5409fd09a6094f08f808a1084a07f3079c074506ee0697064005e90592053b04e4048d043603e00389033202db02920249020001b7016e012500dc009300490000) else (0xd2838013c041010d702b00e2041018dd00d28278082021b4c055fb06e034019a0c405d02b4119100388124060029010004401da508003fc1f60ee072038419e0c905b8286d304400e2049018008002200ed283fc1f40f707203841b20cf050823c109f40f707083781b20cf06682d0142084e820fc03e74107c01e3d81dc0ec06f03701b00d006783341880a204782134a07203501980c802c0145d028413c09b047fb03b81bc0d8068033c19a08f043d5405702400dc05e01f00c005e02d012807c0320110076783301920b405802b41440a104882381100840084001c20cd06483041680b0048821c1080480087882400e206f01e00b4054020008803801900078834019a0c9054828814009104201c2780e206e02f010405e02a010007c03400e8003e41ce0d705f02dc1620a905281e006dd00cd06483041680b005482881220840086702000dc06102f016c0a004f010006c01d5502c20ae037014007c0300178080023c20d006482c015a0a204c824411e084ec07083341920b4058028812208c0427203401680af052828012208e0420043c41a00c906202c01520a20500244109e20ee07482f81760b005782a414a0a2a404400d00580280124060020008801e000e106f03401680a00420130091e20e106782d014409104201c409de20cf05a02b41440a00488238109c80d005a02c014a0a00488238109a00c905a02c01440a00488238021dc0ed074034019e0c90630238109a5078839017c0b4057828811c0848f02d80bc03e01d808003e00e003d540a701b80bc057027807c036017f706b82f81740a004f827012c08a8003fc1fa0f607703781b00c604b7c83c41d00e707083241880b00384001c20dc06803341920a00460226f008003c81d80d006101b8066000fc07083601a00cc0500272000e106f03401920b40500213b81bc0d0067833414408e0427f838416e0b4051027c11c084ff05b82d014409f04882381099a0b4051028012208d0448213c41d40e40680324188088043f4238182d014a084035019805b4105b02b80e204101b007c0232e038819c07c03701800bc0550007883b819a0c905802880e17804001e40ec06802c010406fa507082f814409f0488212000fd076037017e0bb059c001fe0ee07202dc14409f8003fc1dc0e405d828813f0007c83d01d00bf05b82cfc41c80b405882bc14a084,0x1af01ab31a771a381a2019bd195918ce186817dd1760173b17161672161b15df156f14bb1417137f12f5126a11e0115510cb10410fc10f440ec70e4a0dcd0d500cd20c610bf10b810b110aa10a3109c0094f08dc086c07fb078b071a06b6065205ee058b052804c5046203ff0399033502d1026d020901b2015b010400ad00560000)))) else (if page < 21 then (if page < 19 then (0x5a60308104043bb8d8a06102f807f110694082031017eee362969823c04f01f008003e00eddc6c52d304780bc03e010007c01d88834a04101880474a0e406082c4123a5067830417c09fd283d41c80e106f03401820a0aa811f03700f805e029012808002200efd07582ec1600ad0466941c20b3057827c11dd00e2e07f03780bed305002200c004000f806002d012808002200efe077030016c0b0057829813c08ed282f816e0a904f826412208eddc6c503f817c09fbb8d8a07f02f807f661a509703900dc03e01800bc05200ed284b81c80ba03700f806002f014803ae886940580288003fc1820bb05802b4140040c441a501600a34a09001600a0021a741c00ce03881474a0ff070833818209103881474a0e004f02400e2051010da804f02400c20210085d00d28278120021f006002b811e071d2830015c08003f81b806002e014808003e00eb4c14006002000fa03e01800a4041a508003fc1c20ce04881f00e2060028da6060024010006e01f00c005e029012808001da506002a010007f03700f807403601800b005002000f803b58858029c08003701840a8050027808001d5fc34a14006002000dc05e01f00c005e029010007c01dbb8aa81a5067030013c08003700f806002f014808001dd08e0655409703900dc06401f00c005e0290075d00d2823c082021d6214104001fc0dc05401f008003e00ee801a5072030013c080037013c07c03001780b404000ee8210107081f00f1c00ce05b01c40a2036afe1a504f0104043b20d283f41f3c00ce0388144023a50700240082021e820f503e01e00eb698120041010e9417409002080e80436982800f506002b810007501f00c005c02d0107f03d410207503881074a14007a830010007f03a81b807c03a01b00c0058028010007c01da504f0240082021b50090020808403fd00e2e06f02780bed304bc18008002f00f806002000f803b81955034a12e04201c40dc03e01800bc05a00ed6205f02a013c03fbb8d8a05f027807f4a0738003841bc0b405002100e2051027da60a0030010007901f00ec060020,0x17cb1799175a171b16a8163515f615b9157c15181498144f140513c6132c12bc1258121911da115c10de10ac104810160fd90f9a0f360edf0e930e540e180d800d0d0c8f0bf50b360aa909f5094108a7086807e8073406f506ac066d063d060105c4058505530509046f0426034d031002d1029202120178013900fa00e400730000) else (if page < 20 then (0xd2837819e0be050027fc019c0be05481840a201ed281f00ea06403081680b205400e5a60b002000c205e0280134092020ce02a808803e00fd28154074036ddc6c502d015b4a0e4068030412208ed285001800ae04001e007c03001700b404188834a0ae04801b80a003e01800a804000e0066941c80cf06082f815fac425e08003f81b80a803e010007c01d4e03901b80bc05a02a014009e02200d805c01da507002b0150060bf02000fe07d037016c07c01fd906941740b3d620f005702400fe07d03701500a204f01f00c005000ed600f006702400a3a507082f813e08ed2838417c0900470078021a5077039017c0b0057823b1103c015c031017e220d28197b81c80e1067829412208eddc1a5060024010007f01800a004001fd986942fc08003f81f40f206e02f00fb3819009003881474a0ee07202f815e091d2838417c0af04fe7033009801f007fe02b815809003e00c76609001d00d8021b305600e806c02cddc1a503f817c03fa6c1f807f03e017c03fbb8d8a5a6037017807c02f014809404001f008803ba01b1434a0e4037017807c03001780b404001f0077c0320150071034ecc34a0f807202b815808003f81e00dc05e018007c01db307e01f0074036e820f504081fc0ea071b4056017808803e00fd282b80b40560177802b8082031d285001800ae054020007c03001700834a14105702000fe06e02f00f806002000f803b4a14105702000fe06e01f00b804001f0076942800c005d82b815209004001fc0dc05e018008003fa50a0030015c0a904001fc0dc05e01d00c005802000f803ab502b812001f007e941fc0ce02f807eb5033812001f007f410d283381800bb054824010007f03700f806002000f8042000fd07d038419a0bc056c001fa0fa076038419a0bcfe06002e807e01ff00386942000e406082f8178091c441a50880140060020008803a000ff07e83b81c80de05f028bfc1fa0fb07b8390145a507f83901be0c105b82c015e0acd283fc1c80c10578246d304400a0030014808002200e,0x173816ee1698162715b415781548151614cc144113a7135d12dd1245120811a4117410c0108110440fed0f960f570f320edc0e5c0dde0da20d580d1b0cdf0c960c590c1c0bdd0b910aea0a430a070955091808cc088408470818079a0702067705c5050604c7048a044b038a033302dc02a0028b023401ce016a012100b000660000) else (0xe846b12aa05381ca06e02f01500a004f0076230d980fc05e01fc441a5072e9415c0650176941fe0b304f824411d5a819c090017803ffc1e00ce06082400a388c36603a01b6b132f869429c0ce06603200dc05400f803b5881840be05400feb10b002000fa06102a014009a049010007f4a110057027812005001800b80500208083fc1ea0e406082d2020f907a83901920c60446941fe0f507703901c20d006682fb5896982c008003c81840bc05402800835896982c008003e81840a8050010007f58069419c09e007eb12aa04780bc05401f00dc04001f00756a057024009e00fcbc62105d02d808203fe847032d3039018008003701900bc03e01800bc05202000f803b4a0ff07202dc15e091b6057027808203fbf01a506002e816c09e04802000a003e0180082fc169834a140060020007c0370180082fc0694058028d9869415c04101f807ee815c09e02080fffc1fa0fb072033c18e0a2f807b831c16da508003fc1dc0e4059827fc01c80e106802fc13e081d283901a00cf060824758974034a0e404f02000fe06e01f00c005e029010003ba085001ea0c004001ec0ea03e01800a4041a507202b813c09004001fc0dc03e01800a4040010aa811e05b017807c03b010007c01da506702b813c00fd283f819c09e03f817c0a96a022005002680c0052020008803bb486942800fe06002000fc03e01800a4041fc0f0072038419a0c905f827c12205102780a3f81e00e106803341920c0054827c123a507203841a00cf05f82a413e091d283901a00af05002474a0e407083401820bf04ff8030012208fd2838419c0cd05c02dc1640a9053024411c08d0446b10a782000fe06e02a00f804001f0076b103f817c0a801fba01a5088027812005001800b4041a505700b8058028cbe5a60b0034412208003081780a805001069412007f030817c021a50bf830015c08003700f806002f014808003fc0cc461a50bf039010007f03d81dc0dc06402d80f803fa505b027809e036007eb10bf058010007f03701840a003e0106b10b082000fe06e02a00f804001f0076b12d415fc2c008003e81840bc05402800834a0cf05f027c123ac40b405602a69427207c03c0190074036,0x191018831844181f17ef17a51766171d16eb165e161f1592151414ca147314021382130212c31243120411b810ea10a010640fca0f4a0f180ece0e920e3c0e0d0db60d600d160c620bd50b300abd0a800a2909b609290892081507a4075a070306d4062f05af057004fd04c0043303e90351029d025301d3015300c6008900570000))) else (if page < 22 then (0x7883b81bc0cf0668324144084ba01a5088027812005002080b4040011ee06f033c1920a20488212d302d6d3010404201fc440b4057028805c022f0072024410006e014e001cf981035881ced48696fd86971006960008eaa008f0014746040ec075035c1980cb05e02c015b6106b81e80bc05c02d8128035bb8d8a0d702d6b106b81680a9dc0ea06f035c19e08e043fe03b01ba0d706602c015a0aa02e6b032c137ac0bb04e826f580b7ae09e04d8237ac1ac0cf065f083741ac0cddf06e835bec1ba0d6fa06f03701ac0ca04d7e03801ba0d704e75035c1980cb0456f8358197f80dd06b8330139f60eb06b02effc1fa0fb06b7e03ec1d40d705d7f03f01f60ea06bfd8358197f60df06b7f83ec1d60d6ff07d8358177e00e405702a010006e014f0307f03c01c806f03265f07803901c00cf04f82440a3e00a804f0202aa053813c06e02f01540a004f0268124045e00c10540203c01c009e0486230d981fc07e01fd2833813c090027803f4a0ae04f024005e00fe846b10bf05381c808003f81b80c805e02a014009e03efe07803901c00ce06082f815a0910300144091d043661a50bf03f01f008003f81b80bc03ed9869415c09e03f80ff11069415c04f007dd007802780c3a7419c07f02f8153c004155029814803601a00b8058028013409200fc465540d984780bc05401f008003e00e,0xf9f0f3c0ebc0e660e4e0e1c0dd00d870d720d5e0d460d2e0d160cfe0cea0cd20cbd0ca80c450be10baf0b7d0b270ab70a950a660a510a2209f309c409a20980093708fb08bf089d08610832080307c7078b07690747071806e90693064705e105b2052504f604c70488043e03f4034002a9021c01d2019301610122010d00800000) else (if page < 23 then (0x6802d01600a9051027c123b30670138074036c440c001a00700315fc3660a201a808b1115fc1440340117c032015009003880c0052023010003b100288045978c421a401f80bc03f5f8220090043814009a03001780831015ff301900c5cbc6210d982e816d0007f83f41f60f907a03c41c00bf05c0288131a407e82f416b0007f83f41ec0ee075837bc41d40e907203801b20a204c7883b81bc0cf064828811c084e8471707281c40de02ff106782d01520a2050024411c084a0030010007101f00ec05a020ec06e034019a0b0051028012208c0427703781a00cf06682bc144084b5010007883841bc0d00668104042011ec07403941820b005682a40dc05002080f806002f010004401ddc0ec06f834019e0cd065031011de20ee074837c1a00cf066832414408e038c001e20ee074034019e0cd06482c014408e0424001fe0e4068033c17c0a2ee07203781a00cf0510238109dc0de06782780a201e008da6097830010005001f00c004001100757f04f007b4a09e00f6941ea0f107202f81760b705782b4144084e847032aa04b81680a504201b807c03001780b401d74434a04101880bfa11c0cba21a507202100de04f017e941e20e407082bc122084b4c0e1068033418808f04200b402200db4c0d006783241880a104200a4022009e846b12e886942fc0e404202000fe07d03701780a803ed283f41d80d006683101600a10488238119a507883901a00cf06482c015e0a1048823bc41dc0e8068033c19a0c9058028811c0840386941e20e406782f815e0a20424001e20e406783341600a204201c2000f507883b81c80d006082d014a0a204201c3f41f00f507883bc1c80e106803041720b005482941440a00385d10d284001c80e106082f81600a205002134a100072030417c0b30580288140084d625540a701b80d605e02a014009e00eba21a5032f8834019a0c906082d01600ad051024411e084d625540a701b80ce05e02a014009e00ed284001c80c105f02c01520a004274238183900fe06f03200be000f507883b81c80d005a02c01520a204201c2020f507883901820b48003fc1dc0eb072037817c0b4059828b4a0ff078839019e0c105f028ba11c0c1c807f037819009f0007883b81c80e106682c014408403862204f007bfc1fa0fa07a03c41d80dc,0x1a3f19e919ac196d192e18ef1872184d1801178e177617541715167d164d15f61593153014e4147414101393133012b011e5117510eb10530ffc0f990f430ec30e9e0e7b0df00d490d0a0c970c400bc00b400a8c0a01097608df087b080a077206a7061a059c051c04f7046003e0036f0316027e023401b6015200f9007b00560000) else (0xc445d00d986941e20ed07203841a00c8051023c10806c030014409c04101d00d806803301800bc05a0220100047661a508003a41c205102700e806d980c805d0144074011d9869419e0b002880e806db30d283401800b005702000bc03a01b00c004001f0075a62aa04780bc05b01f008003e00ec445a60d2850018008003e80f80600209981c80c205f02a007eaa04cc25c06e03200f806603001780b401d88834a0310178047661a509703900dc03e01780a402200ed9869419e08e02880e806d8883661a5099830015c07f030817804001fd983f80fc03a01b4cc0fe06f03200cc05f8883661a5099830015c080037017804001ffe07883b81c80d00580288108081038018408374034a0e4068033c14409e0420087661a5068033c13e03a01b7883901a00cf052827c11db30700180074036d283c41c80d004f824411da507883901a00a0048823b1106941e209f03f810407f0007f83c41c80b7051027f5896982c008003081780a80500268083c41c80de06782941440910426cc1de0c005d028407c03a01b00c003e00ed98214074036,0xc9c0b320ac10a780a21096f08fc087c083207a5076606e80691060405c7057d04f0045903e6038f033902fc02a5024e01f5019e011e00bb00300000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1501 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4110 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x400000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008002000000000000000000000000000000000000000000002201200010100000000040000801000001001000240020459a00500020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4111 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4111 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4111 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4111 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4111 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4111 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4111 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4111 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4111 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4111 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4111 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4111 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4111 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4111 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4111 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4111 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4111 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4111 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4111 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4111 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4111 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4111 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4111 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 29, refAt (1472+i.val)<4111 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1501) : refAt i<4111 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := seedPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4111, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1501) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4111, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1501
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e70022c1674008b07c30022c274c008b03b70022c14ec008b04bb0022c19ac008b03af0022c074c008b02e70022c1814008b05c90022c06ec008b039f0022c1ccc008b02770022c011404ff07af013fc18bc04ff052f02f14011607660045853d8011610f6004581db801160a76004581da80116097600458303801160b120045858b80116167e0045857a801160cee00458022809fe02b60b9a813bc0ed404ef04bb013bc29c404ef03b7013bc14ec04ef059d013bc2ddc04ef0697013bc113404ef0b81013bc1ecc04ef0b57013bc1ec404ef0287013bc0db404ef05dd013bc19d404ef027f013bc1a4c04ef0677013bc2cfc04ef07ab013bc006c04ef0589013bc2bd404ef097b05d84074e076e01d3829d8074e0d6a01d3853d8074e076601d3843d8074e0cd601d381d78074e13a601d381da8074e09ce01d3825d8074e060e01d3816a8074e0c2201d383d48074e073601d385bf8074e036201d384688074e0e6601d3859f8074e0cee01d380228074e04ee01d384e48074e0b1201d380e980a2e0ec6028b83c980a2e042a0962813bc0edc04ef053b013bc0ed404ef04bb013bc2bd404ef015905cd40696138201a5802f80696089a01a581db806960a7601a585c080696071a01a5807c80696172201a582e780696056601a582c980696034a0277813b80a2e051602e1816d80b86053e02e1815480b860bc602e180dc80b86100a02e1816f80b8605fa02e1855d8240a05b701a5016dc1e3c05b707f5016dc0bf405b70501045b40a2e0b9e028b817d80a2e05ee028b83f280a2e0f1e028b80dc80a2e055205e2813bc0acc04ef0593013bc069404ef0ac7013bc180404ef02770145c1fd4051707d10145c0bac051702fb0145c0a2c119102b382e780ace036602b3815980b6e0a1a02db816f80b6e05b602e1817580b8605f608c8816dc173c05b702af016dc0b6c05c305e30170c228405c301af0170c0bf4101502df83d980b7e05e602df817780b7e114e07e4816dc2b1c05b702af016dc180405b7054d016dc178c05b701af03fa40ace0b9e02b383d780ace0f5a02b3817e80ace035e02b3845380ace055e05e2802fc113400bf03b7002fc14ec00bf0b81002fc0e3400bf0b7d002fc0acc00bf06b7002fc1ad400bf005f016dc270405b70615016dc22f405b70b91016dc042c05b70105016dc2e5405b70bb7016dc058c05b7089f016dc2d3405b70169016dc164c05b701b3016dc0a1405b705cd016dc153405b70273016dc2b1405b7061103d9405a6034a0169813a805a60b9a016983fa805a60a8a0aba80b2c185402cb089f00b2c0b3c02cb026f00b2c2d3c02cb086f00b2c0a140b25016382db8058e05be016381708058e04de016384378058e0b26016380d98058e050a07d6802fc0acc00bf06b7002fc1ad400bf0165002fc058c00bf0169002fc2df400bf044d002fc0ed400bf04bb002fc0edc00bf053b002fc29c400bf06cb002fc1b0c00bf06fd002fc2e0400bf038d002fc043c00bf0109002fc044400bf0bb7002fc2e4400bf05ef002fc2e5400bf0aff002fc16dc00bf02df002fc0b9400bf02e3002fc17a400bf02db002fc175400bf0b03002fc177c00bf02d9002fc19dc00bf0b9f002fc2d4c00bf0677002fc0edc00bf053b002fc0ed400bf04bb002fc29c400bf044d002fc2bd400bf0019002fc02dc00bf0b83002fc163c00bf0893002fc139c00bf005f025ec1f0c097b04bf042e41136076e044d81da811360b36044d81088111200bf0677002fc0e6400bf0363002fc0ed400bf04bb002fc0edc00bf053b002fc29c400bf06cb002fc1b0c00bf06fd002fc1aec00bf0b73002fc139c00bf070d002fc2e0400bf00af002fc267400bf0b83002fc163c00bf0893002fc1b6c00bf044d002fc10bc00bf0865002fc217400bf06e1002fc12f400bf037d002fc123c00bf0b77002fc187400bf09e9002fc1a5c00bf0491002fc214c00bf084d002fc2ea400bf0493002fc0dd400bf09bf002fc1db400bf07c7002fc073400bf01b5002fc18a400bf0693002fc012c00bf005f030f42e56088e0b9582c78115a05670b7d0159c0edc0567053b0159c0ed4056704e70159c12ec05670b810159c29c40567038d0159c0ec4056703b30159c16340567059d0159c274c05670a7b0159c1f0c05670b770159c1b1c056706970159c1af4056706fb0159c2e5405670b3f0159c2e5c05670a850159c2e8c056703610159c18540567060f0159c1a7c05670af50159c2e9c05670bb30159c21d4056706770159c292405670bab0159c2e44056702b305cec0ebc173b034f05cec0d2c173b09b105cec2e7c173b0bad05cec2e74177300c305dcc24f417730ba904a942eae071a0bab85c082eae076e0bab829d82eae14e20bab853d82eae0b1a0bab82ce82eae0d8e0bab835e82eae172a0bab85cb82eae150a0bab81d982eae17660bab843a82eae076a0bab825d82eae16ee0bab85d182eae0c2a0bab834f82eae0c1e0bab82db82eae167e0bab827382eae0f860bab84fa82eae020e0bab808682eae17560bb985d082ee6173e0bb982f382ee6176e0bb9857f82ee6088e0bb982c78115a176f044905dbc163c08b102b385be80ace176602b385d180ace076e02b3829d80ace14e202b3853d80ace071a02b385c080ace0b1a02b382ce80ace0d8e02b3835e80ace172a02b385cb80ace150a02b382db80ace0c0602b381d980ace0bde02b385db80ace061602b380ff80ace0f5202b380f280ace177202b3845080ace15fe02b3834280ace0f9602b383db80ace051e02b3828080ace04e602b3813880ace05660bbb82c982eee0b3e0bbb828482eee0af60ac085dcc29c41773058d05dcc1674177306c705dcc2df417730bb305dcc0ecc177301ff05dcc1a8c177303a105dcc0e5c1773038d05dcc2e04177303b705dcc14ec17730a7b05dcc1af417730b9505dcc2e5c17730a8505dcc21d41773067705dcc0ed4177304bb05dcc2ddc17730ba305dcc18541773069f05dcc183c17730af505dcc2e9c1771) (ReplayFast.packedGroup 4 0xb910028c0ec400a303b30028c167400a309f50028c29ec00a305cf0028c199c00a30b350028c1f0c00a30b770028c1b1c00a3087b0028c1a1400a30b8d0028c2e7c00a30a8b0028c2bd400a3007f0028c048c00a306970028c1af400a308c50028c181c00a306fb0028c18a400a307a90028c2cfc00a30a310028c2a3400a306270028c232c00a305e30028c1bbc00a301b70028c1f9400a308050028c0d6c00a305930028c1a5400a3035d0028c142c00a305090028c0144018f08fb0063c19dc018f03570063c08d4018f08a10063c1f1c018f07850063c2b14018f02b10063c1534018f058b0063c0b740cd100518012801460092005180ae801461062005180348014603160051838980146109a0051842080146018e005180288044e10c6011382718044e0e32011384158044e1086011381c88044e02ee08608022c0e14008b09c10022c017c008b044d0022c0edc008b053b0022c0ed4008b04e70022c12ec008b0b810022c29c4008b038d0022c0e24008b01a50022c1ad4008b03b30022c1674008b0a7b0022c1f0c008b06c70022c21ec008b01130022c1af4008b086b0022c1bec008b00e10022c011403a705b300e9c16e403a70b9f00e9c074c04ef0b8d013bc181c04ef0b3f013bc18f404ef0ba1013bc2c5c04ef0605013bc23440f5101d381b68074e0bba01d3833a8074e17420b3e8022c2e04008b044d0022c1ad4008b03b30022c2704008b0a710022c29ec008b087b0022c0ed4008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x38b0022c1134008b03b70022c14ec008b03b50022c139c008b04bb0022c2e04008b0a710022c0e34008b03850022c011400a30bb70028c03bc00a300ed0028c1ad400a3) (ReplayFast.packedGroup 0 0x8b09c10022c017c008b))))
def a0 : List (Nat × Nat) := [(34,0x6cc1e20c902880e806c010), (47,0x1b30288138074036), (177,0x3c41de0d006783341920a204882100e2048), (178,0x7883b81d00e5068033c19a0c90510244108048), (180,0xee074037c1a00cf064824411c087), (365,0x1e20e807083701b00d006482d01440a0048821c0e2010), (367,0x3c41c20dc06803341940c90500244118071), (550,0xd982d4074036), (1482,0x1b30640120074036), (1499,0x1b30660130074036)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x113835e8044e0df60113833b8044e123a011385bb8044e0d2e011382738044e0f86011384e98044e0762011381d78044e069e011381a58044e1362011385cf8044e02ba011380568044e127a011385d68044e12a60113806182ea201d303b70074c14ec01d303b50074c12ec01d30a710074c113401d306b50074c167401d306c70074c1af401d306fb0074c2ddc01d306970074c2dcc01d306d30074c1b7401d309f50074c1a6401d304e70074c1f0c01d30a7b0074c274c01d3038b0074c1c3401d30b810074c05dc01d3036d0074c177c01d305d50074c19dc01d30b3f0074c048c01d309750074c044c01d305b30074c275c01d3066b0074c0dfc01d307630074c0ebc01d3034f0074c2e7c01d3099b0074c26c401d30bad0074c02f401d300e900d2c25e4034b0baf00d2c20f4034b083100d2c1244034b072b00d2c2c1c115d0113835a8044e1702011382268044e0baa0113859f8044e0bbe0113833b8044e06da011381da8044e09ce011382ce8044e0f86011385388044e14f6011381c58044e076e0113829d8044e1492011380e98044e0cd2011381d18044e0b72011385c18044e173e011384cd8044e0b1e011385cd8044e022601a580cc80696137e01a582288069605aa01a5815e80c0202ef03b700bbc14ec02ef03b500bbc12ec02ef0a7100bbc113402ef06b500bbc167402ef06c700bbc1af402ef06fb00bbc2ddc02ef069700bbc139c02ef07c300bbc29ec02ef09d300bbc27d402ef03b100bbc0d8c02ef0b8100bbc05dc034b01a5013bc2cfc04ef0947013bc09dc051703570145c19a4051705e90145c2c74051703a30145c16cc051703950145c0dfc05170af50145c2e9c0517027f0145c1cac05170baf0145c01a40517096d0145c2ea412a5027f85d3809fe072a027f81d8809fe06c6027f81c7809fe158a027f83c7809fe0552027f8377809fe11be027f8013809fe12a6027f84b6820c204ef06b5013bc29c404ef044d013bc167404ef06c7013bc1af404ef0363013bc05dc04ef01a5013bc251c04ef0b3f013bc0edc04ef053b013bc0ed404ef04bb013bc1bec04ef0b77013bc1a5c04ef0b73013bc1b4c04ef06dd013bc27d404ef0699013bc139c04ef07c3013bc29ec04ef09d3013bc0e2c04ef070d013bc2e0404ef0677013bc25d404ef0277013fc16cc04ff09d7013fc19ac04ff037f013fc1d8c04ff03af013fc0d3c04ff0b9f013fc266c04ff09b1013fc2eb404ff00bd013fc03a404ff0979013fc2ebc04ff083d013fc20c404ff0491013fc1cac04ff0b070457409de14e20277835a809de0cee027784ba809de089a027782ce809de0d8e0277835e809de06c6027780bb809de034a027784a3809de167e027781db809de0a76027781da809de09760277837d809de16ee0277834b809de09ce027783e1809de14f6027784fa809de0762027781c5809de17020277857a809de1492027780e9809de0cd2027782f4809de0746027781ca809de0226027784a9809de174a027784b6809de01ce027785d7809de107a02778418809de115e072a80e9c0ebc03a7034b00e9c266c176101a581db806960a7601a581da80696097601a5853880696089a01a582ce806960d8e01a5835e806960df601a585bb806960d2e01a58273806960f8601a584e980696076201a581b180696170201a582f68069612d201a584ed80696114201a5857a8069606fe01a583b280696075e01a581a780696069601a585d3806960cee01a584d880696173e01a5848e8069602ba01a585d680696127a01a58061806961752095280bbc0edc02ef053b00bbc0ed402ef04bb00bbc29c402ef044d00bbc1ad402ef059d00bbc1b1c02ef06bd00bbc1bec02ef0b7700bbc1a5c02ef04e700bbc1f0c02ef09d300bbc0ec402ef036300bbc2e0402ef012300bbc17b402ef05f700bbc228402ef0af500bbc0ebc02ef034f00bbc0d5c02ef034b00bbc2e9c02ef09b100bbc19dc02ef0b9f00bbc247402ef00ad00bbc057402ef0bad00bbc24f402ef00c300bbc2ea412a5012381db8048e0a76012381da8048e0976012385388048e089a0123835a8048e0b3a012383638048e0d7a0123837d8048e16ee0123834b8048e16e6012383698048e0dba012384fa8048e0d32012382738048e0f860123853d8048e13a6012381b18048e0716012383868048e17020123859f8048e0e86012384a38048e0b66012383358048e075e012381a78048e06ae012381a58048e13620123833b8048e173e012384cd8048e12ea012380578048e175a0123805e8048e01d2012384bc8048e175e0123841e8048e1062012382488048e0e5601238583822ba008b005f0022c1134008b03b70022c14ec008b03b50022c139c008b04bb0022c2e04008b0a710022c0e34008b09c10022c011402470b950091c03cc024700eb0091c03d402470b910091c2edc024706b50091c173c024703b30091c1674024709f50091c29ec02470b8d0091c2894024707c30091c1b1c0247087b0091c1a1c024703610091c181c02470af50091c1af402470b3f0091c0144024709bf0091c031c024705af0091c23ec02470a490091c25ec024701130091c04e40247013503954044e076e0113829d8044e076a0113825d8044e14e2011382268044e0d6a011382ce8044e0d8e0113835e8044e0df6011385bb8044e0d2e0113857a8044e09ce011383e18044e14f6011384e98044e13ea011385c08044e1762011381d78044e0cd6011381d18044e1752011380348044e01ce011385d78044e107a011384188044e115e072a8063c1ad4018f03b30063c173c018f0b8d0063c21ec018f00510063c1ea4018f06770063c0d5c018f066b0063c01fc018f08990063c06e4018f01b30063c193c018f05930063c088c018f04fd0063c203c018f07910063c167c018f06110063c1804018f058303ea401fe0fca007f8402801fe03d2007f80d6801fe0b26007f840b801fe0bc6007f8286801fe0a6607b48028c0b5400a301bb0028c1f5c00a308050028c14340b25) (ReplayFast.packedGroup 4 0xe984ea803a60b3a00e98363803a60d7a00e9837d803a6151600e985bb803a60d2e00e98077803a6176e00e9807c803a6172200e9807a803a6172a00e98273803a60f8600e98071803a613a600e984fa803a6071600e985c0803a606d600e9857b803a6026a00e9833b803a612e600e984a6803a6173e00e98546803a6008a00e981d7803a606a600e981aa803a6154200e98579803a6136200e982dd803a612a600e984d9803a6175200e980c682732008b08db0022c164c008b01b30022c202c008b01af0022c229c008b02af02f14008600be0021822680086076e0021829d80086076a00218273800860976002185c08008614e2002181c680086008a002181b180086004200e9807d803a601e200e9807b803a601fa00e985c8803a6176e00e985ca803a60d6a00e981d9803a60b3a00e984fa803a613a600e9853d803a60f8600e98363803a60d7a00e9837d803a601d2011381bc8044e11020113843a8044e15ea0113833b8044e123a011380898048e02ee0123859f8048e0272012380558048a0273015b009cc05640e65012381da8048e09ce0123809a8048e0976012381db8048e0a76012382ce8048e16ee0123834b8048e14f6012384e98048e0246013984ad804e617520952809ac04e4026b01350395405de0bda017782ea82282024700e70091c01a402470baf0091c20f4024708310091c22bc0e55011381db8044e0a76011381da8044e0976011385388044e089a011382ce8044e0d8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe98010803a60d6e00e9853d803a600be00e984c7803a601fa00e984e0803a6150a00e981b6803a6144a00e98226803a6076e00e9829d803a6076a00e9825d803a615ea) (ReplayFast.packedGroup 0 0xe98538803a6071a))))
def a1 : List (Nat × Nat) := [(16,0x1b30788144074036), (34,0x2000e106803341920c105a02c01440a00488210090010), (40,0x3c41a00cd06202c015a0a2050024411e084), (63,0x80034019a0c405a02c01520a5051028012208f0460210080036), (99,0xf107203841a00cd06202d014409104201c0080036), (116,0x1b302880e806c01f), (154,0x26607202f815009e01f), (187,0x4001c20d006482d013e084), (319,0x1888b4c5540d284001c20df068032415c0a0037015c07c02f010007c02200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44f00dcc03b4089101a5822e8069601da04588089c0ecc0227068f0089c15b40227098f0089c1634022706770089c2c34022704f70089c21ec02270b8d0089c14d4022700df0089c1a1c022700510089c1ea402270b130089c01fc022708990089c1414022701b90089c164c0227064f0089c13fc022704fd0089c088c022707930089c1e44022708170089c0afc022707550089c08a4022705490089c27840227067d02224037e09ee00df84c78037e10f600df829a8037e11ae00df858b81ea2019703b30065c13dc019705350065c0db40197038d0065c00840197068f0065c15b4019700ef0065c263c01970b8d0065c181c0197058d0065c21ec019703b10065c1a44019704db0065c27d401970ae70065c16740197066f0065c19cc019703950065c1794019701130065c032c01bf06d5006fc1b6401bf06c7006fc1af401bf08fb006fc19dc01bf0803006fc036401bf0389006fc031c01bf01a5006fc0e140d0d00d9827b8036610f600d9829a80366071a00d98342803660dc600d98075803660d5200d98462803660f5200d9846580366046a05e28065c0e5c019703b30065c13dc019705350065c0db40197038d0065c263c01970b8d0065c181c01970b3f0065c0d840197058d0065c21ec01970a250065c0d8c019709050065c1c3401970ae90065c16740197019d0065c19dc019709310065c249c019700430065c01040197003d0065c1af4019706970065c2dec019707270065c1c94019707210065c1b44019706d70065c2ce4019706e10065c123c0197061d0065c1244019705fb0065c2cdc019707110065c1c04019700cb006cc0e1401b3086b006cc0e2401b300d9006fc1a1401bf08c5006fc1d6c01bf06c5006fc1ea401bf0627006fc24cc01bf08cb006fc037c039705e300e5c08c4039701b700e5c20140397059300e5c0d740397050b00e5c1424039707f100e5c1f1c0397078500e5c0e8403970393040f4032e076600cb827b8032e120a00cb83868032e0b3a00cb82c68032e071a00cb85128032e0d7a00cb83688032e0dc200cb82478032e0c3a00cb82488032e166e00cb82fd8032e167200cb85c68032e06c200cb843d8032e0a6a00cb85748032e0d0e00cb83548032e019601cb80758072e0dc601cb80288072e0d7e01cb859d8072e01ce01cb80c68072e108e01cb81c38072e024601cb84758072e032a0b2e8091c0b44024702ad03ea4044e0b1a011381d98044e0042011383478044e0ada011380778044e131e011383378044e09ee0113829a8044e06da011381c68044e171a011383038044e15ce011382ce8044e0d4e0113836d8044e088a011383638044e0d7a0113847d8044e01ea011383438044e088e011380638044e01d606e2807ac19dc01eb04f7007ac263c01eb087b007ac0d8c01eb0535007ac0e1401eb0045007ac1a1401eb08c5007ac1ea401eb08cb007ac08b401eb0817007ac1d9c01eb02bd007ac22a401eb05c50180403be06c600ef81b6803be071600ef81d9803be004200ef8347803be0ada00ef829a803be09ee00ef82c6803be071a00ef807a803be01f200ef80778044e0226012384b98048e024601cb831a8072e034a01cb80ce8072e089201cb80228111a034b036300d2c0ecc034b053500d2c13dc034b058d00d2c115c034b0045022c406760b5e019d8401806760766019d829a8067609ee019d82c680676047e019d811680676162607a88091c0ecc024704f70091c14d4024700210091c1a3c0247056d0091c0e34024709f10091c181c024709730091c16bc024706030091c24a40247045d0091c1744024704670091c08fc0247012300cec2794033b0aa100cec2a44033b03af04aa4048e0766012382b68048e12e6012382d78048e06c60123829a8048e09ee012382c68048e11a20123810e8048e1626012381618048e0fbe012385338048e047a07688089c038c022700f90089c180c0227036d0089c0e2c022703b30089c00840227068f0089c15b4022705350089c13dc022706910089c16740227058d0089c0e34022706770089c2884022701130091c24a40247045d0091c253c024705d10091c23fc024706e10091c226c0247024d0091c1b5c024709170091c1b1c02470af30091c1b040247065f0091c2584024701b902f14044e0b1a011381d98044e0042011383478044e0ada0113827b8044e071a011381b68044e0c06011385108044e11720113833b8044e01de011380718044e01f20113807a8044e0716011385738044e0da6011383488044e0b3a011380918044e15e60113809c8044e03ba011380f18044e0cbe011380898067603ca019d837380676088e019d83548067608ae019d850f806760dae019d8109806760d8e019d84ed806760d7a08fa8089c180c02270a210089c00840227068f0089c1a440227038b0089c03e4022706770089c048c022703b30089c15b4022700e30089c2bcc022701390089c1634022704f70089c0e340227036d0089c22e4022700ef0089c16740227019d0089c2cfc022700430089c010402270b7b0089c1b5c022706a70089c044c0dc5019d8077806760766019d829a8067609ee019d8010806760d1e019d84458067601d2019d822480676049a0458809cc0ecc02730535009cc13dc0273058d009cc105402730417009cc2a840273024d03384048e075e012380ce8048e127e09168089c0ecc022705350089c13dc022701e30089c197c022701b90089c06cc0227064f0089c164c022701cb043f403a601c600e98301803a6076600e982b6803a60a6a00e9827b803a60b1a00e981c6803a6111600e980bb803a6147e00e98336803a615e60a2a8010c0e34004303b70010c29c400430b810010c14ec0043005f0010c008401d306b70074c263c01d30a850074c29ec01d300fd0074c03d401d300f90074c038c01d300ef0074c0db401d309c10074c2e5401d30b910074c2edc01d30a250074c03a402270b3f0089c181c0227088b0089c27c402270a770089c28fc02270a2b0089c28a4154d) (ReplayFast.packedGroup 3 0x2100e5c1a3c0397056d00e5c14d4039704f700e5c0ec4039704b500e5c16740397058d00e5c0e34039700ef00e5c19dc0397087500e5c2c34039701b900e5c2ddc039706c700e5c1a7c039706bd00e5c03ec0397094700e5c072c03a7044f00e9c17b412dd01cb81d98072e09ee01cb82c68072e033a01cb81218072e0c12045c80dcc1a9c0373019d036c403be06da00ef81d9803be0ada00ef827b803be0b1a00ef8489803be124200ef82f6803be0cde06728065c0db4019703b30065c00840197068f0065c15b4019705350065c13dc0197058d0065c0e34019700ef0065c263c01970b8d0065c21ec019706070065c032c037308ff00dcc19dc03730b0d00dcc044c037301a500dcc06740373))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d381b68074e004201d383478074e0ada01d3827b8074e0d2201d384fa8074e0b1a01d381c68074e0cee01d385398074e0c6a01d3811f8074e07ca01d380dc8074e02ee01d384d78074e06f201d383198074e167e01d385198074e153a01d381e88074e016e01d381b98074e10ee01d384ef8074e045e03e280e5c032c0397036d00e5c0ecc0397) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe382488038e0bf600e381d88038e096a00e382ce8038e076600e3829a8038e131e00e3807e8038e0d3e00e385bb8038e07aa00e381e98038e139600e3831c8038e01c6) (ReplayFast.packedGroup 0 0x38e071600e380658038e039600e384ee8038e0c3a))))))
def a2 : List (Nat × Nat) := [(16,0xd98144074036), (101,0x69412205102780e806c021), (108,0xcbe0f107203841980c105e82d014a0a0048823c0a204f), (111,0x8003901a00cd06483041680a5050024411e070), (113,0x6940a204f02000e806c021), (116,0x34a0f5070833419209f04881c40a204f), (119,0x6941ea0f10680240082021), (122,0x4001c80e106803241760b605a029414009104781c0080036), (137,0x6c834a0e006803341400910380100074036), (145,0x3f41e20e106803341940c4), (156,0x1a5078038415008e04000e806c028), (206,0xd284001c80c105d82dc1600a0), (210,0x1c00cc05d014409e03a), (220,0x6230d284001c80c10580280074036), (229,0x6941e205102780e806c021)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d30073c1b7401cf06990073c1ba401cf06ff0073c241401cf070d0073c14d401cf04b50073c0a2c01cf00e70157c0574055f06590157c093c055f06d50157c10c4055f06e10157c056c055f01590157c123c055f061d0157c1244055f07050157c157c0e0d028b81bf80a2e0cb2023080e5c2a14039703b300e5c15b40397053500e5c072c051703ad01574039e13ea00e781d98039e004200e783478039e0ada00e780658039e150a00e781c68039e0b1a00e7827b8039e0cde00e780718039e167e00e781588039e04ee00e783398039e0d2200e780788039e01ee00e781458039a0563038b0158c0ecc056305350158c2b9c056309090158c266c0563048f0158c1964056306e10158c093c0da902af81ea80abe07ca02af81278196201cf038b0073c163401cf068f0073c0ecc01cf04f70073c15b401cf0a850073c19bc01cf00e30073c2a5c01cf0b3f0073c180c01cf0ae70073c1b4c01cf06dd0073c1a6401cf05350073c0ec401cf04b50073c241401cf059d0073c088c01cf07110073c1c0401cf06590073c16e401cf021b0073c093c01cf09e10073c1b5401cf06d90073c18ec01cf04310073c115c01cf06e10073c1b1c01cf09750073c1a5c01cf06690073c123c01cf06bd0073c1bec01cf02af0073c25b401cf09590073c2ebc01cf083d0073c20c401cf00e70158c22bc140502af81d980abe0a6a02af81d880abe096a02af82ce80abe0b1a02af836380abe0d7a02af837d80abe0c5202af84a980abe03ba02af80f180abe11be02af83f480abe0a3606ee8154c0ecc055305350154c0ec4055304b50154c16740553058d0154c1b1c055306bd0154c1bec055309050154c1c34055304f70154c243405530a550154c2cec12a5028b81c580a2e0b1a028b81d980a2e09ee028b82b680a2e150a028b833780a2e01c6028b854b80a2e167e028b82d780a2e13ea028b857380a2e0da6028b836e80a2e0d32028b848280a2e0e1a028b82ce80a2e075a028b851880a2e0396028b802780a2e0446028b836a80a2e0db2028b831d80a2e0862028b807e80a2e0dc2028b836380a2e12ea028b834b80a2e091e028b835e80a2e134a028b830e80a2e13d2028b851d80a2e0922028b859d8245204ef038b013bc0e3404ef058d013bc008404ef068f013bc0ecc04ef04f7013bc15b404ef00cb013bc2a1404ef066f013bc038c04ef0a97013bc2cfc04ef05af013bc180c04ef03b1013bc1a4404ef04db013bc27d404ef0ae7013bc1b4c04ef06dd013bc1a6404ef06e9013bc1bfc04ef0905013bc1c3404ef0535013bc12d404ef059d013bc0e5404ef05e5013bc072c04ef00f1013bc03dc04ef01d3013bc08c404ef015d013bc013c04ef0223013bc1b5404ef06d9013bc18ec04ef0461013bc10c404ef00fd013bc1b8404ef06c7013bc25d404ef0697013bc123c04ef06bd013bc269404ef061d013bc27a404ef0a3b013bc124404ef0b3b048a405760e1a015d811e8057602ba02778583809de15ea02778248809de0dae0277830e809de091e06e0811ec110c047b0701011ec1c44121d02318057808c6015604428027c0ecc009f058d0027c2b9c009f06d30027c15b4009f0a850027c180c009f066f0027c074c009f04f70027c038c009f0b3f0027c27d4009f06dd0027c1a64009f09050027c088c009f07110027c1c04009f00fd00274088e07660223829a8088e07620223825a8088e0b3a022382c68088e0bf6022382488088e0c3a022382478088e0dc20223836b8088e0d8e0223857a8088e12ea0223835e8088e136e0223837d8088e137209528027c0ecc009f058d0027c2b9c009f06d30027c15b4009f0a850027c180c009f066f0027c074c009f04f70027c038c009f0b3f0027c16bc009f05350027c0ec4009f04b50027c1674009f004f0111c12440447061d0111c123c044706e10111c1b5c04470b770111c2bd4044709750111c1a5c0447093504e74013e0766004f82c68013e15ce004f83698013e0ada004f85428013e0c06004f83378013e03a6004f827b8013e01c6004f859f8013e0b5e004f81d88013e09b6004f829a8013e13ea004f81118013e0462004f836b8013e0dc2004f83718013e091e004f84978013e13d2004f811e8013e06ee004f82dd8013e04ee004f81bc8013e10ca004f84d38013e122a004f80278213204ef066f013bc08d40cd1023d82d7808f60766023d829a808f60b1a023d83d4808f61342023d803b808f600e20420811ac19bc046b02d5011ac0c04046b05c9011ac0af4046b0581011ac176c046b023304ca408c60b5e02318482808c60e1a023181d9808c60a6a023181d8808c6096a023182ce808c60b1a02318363808c615ea023184ba808c60d7a023184d2808c60df6023184d0808c614aa06c08111c16bc04470ae70111c1b4c044709050111c1c34044706a90111c1b940447068b0111c10cc044706d70111c123c044706970111c25ec0447092f0111c27a4044709330111c2684083101d3829a8074e09ee01d384408074e0b6601d383358074e0cd206e680e5c0e2c0397058d00e5c0ecc039704f700e5c15b403970a8500e5c19bc039700e300e5c2a5c03970b3f00e5c180c039703b100e5c136c0397090500e5c1c340397053500e5c12d40397059d00e5c0f540397069f00e5c0f9403970b7700e5c02bc039706d700e5c1b840397048f00e5c18740397049100e5c17ec03970b0700e5c03f403970a1d00e5c072c03a7088100e9c16cc03a7066b00e9c19a414dd01cb81d88072e096a01cb82ce8072e076601cb829a8072e0d3e01cb85bb8072e0dae01cb83708072e091e01cb830e8072e092201cb82fd8072e0d7201cb837d8072e167e01cb80578072e0b5e01cb85748072e07a201cb859c8072e146e01cb84cb81b1201fb0195007ec0664123d00e382ea8038e0bda06728065c2bac019700cb0071c072c01c7098f0071c03f401c706390071c0f4c01c703d50071c038c03a705af00e9c244c03a7091100e9c093403a709d900e9c271c1289) (ReplayFast.packedGroup 3 0x1cb82d98072e0b1a01cb827b8072e110201cb82d78072e0c0601cb85738072e0da601cb81c68072e01f601cb80788072e01ee01cb822e8072e0d6201cb80e98072e049601cb81d78072e0cc601cb84eb8072e167a01cb82438072e0bee01cb83d48072e085201cb859f8072e06e601cb803b8273a01cf00cb0073c2a1401cf06030073c0ecc01cf00210073c1a3c01cf056d0073c2b9c01cf06d30073c1a4401cf09f50073c163401cf038d0073c19bc01cf01cb0073c03c401cf00f70073c074c01cf038d0073c27d401cf00210073c1a3c01cf06910073c032c01cf01cb0073c163401cf03b30073c13dc01cf056d0073c2a1401cf066f0073c038c01cf0b3f0073c0ec401cf04db0073c2b9c01cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b300d5c15b403570ae700d5c1b4c0357053500d5c13dc0357058d00d5c0e340357088100d5c16cc035701cb00d5c0f54035703df00d5c1a7c0357024b00d5c03b4035700f300d5c1a2c03570b3d00d5c074c0357060500d5c1ea40357030700d5c0744035702d700d5c206c035705db00d5c06ac0ca501cb85428072e076601cb82b68072e0a6a) (ReplayFast.packedGroup 0 0x3570a8500d5c180c0357))))
def a3 : List (Nat × Nat) := [(39,0xd283f81ea0e1068033817609003a81b80bc04c024010407c03a01b008002200e), (101,0x34a05102780e806c021), (113,0x8003d41c80e106802d013e084), (115,0x1a507082dc1200510278104074036), (126,0xe820f504081fc0ea041), (174,0x1c5c1fc0e405a02b8144072037819009e022), (213,0x6941ea0e005b82bc1200510278104074020), (233,0x19cc2000f107203401680af05281c0098048), (273,0x74036286941c80ae037017808203e010007c02200e), (280,0xfe057010407e01f), (282,0x1ea0f107783901c20d006683241760b405802b4144070), (286,0x1c5c1fc0ae03f01c80de04f), (315,0x1a5070837c1200510278104074036), (325,0xf1072038416e0ae051010407e01f), (340,0x3819888aa81a5072030010006e032017807c030017808003e00e), (344,0x34a0f1072038416e05f02a013c07401f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5110172c1494114502e382d780b8e120a02e3838680b8e087602e3835980b8e090a02e3824380b8e00de02e3838380b8e032a02e380bf80b8e1422082a8170c170405c303030170c0c1405c305db0170c0ad40b8902b182b680ac60a6a02b1827b80ac6074602b180ae80ac60cc602b1832d80ac6161e07a88145c02ac0517028b021d405d615ce01758369805d60dba0175834c805d6120e0175815881ac202b703b300adc15b402b7038b00adc2a1402b702c300adc0b7402b70b3f00adc13dc02b7058d00adc21ec02b705af00adc180c02b703b100adc136c02b7090500adc1c3402b7053500adc12d402b709f500adc167402b7015b00bac2bd402eb06d100bac10ec02eb041300bac285c02eb06d700bac1af402eb066f00bac2c3c02eb06e100bac1bec02eb05b900bac123c02eb044300bac187402eb049100bac17ec02eb00fd00bac24bc02eb0a1d00bac246402eb02b300bac019402eb018b00bac216c02eb082b00bac20b402eb01750170c283c05c3091f0170c26ac05c3017f0170c05cc1129015b81d98056e0ada015b85428056e05ba015b859f8056e0b5e015b84fa8056e15ce015b83698056e0dba015b834c8056e0dd2015b829a8056e09ee015b81d88056e096a015b84828056e0b3a015b82c68056e02b602e1824880b860d6602e1830e80b860b9e02e1833780b86091e02e1833980b860dc202e182f280b860dae02e1836380b8612f602e184a980b860d7a02e184db80b860df602e1838880b8612f202e1838080b8600d202e1805e80b8601fa02ae816ec0ecc05bb0535016ec13dc05bb060705c740b0e06c202c385c7828ca02b7090500adc17ec02b7071100adc0ecc02b704f700adc163402b70a8500adc15b402b7087b00adc16bc02b709f500adc2b9c02b706d300adc1b7402b7069900adc0ec402b704db00adc14d402b704b500adc056c058705cf0161c19bc058706730161c038c058705e50161c2cfc058707010161c03f4058701ab0161c1b5c058706e10161c123c0587092f0161c2874058709e90161c0abc05870b390161c01ac058706fb0161c0acc0587018b0161c20ac0587082d0161c283c05870a030161c05cc058704cd0161c2394058704e1042340ace0d7202b3834b80ace175e02b3841e80ace106202b384578280a055f03b10157c2174055f09150157c018410a501ab82d7806ae076601ab829a806ae076201ab825a806ae0b3a01ab85bb806ae12f601ab834b80aa202b7090500adc1c3402b703b300adc14d402b704f700adc0ec402b704b500adc167402b7058d00adc1ac402b7041b00adc187402b705bb00adc2dfc02b7048f00adc10a402b70b3f00adc1b8402b7006b00adc1b5c02b70b7700adc1b1c02b7069700adc1af402b70b3b00adc1bec02b7006904bc4039e0b5e00e780658039e13ea00e785738039e0da600e7836e8039e0d3200e783748039e076200e780108039e0d2200e7826d8039e076600e783478039e0ada00e785758039e0d7600e784828039e0e1a00e7829a8039e09ee00e7825a8039e0b3a00e782c68039e01ce015b80d58056e14b2015b81578056e01f6015b821d8056e08ba015b83588056e0d66015b80388056e0c3a015b82fd8056e091e015b83708056e0dae015b85bb8056e0d8e015b834b8056e0d7a015b837d8056e02b2015b80ad80ace090e02b384af80ace015a02b3807e80ace039602b384a980ace167602b3803380ace0186096480adc0ecc02b7053500adc0ec402b704b500adc167402b7058d00adc187402b7048f00adc1b8402b706d700adc1b1c02b706bd00adc1bec02b70b7700adc1a5c02b7007100adc2a1402b7056d00adc241402b7070d00adc13dc02b705b900adc198c02b7024f00adc221402b7065500adc2cfc02b7039500adc02ac02b7097900adc01a402b709b900adc2cec12a5015980ad8056602b202b3838280ace0abe07068157c2bac055f06bb0157c06ac055f0a590157c16bc055f0a850157c0ec4055f04db0157c0ecc055f056d0157c2414055f070d0157c14d4055f04f70157c12d4055f059d0157c0e34055f03d50157c0f7c055f06a10157c1a7c055f03d10157c0384055f00ed0157c03cc055f06b90157c2ddc055f05f50157c1a2c055f06fb0157c1b5c055f0b390157c1b84055f048f0157c1874055f04910157c17ec055f0b370157c0abc056702b30161c0f94058705b90161c221c0587024f0161c2cfc058700ab0161c0b0c05bb0933016ec030c05bb0937016ec068405bb019f048f40b0e076602c382b680b0e0a6a02c3854280b0e0b7202c3844380b0e167e02c3830180b0e09ee02c3833480b0e076202c3825a80b0e0b3a02c3834f80b0e16ee02c3836b80b0e0dc202c3824780b0e0c3a02c3824880b0e0d7202c3837d80b0e15d602c3835d80b0e0d4202c3848280b0e0e1a02c3857480b0e0b1a02c384a880b0e0d8a02c3859d80b0e058202c380ee80b0e03c602c3803480b0e061602c3841880b0e05a202c3830880b0e06ca02c382ed80b0e062607948159c0ec4056704b50159c1674056703b30159c14d40567069f0159c2ddc056706d70159c1b840567048f0159c1874056704910159c17ec056706b90159c1bec05670b390159c2bac056706bb0159c1a84056705af0159c136c0567056d0159c24140567070d0159c13dc0567058d0159c066c056700ad0159c072c056709510159c2cec056700c30159c0634056708650159c2cbc0567082d0159c05d4123d02af81d880abe096a02af82ce80abe076602af829a80abe0d3e02af85bb80abe0dae02af837080abe091e02af830e80abe092202af82fd80abe0d7202af837d80abe167202af857580abe0d7602af835080abe0b5e02af854280abe09b602af82b680abe120a02af838680abe09ee02af82c680abe075e02af833180abe07ca02af805680abe039602af84a880abe167602af806180abe031a02af843280abe165e02af841680abe02ea091e80e5c17ec0397093300e5c030c0397018d00e5c28e41055) (ReplayFast.packedGroup 3 0x7a900cac196c032b02c300cac0b74032b0b3f00cac16bc032b02f300cac10ec032b06b100cac1214032b048700cac01bc032b0195017bc269405ef0937017bc1a5c126902f381d980bce0ada02f3830180bce09ee02f382c680bce10f602f3818080bce0bb602f3815e80bce0d0e02f3819680bce0a6a02f382e780bce0ce602f385c680bce0f1e02f3802880bce072602f3856982b1205cb058d0172c0ecc05cb05350172c15b405cb0a850172c180c05cb04f70172c21ec05cb03730172c1ea405cb02e10172c196c05cb02dd0172c2cfc05cb055f0172c15c405cb03010172c0b5405cb02030172c1a0c05cb02d30172c176c05cb02e30172c173c05cb08a90172c1f9405cb08050172c1d1c05cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59f00cac1714032b058500cac0c04032b019500ccc2494033307b900ccc0664036f05cf00dbc2e34036f08cb00dbc178c036f01b7011dc08ec0f8d019982d7806660876019982438066609060199803780666033202f3804880bce134a086480cac2a14032b058d00cac0ecc032b053500cac13dc032b056d00cac21ec032b060300cac0dcc032b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x53500cac13dc032b056d00cac21ec032b060300cac0dcc032b07a900cac196c032b02c300cac0b74032b0b3f00cac0ec4032b069100cac136c032b02e100cac0b94032b) (ReplayFast.packedGroup 0 0x32b0a8500cac1634032b068f00cac0ecc032b))))))
def a4 : List (Nat × Nat) := [(115,0xd282dc1200510278104074036), (172,0x1d08e060e4037819009e02f), (173,0xd283d41a00ae04881d40dc06002f013c08203e01d00d8050020), (186,0x34a0f107202dc0c005f02a013c07401f), (202,0x1bb43641a5080034019c0ae04881b80c005e02080f8052020), (213,0xe066220d2839010006e032017808203e017808003e00e), (229,0xe847032aa03d41c80c004001fc0ea06e032017807c03001780a404000e), (325,0xf107202dc15c0a2030010407e01f), (343,0x34a14009703d418008003f81d40dc03e01d00d806002f014008003e00e), (344,0xe2e0f507883401680b005702940e4070037819009e022), (345,0x358969829c11e03701780a804f01f008003e00e), (353,0xd283c41c80d006702b812200f), (366,0x34a0f1072034013e091), (368,0x8003d41e20ee07203401680b00568288122070), (369,0x6ed0d283f81f80ea072038015c06e03201800bc04101f00a404001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3f0027c2944009f09090027c013c02b705b900adc298c02b7066b00adc08ac02b707ef00adc039c02b7030b00adc181402b702bd00adc07ec02b7099302ed4039e05a200e783088039e062605da802ac2b9c00ab06db002ac1b8400ab048f002ac187400ab0a85002ac180c00ab03b3002ac15b400ab06d3002ac163400ab038d002ac015401cf03d30073c03ec01cf00f10073c03dc01cf06b10073c19bc03a500558542801560766005582b6801560a6a005582d9801560b1a0055827b80156110200558573801560db60055837080156091e0055830e801560922005582fd8015607620055825a801560b3a00558353801560d8e0055835e801560df6005582d7801560c060055826d80156120a0055838680156071a0055816e801561392005582c480156166a0055859f80156141a005581bf8015603ea0055812880156089e005584848015608aa005580768015601e6005585cc80156160e00558224801560d520055849780156143a00558159801560316005584158015600aa00e781608039e101200e7830880c1a00ab0a85002ac15b400ab0535002ac105400ab07a9002ac28e400ab02d5002ac06ec00ab07c7002ac015401cf037d042d40386019600e18542803860c0600e181d980386004200e18347803860ada00e1829a8038609ee00e182c680386071a00e180738038610f600e180708056e0b66015b84e48056e0b12015b859a8056e0496015b80ed8056e0cca015b822e8056e034a015b80798056e0cd6015b822b8056e02b6019983d48066603e2019980fc806660b92030680adc06c402b702c100adc194c02b7030700adc0b5c0bb500e181d98038609ee00e182c680386019600e1854280386004200e18347803860ada00e180738038610f600e18301803860a6a00e184fa80386071a00e180ad8038601c2019980768066601e6019980b9806660f52019980cc806ce0b7201b3833182c3a0333058d00ccc0ecc0333068f00ccc15b40333053500ccc27d40333015b00ccc05cc033307a900ccc0e5c0333090500ccc0ec4033304b500ccc1a44033304db00ccc2b9c033306d300ccc1b740333069900ccc1ba4033306ff00ccc2a140333060300ccc13dc0333087b00ccc0ac40333038b00ccc0b0c033302dd00ccc2cfc033305af00ccc08c40333018700ccc06640367044300d9c1c040367042d00d9c1c440367006b04964066606e6019981d9806660b1a019984828066607620199825a8066609b6019982b68066613ea01998573806660da60199836e806660d3201998374806660dfe01998542806660c060199827b8066610f601998158806660716019981618066605ba0199859f806660b5e0199829a806660b3a019980bf8066602da019980cc806ce0dae01b38370806ce091e01b38497806ce143a01b384f4806ce02de01b380c5806ce056601b3837d806ce0d7a01b384ab806ce0da201b3803580aba02df06d700b7c1b8402df048f00b7c187402df049100b7c20ac02df082d00b7c283c02df016f0501406660b5e019981d9806660a6a019981d880666096a019982ce806660b1a019983638066615ea019984bd806660d7a019984d2806660df60199848680aba02db05af00b6c0ec402db04db00b6c0ecc02db056d00b6c14d402db04b500b6c241402db059d00b6c163402db091f00b6c217c02db05fb00b6c05b40333049100ccc1f4c0333061d00ccc123c033306e100ccc1b5c03330af500ccc25ec1259017f81b9805fe0766017f82b6805fe150a017f8161805fe05ba017f859f805fe09ee017f82c6805fe10f6017f82d7805fe0c06017f829a805fe0762017f825a805fe0756017f82ed805fe02fe0199836b8066615ea019984bd8066612a6019984d280666014a085c80bfc088402ff02bf00bfc1aa402ff06e300bfc06c402ff079300bfc075402ff01d700bfc164c02ff059f00bfc184402ff01b300bfc202c02ff028700bfc0c0402ff07b300bfc299402ff052f00bfc2afc0e9d017381d9805ce0b1a01738482805ce0d1e017381d8805ce096a01738348805ce09b6017382b6805ce15ce01738369805ce0dba0173834c805ce0dd20173837f805ce150a01738301805ce09ee0173843d805ce0562017381c5805ce05860173816e805ce167e0173829a805ce0b3a017381bb805ce0b760173832d805ce0462017380c3805ce02ea017384a9805ce0fa6017384ab805ce083e0173836b805ce02da0173837d805ce0dc201738247805ce0c3a0173850e805ce092201738159805ce031601738415805ce105a01738507805ce1406017380b7805ce02e6017f842f805fe02fe08e480c3c066c030f01a100c3c067c030f048b00c3c249409190175859f805d60462017582d7805d60716017581d8805d609b6017581d9805d60ada0175829a805d6096a017582ce805d60b1a017580ba8061e15ea018783688061e08860187836b8061e0d7a018784d18061e1286018783708061e0df60187802a8061e091e0187842d8061e0c3a0187850e8061e0922018781598061e0bf6018780c58061e1056018784168061e030e0199850780666123e019980b7826aa02eb0b3f00bac08c402eb05af00bac0ecc02eb053500bac0ec402eb04b500bac241402eb059d00bac01bc02eb017500ccc1c040333071100ccc17ec0333049100ccc18740333093500ccc123c0333069700ccc1b84033306d705bb405d6167e01758508805d6134a01758415805d6126e0175851c805d60d2e017582fd805d60922093480adc0ecc02b7058d00adc241402b7068f00adc0ec402b704b500adc1a4402b704db00adc15b402b709f500adc2b9c02b706d300adc1b7402b7069900adc1ba402b706ff00adc2a1402b7060300adc13dc02b7087b00adc0ac402b7038b00adc0b0c02b702dd00adc2cfc02b705af00adc14d402b7017500adc0a2c02b7015b00ccc0dcc033307a900ccc196c0333019500ccc0ebc0333066f00ccc10ec033306b100ccc121c0333006f00ccc24d4033309a500ccc24dc0d2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f82478013e0c3a004f82488013e0bf6004f802a8013e085e004f85458013e02b2004f84bd8013e009e015b843d8056e05ba015b859f8056e14a2015b84848056e0552015b81d78056e01fa015b822a8056e0b72015b832d8056e161e07a88027c2414009f070d0027c0ecc009f00210027c1a3c009f056d0027c0ec4009f06910027c136c009f0ae70027c0384009f06db0027c1b84009f048f0027c1874009f04910027c27d4009f00cb0027c1114009f00550027c10bc009f01590027c1a9c009f0a8b0027c2a14009f06030027c0e2c009f05350027c13dc009f058d0027c0e34009f03d30027c03ec009f00f10027c03dc009f06b10027c1124009f06a90027c19bc009f02770027c038c009f) (ReplayFast.packedGroup 2 0x4f80658013e150a004f83018013e0762004f80108013e0d22004f826d8013e0766004f83478013e0ada004f84828013e0e1a004f829a8013e09ee004f825a8013e13ea004f85738013e0b3a004f82c68013e071a004f82d78013e01c2004f83538013e0db6004f82228013e16ee004f83708013e0d2e))))
def a5 : List (Nat × Nat) := [(39,0x34a0510278104074036), (115,0xff07b83d41e20ed07203341680a2), (182,0x6941ea0ae04f02000f807803a81b809e04101f00a004000e), (183,0x6230d285f81c808003f81e40dc06402f015007c01f), (185,0xd906941a00ae05682440c205e02a013c082020), (186,0x6941fc0f5057027810007503701780a804f02080a404000e), (191,0x6941ea0e0068033816e0ae054824410007f03e81b80bc04c024010407c020), (195,0x3641a507f02040c2041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38d001ec263c007b0a85001ec2884007b036d001ec231c007b09a9001ec02dc007b00cb001ec19b4007b09d1001ec0e8c007b0af3001ec04e4007b00e1001ec2cfc007b0927001ec23ec007b0043001ec0104007b003d0078c1a5c01e306bd0078c255c01e30b7b0078c1b4401e306d70078c197401e306e10078c123c01e3061d0078c124401e305fb0078c242c01e307110078c063401e307010078c286c01e30b2f0078c05bc125500e185138281201970a850065c2b9c019708ff0065c281401970aa30065c09340db500b781d9802de0a6a00b781d8802de096a00b782ce802de0b1a00b78355802de089600b78370802de0dae00b78363802de0d7a00b7837d802de11f600b784bf802de049a00b784ed811da0047004f0011c2b9c004706d30011c1b74004703b30011c00840047068f0011c15b4004705350011c13dc0047059d0011c16340047038d0011c19dc00470023005bc27c4016f05dd005bc28f4016f0973005bc181c016f045b005bc1aac016f044b005bc1ab4016f06e1005bc0674016f061d005bc1b5c016f0b0d005bc18d4016f06c7005bc1ac4016f06bd05444008e0cee002380278008e0766002380108008e0d1e002382b68008e0a6a0023827b8008e13ea002382c68008e071a002380658008e016e0023822d8008e004600e18542803860c0600e182db82c8a0047059d0011c1634004706d90011c1b1c004706bd0011c0f54004703b30011c13dc0047038d0011c008c01c309470070c117401c30a2303044032e076600cb82b68032e0b1a00cb81d78032e161a00cb831a8032e153a00cb84c78032e150a00cb854d8032e06da00cb80708032e06d600cb81218032e01d600cb84fe811da016f0677005bc0ecc016f056d005bc13dc016f059d005bc1634016f038d005bc02dc019700cb0078c263c01e30a850078c038401e3023f0078c03ac01e306ab0078c0f6c01e306e10078c248c01e306d70078c038c01e306c70078c1af4128d00eb81d9803ae0ada00eb81c6803ae12e200eb84a5803ae0bde096e8070c0ecc01c3056d0070c0e3401c3044b0070c0f4c01c300230070c113c01c305ef04b74032e076600cb82b68032e0a6a00cb827b8032e0b1a00cb83018032e10ea00cb85918032e033a00cb82db8112a016f0677005bc2b9c016f06d3005bc1b74016f03b3005bc15b4016f0aeb005bc1aec016f0905005bc1c34016f0535005bc13dc016f058d005bc0e34016f036d005bc177c016f05e1005bc2a14016f0b3f005bc180c016f0875005bc2c8c016f03a3005bc16dc016f05b9005bc16cc016f0689005bc1aac016f044b005bc1ab4016f0437005bc11f4016f0477005bc0f6c016f0999005bc1a5c016f06e1005bc08fc016f061d005bc02dc019701070065c0434019706d70065c12440197046d0065c119401970ba70065c03d4019704270065c1ea4019706050065c2cec0197021d0065c0c04019709e90065c1dcc019703430065c064c08f5004f81d98013e0042004f83478013e0ada004f829a8013e09ee004f84fa8013e0b1a004f81c68013e0196004f85428013e0c06004f8027803860cee00e1843a80386161a00e185918038601c200eb8075803c600aa00f182ef803c601f600f181ef803c6089e00f18078803de01ee0113811f8044e08de011382338044e01ea011383d48044e0c0a0113810e8044e0602011383be8044e0c22011383278044e0a3e080e807dc015401f703b3007dc14d401f704f7007dc0e3401f7058d007dc15b401f70603007dc19dc01f70b0d007dc2c8c01f70875007dc03ec022700ed0089c03cc022703d30089c0f64022703d70089c08fc022700f50089c1ea4022706050089c0874022703010089c1df4022706110089c193c0227051f0407403d60cee00f5811f803d6161a00f58116803d605aa00f583b9803d6060200f5810f803d60a4200f582e4803d60bb600f582f1803d60a56096a802ac0ecc00ab0535002ac13dc00ab038d002ac163400ab056d002ac180c00ab0677002ac2c3400ab0b23002ac21d400ab0ae7002ac067400ab06db002ac0f4c00ab0055007ac03ec01eb00f1007ac03dc01eb07a9007ac113c01eb0449007ac08d40d5100eb8575803ae0d7600eb8542803ae076600eb82b6803ae0a6a00eb827b803ae071a00eb82c6803ae0c0600eb8586803ae164600eb82d9803ae14b200eb82dc803ae074600eb81c5803ae120a00eb8386803ae076200eb825a803ae15ce00eb82ce803ae0daa00eb836c803ae0c7600eb81ea803ae08c200eb8218803ae0dc200eb8363803ae0d2e00eb807d803ae01ee00eb8543803ae174e00eb8247803ae0d7a00eb822e803ae08ae00eb830e803ae0df600eb82ef803ae12de00eb8071803ae092200eb859f803ae0c6e00eb813f803ae140600eb85d7803ae00d200eb84b6803ae167609528070c0ecc01c300210070c1a3c01c3056d0070c032c01c30a850070c163401c3004f0070c19dc01c30b0d0070c13dc01c308750070c2b9c01c3038d0070c27c401c305dd0070c038401d7019d0075c200c01d706d50075c03ac01eb00d900d2403ae076600eb827b803ae0b1a00eb833b803ae0bba00eb8347803ae0ada00eb84f8803ae161a00eb8301803ae0a6a00eb806f803ae022600eb83438031a01c303b30070c13dc01c3058d0070c013c01c306770070c177401c300210070c1a3c01c3056d0070c0e3401c309f10070c032c01c30a850070c2c3401c308750070c180c01c305350070c2b9c01c306db0070c111401c300550070c1ea401c300e10075c112401d700df0075c1a1c00a100e1837080386091e00e1830e8038609ee00e1833b803860bba00e181c68038601da00e18075803860d6200e1807a81aa200ab0ae7002ac1b6c00ab03b3002ac14d400ab04f7002ac0e3400ab058d002ac15b400ab0603002ac19dc00ab0b0d002ac2c8c00ab0875002ac2c4c00ab0229002ac205c00ab01eb002ac089400ab0301002ac176c00ab0b21002ac0b4400ab044f002ac03b40dc5) (ReplayFast.packedGroup 3 0x410078c1b4401e30b110078c2ce401e3059d0078c163401e306bd0078c1b1c01e303730078c255c01e300af0078c187401e304910078c17ec01e305bb0078c16bc01e303b10078c136c01e303b30078c15b401e309050078c1c3401e304f70078c27d401e30aeb0078c010c01e3065d0078c1a5c01e300a50078c063c01e30b2f0078c05bc123d00a5842e8029610ca00a58052803c60cf200f180498247a008709f50021c24bc008709e901574010607660041829a8010609ee0041812582c9a007b03af001ec0d8c007b0023001ec16bc007b004f001ec0ec4007b0021001ec1a44007b04db001ec0ecc007b068f001ec15b4007b0905001ec1c34007b04f7001ec27d4007b059d001ec1634007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf5826d803d6123e00f58475803d6074e00f580b7803d605ae00f580c5803d6060e00f585d7803d6106200f580f5803d603c200f5815c803d615ae00f581b2803d60eae00f583f4803d6042607948078c187401e304910078c0ec401e304db0078c0ecc01e3056d0078c241401e3070d0078c167401e3058d0078c1af401e306c70078c1a9c01e3) (ReplayFast.packedGroup 1 0x3d60d7200f5834b803d60b1a00f581d9803d60ada00f58331803d6120a00f5830e803d6092200f582fd803d60e2200f58380803d60c0600f581d7803d60762))))
def a6 : List (Nat × Nat) := [(17,0x1a50288100074036), (30,0xd284041e00bb0488144074036), (32,0x6941e20e406782ec16e0af), (33,0x6b10d283d418008003f81d40dc03e01d00d806002f014008003e00e), (39,0x1a5028813c074036), (42,0x34a0f507882ec140090028813c080036), (82,0xe825a82bf85001ea0c005602000ea04101f00c005a020), (91,0xd2833817608e027010406c021), (101,0x34a0f0072038019e0bb0488144082036), (112,0xd283901c20d006782a413e091), (117,0x34a0f5067830417c0a004801c40a2021), (120,0x6b12e886941ea0f106782ec15208003f81d40bc04101d00d804001f), (122,0xd626232d306942020f507883b81a00bb05b82c015207c03a81b80bc05401f008003e00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13984cf804e616220a168089c16bc022703b30089c14d4022703b10089c12d402270ae70089c16740227058d0089c1b54022706d90089c18ec022703d50089c26440227045d0089c108c022706e10089c1b1c022706970089c25d4022701870089c123c022706bd0089c175c022706fb0089c00ac0227003f0089c02f412c900318011800c6009e003181d8800c6004200318348800c609b6003181d9800c60d1e003182b6800c60a6a0031827b800c615ce003182c6800c6071a003180188044e0daa0113822d8044e0c2a0113809c8044e0c060113801e8044e171a011380c78044e0b76011280c7c1634031f03b300c7c15b4031f066300c7c1184031f05af00c7c0b74031f0b3f00c7c2644031f053500c7c13dc031f0b8500c7c0e54031f03af00c7c1674031f06d900c7c1b1c031f06bd00c7c23ec031f061500c7c2e34031f05b700c7c21ec031f060300c7c2b9c031f06d500c7c1b84031f048f00c7c1874031f049100c7c0ec4031f04b500c7c1bec031f063b00c7c1a5c031f090500c7c1c34031f07a900c7c105c031f00cd00c7c0c1c031f02c500c7c176c031f033f00c7c056c031f0b2b00c7c10c4031f065d00c7c25ec031f0b11052a404e615ce01398018804e60daa01398370804e6091e0139830e804e60922013982ce804e60b1a0139836c804e60d8e0139835e804e607660139829a804e609ee01398027804e608b60139830a804e6088a01398011804e6076201398010804e60d220139826d804e60d1e013982b6804e6071a01398542804e606da0139847d804e6144a01398502804e615460139844e804e601c20139851f804e6154a01398553804e2006300230018c16bc0063004f0018c0ecc006300210018c1a3c0063056d0018c13dc006306910018c16340063038d0018c00c4031f003d00c7c2a14031f0a2100c7c0db4031f00b700c7c032c031f05ef0339400f60766003d82b6800f60a6a003d82c6800f60c06003d80c6800f60b6e003c80c6c13dc031b056d00c6c21ec031b053500c6c2c3c031b02e103d4400f60766003d82b6800f605ba003d82ce800f60b1a003d8355800f60dc2003d836b800f60d8e003d835e800f611f6003d8573800f60da6003d836e800f60d5a003d830e800f60922003d82fd800f6167e003d81d8800f609b6003d829a800f60b72003d82d9800f608fa003d84cd800f601fa01848018c008c0063004f0018c0ec4006300210018c1a44006304db0018c0ecc0063068f0018c15b4006305350018c13dc006309f50018c16340063038d0018c0ebc0063003d0018c19bc0063087b0018c0b74006306630018c2cfc006308ff0018c00c4031b044b00c6c11f4031b099b00c6c0614031b05b300c6c0ecc031b04f700c6c14d4031b058900c6c2724031b01f503324061615ce01858369806160dba01858356806160c3a01858248806160d5601858370806160dae0185816e80616167e0185805780616120a018583868061605860185821b80616162201aa8018c0ecc006304f70018c16340063056d0018c21ec006306030018c0d8c006305350018c0e34006306150018c2e14006305b70018c2e340063003100c2c1ea4030b00cd00c2c0c1c030b02c500c2c176c030b033f00c2c056c030b05c900c2c25ac030b01bb00c2c204c11b9015b82c68056e0766015b829a8056e0f52015b827b8056e0c2a015b83438056e0f72015b82af8056e0aea015b82e68056e1576015b856e8056e03760b2c8066c14d4019b04f70066c1854019b02e70066c0b54019b02030066c0b2c019b05c50066c1eac019b051f0066c028c019b07470066c13b4019b05990066c2af4157500a38139822d2006303b30018c14d4006304f70018c15b400630b850018c0e540063038d0018c185400630b8d0018c16dc0063058d0018c19bc006302dd0018c23fc00630b3f0018c198c0063087b0018c180c006303af0018c16bc00630ae70018c1b4c006306dd0018c1a64006303b10018c12d40063059d0018c0dcc006305bb0018c044c006306d70018c1b6c00630b770018c1b1c006309530018c0104006306970018c1af4006302310018c2bd4006306fb0018c19740063097b0018c00c40147048f0051c028c019b03070066c0b5c019b05db0066c0ca4019b032b0066c0c84019b00f70066c1534019b00fb0066c1e4c019b05a70066c1fa4019b021303ca4028e071a00a381608028e03da00a383728028e0f5600a382958028e0de600a380518033610ba00cd80a080336017a00cd84bb80336107a00cd835880336096200cd80668209a022705350089c15b4022705b70089c13dc0227087b0089c19bc0227038d0089c1b840227048f0089c1874022706b10089c044c02b7030700adc0b0402b702c500adc0ae402b7068700adc1aa402b705db00adc167c02b700ff00adc0cf402b706e300adc0a0c0fa9011382b68044e0cde011383708044e091e0113830e8044e0d620113829a8044e0b6e0113827b8044e170a0113830a8044e10f6011381c68044e05ce0113816b8044e0bb6011381948044e0656011381908044e01ee011382a68044e051a011385628044e01f6011383c98044e0362011380e48044e0d0e011383548044e0f6a0113807f81b8a01f70535007dc077c01f70503007dc15e401f70745007dc184401f7068503db403de0b9a00f782be803de0b3e00f783cf803de0f4200f780ec803de050a0592807ac14d401eb04f7007ac07b401eb01e1007ac1eac01eb07c1007ac141c0b250031835c800c60d2e003182c6800c60766003182b6800c60cc600318482800c60c3a00318248800c60bf600318388800c60e0200318057800c60cde00318358800c6075e003181d8800c609b600318386800c616220031832e800c6035600318504800c60d4e0031807a800c60056003180c5800c6105600318416800c613c6003180c2800c61406003182648209a005706b90015c1a5c00570baf0015c20f4005708310015c280c0057002b0018c009c006305d30018c00c40c49) (ReplayFast.packedGroup 4 0x1a580108069613ea01a58573806960da601a5836e806960d3201a5837480696004601a581d9806960a6a01a58347806960ada01a582db80696071a01a5827b80696168e01a582f3806960bde01a580cc80696072a01a585c980696167e01a580188069601de01a582d780696076201a583488069609b601a5825a806960b1a01a581bb806960f5201a5808980696027201a5836b806960db601a580c98069600820af480ccc1a440333068f00ccc061c033306b300ccc121c033300fd02fd4064e07660193829a8064e07620193825a8064e0b3a019382c68064e0d8e0193835e8064e0df6019385bb8064e0d2e019384828064e0e1a019380c78064e12ee019382488064e0bf6019381548064e0e220193858881c02031f003f00c7c02f412c901398010804e613ea01398011804e60062013981c6804e60d1e01398077804e60766013982b6804e617260139859f804e60a6a013982db804e609ee013985a3804e6072a013982f3804e60bde013982dd804e60226013981b9804e60c06013982d7804e6076201398348804e609b601398482804e60e1a0139825a804e60b1a01398370804e6091e0139830e804e6092201398358804e60bf6013980c3804e60e2201398380804e6015e01398078804e60df60139835c804e60d2e0139834f804e60bae01398083804e6021a01398015804e60dc601398354804e6007e0139805e804e6058201398594804e606f201398440804e612ca))
def a7 : List (Nat × Nat) := [(21,0x6b12d304780bc05401f008003e00e), (24,0x1a50488144074036), (30,0x1a508003d41e20d004881d409c041), (81,0xee07683a01ce0d0067832411c084), (102,0x10107883b81da0df068033c1600ad0540294142091), (122,0x1d20d006583181600a9052825812208e), (123,0x1f80f607703b41d00e4068033c18c0ac054828811c084), (125,0x3c41da0e807203601ac0d006382a414e0a5), (137,0x1b20d283f81c00ba05602400bc05402080e804001f), (156,0x65f0d283c419e0a90470144074036), (173,0xd283f41f00ee07603a41c80df068033c1900bc05802a0142091), (194,0x34a0f1072034019c0ae04882000fe06402f0138082020), (198,0x10007a83c41dc0d005a0294122070), (199,0x169823e0c004000f806002d012808002200e), (201,0x6c531106941fc0e406002000c805e01f00c005e02d010007c02200e), (204,0x1bb43641a507f0380102041), (210,0xd283c419e08e02880f807403601800b402200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67d010ec14840ed5020382b68080e0cde020382f78080e09ee0203829a8080e0bf2020382db8080e0bb6020380fa8080e0406021d8182808760616021d80f380876056a021d8196808760f52021d82cf808760f12021d83288087603f6021d80fb808760e76021d855c80876156e07828101c15b4040705db0101c19bc040705ef0101c14d4040705b70101c13dc04070203010ec2c3c043b0303010ec1ea4043b02b502e24080e0a6a020380ff8080e0f52020383cf8080e03ba020380f18080e0abe020382be8080e0fd20203833e8080e0ffa020382aa81d1203eb056d00fac176c03eb066f00fac14d403eb032300fac0c5c03eb032500fac0c2c03eb030300fac167c03eb078900fac194403eb01ff00fac15fc03eb057b00fac1cec03eb07e703c14076e0ada01db83378076e09ee01db82f78076e0ce601db829a8076e0b6e01db80fa8076e03b6020382ed8080e06460203818b8080e0c22030a80edc17bc03b7080d00edc076c11d901f5829a807d609ee01f582b6807d60b6e01f58337807d6160a01f582f7807d60ce601f582fc807d603ea02038101808760bb6021d840680876055a021d8168808760a46021d83c5808760a5a05e28101c14d4040705b70101c07e40407030b0101c079c040702b50101c1ea40407059f0101c07dc0407028303f9407e6074e01f9827b807e60a6a01f982fc807e60b6e01f98174807e603fe01f98308807e60f5201f9843c807e603ae01f983d0807e604f201f980f1807e60a4601f983f4807e60a02074a80fac14d403eb04f700fac15b403eb066f00fac2c1403eb067300fac076c03eb05db00fac0e9c03eb01e100fac0ba403eb01ff00fac0b2403eb061100fac1ea403eb0ab100fac21e403eb01d700fac1e8403eb01e300fac148c03eb07e900fac14040e9501e1829a80786061601e180f380786056a01e183d4807860b3e01e180fe807860b0e07d680edc203403b7033900edc148c03b7061b00edc14ac0bc501a581c6806960b1a01a58010806960d1e01a581d9806960a6a01a582b680696004601a5827b80696022601a58307806960bf201a5859f80696027201a581b0806960b6e01a580188069601de01a582d780696076201a5825a806960b3a01a582f3806960cc601a585a48069603aa01a580d28076e0ce601db80ed8078613c201e1836c80786088a01e1836380786043601e1835e80786102201e1837d8078611e601e183438078608ae01e185da80786001601e180f0807d6106e01f5805d807d603ea01f98406807e6067201f98291807e60c3601f982958178a03eb045f00fac21f403eb037b00fac19f403eb059300fac0a1403eb050500fac1ed403eb07d700fac0b240c8901e181af80786166601e183518078605aa01e1847b807860c3601e183eb807860506064480edc163403b703b300edc15b403b7066300edc0e3403b704f700edc179c03b7067300edc14d403b70b4900edc16dc03b70ae700edc093c03b7022b00edc1b6c03b707ef00edc23bc03b7078900edc194403b7064f00edc147c03b701d900edc1aa403b7010300edc1b8c03b7080d00edc2b1c03b7031502ed407660b6e01d9857f807660d0a01d98325807660f6e01d9815e8290a03ab03d300eac093c07a901a581d980696004201a58347806960ada01a581c6806960a6a01a582c6806960cc601a585a4806960bce01a582db8069609ee01a5857380696034a01d58127807560daa01d5822e80756020e01d58086807560dc601d5857f81aa2034b03b300d2c14d4034b04f700d2c2b9c034b06db00d2c113c034b010700d2c0434034b06e300d2c2bfc0d51013981bf804e604620139833182d22022703b30089c14d4022700210089c1a3c0227056d0089c16dc0227038d0089c008c022700310089c03bc022704f70089c2e4c02270b470089c2cfc022703950089c179c022705ef0089c044c02730041009cc04e4034b037f00d2c2c9c046100418575801060d76004184ce80106008201a5834b806960bae069e8020c0ecc008305350020c0ec4008304b50020c167400830b770020c18ec0083004103534044e0766011383478044e0ada01138089801be00de01a584ba8069600e201a5803d806960d4e01a5836c8069600820a168037c0f4c00df03d50037c254400df00410037c01bc07a1011381d98044e0d1e011382b68044e13ea011381bb8044e00ee011380358044e022601a581e980696008203d0809cc00c4027303b3009cc00840273068f009cc15b402730535009cc0ec4027304b5009cc16740273058d009cc075402730377009cc0694027307a9009cc1a7c0273013900ecc1b5c16ed01d580108075613ea01d58573807560da601d5836e807560d3201d5837480756004601d581d9807560a6a01d58347807560ada01d582db80756071a01d5827b80756168e01d582f3807560bde01d580cc80756072a01d585c980756167e01d580188075601de01d582d780756076201d583488075609b601d5825a80756120a01d582ce807560b1a01d580e4807560dae01d58353807560db201d5837080756027201d5802080756091e01d5830e80756092201d582fd807560e2201d583808075603aa01d980db807660df601d9835e807660da201d980dd80766125e01d98508807661472082a80eac241403ab05fb00eac1c4403ab070100eac104c03ab01bb049d407260b5e01c9848280726076601c982b680726076201c9826d8072613ea01c98573807260da601c9836e807260d3201c98374807260dfe01c98376807260e1e01c9829a80726096a01c982ce807260b1a01c983638072612a601c9835e807260df601c980db80726091e01c9837080726036601c9857a80726127a01c980dd80726092201c984bb80726017a01c9851680726128201c984328072612ce01c980488247a0377070d00ddc17ec03770b1100ddc1c040e2101b7830e806de005601b78248806de017a01b782fd806de128201b78432806de0122091e80d9c2b9c036706db00d9c01040da9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3350101c1e0c0407073b03c54076e0b1a01db81d98076e0d1e01db82b68076e0cde01db827b8076e0bde01db83398076e0a6a01db83078076e0bf201db83bb8076e0fc601db81098076e0b6e01db83018076e0d0e01db80ed8080e0406021f84928087e0c32021f810e8087e043e022181858088603ce022182b981ee2043f02c7010fc0d04043f059f010fc1e24043f031f010fc148c0ea5021d82b6808760cde021d829a808760b6e021d827b808760c32021d82f7808760ce6021d810e8087e0616021f81698087e058e021f81a08087e0f52021f82cf8087e0f12021f80ee8087e0f42021f813c8087e0a460752810ec14d4043b04f7010ec079c043b07b9010ec15d4043b07c9010ec164c043b) (ReplayFast.packedGroup 2 0x80e0c06020381d98080e0a6a0203827b8080e0cd2020382b68080e0b1a020381018087e05a6021f81638087e0686021f819c8087e0f52021f833f8087e03ca021f844b8164a040706030101c0ecc040705350101c13dc040706690101c0c2c040706050101c1724040701fb0101c07dc0407))))
def a8 : List (Nat × Nat) := [(32,0x1a5078839019e09001d00d803e00f), (55,0x34a0f1072033c12004101d00d806202c), (137,0x6941e20cf0470144074036), (156,0x3d41e20e4068033c1680ae051010407e01f), (210,0xd283fc1e20cf02880e806c030), (217,0x32f06941e20e406782bc074036), (219,0x1ac4b4c0f506002000ea05e02a010407c030014808003e00e), (221,0x1c0c1fc0e403901bc0c802f), (228,0x188834a0fe07a83c419e09004001d40bc04101f00e806c030016008003e00e), (234,0x1fe0bf04800e806c010), (236,0x7b83c41c80de06c034019e0c905b0288110084), (237,0x6c834a0fe07883841a00cf064030017e08f), (240,0x2000fb07c83c41dc0ec072034019a0c405a02c414a070), (250,0xfc07b83d41e20ee07083781a00c005d82dc1680b2052827811e070), (252,0x4001f20f607883b41c80cf06682dc1680b2058829414208f), (257,0x1a508003f41ea0f107703401920c405d82c813c08f), (270,0x7e83e01ec0f507883841a00cf064030016e0b4059029411e070)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db0053c0664014f03b30053c14d4014f04f70053c183c014f05f90053c1ddc014f07e30053c084c014f058d0053c1a3c014f056d0053c2cfc014f01390053c16dc014f00310053c03bc014f06030053c176c014f00c10053c0c9c014f03290053c0cac014f03210053c029c01e303070078c03c4029f038900a7c041c029f068500a7c1edc029f058b00a7c09cc029f027100a7c1714029f05a700a7c1ea4029f01df03f4403c6071a00f181d9803c6004200f18347803c60ada00f182c6803c60bb600f184fa803c6004600f182d7803c6006200f18077803c6022600f1829a803c609ee00f18307803c60bf200f1859f803c6027200f180d2803c60fc600f183bb803c603b600f18573803c60da600f1836e803c60d3200f18374803c6033200f18060803c6064e00f182db803c60c0600f18053803c6060e00f181d8803c60d2200f1826d803c6120a00f180788053e0d62014f83598053e0876014f82438053e08de014f84e78053e12ba014f80dd8053e059202e28078c0e3401e303b30078c008401e3068f0078c15b401e3058d0078c176c01e309f50078c008c01e305af0078c00c401e300ef0078c044c01e305350078c13dc01e3060f0078c17e401e30b3f0078c04e401e301a50078c1f8c01e307770078c076c01e30ae70078c1b4c01e306dd0078c1a6401e306e90078c066401e300c10078c0c9c01e305b70078c180c01e300a70078c0c1c01e303b10078c12d401e306910078c167401e3014f0078c1a7c01e303e50078c0f6401e306b90078c2ddc01e30a130078c0b5401e306fb0078c1b5c01e307a90078c1b8401e300f102474053e071a014f81d98053e0042014f83478053e0ada014f82c68053e0bb6014f84fa8053e0046014f82d78053e0062014f80778053e0226014f829a8053e09ee014f83078053e0bf2014f859f8053e0272014f80d28053e0fc6014f83bb8053e03b6014f85738053e0da6014f836e8053e0d32014f83748053e0332014f80608053e064e014f82db8053e0c06014f80538053e060e014f81098053e0656014f81908053e0cfa014f82c98053e0a1a014f82828053e06c2014f81d88053e0d22014f826d8053e021a014f80c48053e029e01d783fe8075e0f4201d781ca8075e03ae022583d4808960cf60225816a8089603920225837181b5a031303b300c4c14d40313061100c4c1714031306e300c4c10d4031301ff00c4c1094031306d700c94053e0a6a014f813c8053e0af2014f81398053e0fd2014f83738053e0b4e014f816a8053e0ca607a88053c044c014f03b30053c14d4014f04f70053c183c014f05f90053c008c014f05af0053c0694014f07770053c1f8c014f02130053c0084014f068f0053c15b4014f058d0053c176c014f09f50053c00c4014f038d0053c03bc014f0b3f0053c04e4014f01db0053c2b9c014f06d30053c1b74014f06990053c1ba4014f01990053c0304014f032b0053c0c84014f067d0053c164c014f050d0053c1414014f03a70053c16dc014f03b10053c1a44014f04db0053c0bb4014f00a700a7c1ea4029f01fb00a7c19fc029f014f00c4c2adc03130aad00c4c2b0c0313059f00c4c1ff4031307b300c4c09cc0313010700c4c0f640313046f00c4c043408c5010780838062607be018980818119a020f010700c4c03fc07ad014f85588053e0abe014f83af8053e0fd2014f82a88053e0aaa07fc8053c0ecc014f05350053c13dc014f067d0053c164c014f050d0053c17e4014f03730053c16ec014f01dd0053c1fa4014f00a700a7c1544029f055503fe4029e06ca00a782868029e0a0a00a781ae8029e167e00a781b08029e0b5e00a785738029e0da600a7836e8029e076600a7829a8029e13ea00a782ce8029e0b1a00a785668029e0b2a00a782888029e06ce00a783f38029e0cfe00a781d48029e156e00a785618029e0b3e00a783d98029e073600a780538053e017a014f80c48053e1062014f841d8053e03fe014f80a98053e0442014f82588053e095e014e8110c1c8c0ff1015384dd81232029f090500a7c2164029f014f00a9c054c11c901ff8237807fe026604748053c16bc014f09f50053c1674014f08650053c2174014f05a90053c1c7c014f00a7050040306042600c181d98030609ee00c1829a803060bf200c182b6803060b6e00c18301803060b1a00c181c680306043200c1810f80306018201ff8192807fe065a01ff8185807fe03fe022183d48088603ba022183f4808860a960221828e81652043f0219010fc15b4043f0535010fc078c043f032f010fc1ea4043f02050185408660ada0219829a8086609ee0219858780866060a02198181808660f520219815a81712018303b30060c13dc018305350060c17e4018307410060c084c01830b3f0060c183c018303610060c15b4018305b70060c180c0183058d0060c0e34018300c1010cc1ea4043301fb010cc08140433030b010cc0c8c043302b5010cc19f40433059f010cc164c0433075f010cc19fc0433050d010cc1fa404330ab7010cc15440433055503fe40306074e00c18109803060c0600c181d9803060a6a00c1827b80306120a00c182ce803060b1a00c181c6803060b7600c180f78030603ca00c1843c80306061600c18310803060b3e00c1830880306074200c1810c80306063200c182bf803060afa00c182bd803060f2200c18566803060bc600c181b480306159e00c183c18030606fa00c182998030610ba00c1856080306017a00c180608087e072a021f841e8087e1062021f810f808860ff20221825080886093e0221842780886079e0221821480886020e0424810fc1c8c043f00270394407d6055601f58192807d6054601f582ca81fa203b703b300edc14d403b704f700edc183c03b705f900edc1ddc03b707e300edc084c03b7068f00edc15b403b705b700edc180c03b7058d00edc17bc03b7066f00edc19cc03b701db00fac2bfc03eb068500fac080c03eb05db00fac07d4043f02a7010fc21c4043f0651010fc14840c9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14f85738053e0da6014f836e8053e0d32014f81d88053e09b6014f81d98053e0ada014f80c98072201e305af0078c27d401e30ae70078c1b4c01e306dd0078c1a6401e303b10078c136c01e303b30078c15b401e303d90078c1b8c01e304350078c07fc01e306d70078c064c039100c181d9803060ada00c1829a8030609ee00c181c680306071200c18083803060d0a00c181018030605ae00c1819f80306066e00c1833f803060b2600c1827d803060a0200c1844b803060f9600c1817a803060c0a00c180f98030612d600c183c1803060fe600c1856582b42014f00210053c27d4014f0ae70053c1b4c014f06dd0053c1a64014f06e90053c008c014f01a50053c0e34014f05af0053c044c014f) (ReplayFast.packedGroup 2 0x18982d78062607660189829a8062607620189825a806260b3a018980c48075e16ee01d780a781a7a031303b100c4c136c031303b300c4c15b4031309f500c4c2414031306d700c4c1b840313048f00c4c18740313049100c4c17ec031301bb00c4c1c440313091f00c4c1c040313016f00c4c28440085014f82d78053e13ea))))
def a9 : List (Nat × Nat) := [(83,0x1a507e03c419e0bf02880e806c030), (96,0x1a507e83d41e20ee07002ec16409e048023c0a204d), (120,0xd283f81ea0f1070033c1980ae04802000ea04c02080f8074036018008003e00e), (131,0xe006402400a204d), (167,0x31106941fc0f5078833c12008003a817808203e01d00d806002f010007c02200e), (169,0xd360fe07e01f00be01f), (196,0xd283f81ea0f106782b812008003e01d40bc04101f00e806c030017808003e00e), (237,0x3641a507f03c41c20d0067830017e08f), (250,0x1f20f506c83241700b7059029813c08f), (268,0x2000f907a83c41dc0d005a02c014a070), (271,0x2000f907a83c41dc0d005c82d014a070), (272,0x2d015007403400e006c03000a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e1004ac1b5c012b0069004ac1ea4012b0629004ac012c012b05db004ac0864012b01fb004ac07dc012b0205004ac0c2c012b02bd004ac0cb4012b0687004ac11ac012b0789004ac040c012b073b004ac11d4012b01e103f54012e0766004b829a8012e0762004b825a8012e0b3a004b82c68012e120a004b83808012e0e22004b82fd8012e0922004b830e8012e091e004b83708012e0dae004b83638012e0d7a004b837d8012e0d1e004b82b68012e0cde004b81c68012e09ee004b82f78012e0ce6004b82db8012e0c06004b85738012e0da6004b84928012e0c32004b81698012e0916004b80fe8012e0616004b80488012e00960095857f802560d0e061a8025c0e74009705fb0025c12440097061d0025c123c0097038d0025c1a14009706df0025c004c009701030025c015c0097046b0025c2cc4009702b70025c21b40097004b0381401a60ada00698337801a6071a0069827b801a60bde00698339801a60a6a006982fc801a60b6e00698587801a603ce006980f2801a6061600698034802560bb6009581638025605a2009582cf802560d0a0095836f802560206009582358025604e607ca8034c078c00d301e50034c079c00d304550034c14d400d3038d0034c018c00d306110034c1a1400d306df0034c040c00d3046b0034c0a9c0f6d000b82c68002e0766000b80108002e0d1e000b82b68002e0046000b80188002e071a000b80778002e0226000b81b08002e0a6a000b827b8002e0c1e000b82fc8002e167e000b809c8002e034a000b80eb8002e0cde000b82f78002e0ce6000b80538002e0b6e000b83018002e0b5e000b84fa8002e15ce000b83698002e0dba000b834c8002e0762000b825a8002e0d22000b84828002e0b3a000b80a78002e08aa000b81f28002e0886000b83808002e01e2000b83888002e0bf6000b82488002e0c3a000b82478002e0dc2000b836b8002e0d8e000b835e8002e0df6000b84bb8002e007e000b80348002e017a000b8005802560bb6009582468025604320095810f8025610fa00958030802560c520095815f8025603ca009581858025600c600958308802560d0a0095836f8025602060095823580256054e07b68031c077400c703a70031c21e400c703170031c234c00c705230031c16540f29006181c6801860a6a006182b6801860b6e0061810f8018609ee006183078018606c2006181b980186002600618047801860f520061816a801860dde00618185801860a460061828d8018606460061815a8018611c2006183af81e52001703b30005c14d4001703b10005c12d40017059d0005c1634001709050005c1c04001707110005c17ec001704910005c18740017048f0005c1b84001706d70005c1b1c001706bd0005c1bec0017068f0005c15b40017066f0005c0e34001704f70005c17bc001706730005c16dc001706030005c16bc00170ae70005c1b4c001709250005c18640017048b0005c0254001708570005c002c00c303730030c1ea400c302d30030c07f400c300130030c186c00c30aff03434004e071a001383428004e0dbe001380818004e00260061823580186166208368005c0ecc001705350005c0e34001704f70005c180c001706190005c0ec4001704b50005c1674001709050005c1c04001707110005c17ec001704910005c18740017048f0005c1b84001706d70005c2ddc001706970005c18a4001709530005c079c001701e50005c0184001700630005c0c2c001708550005c20dc001702c70005c0b440017000b00b5c125c02d7068500b5c11ac02d70897034a4053e0766014f82b68053e0762014f826d8053e13ea014f85738053e0da6014f836e8053e0d32014f83748053e0dfe014f829a8053e096a014f82ce8053e0b1a014f80a7805ae0922016b830e805ae0392016b8247805ae01fa016b8370805ae0dae016b85bb805ae15ea016b834f805ae12ce022280a7c0ecc029f053500a7c0ec4029f04b500a7c1674029f058d00a7c17ec029f00fd00a7c0624029f016b00a7c123c029f06e100a7c1b5c029f0b7700a7c2bd4029f014f034f4075e13ea01d785738075e0da601d7836e8075e0d3201d783748075e076601d7829a8075e076201d7825a8075e0d2201d783478075e0b3a01d782c68075e033201d780608075e031201d780788075e039201d782488075e02d601d782478075e0dc201d7836b8075e16ee01d7857a8075e029e069e80b5c05ac03af05af00ebc0ecc03af053500ebc0ec403af04b500ebc27d403af059d00ebc163403af01d700efc010c03bf06d100efc285c03bf06bd00efc27bc03bf06fb00efc02f40055004381d88010e09b6004381d98010e0ada004384828010e0376004280ebc16bc03af03b100ebc136c03af03b300ebc15b403af090500ebc1c3403af053500ebc13dc03af04b500ebc167403af058d00ebc06dc03af06fb00ebc1af403af06d100ebc06ec03af0a110597407260b5e01c9830e80726139e01c98247807260c4e01c98370807260dae01c88078c241401e303e50078c110c01e307010078c053c01e307110078c1b5c01e305fb0078c1b8401e304910078c1874091d00c1848280306026600c1838080306090e00c183888030612fa00c182fd81242014f01a50053c0e34014f058d0053c0084014f068f0053c0ecc014f05350053c15b4014f00230053c13dc014f01130053c183c014f05f90053c2cfc014f01390053c0d84014f05b70053c00c4014f00ef0053c16bc014f09f50053c2b9c014f06d30053c1b74014f06990053c1ba4014f06910053c1f8c014f07770053c084c014f01db0053c0664014f00a70060c0eac018300c10078c03c403af018900ebc0e5403af0aff00ebc04cc03af03e500ebc11ac03af010d0243404ce137a0133809981ac2031305af00c4c0ecc0313053500c4c0ec4031304b500c4c27d40313059d00c4c16340313018900ebc0f4403af0af500ebc1b4403af06d700ebc1af403af06e100ebc1bec03af048f00ebc06dc03af002b00ebc063c1495) (ReplayFast.packedGroup 3 0xa782488029e091e00a784d58029e0bf600a780dd8029e0dc200a7807e8029e0dae00a785bb8029e0d8e00a7834b8029e0d3e00a7835e8029e0df600a7849e8029e12a600a7859d8029e00ce00a7806182592012b058d004ac0ecc012b0021004ac1a3c012b056d004ac008c012b0031004ac0e34012b00ef004ac044c012b0361004ac14d4012b04f7004ac183c012b05f9004ac2cfc012b0139004ac0694012b01d7004ac19bc012b05ef004ac029c012b05b7004ac180c012b03b1004ac1a44012b04db004ac27d4012b0ae7004ac1b4c012b06dd004ac1a64012b06e9004ac1bfc012b0905004ac0f94012b0443004ac1c04012b0461004ac1c44012b05fb004ac1244012b061d004ac123c012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb82c68002e0042000b83478002e0766000b829a8002e0ada000b80118002e09ee000b80898002e0c1e000b82fc8002e167e000b809c8002e06c2000b80188002e01de000b82d78002e0762000b83488002e09b6000b84828002e0e1a000b825a8002e13ea000b82ce8002e034a000b800580256012a00a784de8029e143600a7809d8029e026e) (ReplayFast.packedGroup 0 0x2e071a))))
def a10 : List (Nat × Nat) := [(5,0x6941e20cf02880e806c030), (9,0x69c33996982200fe072033c1980a104201f80a2030014808002200e), (33,0xe066b10d283f81ea0c004001fc0ea03e01d00d806002f014008003e00e), (37,0xe2e1b20d283f81fa0f1070833c15a07e028810406002f014808002200e), (48,0xd386732d304402000fe07c83d41e20de06782f816e0b4052828411e07e038014408203901800a4040011), (49,0x10007c839c17c0b805b82c41520a5050827811e036), (52,0x69c33983f81ea0f1070833c17c0b4054829411e07e038014406c011), (96,0xd8a1a507f03800be01f), (153,0x1a507001fc0be01f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85300a7c1374029f01550384404ee0f92013b83e5804ee09f60592805fc2a14017f0293005fc179c017f0ab5005fc0b44017f02d7005fc0b34017f02d3005fc0b1c017f07ed005fc1fbc017f0683005fc086c017f00bf009dc290c02770759009dc1f24027707cd009dc1584027702b7009dc1f2c027704f3009dc13ec0b2500bf810d802fe06fe00bf8542802fe074e00bf815e802fe062600bf82cf802fe0a6a00bf856f802fe15c200bf81fe802fe07ee00bf81d9802fe04be00bf8131802fe048200bf8123802fe0d6a00bf83c0802fe0c5600bf81ff802fe07f600bf847e802fe064a00bf8043802fe008e00bf804f802fe00b200bf83db802fe017200bf81ad802fe018600bf805f804ee10a2013b80af821b2027303cb009cc0f84027303dd009cc0f3402730043009cc1b5c027306e1009cc123c027300e5009cc0f6c02730a6d009cc2a140273061d009cc1244027305fb009cc0ee402730829009cc209402730393009cc04e402770831009dc02f40277018b009dc282c027703e5009dc179c027702d9009dc049c02770ad7009dc280c02770115009dc045c027703d7009dc23a4027702bd009dc0a4c02770aff009dc0d24027703d9009dc04b4027708eb009dc2ad4027707ed009dc1fbc02770313009dc04ec029f02cd00a7c0b1c0b3d013b8542804ee061a013b83c5804ee06f2013b81be804ee04b6085c8093c0b64024f05e70093c0e44024f03930093c0f34024f00430093c1b5c024f06e10093c123c024f061d0093c1244024f05fb0093c0ee4024f0acd0093c0494024f0127009dc0f64027708eb009dc0a4402770aff009dc0b4402770347009dc227c027703d7009dc046c027708e9009dc0c54027708e7009dc1a1c027702bb009dc15ac0ef1013981ee804e6079a01398021804e60dae01398370804e6091e01398536804e6104a013981c8804e61052013981c9804e60796013981f0804e601ca013981ed804e6150a0139830e804e60922013982fd804e60772013981b2804e6099601398357804e6140601398092804e6024e01398269804e607b201398475804e6107a01398148804e605a2013980c5804e61416013981f2804e60bce0139816c804e615fe0139844f804e607ae0139808d804e611d20139818a804e6100201398470804e6051e013982c9804e60a0a07b28072c29b401cb01370072c24e401cb08290072c209401cb00e5009cc20c40273083d009cc134c027304cb0501404de07160137809f804de028e01378418804de107a013784678279a0227069f0089c0f2c022706470089c25240227069b0089c1bf402270b790089c1b340d850105814c8041615fe010582e68041602060105813e8041605de0b4e8024c0f94009303dd0024c08c40093099d0024c0f44009309e90024c012410990103814c8040e15fe010385a682d2a020301b50080c06f4020305930080c06a40bc500f18080803c6020a04668056c1a2c015b010102fa4029e0bc20030804ac1be4012b06bb004ac1bf4012b06c3004ac1b34012b04a5004ac12a4012b06f1004ac14440de900778426801de10a60077824d801de094205d28037c0b3c00df026f03ea401ae06ae08be8021c1b2c008706c30021c0f2c0087069f0021c1bf400870b770021c1294008704a902d2400c60bf2003182f581982001703b10005c0ecc0017058d0005c1674001704b50005c14d40017004f0005c008c001700310005c002c00870a850021c0db40087091d0021c244c008709210021c246c008706fb0021c17b4008706bd0021c1b1c008706d70021c1a9c008706e10021c0934008709ff03554002e009e000b81d98002e0042000b83478002e0ada000b829a8002e09ee000b82c68002e071a000b83018002e00160043822d8010e089600438021801ae086e006b8440801ae0b66006b8125801ae13ae006b859e801ae0f52006b80e8801ae161e006b8461801ae1036006b8183801ae09f6006b816b801ae0ca605da8021c0ecc008705350021c0ec4008704b50021c16740087058d0021c013c0087000b0021c1aac008706e10021c1b5c008706c70021c1af4008706fb0021c00c4008703db0021c008c008709750021c2b9c008706d30021c1b74008706ad0021c1874008704910021c112c0087045b0021c0e34008700210021c1a3c008700ef0021c180c008705af0021c15b400870aeb0021c1aec008704f70021c1a44008709f50021c241400870a750021c010c00d704270035c254c00d7006b0037c16e400df06630037c196c00df024f0037c195400df06590037c2e2400df02050037c0e5400df04770037c2cfc00df030b0037c043400df00ab0037c119400df01b70037c0af400df01a1023c401ae0bf6006b826d801ae08fa006b80dd801ae01fa006b8056824f2008703b30021c14d4008703b10021c12d40087059d0021c1634008706ab0021c1b84008706d70021c1b1c008706bd0021c1bec00870ae70021c1b4c008706dd0021c1ab40087061d0021c1244008705fb0021c25d40087044b0021c116c008705af0021c15b4008709f50021c189c0087006b0021c2cfc008700ab0021c01bc0087047d0021c03f40085006f830e801be0922006f82fd801be0b72006f8331801be049e006f832a801be0cb2006f81ca801be08ee006f8015801be031e006f80d0801be033e091e8035c0ecc00d7056d0035c14d400d7058d0035c01ac00df05b90037c198c1109006b81d9801ae0a6a006b81d8801ae096a006b82ce801ae0b1a006b8355801ae0dc2006b836b801ae0d8e006b835e801ae0df6006b8573801ae0da6006b836e801ae0d5a006b830e801ae0922006b82fd801ae12ea006b8344801ae0d2e006b82d7801ae09b6006b82b6801ae120a006b8386801ae09ee006b823e801ae0376006b85c5801ae01fa006b859d801ae00ce006b806182592001700310005c008c001703b30005c00840017068f0005c15b4001705350005c13dc001701130005c183c0017000b0035c01bc00d700770035c01ac07a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14f82f38053e0726014f82628053e017e014f82088053e081e014f81e38053e16be014f85b98053e15f6014f857f8053e0da6014f83418053e0dba014f834c8053e0dd2014f83758053e029e015f83fe8057e0276015f82be81722029f08eb00a7c17ec029f049100a7c1874029f048f00a7c1b84029f06d700a7c1044029f03c700a7c183c029f044100a7c17e4029f03f300a7c11cc029f03e300a7c0d84029f040f00a7c2dcc029f05e700a7c2a14029f027500a7c185c029f027300a7c164c029f05c500a7c1424029f042b00a7c270c029f0ac100a7c0044029f057b00a7c1e7c029f0a7b00a7c1ad4029f010900a7c2074029f006700a7c2aa4029f0b7100a7c1b54029f005900a7c2154029f) (ReplayFast.packedGroup 2 0x15f85428057e0122015f83f68057e0fde015f81868057e0436015f81058057e08a6015f833b8057e010e08648048c2a140123034d0048c0d24012306770048c219401230091024440546041205ca806ec042401bb0151006ec004401bb0821006ec03741039014f85428053e0526))))
def a11 : List (Nat × Nat) := [(5,0xd28144074036), (24,0x6782f816e0b4051028013e084), (33,0x3110288120010), (36,0xd6256a07f02b81200800370104060029010007c020007), (53,0x1e20e106f03401820b40500210098048), (55,0x3c41ca0dc06803341940c9), (59,0x55409701b807c030017806c02e00e), (72,0x28010107f83f010007c01f00c0052020), (74,0x2b582d0144022), (83,0x67830417c0b705a028813e084), (86,0x57f06603200e2051), (95,0x1fe0fd07703b41b80d60678324100020), (110,0x710268128088030016808002200e), (114,0x6b104001c80dc06102a014009e03e011008003e00e), (120,0xe006401c40a204d), (128,0x6683241680ad0510234112084), (129,0x4001e20ee06783341920b00510238108071), (130,0x7883b819e0cd06503241600a20470224108071), (137,0xd202d014409e0480184042010), (147,0xff078833c12006102e816c0b2010), (155,0x2c208003901b80c205e02a014009e03e011008003e00e), (156,0x58012008003701840a003e010007c02000e), (157,0x3b81d00de068033c1920c6062028811e084), (167,0x1fe0ee076835819e0c904001f00ba020), (168,0x3c41d00ad0548298148088), (175,0xa003fc1f80fa07703b01d00de06802b410007c01f00c0052020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2470068c091401a300db0068c1ad401a305ab0068c0fec01a303fd0068c01e401a300590068c027c01a300c30068c0fd401a302bf0068c1f7401a3040d0068c0d6c01a3011b0068c022c01a308330068c0344017100c380438030e008e00c3805c8030e018608548084c0d1c0213055f0084c156c021303310084c2d8c0213077f0084c1e2c021303150084c150c021305d90084c184c0213030b0084c0c14021301ef03dc402ce0bce00b381c9802ce098a00b38208802ce11d600b38207802ce078e00b38239802ce0bf600b385b9802ce0b2600b38248802ce0da600b3813d802ce0dba00b383fe802ce0d3200b3855e802ce15b200b382c3802ce024a00b38242802ce069600b38408802ce0a9207888054c179c015300a90059c1044016703c70059c164c0167027b0059c1ff40167057d055e402a60bce00a98542802a6068e00a98166802a605a600a98163802a6157a00a983fd802a60ffa00a981b0802a604f200a982a3802a60a0200a98305802a60b3e00a983f7802a60f3200a9829a802a60a6e00a9856f802a615c200a981fb802a6066600a9819c802a606fe00a981d9802a604c600a98130802a6048e00a98122802a607fe00a9835a802a60f1a00a9847e802a607f600a981fe802a6013e00a98175802a6081a00a9802c802a6011600a9805c802a60fb200a98061802a607ea00a9802382152000305e70000c0e4c00030a850000c0a4c000300010054c09c4015307fd0054c1f24015300b30054c02a40213057d0084c0b44157900b38149802ce04e200b383e6802ce0f9200b38262802ce082200b38475802ce081e00b381e3802ce0bf600b385b9802ce15fe00b382c9802ce092200b38369802ce08e600b3827d802ce0dba00b38325802ce0d3200b3814f802ce15b200b3809281212015305e70054c2a14015302930054c09c4015307c90054c1ff4015300b30054c161c01530abd0054c02a4021303b70084c14ec021305c90084c2bfc021304f30084c13e40f9500a98542802a60bce00a98149802a604e200a983fe802a60f9200a98059802a60b0e00a9855e802a602be00a981d9802a60d6a00a98199802a6068e00a983e6802a606c200a98084802a60b4200a98054805ae06fe016b834e805ae0d36016b8123805ae048a016b8131805ae0ec2016b8186805ae0eda016b8160805ae0b92016b81fb805ae11fa016b81fa805ae07fa016b81ff805ae07f6016b804f805ae010e016b802c805ae008e016b805c805ae0186085480afc13dc02bf0535057f402a604e200a98542802a6052600a982f3802a60f3200a981d2802a6063a00a982a4802a6062a00a980a7802a6169200a9829a802a607fa00a981ff802a6076600a98206802a609de00a9829c802a60a6a00a98542802a60d6a00a9834e802a60d3600a98309802a60bb200a9828a802a6011600a980548057e02be016b81ce805ae05f6016b8160805ae10ce016b83b6805ae0b56016b8321805ae02f6016b804f802e202bf030d00afc028402bf07f500afc083c02bf035b03de4053e0c5a014f81378162a021303330084c0d1c0213033b0084c1a3c0213008f0084c1a740213069b0084c2d94021307990084c099c0213026b0084c08e4021302690084c1524021305570084c22b40213030d0084c1724021303bd0084c13bc021305370084c178c0213081b0084c1e44021301af03dd402ce068e00b383bf802ce0fda00b383f7802ce0f1600b382a1802ce063a00b38007802ce076e00b38047802ce076600b38301802ce09ee00b3829a802ce0ada00b3832b802ce061600b380fd8181200030a850000c0a4c000305e70000c0e4c0003014f0000c000401670ab50059c0d1c0167077f0059c1fb4016707ef0059c1e2c016705430059c086c0167000f0059c0edc0167008f0059c180c016709250059c0c2c016702b703ac4023e0d3a008f812f81a6a001f0227034640006029e00018542800060526000182f3800060726000182628000608220001847580006081e000181e38000616be000182fd8000616e60001857d8000615fe000182fc800060c1e000181b0800060922000183698000607c6000182398000607e600018220800060c3a0001836e80006091e0001834c800060dc200018374800060dae000183758000602be0001813a800060c2e00018139800060b2600018282800060a1600018284800061582000185548000615560001836a800060b92000182cf8000601660001853d800060d6a0001803a80006021200018047800060c5200018050800060d3a000181da80006076e000185b4800060422000180b5800060d0200018363800060176000185bb800060d7a0001841c80006103a0001834b800060df600018007800060d2a000180008189202d708eb00b5c17ec02d7049100b5c187402d7048f00b5c1b8402d706d700b5c29ec02d706b500b5c217402d70b5900b5c0df402d7042b00b5c07340edd00a181a680286041a030c8047c23ac011f05fb0047c1244011f061d0047c123c011f06e10047c1b5c011f04110047c167c011f0a7b0047c1ad4011f01090047c01d4011f040f0047c1b2c011f06c30047c1bf4011f0a850047c28bc011f00670047c02ec011f00910047c0c34011f008d0047c082c011f042b0047c0164011f08550047c214c011f04dd0047c05540e11008d833b8023610ca008d842e80236011a008f80478028601420b7a80afc103c02bf041100afc23ac02bf05fb00afc124402bf061d00afc123c02bf06e100afc1b5c02bf06cb00afc1b0c02bf06fd00afc2a1402bf05e700afc0f1c02bf0b5f00afc183c02bf044100afc17e402bf03f300afc2bfc02bf047300afc2bec02bf03e300afc0d8402bf0b7300afc0a4c02bf07fd00afc1f2402bf038700afc2b2402bf0aaf00afc164c02bf05c900afc13ec02bf04ff00afc04ec02bf038100afc1a1402bf0a7b00afc15bc02bf06b500afc2dc402bf007500afc042402bf00dd00afc10ac02bf015100afc107402bf015f00b5c02ec145d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x513006dc0eec01b703c3006dc0f1401b7012f006dc049401b706f3006dc2b5c01b706fb006dc123c01b706bd006dc1b8401b706d7006dc1b2c01b706c7006dc1b0c01b704a5006dc1bf40ded00d1819980346070600d1854280346068e00d181c980346098a00d180688036e148a00db82c98036e0aca00db82b48036e0a2e00db828c8036e077600db81e08036e078600db81e28036e0b4200db81d98036e025e00db80928036e011e00db83798036e15ae00db81db8036e0df600db82478036e0d0200db835e8036e0dc200db836b81b1a01a3039d0068c0dfc01a30a850068c14d401a305370068c2b7c01a30ae10068c100401a304050068c102401a303ff0068c0ecc01a302630068c098401a3) (ReplayFast.packedGroup 2 0xa98000802a60bce00a981c9802a6150a00a98054802ce016600d181a380346021200d1855e803460ff600d183fe8034606c200d182a3803460a0200d18305803460f1200d183f7803460f3200d18068805ae061a016b806d805ae15be016b813182b8201b704c5006dc164c01b70517006dc146401b7))))
def a12 : List (Nat × Nat) := [(0,0x7f83b819e0c904001f00ba020), (7,0xbf05e82d81680b3), (70,0x6220a0030010003e01d80c0052020), (71,0xd9069017e0bd), (80,0x7f83c41dc0ec07403401820a9), (84,0x3fc1dc0d7068033c19808a04001f00ba020), (97,0x20008203e01e00dc06002f01500a404000e), (109,0x3801ae0cc051022810c05d), (132,0x3fc1fa0f107703b01d60de06e035c1a00c8), (167,0x1ca0d806803341920c6), (175,0x3c41dc0de06783341920a5)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78b00d7c1684035f049100d7c06bc036b033100dac0c3c0e0d000d8370800360dae000d858180036150a000d81a380036071a000d81c780036001a01b580da80726062a01c983f78072616c601c9845580726066601c9815280726039201cd83ba80736039a01d1853d807460b3e01d185b081e82039b06b500e6c1a74039b02f900e6c0edc039b07a100e6c220c039b030f02cf40726068e01c982d78072604c201c9835a8072616ce01c9817c80726061e01c983d08167a001b06d70006c010c001b037f0006c06f4001b04e90006c1314001b06770006c2bbc001b02410006c0914001b0b690006c1b54001b069b0006c1634001b059d0006c274c001b0af50006c2ddc001b0ba70006c1a5c001b0b6f0006c1a4c001b003f0006c019c001b000d00e4c00dc0393005b00e4c28d4039309ed00e4c21540393071500e4c133c039304dd00e4c137c0e7101b58370806d60dae01b58021806d606fe01b580de806d6150a01b581a3806d6071a01b581c9806d6036a01c9818e80726048a01c9812780726115601c9836a807260e9201c9828a8072606ce01c982938072615ea01c983f48072600e201c983408072616ee01c985bd8072616de01c98259807260176085c80dac1b84036b06d700dac010c036b037f00dac06f4036b038d00dac1b6c036b01b500e4c1ad40393058d00e4c1674039305af00e4c25d40393098b00e4c1b1c039300bb00e4c1af4039306fb0526406d6150a01b581a3806d60c0601b5817f806d605e201b5817c806d6035e01b583ba806d60d3a01b5844480eda035f06e100d7c1b5c035f004300d7c01f4035f0a8500d7c0d1c035f025f00d7c0984035f078b00d7c1684035f079300d7c0cc4035f034500d7c011c035f07a100d7c0c440b3d01a98262806a6037a01a98369806a60dba01a9834c806a6150a01a981a3806a6071a01a981c7806a6072601a983f6806a60f3201a984c4806a6066601a98198806a6074a01a9818e806a6062a01a9818d806a6059a01a980cf806a6076e01a980d0806a60d6a01a9834d806a60d3a01a9817f806a605f201a98523806a600ae01a98247806a60dc201a9836b806a6008601a982d8806a6034e01a9836d806a60daa01a980da806a60dca01a980d7806a609b201a880dec2db4037b0b7300dec1a5c15c501b582d8806d60dc201b58523806d6098a01b58369806d60db601b5836a806d60dba01b58372806d60d3201b580d7806d6024a01b580d4806d615b201b5826b806d6081601b58248806d60e1a01b583858124a035f04c500d7c1b4c035f06dd00d7c1a64035f06e900d7c1b94035f05b100d7c1b84035f06d700d7c2c0c035f048100d7c1ac4035f06b300d7c120c035f043b00d7c1c34035f0ad900d7c124c035f014b00d7c001c035f0b5d00d7c133c035f04d300d7c18a4035f0b5100d7c2354035f00590214406a6071e01a98092806a60c9201a9856c806a6001a01a98248806a6103a01a982fd806a602f201a98474806a6029601a9808d82232034f040300d3c1b7c034f06d305b94015e098a0057830e8015e1406005780d28015e0d62005782678015e09a6005782318015e08e2005781f78015e0236005784128015e027e083c8023c26d4008f06e10023c1b5c008f00430023c18a4008f0b750023c2bd4008f0b730003c1b84000f06d30003c1b94000f06db0003c23d4000f00070023c021c008f00570023c011c10d901a58262806960c3a01a5850180696024a06b080d0c0ecc0343056d03474067e0d1a019f829f8067e0a7a05a080c5c100c031706e300c5c18c403170b7300c5c2da40d39016b8542805ae0312016b81a3805ae04f6016b8000805ae0bce016b856a805ae0ffe016b82af805ae0ab6016b81cf805ae0b0e016b82be805ae16c6016b81d2805ae063a016b82a4805ae062a016b82ab805ae1312016b81c9805ae0efe016b83c5805ae0a86016b8542805ae0bb2016b8309805ae0d6a016b82ce805ae0d4a016b8369805ae06fa016b81c7805ae098a016b81bf805ae02d6018b833b8062e0316019f82378067e0dbe019f82318067e0892019f82388067e091e019f80458067e0236019f85018067e10b6019f80a08164203170af100c5c1c340317067700c5c1314031706dd00c5c1a64031706e900c5c0ec4031704db00c5c16740317018b00cfc1ac4033f046700cfc1acc033f048300cfc113c033f061d00cfc2b64033f070500cfc022c033f048f00cfc04ac033f014900cfc216c033f06e100cfc05ec033f06d700cfc2234033f011f05bd4062e15e2018b833b8062e0762018b826d8062e096a018b82ce8062e071e018b82628062e025e018b80928062e13f6018b856b8062e0e5a018b82fe8062e0e72018b82478062e10be018b80458062e0dca018b842d8062e0292018b80bd82232031304c500c4c23ac0313040f00c4c11cc0313048500c4c17ec03130b7300c4c04940313049100c4c1b4c03130ad900c4c1a640db9016b8274805ae0efe016b83c5805ae0a86016b812d805ae04ba016b812c805ae0472016b82ec805ae0bc6016b8309805ae0f22016b8184805ae034e07b88068c2a1401a300a90068c0a5c01a302950068c0e3401a3038f0068c000401a305e70068c14d401a305390068c13bc01a305370068c158c01a3036f0068c2b7c01a30ae10068c100401a304050068c104401a304090068c0f3401a303b30068c2af401a303510068c049401a305b10068c1ad401a302ff0068c0bc401a302f90068c16ac01a300110068c02cc01a307ff0068c1efc01a3060b0068c0fec01a307990068c201c01a3037f0068c098401a302490068c091401a303ff0068c1f6401a303e70068c0ff401a3009f0068c016401a303f50068c26b4018500b3829a802ce076600b3835a802ce15be00b38570802ce079a00b382d8802ce06c200b3840e802ce02f200b38059803460f3200d181d280346063a00d1818a8034607fa00d1820680346011600d180a5816f201670ae10059c13bc016702490059c091c0f75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd814b8003601a2000d806d8003606b2000d813d800360312000d81a38003602d6000d81b0800360386000d827d8003609fe000d827e800360382000d80d48003606fe000d8006806be091e01af830e806be140601af80d2806be00ae01af8358806be099e01af8269806be07de01af818a806be107a01af8455806be027e01af81c881642001b00db0006c0d64001b01a90006c1314001b01bd0006c1b4c001b06dd0006c1a64001b0a850006c0d1c001b03930006c069c001b000d00d7c12ec035f04b500d7c1354035f04d900d7c102c035f0ae500d7c101c035f03b500d7c0ec4035f070d00d7c0494035f06b500d7c1a74035f008f00d7c2b64035f02ff00d7c0bc4035f02f900d7c0914035f) (ReplayFast.packedGroup 2 0x15308250054c04f40153013f0054c20f401530b3f0054c0f2401530b410054c0fac015306b50054c1a5c015300750054c23340153081d0054c2d740153035f0054c1a1c0f61000d81c7800360002000d82f380036098a000d8542800360152000d81c680036052a))))
def a13 : List (Nat × Nat) := [(3,0x69c310832016c071034010406002f014808002200e), (6,0x1fe0ee06b833c19808a04001f00ba020), (35,0xd380f806402d81680ae054028812007102080c004000e), (43,0x6b107c03801980c804f02000ba05602800f804000e), (84,0x1d08e2e0ec06e034019a0c8057027812008003081780b005001f008003400e), (89,0x4001fe0ee06f035c1460900478228100061028012404000c), (196,0x3f01c00d706602880f805d), (197,0x3941980c005d02d814404c), (207,0x4001fa0ec06e02e816c0b3), (208,0x6c834a0e5), (210,0x6b107001740ac04d), (211,0x34e033014404c), (222,0xc400a2)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e7002cc027400b30059003cc08bc00f3019f003cc0edc00f30079004fc1fb4013f0799004fc0cec013f0553004fc1a3c013f07fd004fc0424013f069b004fc02f4013f030d004fc1ec4013f05670343401e6011e0079812d801e60c060304802cc179c00b30a85002cc0d1c00b3009d002cc0e4c00b3000d002cc0a4400b302d1002cc06a400b3009b002cc123c00b306e1002cc1b5c00b30001002cc1e2c00b305a1002cc0ccc00b30059003cc06f400f30593003cc2d5400f3089f003cc06fc00f30361003cc021c00f306b5003cc2da400f3069b003cc027c00f30345003cc01e411c1009f83708027e0dae009f80218027e0b62009f82f38027e150a009f81a38027e013a009f83cc8027e1692009f818a8027e0622009f82b28027e01420046804ec0c74013b024503cc4021e0766008782c68021e0c060087853d82c8a00f305af003cc098c00f30265003cc1ad400f3030d003cc1e1c00f30613003cc159400f3032d003cc1d2400f3051502ec4016607260059800680166150a0059816880166068e005983c5801660666005981d4801660b420059814880166071e00598000801660bce0059829a801660aba005981b78016615be00598200801660be6005981ff801660766005983d8801660d6a005981af801660c260059804e80166041e00598186801660b560059809380166073a0059803c80166013e005983cc8016606fe00598122801660492005981238016604ca005981fe8016607ce005981fd801660f0e0059802c8021e0812008780548021e081a0087815f8021e07ea00878043802ce018600b3805c802ce135a00b38062802ce09a6083e8054c046c0153008b0054c02e40153017b040a402760a6a009d81d9802760d6a009d856f802760bce009d854280276079a009d8087802760b62009d804e802a60f3200a981bf802a604c600a98124802a6048e00a982d5802a607ce00a981fd802a6013e00a9800c802a600b200a9840e802a611b200a980338214a013b0535004ec0ecc013b06b5004ec0f34013b010f004ec179c013b0549004ec154c013b0789004ec1f34013b00b302044026e150a009b80068026e0522009b81c78026e0002009b82f38026e0726009b82628026e0c3a009b85768026e1406009b82488026e0e1a009b82678026e09a2009b82698026e0926009b82fd8026e11d6009b81a38026e05a2009b80d48026e0152009b829a8026e15be009b85708026e0802009b82f98026e0766009b83ea8026e0f62009b835a8026e06be009b805e8026e0f16009b82d08026e0666009b81ff8026e0136009d81e680276021e009d804e805360f32014d82f8805360a92014d83e6805360f12014d805981ac2013b03cd004ec14d4013b03b3004ec1ad4013b0ae1004ec2b7c013b0a85004ec098c013b0249004ec091c013b05ab004ec0f9c013b03fb004ec027c013b0019004ec0164013b08d9046a4026e0a6a009b81d98026e0d6a009b83098026e06be009b85708026e15be009b82ae8026e0bce009b81078026e0b56009b803c8026e013e009b80938026e0f32009b81bf8026e048a009b81238026e07fa009b81fd8026e00b2009b841f8026e013a009b804d805361122014d842780536029a064c8093c179c024f05530093c0c54024f03450093c1f34024f05d90093c071c024f05410136402f606be00bd82f3802f616ca00bd8298802f604be00bd8133802f604d600bd811b802f60bc600bd83cc802f60be200bd83e2802f60a9200bd82ab802f60f9a00bd80e281e42015303930054c2a14015302910054c0b44015301a90054c0d1c0153038f0054c131401530a030054c134c015304cf0054c179c015305930054c227c015301bf0054c13ec015304ff0054c0704015303610054c02a4017b07b1005ec1a1c017b0567005ec15ac017b056f005ec06bc017b030d005ec2c04017b05a1005ec0ecc017b0379005ec0ccc017b037d005ec2d94017b0109005ec0edc017b068d005ec0c74017b0799005ec0dfc017b025b005ec0854017b085d005ec1f6c017b00bd0093c02ec024f083d0093c0fb4024f03c90093c23d407d10109834d8042604d2069c8054c0e4c01530a850054c0a44015302d10054c06a4015305930054c179c0153089f0054c0704015301bf0054c0d1c015300a90084c2034021307870084c1524021302a10084c14ac0213077b0084c1e640213064f0084c0904021302450084c09940213019f0084c0edc0d3500a981af802a6150a00a98148802a60bce00a981c9802a605a200a980d4802a6113e00a981b0802a616aa00a982c9802a6038200a980df802a6021200a981a3802a60c3a00a98248802a60bf600a98249802a6071e00a98262802a6140600a98269802a6099e00a98576802a60e1a00a98358802a602d600a98470802a6063a00a9818a802a6063600a98474802a60b3e00a980d7802a60c0600a980548049e0a62012783e28049e04660127811b8049e033e012781db81a7201530a850054c0a44015303470054c0b44015301af0054c0444015306030054c1874015304910054c124c015304d30054c133c01530aed0054c1c34015303930054c13140153078b0054c1684015303330054c15940153019f0054c0c34015303b70054c0de40153069b0054c291c015300a90093c049c0387011b00e1c20740387044700e1c1a2c038703ed00e1c00fc03870697052d406d606be01b582b6806d60b4201b58298806d6040207c480d7c1ad4035f030b00d7c15a40765016b81af805ae150a016b8148805ae0bce016b80d4805ae113e016b81b0805ae16aa016b82c9805ae0382016b80df805ae0722016b82a4805ae0f32016b81bf805ae02d601af8054806be0e9201af8288806be0f8a01af8088806be0d6a01af8182806be03fa03b28088c042c0223011101eb406a609ea01a9827c81ec202d70a8500b5c0a4402d708e100b5c06fc02d7039100b5c0a9402d700a900b5c05ac0353030b00d4c042c0353011101eb405ae05760b608068c2d140791) (ReplayFast.packedGroup 3 0x37801b8016e00b600bd8478802f606be07148059c0ccc0167088903f6402a6097600a9833b802a600fa00a98087802a615c200a980de802a615e200a98542802a6068e00a9836b802a6072600a98262802a60fde00a983cc802a6066600a981bf802a6033e00a9836a802a6042200a98340802a615ea00a985bb802a60d8e00a9834b802a60d7a00a98349802a60df600a9801b802a600b600a985a1802a611e200a98429802a6007e00a980ab802a602aa00a9841e802a6099e0738804fc0c6c0f41007981d9801e60c060079853d801e6061600798182801e60d0e007980f7801e60f62007980fe81f8200b30393002cc003400b30a85002cc0a4400b302d1002cc06a400b30347002cc000400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378369800de04f6003781b0800de160600378021800de0dca003783fe800de070e0037803c800de0d6a0037834e800de00fa003781da800de076e0037825d800de0166003780cf800de0daa0037818e800de042200378340800de01520037857a800de16ee00378363800de07320037834b800de0d7a00378343800de0d260037837d800de0f62) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3781c7800de0002003782f3800de0726003781a3800de05a2003780d4800de00b20037833b800de15c2003780de800de0b26003785aa800de113e003782fc800de0c2a) (ReplayFast.packedGroup 0 0xde013600378247800de0dc20037836b800de150a00378006800de0522))))))
def a14 : List (Nat × Nat) := [(27,0x1fe0fd077035c19e08a04001f00ba020), (60,0x6220d284001e20ee07603701a00cd064030015c090), (67,0xc441a508003d41e20ee0680304144084), (77,0xd620ff077035c19e08a04001f00ba020), (78,0x4001fe0ee06f035c1820b7), (79,0x3fc1dc0e8073835c18c0a6), (104,0x3b81bc0cf04f02400a201e), (132,0xd9069017a0b1), (136,0xc804801c40c2051), (212,0xec06e034019a085), (215,0x4001e20ee07603941a0070), (218,0x10007e83b01ca0dc052824011a08a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d83c5801360a86004d804780136001e03b6800cc13c4003305e7000cc167c00330987000cc0a24003302c7000cc1ffc0033050b03f94005e037a001783698005e0dca001781c78005e023e0017836b8005e150a0017814b8005e0086001781c68005e017a001781a38005e098a0017836e8005e0d32001782f38005e0fde001785b18005e0f320017802d8005e06fe0017836a8005e0032001782cf8005e148a001780238005e024e001780018005e004a001781da8005e076e001785b48005e0d020017810b8005e04a60017804e8005e0422001783648005e0f420017833b8005e0d8e0017800b80136056a004d8038801360d7a004d841c80136016a004d837d80136017609008012c0e3c004b011f0012c06f4004b06d50012c1b5c004b00430012c0e34004b00290012c009401890047826a8011e09b2004782058011e0e1a07068012c000c0049002981bf800a6048e00298129800a604ae0029833b800a60d3a002984ba800a60b1a002982ce800a60d8e0a4e8012c1254004b059f0012c0dfc004b038d0012c0e3c004b011f0012c1b5c004b00bd0012c2a14004b03470012c1314004b01bd0012c1b4c004b06dd0012c1a64004b00170012c0094005306b50014c16340053059d0014c2414005309250014c274c00530ba70014c262c005306c70014c1c34005300b50014c019c005300bb0014c1af4005307070014c1bec0053005d0014c2404005308550014c02740053004d036d40096002e002581bf80096071a0025836b80096071e0025826280096150a002583018009605f20025803a800960d3a0025834d80096013e0025841c80096013a002581248009606e20025801f8009600ce00258040800960db6002585818009610aa002580148009611620025841d80096099e0025825880096013200258425800961032002580418009601120025827281cba00330a85000cc0d1c00330799000cc2d8c003301bd000cc1b4c003306e5000cc0e3c0033011f000cc1b5c00330043000cc0e34003300bd000cc124c00330393000cc1564003302cd000cc29ec0033010f000cc1ad400330127000cc0bfc003302f9000cc000c0033001d000cc1a740033008f000cc1a6c0033009d000cc092400330247000cc0984003305b1000cc16840033073f000cc2c0c003300c5000cc0c3c00330311000cc15b4003300190012c1f64008d001d836b8007614f6001d835a8007600b6001d836a800760f32001d81bf80076076a001d81db8007616d2001d8273800760d02001d812a8007604a6001d804e800760422001d8386800760d92001d8581800760cee001d80398007616ba001d800e800961072002580338009601760025842980096012e085c8002c0e3c000b0a850002c0e4c000b05e70002c00dc000b009b0002c047c000b06d70002c13c4000b00bd0002c124c000b03470002c1314000b01bd0002c1b4c000b06dd0002c1a64000b04ed0002c13ac000b035d0002c1f24000b02790002c151c000b060b0002c1fbc000b0b630002c1e64000b005b0002c2914000b037f0002c0b34000b01af0002c02ac000b00b50002c043c000b01270002c0534000b03b50002c0edc000b019f0002c0954000b02530002c0274000b02110002c19dc000b06d50002c042c000b0b030002c0314000b06810002c2b5c000b0ad90002c01cc000b06c70002c123c000b06b10002c1af4000b01a70002c1b94000b012f0002c1bec000b011b0002c2dec000b09010002c0d9c000b00930002c0094000b0005038d4047e0dc2011f83718047e034a048e8085c1314021701bd0085c1b4c021706dd0085c1a64021700b50085c0dfc0217038f0085c047c0217048f0085c1874021701a50085c2c0c021700c50085c1ac4021704630085c00740217010b002b4047e076e011f81da8047e06fe011f80de8047e0da6011f83708047e034e011f83728047e0daa011f80928047e0256011f85b48047e0d02011f812a8047e04a6011f804e8047e0422011f83648047e07e2011f833b8047e16f6011f80398047e06ce011f80498047e023e0155801280556000a0155838d82192029b02cd00a6c06bc029b060300a6c1a74029b008f00a6c1a6c029b026300a6c1684029b056501864049e0d2a012783248049e0d2e012782fa8049e034a012780958049e091e012783708049e0dae012783658049e16ee012783618049e094a0127837e81692021f04d70087c1364021f040b0087c1c340e1500cf841c8033e019e08328062c0fe401870af50061c1b3c01870af90061c1af40df500bd8262802f6037a00bd8369802f60dba00bd834c802f60dd200bd8248802f60d6600bd830e802f615b200bd8247802f6024a01a6805ac23a4016b0471005ac120c016b05fb005ac0494016b0491056c402ae057600ab818781de2015300750054c20e4015300030054c1924015304b70054c12e410a9009b82f38026e052a009b81a58026e0f12009b82a381f22006f04f1001bc13ac006f0291001bc0a14006f07c9001bc227c006f0279001bc1414006f061103d9400360002000d82f3800360726000d826280036150a000d8006800de05220037804d800de091e00378370800de0dae0037801b802a6082200a98475802a6078e00a98234802a6037a00a982c9802a616aa00a9844f802a60bf200a9830a802a60bf600a98369802a604f600a98220802a606c200a98581802a6008600a98248802a60dba00a983fe802a60d3200a98141802a615b200a98267802a609a600a98054802ae069a00ab81a5802ae069200ab833b802ae090a00ab8244802ae015600b58086802d6023600b5841e802d6027e08248054c1044015301bd0054c02cc0153031d0054c02a4016b06db005ac04fc016b00b5041e402ce0fde00b3802d82aca015304690054c104401530a850054c1524015303150054c0c6c015307890054c1224015306110054c167c015304850054c046c015301af0054c04441049005b83f78016e04560798802cc0c7400b3058f002cc2acc0fdd) (ReplayFast.packedGroup 3 0x37000ac026c002b011f000ac1b5c002b0005000ac0a5c002b0043000ac0e34002b00bd000ac124c002b0347000ac1314002b01bd000ac1b4c002b06dd000ac1a64002b04ed000ac13ac002b035d000ac1b94002b0017000ac0e94002b031d000ac154c002b0315000ac0c6c002b0557000ac1b6c002b00b5000ac0064002b055b000ac0b34002b0a7b000ac1ad4002b014b000ac0134002b0333000ac0d14002b0b69000ac1a74002b069b000ac16c4002b008b000ac295c002b005d000ac005400cf010f00934005600060015841c8005606c20015800a8019e0ffe006785818019e0a1e0796802ec2a1400bb0179002ec02ec00bb0867002ec02e400bb0613002ec0df40b41004d83bf801360fda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1782788005e037a001783698005e0dba0017834c8005e074a0017818e8005e0aa60017818a8005e0636001782248005e016a0017800c8005e0236001781cc8005e14f6001782c88005e0d6a001780be8005e0286001780a58005e10d20017841a8005e114a001780428005e0e4a075c800ac13c4002b038f000ac2a14002b0393000ac179c002b) (ReplayFast.packedGroup 1 0x1780948005e071e001785428005e0726001782f38005e006e0017804d8005e023e0017836b8005e098a))))
def a15 : List (Nat × Nat) := [(2,0x3fc1fa0ee06b834019e0c804582000ba020), (6,0xff077035c19e08a04001f00ba020), (10,0x1a701fe0fd077035c19e0c804582000ba020), (11,0xff07e83dc1dc0d7067831011608003081740b60500260124040008), (12,0x1fe0fd07b83c41dc0e6072033c18c08b), (14,0x71732f188436610007f83d81dc0e506f035c1000500100044010007), (18,0x1b207f83f41dc0ea07203801bc0d7068833018c0bf05d028812008002e8124040007), (20,0x18883640ff05f82e815e0900400140040011), (27,0x7883b81bc0dc06b833c19a08b), (35,0x38183a81c8023), (38,0x34810007f83f41f40ee07603781b80b6), (44,0x1b308003fc1f80ee07503781ae0b7), (45,0x2000ff07b03b81bc0bb), (77,0x7f83c41dc0e106e035c19e08b), (84,0x12e08801c40b4056028012407c02f010004401c00a), (85,0x4001fa0f907b03c41ca0d8), (89,0x8003fc1f80f607703a81bc0d7), (90,0x1b141f00e006b83300f005d), (94,0xe040e006b833014405d), (97,0x622057028805c022), (98,0x31102b814402e), (103,0xd0058028012408c030010004401c008), (143,0x65f07003300ba056), (147,0x1c00cc051021810805d02b0088014006), (166,0x1b208003f41e20ee07283701a00bf)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f70004c21ec001306030004c019c001301310004c0dac001300170004c0e2c001303b10004c12d4001305350004c2ba4001306c30004c1bf4001309050004c1c340013059d0004c0e5c001309f70004c28cc001305ff0004c007c0013001b0004c271400130a5d0004c2724001306970004c1c740013061d0004c1ae400130b770004c1244001306fb0004c1b5c001305fb0004c2c64001307110004c01f40013017d0004c051c001301910004c0204001307010004c260c00130a530004c0944001307630004c19dc001306a70004c1b64001303b70004c1a3c001306910004c06340013029d0004c1a2c001300090019c1abc00670a030019c047c006700d30019c00e400670adb0019c0604006701830019c247c006707350019c046c006701490019c05c411190009833b8002602820009809f8002607660009829a8002607620009825a800260d720009837d80026163200098574800260d860009837e800260b3a0009801680026105e00098019800260b4a000981b3800260232000980448002610ca0009842d800260e2e0009803280026001207d28040c1874010304910040c2c1c1525007d81cb801f61052007d8412801f6023e007d8097801f6023205a4803ac04c400eb03b3003ac14d400eb03b1003ac12d400eb059d003ac163400eb0397003ac01d400fb06fb003ec1af400fb0b19003ec1b1c00fb06d1003ec1b5c00fb09c9003ec1b8c00fb06a9003ec01f4010308290040c209401030115008f401f6120a007d836b801f60dc2007d8247801f60c3a007d8248801f60bf6007d8388801f60262007d81b5801f60e1a007d81d8801f6096a007d82c6801f6027e007d80a3801f600fa00818263802060b4600818348802060d2e008181db80206153e008183b180206160e0700803ec04c400fb0831003ec20f400fb0905003ec1b5c00fb06e1003ec123c00fb061d003ec124400fb05fb003ec1c4400fb070d003ec0ec400fb04b5003ec039400fb0b07003ec1c0400fb0a53003ec094400fb06a7003ec1b6400fb002d003ec00e4140500758098801d607620075835c801d611f20075834b801d600ea007d84e9801f609b6007d836b801f60d22007d850a801f6027e0a80803ac163400eb059d003ac1a9400eb06d3003ac1b7400eb08f9003ac1a6400eb06b9003ac1a5c00eb0131003ac241400eb070d003ac0ecc00eb0535003ac0ec400eb04b5003ac01d400fb013f003ec04dc00fb002b003ec25e400fb048f003ec124400fb06e1003ec17ec00fb0b07003ec1b5c00fb0711003ec030c00fb0701003ec272400fb0a53003ec094400fb0a35036a401d611f200758098801d6120a00758386801d607660075829a801d607620075825a801d60b1a0075800e801d6142a00758039801d60dae00758247801d601860075830e801d614c2007585c3801d601ca007584e4801d6092200758239801d608e200758583801d6124a0075823a801d60ec603b6802bc23e400af0905002bc1c3400af03b1002bc12d400af0057003ac01cc00eb048f003ac187400eb00e5003ac05640921007382c6801ce0b3a00738352801ce0da6007381d9801ce0a6a007380d3801ce13f206e48038c0ecc00e304f70038c163400e305dd0038c14d400e3098d0038c2c4c00e3022d03d44019e0a6a0067827b8019e0536066a802ec163400bb059d002ec1a9400bb06db002ec06740da90057809f8015e0b1a005782ce8015e0d4a005783698015e0dba0057847c8015e0d32005784828015e0e1a005781d88015e096a0057809b8015e12f2005780ac81242004b03b30012c14d4004b03b10012c12d4004b058d0012c1674004b06c70012c1af4004b06fb0012c0074004b013f0012c2ddc004b06970012c17fc004b06a50012c1b4c004b06dd0012c23e4004b06990012c274c004b0a7b0012c2414004b070d0012c0dfc004b01370012c00ac004b09790012c123c004b04910012c1b84004b05fb0012c0564004b0b070012c1c44004b00c30012c1c04004b02510012c1b54004b058d0012c1674004b06a50012c1b4c004b06dd0012c0ecc004b05350012c0ec4004b04b50012c1b1c004b06bd0012c1bec004b08f90012c1a64004b0b770012c1a5c004b09d30012c29ec004b037f0012c2414004b070d0012c0074004b013f0012c04dc004b09790012c28d4004b04910012c094c004b015900624007611f2001d852f800761052001d824780076025a01a6800bc0ecc002f0535000bc13dc002f058d000bc0e34002f00f9000bc03b4002f00f3000bc263c002f087b000bc19ac002f066902314005612ea001585d3800560cee001581238030a000b0ab50002c0d1c0fdd000380008000e0bce000381c98000e098a000385428000e071e000380068000e06ba000382758000e09e2000382768000e006e000385b58000e0136000380c48000e068e0003808f8000e0dae000380028000e071a0003814b8000e00860003800a8000e091e0003830e8000e1406000380d28000e0d62000382018000e08c6000380938000e00060017800b800760fde001d85b1800760f32001d802d8007606fe001d800e800960d6a002582c6800960c62002582cf80096148a002580128015e00ce005781db8015e056a005783b18015e1482005780628015e152a0056800ec179c003b0a85000ec0d1c003b005b000ec1e64003b0b63000ec1fbc003b038f000ec047c003b06d7000ec0a5c003b0043000ec0694003b0463000ec000c003b038d000ec02f4003b05fb000ec124c003b01bd000ec0e4c003b0603000ec0bc4003b02f9000ec0174003b08e9000ec019c003b001d0038c0c3c00e3008f02d04019e150a0067814b8019e071e0067808f8019e037a006782f38019e0b3e006785228019e004a0067804f8019e076e0067810b82da200bb037f002ec069400bb0463002ec187400bb06b1002ec131400bb0a03002ec0e9c00bb011b002ec052c00bb0591002ec04f400bb0143002ec230400bb0623002ec01f400bb0057002ec09240ced) (ReplayFast.packedGroup 3 0x49d001cc1a9c00730873001cc1a5400730655001cc035c007304ff001cc261400730707001cc07c40f3900338263800ce0d22003382c6800ce0b3a003381d9800ce0a6a003381d8800ce096a0033847c800ce0df60033835e800ce0d8e0033854c800ce08fe0033831f800ce0cee003381a6800ce098200338261800ce14fa003384d5800ce040e003382ff800ce109200338422800ce0dae00338255800ce0c0600338482800ce007600338251800ce0ff2003382e9800ce0b5a00338064800ce0d5200338398800ce111e0033806a81b8a003f083d000fc20c4003f04a3000fc12740ba5001b81d88006e096a001b84828006e0b3a001b858d8006e162a07368004c0ecc00130a850004c16340013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48f0017c1874005f04910017c131c005f06910017c130c005f04c10017c129c005f0a850017c17fc005f01470017c04fc005f09050017c1c34005f04f70017c2114005f08490017c007c005f037f0017c18fc005f0a7d0017c2a64005f06770017c26ac005f047f0017c081c005f034d0017c16fc005f08b30017c00cc005f05970017c00bc0073) (ReplayFast.packedGroup 1 0x5f058d0017c1674005f03b30017c14d4005f03b10017c12d4005f08f90017c1bec005f06bd0017c1b1c005f06d70017c1b84005f))))
def a16 : List (Nat × Nat) := [(1,0x7f83b81ae0cf04001f00ba020), (2,0x3fc1fa0f607883b81bc0d6), (4,0xd284001dc0e404882000c204f01f008003e00f), (10,0x31106941fe0bf05100c4044011), (11,0xd284001dc0e404881840a204f), (13,0x6b12aa069429c06e03201780a8050027807003000e), (14,0x16982c00cc05102000fa06102f014004001f), (15,0x55408f017809604701f008003e00e), (18,0x31106941980bf04001f40c205e028013c04001f), (23,0x2aa06942c20e403701900bc055028013c04001f), (43,0x2d306941c80cc06402000c806102f014009e03e017808003e00e), (46,0x65e0d284001c80c10580280074036), (51,0x10007883b81c80cd0580294122070), (56,0xd284001c80c105f02ec160091), (57,0x1a70b4c1a50b0033019008003081780a0020), (58,0xd283b81c80d10660320122080030814009e03e017008003e00e), (62,0x197cb5057f0b0033010006102f014009a020), (64,0x74235885f829c0e404001fc0c805e02a014009e03e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6d8013801b61046006d8265801b6023a006d8501801b6006a05a48013c0e5c004f012f0013c0694004f002702d24004600da001180088207201e701070079c11bc01e703d90079c043408c500ed8482803b60e1a00ed82fd803b616220a8e806bc0ec401af04b5006bc163401af0095006bc2cfc01af099d006bc183401af0439006bc031401af03d1006bc10ec01af0433006bc10fc01af0443006bc1a5c01af010d006bc046c01af0197006bc2a3401af0825006bc04fc150100af8320802be07f600af804b802be0b6e00af8301802be07f200af82ce802be0b1a00af8368802be0d7a00af837d802be076600af8062802be0dae00af8370802be091e00af8306802be0d2e00af821c802be077e00af8049802be052e00af830a802be10f600af85c2802be147a00af84e8802be06da00af833a802be072a00af82f3802be0cee00af821d802be167e00af8221802be015e00d780cd8035e01aa00d781d08035e017600d780338035e0cd200d782e18035e060600d7821a8035e0d5200d782208035e073a00d7815f8035e01fe00d780968035e14d600d7821f8035e027e00d780a18035e028a00d7808d8035e1506002a806ac21ec01ab0297006ac0c1c01ab02c1006ac0ae401ab01ed006ac1a1c01ab07ab006ac14ac01ab05e3006ac146c01ab00d3006ac0a3401e900d381af8034e0b9a00d385a78034e0a9a00d383d18034e09da0744805dc2e140177087b005dc185401770297005dc16dc017702e7005dc0b5c017700bb0069c173401a7054d0069c032401a705e30069c148401a705230069c06b401a700fb03c9403260a5200c98295803260a5e00c983d580326036200c980d1803260d0e00c982c9803260f6a00c983fb803260afe079e805dc2aec0177028d005dc153c01ed00b981ba802e60afe07a6804dc2ab40137057b0558402660a5a07e6804bc0ecc012f03b1004bc16d4012f01cf03204024e07f6009381df8024e0c2a009382c68024e1176009385ad819020117061d0045c1244011709090045c29fc01170b1b0045c2c54011707070045c157c0e09005383018014e14f2005381d98014e0762005381fd8014e018a0053836b8014e0dc2005382478014e0c3a005382488014e087a005383868014e00a6008b82098022e039e008b815f8022e0e0e008b81648022e0616008b81848022e0536008b81bc829a200a706030029c0fec00a703f90029c167400a7058d0029c1b4400a706bd0029c1bec00a703b30029c0ec400a703bf0029c0dcc00a700530045c1904011700850045c16d4011703d10045c21ec00cd007b82ce801ee0b1a007b8368801ee0d7a007b81b1801ee15fa007b803d8285a011301610044c059c011308490044c12641071008581b18021613020a688041c208c0107012105c34019607660065829a801960b1a0065818d801960a9e006585858167a0077022f03c0400e6061200398182800e6050207a48019c16340067034d0019c198c006706770019c29240d1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6a50016c1b54005b06c70016c1a8c005b06bd0016c1a5c005b03970016c0dac005b00c10016c00b40163003f0058c02c4021b0a350086c2864021b013f0086c2e9c021b08230086c0314021b01290086c22cc021b09eb0086c1e74021b0ad90086c238c021b074d0086c1cf41581010b83b98042e0a420770801fc0ec4007f04b5001fc1674007f03b3001fc14d4007f0b77001fc1a5c007f04f7001fc1634007f0361001fc1974007f08b30062400b60c3a002d8247800b6150a002d8301800b60762002d825a800b60766002d829a800b60b1a002d804a800b609ee002d809e800b6007e002d8411800b60252002d8097800b60962002d84f9800b6034e002d80168042e164a010b80338042e13320596807fc19dc01ff058d007fc0ecc01ff056d007fc176c01ff0239007fc144401ff0535007fc13dc01ff0603007fc2c8c01ff0875007fc263401ff0b09007fc1dcc01ff0767007fc07a401ff05c7007fc07ac01ff02c7007fc0ce401ff02d1007fc167c01ff079b007fc1a1401ff07a5007fc15dc01ff031b007fc1d440f9d00f9830e803e6092200f982fd803e60b4600f98412803e6105200f98503803e6025200f9848f803e6022e0a02807bc0ec401ef04b5007bc0ecc01ef0535007bc163401ef0095007bc13dc01ef0361007bc1e5c01ef08b3007bc17ac01ef0a590355403d6076600f5829a803d609ee00f582c6803d60bbe00f5811f82c7a006b04cb001ac12b4006b0a03001ac00d40b49) (ReplayFast.packedGroup 0 0x5b07a90016c2c4c005b05dd0016c1a7c005b))))
def a17 : List (Nat × Nat) := [(8,0x88014009a02f016808002200e), (19,0x35896a0afe06102e813403e017), (22,0x3771b14cbc6222bf06942000fe07d03c41dc0e406e030417c0ba05b02d01600ac053029414408403081600a003701a008003e01d), (25,0xd284041fe0f107202b807e01f), (26,0x35896a0afe05902a007c036017), (28,0x2000f107703b01c00ce06602c0120070), (29,0x4001fa0fa07a03701820bb), (31,0x188834a0f107202f803e00f), (41,0x69422010007c83c41dc0cd05702780d4050017008001c009), (50,0x1a508003fc1ee0ee072035c17c0b3), (54,0xd625a82bf85800c205e02a014009a049010007c036017), (61,0x34a11005702780a004101880b8040011), (65,0x1ac4b4c16003c81840bc05c02a014009a020), (66,0x169834a11005702780a0030017008002200e), (68,0xa704401e208103881780a004f010004401c007), (69,0x1d08d625540a701b80c8054028013c03e00e), (73,0x6941e20cf057028012202e), (75,0xd2839415c02e), (76,0x1f80c005e82d01580a1), (77,0xfe07e03ec1da0df), (87,0x6941e20cf05702b012202e), (92,0xed05d02b81580ab), (93,0x10107883b41c80cf05a02b01520a50510284122084), (100,0x1f80ed07203401940b005602a41440a104e824411c084), (105,0xee07603981be0d006783281900c4056027011c08d), (106,0x3c41dc0ec072037c19e0b405602a414a0a10488238108070), (107,0x1b30d283f81f00e006402b814409e048017805c020), (118,0x7030d986942fc0fc07c039010007f032017807c02f), (121,0xe00660320120051), (122,0x5d10d284001c80e106082ec16e0b0), (123,0xd3a1a5078839017c09f04d025812000f), (124,0x35896a0afe16007a82000ea06102f014004001d), (127,0xd284001fe0f807a83c41dc0e005f02d813a040), (133,0x2000be05e02c0132040)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1502 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1502 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1502 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1502 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1502 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1502 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1502 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1502 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1502 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1502 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1502 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1502 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1502 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1502 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1502 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1502 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1502 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1502 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1502 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1502 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1502 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1502 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1502 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1502 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1502 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1502 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1502 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1502 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1502 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1502 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1502 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1502 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1502 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1502 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1502 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1502 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1502 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1502 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1502 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1502 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1502 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1502 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1502 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1502 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1502 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1502 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1502 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1502 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1502 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1502 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1502 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1502 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1502 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1502 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1502 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1502 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1502 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1502 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1502 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1502 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1502 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1502 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1502 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1502 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1502 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1502 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 11, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1502 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4235) : outRef i%2≠0 → outRef i/2<1502 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4235 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4235 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4235 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4235 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4235 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4235 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4235 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4235 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4235 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4235 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4235 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4235 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4235 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4235 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4235 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4235 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4235 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4235 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4235 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4235 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4235 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4235 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4235 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 30, newAt (1472+i.val)<4235 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1502) : newAt i<4235 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
        · have h := newPg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
