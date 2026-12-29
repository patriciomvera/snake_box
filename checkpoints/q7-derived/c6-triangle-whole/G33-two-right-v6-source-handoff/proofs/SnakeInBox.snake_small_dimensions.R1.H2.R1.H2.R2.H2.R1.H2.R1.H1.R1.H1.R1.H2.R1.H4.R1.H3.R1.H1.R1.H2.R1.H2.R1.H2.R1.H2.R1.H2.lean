import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x144050e143cfca3f00fb43df84df3efcfb33e90f993e2cf7d0c3431a0c50fa33e60f7c0a1c2880a3481607cc81820508133e88f973dec1bd06f81bf1ea41541eb07a71e98f963e24f7a3de426c09b426f07b459d166c59a1664f7806d41b606dc50a054050c142050706941a6069c251 else 0x23cc8e823d08f221e08762fc07f91fdcbdc3f3cfaa3e0c6fb1bd06be2adc6c71ae8aba1b246bb2af06c62ae4fbe299c6111838b51150057815dc5762cc042f10b8aae3f38fa93e74f820cbc3332858fbd2968fd63f34fc33ea0f9c3e3cf813f54fcc3f08fa73e6cf8016285883e984fa) else (if page < 3 then 0x3514d163450d133444d10343c1f833cccf233c4cc4330c1584000fff3ff8ffb3fccfea3f68fd33f24fbc3eb8fa13e50f8727d49f127c0fc83e189d8275cb672da099d27109c62724b562d54b582fd4984260c9912ce0b372ce8be33fe0fe73f18fab3e7cf84243c90b24208ea23988e7 else 0x34f4ef734e8d393bd0d383bc8ef128e4a2e3388edd2894a2a3b549b526f09b926dc96c25c096e24e8db73a4491221788592160d3434c4d301f687e233e0cfa38dce2d1a2068e1a2c68917845e434b4de834a8de634a4d28349c5561564cd43700dbe36c83e00f70cef0cd4d4b351cd46)) else (if page < 6 then (if page < 5 then 0x3cf8c633a7cea23cb0f2e3d70e9830fcc3330d4f663024c083d88e6c39acf0939a8e723c20e713c1cf602fb0be73938e523930e503bb8f562f60e202eb0ba82e9cf40384ce173860e123ce0dff3810dfe37f4f033cd8f022d34f282bc0d973658f0035b8aa12b68add2b70ad72b7ca6a else 0x2900a302880a1028009d02680993b50a0932e8cb4328cc89320cc683134c123004bf62facbe52ed4b7b2da8b5a2d28b3e2bf49ff27989cb265897f253092d248087b20807fa1ecc70a1b2c6131698579145c43632d4caf32b0ca93dbcc9c3268c993ad4eb73af0f3c3ad8ebb3cecebe) else (if page < 7 then 0x48c118045c0e902c409302400e802c0091023d02f40ac141052013b04e814004e413304c813804b412c04c012a047c1200474115044010c042c108041410204040fb03e00f603d40f403c80ee03b00eb03840dd03600d703580cd03240c603140c4030c0c203040c002ec0b302b00a7 else (if page < 8 then 0x3bfcd4f3bd4ef333f8cfb3b64ed83b5ccc12818ee63480d1e3470d173454d123438cdf3360cd0332ccc93318ccc24b0c553148c51206c81f207881d2fc47af1ec8a241ec4a231ec0a222f78bf42f88bdf16945a22d505a32d48a5f14585132884515287c5142878b2f2d5cb3907d8131 else 0x36ce212e84e8b02fc50d053014302b41001bd46f9046ca2006a0ac72ae0f343c98e923db0f6b3da8e5c397ce5e3bf0f633974f613d7ce3e3904ee33900ee23d68ee13d5cf553d90f5b3d60dec3be8dee3ce4ded3cdcef83cd4dc83b80edf3ca4ede3cf4f2d3ca8d523544f053540f01)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2cb4b4e40b897240950241f950234080c7f2eb8baf2a94aa626f894421890263c30aab28d0b2011006812e68da40c54e2c072c2a40c60abe106842337849e836ec9f30c64db83db84e11b981252c9479b0e703262e44c2a3c780ce02f0f1535e0dbd0254ec436f013734340ea03cc0d3 else 0xff841b0fe040d3864eab3894ea83aa4e8d30b05ea09648e02b8025007a85e22ef8b042ab4bd61898b350a30bb72e708ec2ac8a3310fc7291c887211c7871d114444d1124448111c80b201879d1e7879c14045e717a455e0d4c4533050c4f3140bb62ee8bed2ee4bd932c4ca140d1032) else (if page < 12 then 0x389ce8f3b00c812ecce2a3a40ec13b4cf423d0cf673d10f68297494a252094621a4600251c56c252456d25cc56e23688db23786ac2360df837ecd8537d0e9a3834bab374cdf73824d8d3a6cf713dc8eb13d14e0e3da46dd21ac86421a887215ac7f01fc47ea3200ca226fcbb23118421 else (if page < 13 then 0x3a5c3162db031b1b70b6e1b5c24c367425d32e44321b5090e32b81040c8809e026cd5804a40be3a4cdd617e8601180c9e32630e443750e49392ce993dc0d8f3644918245891f364ce4839987031c2470624649de37e8e953a38e6739a0e693abcdd03600d8a3890e263120bb03114e0c else 0x33a885a1a94ce63610b3c33902f32efcc8f31c8c1a0be02f72b508fb23f46d93a2869e1a106832aa058c2384c973ba827539bceb827b86153cfc3172b10efe3bbc25a30c8b1f3508e74312cf1123b8b7d2410ce933a09051f04ec5238890a0ba48ff34f86ea0f506d53678e650fd0403))) else (if page < 16 then (if page < 15 then 0x1e84f4632f48dc11042930c4c8e50f64a5918409bb0ca01fb05489b4343063e3a708e43104c4039b4e8533945e52008d5c1a546ed17c4873215c57d35982fe35683213acc2e533b06bf316c2f11b886b13c68b333504d680248e55279d0312e602ee25b46c523c42f61b8c6e40c1032a else 0xc9c2f91c409ed10c42e72764c263b28ac330940fc3c587df0cb49fa0cc461231dcc9227c8c963c48d7338886c13ad0d373b082ed0f6cd7025ecde2348c1a30c300d00c940d223bc6ee2aa8ed01bc0ec63b24e0f3820d743ac86803b0c3e7185cd721cb0f1c369cf1d32fc8123698cc0) else (if page < 17 then 0x29acd55304ca662bfcd7c3804d7b3a203510fb8d9537e4ba036503f1354cd7d0f883ef3a10e433198f1839908d93918c3b37c43f03870b7c367cc2b30b4c291cb47c721847b540b46252c08b0036b865336a8dab0534f0f36a0f0d3664e1e2e8c4e3368cee436b0b623ae4ec7329c9b6 else (if page < 18 then 0x2600fd37d80970270b9e03f8d8702f40d10350b5b3608ddb2b14128360cbb435fc0cf362c28b0c708170fccc7332c000026e0dcf37302e6386886734247f20ec057436706bc0b787f615a0d621bcc094188461d0c3c6820b74ce730e83dd3b2cd5736bcc2e393c1490fa03e6398cb01 else 0x40d40e502c85a8039c09f07e8d8904883d604d0c2203fce830458d6904681260db43e4031c5c8038c0e60258690)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4481a840e40f428d8bc340e410c40e503940e49c51c7d03940e503940e503936980b903dd03940e503933100ba40e460d26b813f3b0cd4940e4e9240e4e7740e4001032432f06c43fd03c82f71f102e81ae42f603a00db0cb811706c013c037814018c00f5037013d0674141068c13e else 0x40e503940e503940e503940e503940e503940e503940e503940e40ed40e50390978d5c40e50390ff837840e4c3c40e409b1b8d039200d03906790393c7103940e50390ffd03940e503940e40dd40e4da53ca033240e50390a4503903d903903c48ff026027206900e90cd012840e40a8) else (if page < 3 then 0x271d03940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e50390ff069740e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503933408f5 else 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e48ee40e41c040e503940e503940e503940e50391a4103940e40c840e503940e5039338103940e503940e5039)) else (if page < 6 then (if page < 5 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503931680ca40e5039038103940e503940e503940e503940e503940e503940e503940e50391b90cd440e5039 else 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039) else (if page < 7 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e4d9e40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039 else (if page < 8 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039 else 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039 else 0x40e4ef533f810840e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039) else (if page < 12 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039 else (if page < 13 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039 else 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039))) else (if page < 16 then (if page < 15 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039 else 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039) else (if page < 17 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039 else (if page < 18 then 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039 else 0x40e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e503940e5039)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3b80dc04e017dc06602700bf2037013805e6a12f9a84b66a1299a8446680b403a00f006a03201200525e12d9784a65e11f9784765e1199784465c0ae01f00c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a11f9684765a1119602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b404800cda03d01680ae540aa03500e805802b011002b580ec05e02bd602f01680afb01780b40572908fca423b29088ca015003801800a404c0240044a015006801800a404c0240044a015006801c00c00520240046901c80a404f26053019806c028013808800d9c06e02f013e701780a404fb80bc0520278f84763e1198f84463a1118e027007802000e806802800c8e02700b802000e806802800c8e02700b803c010007402800c8d02680b403a00e006c02400ab603b00f806ed80ec03a01bb601f00e806fb00f807403719088c60130038010006402c014004460130058010006402c01400446013005801c00800320140045901c806402f1604b015806c01800b804800d5c06e01f00bd700f806402fb807c03201788024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c,0xe920e640e370e0a0df40dde0dc80db20d4e0d380d220d0c0cf60ce00cca0c660c020b9e0b880b720b5c0af80a940a300a02099e09700942091508ff08e908d3086f080b07a70779071506e706b9068c06760660064a063405d0056c050804a404760448041a03ed03d70373030f02ab027d021901eb01bd0190012c00c800640000) else (0x7f03781ac05fc40de04f017ff03881bc05fc40de06b017fd03881b405bc40da06b016fd03881b40d7e40e2069014f1034819c053e40e2069033d8425f6108fd842236007002000c205e02e01600416007002000c205e02c0140041fc0be04f00fff02f815c09ffc0be05b00fdf02d813c03ffc0be05b027ff030817c03f840be04f00fff030817c09f840be05b00fe102f816c09f5d095d701b807c03001740b40540267d030817403bf40ba05b00efd03081740b75806c01e00b205602a0120031e40c205900cf902c815c033840b205700cf903081640afc40a204f008e1028813c023c40c2051027d3c25f4f08fd3c23b4f088d380dc05e028013c09404600753819c06e02f014009e04a00767814409e047a584af5816c09e04ba084d68212fa084b68211fa0847682119a08446761359d84be7612d9d847e7611d9d8446740ba03d00f807803b019006a740ba03d00f807803b015006a6e11f9b02d80ec03e01c00dc04c016,0xb3f0b110ae30ab50a870a590a2b09fd09cf09a10973095d0947093108cd0869083b080d07df07b107830755072706f906cb069d0687062305f505c705990535050704d904ab047d044f042103f303dd03c703b1039b033702d302a4028e0260024a0234021e020801f201dc01c601b0019a0184016e0158014200de007a00640000)) else (if page < 3 then (0x2b413a091046e682b411a08bcd04e82341175a09d046822f3412208d045d6824411a08b9d0488234117940aa04d023811808b0056482a4122089c904c8244113520990488226a4122089043cc8244112087c6053025811c088043801afe17dbf85e6fe171bf8586fe14fbf8506fe135bf84befe12dbf84a6fe11fbf8476fe119bf8446fc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa12dbe8446f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f3e81d40da05dfa07b0368176f40fa03e01ec0e406a02d00ebd81ac0b603bfe07b02d80eff81ec0d603bfe07b035816fe81ec0d605bfe07d03d816ff81f40f606bbc03e010007903b01d00b0038bc03e010007903b01a00b0038f207502c80e7f81dc0ce057f2077033815ff81e40ee057fe07903b819ee2161b88506e212db8847ee211db88446e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3f81bc09e02fde06702780bf781ac09e02f,0xc1e0bef0bc00b910b620b330b040ad50a7f0a500a2109f209c30994093e0928091208fc08e608d008ba08a4088e08780862084c08360820080a07a6074206de06c806b2064e05ea05bc058e052a04fc04ce04a004720444041603e80384032002f202c402960268023a0224020e01f801e201cc01b6015200ee008a005c002e0000) else (0x3ac1b60cb045f5836c19e0cbeb066832c117b60cd065822fac1b60cd065e7833419608beb0678334197b60cf066832fa01b00d00648318110048e706b831c08fae0cf063821f9c1ae0cf063e4831c10e047d7064831c08fae0cf064831ef81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05f02f01760aa04d00eaf81700b7059029812c036f605f02e016e0b205300dbd817c0b805b829812c036bc05c02d41640a404a00d3d416a0a504add82dc16a0b3f005882b81580a804800c3b01780b005682a814802cec05e02c015a0aa04600b3b01780b0056829011802ceb05d82ac117d60ad055822eec15a0ab045dc02c01520a60520220051d00b805802a414c0a40147482a414a089e9054829c113720b7054829ed415a0a9052ef028013e09a04b023803dbc0be050027c13408e00f6f02f814009f04b023803dbc0be04f826812c08e00f5e028013a09a04a0230039b80bc050027413408c00e6d82ec13608bdb05d827c1377609f04d822f6c17609d04ded827413608bbb04e826c1173e09d04d822ee014009904b0250110018d805c02801320960440062dc13e097043eb82dc132097b704f826412f6a09d04c8257401600a00488238118010d0058028012208e04400428412208d044e702b813c090047821801d9a0ad04e82373415a091046e6827412208d,0xfb60f870f580f290efa0ecb0e9c0e6d0e3e0de80db90d8a0d5b0d2c0cfd0cce0c780c220bcc0b760b200aca0a740a1e09ef09c0096a091408be08680839080a07db0785072f070006d106a20673061d05c70571051b04c5046f0440041103e203b303840355032602d0027a024b021c01ed01be0168011200e3008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x3fc1fa0fb06dfc03dc1e40e606b02d80edfe0f706b82dffc1ee0e705bff83dc1ce0d7ff07c83dc1affe0f907b839ff41f20f505ac001e20ee07603a01a0070f107703b01d00d005801c2000f107703b01a00b00384041fe0f1077ff03c01de0e606702b80ddfc0ef075039819c0ae0377f83c41de0ebfd076833415be20ed06682b7f41e20ed066f683ac19a0adfd07683ac15bfa0ed0758337c41da0eb056f883b41d60cdfd07883b41d7f40ee07603ac1940aa0357c03a41cc0e406402a00d1f20e906482a7e41e20e9054f4839c1920a9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cd0007083781b80d80680282000e106f03701b00d00304001c20de06e03401400608003841bc0d806802800c10107f83841bffe0df067827ffc1be0db04fff83841be09fe106f833c13ffe0e106f836ff41ba0cd04efe83841ba09de106e833413bba0db0668277f41ba0db066fe83841ba0dbe106e836c19bf40de06e036c19409a02d7c83841b20d7f0070034419c0c80480143c41a20cd048f0834419a091f1070834419bdc0de068033c1940c60477703781a00cf065023809dde0cf063813fbc19e0cb027ef833c19604fcf065831c09fbe0d1067813fb01b80d0066832811804c,0xe860e570e010dd20da30d740d450d160ce70c900c3a0be30bb30b5d0b070ad80aa90a7a0a4b0a1c09ed09be098f0960093108db08850856082707f807c9079a076b071506be0667061005b90589055a052b04fc04cd049e046f0440041103e203b30384035502ff02d0027a024b021c01ed01970141011200e300b4008500560000) else (0xce0480138020005ba04800e8020005b604800d8020005ac04800b0020005a804800a00200059e04800780200059c0480070020005980480060020005e3831b8e046808207fc0fffa07dfb03dfc81e7dc0efe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05ddb02dec81675c0afa2051bf01fde80f6ec07772039b701bda80d6cc06762031ad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440230107f03f01f00f00700202000ff07d03d81dc0de03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fd0107f83ec1ef0007e83e81e80ec05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfb075836c177fe0fb06d82effc1f60eb05dff83ec1d60dbfd07d836c177fa0fb07582eff41f60eb06dff83f41f60bb,0x93408f808bc08800844080807cc07900754073e0728071206fd06e806d306be06a90694067f066a06550640062b0616060105ec05d705c205ad05980583056e05590544052f051a050504f004db04c604b1049c04870472045d04480433041e040903b2035b030402ad027d022601cf01780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0xaa0059a005920059400b5002e8016400b180166005b002f002f02377eb034eff03f00fc07c002ff03cc0fc005fe03f01cc00bf807c0398017e01e6078002fc01e00e6005fe07801f80e0005f807801e00e0005f307801c000bfc0e003f018000bf80e003e018000be60e00300017c01c00700300017f819c07e0270017cc19c04e002e701cc09c005f305d00e800b7407301d00173817404e01d0017cc16c036002db01cc06c005ba05b00e806c005b403980d000b6c0b401b00d000be60ac0160016b00e602c002e702b009c02c002dd02b007402c002db02b006c02c002f982a0050005a803980a000b9c0a802700a000b6c0a801b00a000be609e00f0016780e601e002e7027809c01e002db027806c01e002d4027805001e002f982700380059c039807000b9c09c027007000b7409c01d007000b6c09c01b007000b6809c01a007000b5809c016007000b5009c014007000b3c09c00f007000be609800c00167013001c00c0017cc120010002c801cc020005,0xba80b940b800b6c0b590b470b360b250b120b000aef0adf0ac70aaf0a730a440a1509e609b70988094c091008e108a50869083a07fe07c2079307640735070606ca069b066c0630060105c505960567052b04ef04b304840455041903dd03ae037f0343030702cb029c026d023101f501b9017d0141010500c9009a005e002f0000) else (if page < 8 then (0x3741a20cdcd06582377419a0cbd1066832fa4192089c90638227a41920c7d9064831f441920c7e606b03381900c704373035819c0c7043011b341939608f045d5823c1173608f045e582341175608d045cd82341171e08d045e3829c10f8e097043e3823c10f8e089043d3822410f2e089043c5821f980cfd81cfb81cfa81cf5812c057ec0d602bde06b015ed03580afd81b40d79c08e027ee067013f7033811f7819c04fbc0ce047d2067013e9033811fb81a40cfcc0d7cc0cfac0cfec0b601bb604b00dfb02f816ee816c037ec0ba05bba05b025f702b805eb811c02fdc0ae047be05700bdf02b811ec815c02f640ae047be05902bf302df302bd2819406a02d013009600aca005,0x842082007fe07dc07ba0798077607540732071006c7067e066906470625060305e105bf059d057b05590537051504f304d104af049a04860472045e044a0429040803e703c603a50384036303420321030002df02be029d0289027502610240021f01fe01dd01bc019b017a01590138011700f600d500b40093007f006b00140000) else (0x71c13c04f00f0016000e106f03601a00a08003841bc0db06803341400608003c41d80e806802c23806102d808003a01a002ff02000fe06e03081780ae05001f008002fa70ce60058003cc1b80bc03e00178010006102f01700a0030010004400b3401e00e006a032002d8010006102f01600a0020b002000c205e02e0140041ce0ce02b013800b9c0ae04788024009e0300100044018008e3819c09fc702b813ff81f80fb07903a81b5fc0f807b83c81cc0d6f3059fd83cfdc1e7ea0f3eb06582afec1d60abef07582afbc1d60cbfb07783afb41d60abfb07683afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0a7ef073831fdc1de0e7e9073831fdc1d20e7ef074839fcc1d7e60e7eb073ed832c137f60db065ef836c137f60df06dee836c137f60dd06dee836c197be0dd06deb831c12fee0d7063ef835c18fee0d906bec835c18fe60dbf306bed835fb419a08ddd0668237b41ba0cdd10668237b41a20cd,0xb0b0ace0a840a2009d6097f08f508d00886080907bf0768071106d506b40650062d060a05c105780563054e05390524050204e004be049c047a04580436041403f203d003ae038c036a03480326030402e202cd02b802a30281025f023d021b01f901d701b501930171014f012d010b00e900d400bf00aa00880066004400220000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x6ee36283580adbb8d8a0da02d6ec362e4805b00db2418871017e6fc02a00517e0ba3698affdac1f0078e046ed07001837783800c1ac0d360ce02769d067013b2402e8075880168034bf00ac016672324f1819dc602769a02601236283f81e407e03201680adfc0fa07b03301900ac054011004b1c17c0a004f826810e01e8003c81c20dc068028013e0920304001f20f207203841bc0dd06782801252e03700f806002f013003ab01500a5c805402601120860046602b013808d04500325c07f02780f806002f015003b6283681ac07f02f813ec00e004001840bc05c02780800237004001fc0e206802780c0023d60db05f02f01760aa04d5f810007f039813c07dec0be05c02dc14c096bf02000fe07302f00fbc015c08003881b80d805001f00c005e02a0076f02f814009f04d025b771b141e73403980f007003500a7f038010007f03d01b80c205e02e016007c020da06b01680ac005ddc6c502d015b9810007f03701a00ce05e02b80f804d6809001a00425c0ae033811c07c030017803a000fd07c83b01d20e106803341780a003e0182000f107703a019a0b003871c1ce0cfba009c00e0016e80260030005e3835c19fbe0cf047f982f81700b704b78016000ff07583781b60cf05f7b02f81700b7059025ba083c81e0070002f583341780b00568230117ec0da06b02f81700b201780a404e005fa06d035817c0bc05900bc05a02b002c7013807b02d808003a005,0x10931061102f10170ff20fda0fc20f9d0f850f6d0f480f160ef10ebf0e9a0e750e500e2b0e130dfd0de70dc20d690cfa0ca40c330bb50b5e0b3c0af30aaa0a4609fa0989092508cf0885083c07f2075b071206ed06a3060c05d0059e052104f2048e03f6039f037c034a031802f502d302970286022f01e601a7015100d400570000) else (0x2100e804708084023080640230807c0230005f02f01700b0050404173720a1bd05cdf82e6e4163e20ee076038419e0b003847813c05e02d813c05e02000f8076e016c09e03c017808003e01d0070033b585f81fa0fb05d82000dc05b02780bf8e0cf027c400a002f010004401c00c9704a815406e03500bc058026011004401c00adc04e826812808c00e74238183a81cc0e40326b10798152f814409fd00e2e06a0335d004f008803ddace8470307883a41c807f03b81900af2c03580f006002d0120033a11c0c1c806a0330192000fd07903901c20de0680280124060e80717037813c05fbc0a204fd386730260123901a80cc06402d01580a80220095ec0e406a03301900455903901a80cc06401152c0e406a03301900452b03901a80cc06401149c0e406a03301900457b03901680ac0540095740e405a02b01500252703901680ac05400946c0e405a02b01500251703901680ac0540095fc1d407a03701b00d604a0154bc1d407a03701b00d604a0155c41cc07603701a00ce0460135fc1cc07603701a00ce0460134bc1cc07603701a00ce0460135fc1ac07602f01600ae04600b5a82bf827003969813801cb4c09800c57e0490240024010afc555049004bb51cfc1e40f003901c3b51d041e4072e860f203970307503981c806a0330193a11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb583f80fddac1f807ced4743e7c717,0x108610661045102510050fbb0fa50f900f7b0f660f510efb0e8a0e0e0d8e0d6b0d140c7c0c330be70bc20ba10b6f0b3d0abd0a660a1a099c095d093c090a089b0851080707bd0773072906df0695064b060105b7055304ef048b042703c3035f032d030802e302a40272022601f401cf0176012a00f800ac007a0055003000180000)) else (if page < 12 then (0xbf050df82c6fc17b0207f03cc081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c73c19604f025df01f808003e81e80f206c01afd01e80d7c80e406be80d405be80d403be80ec06bc80d40337807c02000fa07903b016006bc80dc033e4072037f203900cfe037017fe03b017ff01f80bff017807f880c405f7a0ad04ede82ec13b4209d048d0827c13b7e0bb05bdf82ec13fc20de06c0340162060e105082678414209de1050827f84142091ff05f82de020ff07cc041fe0fdff05f82ee020ff070ff82fc13f0107f83c68008001f00f00700300107d01e80b7101780b7d01d80b6e00f004001f40e206e02800b790148067901b80a7c80e4053880bc0530207d03cc081fc0fbf407a03b8103e8186040fa071c405e011,0x93c0927091208fd08db08b908a3088d08770861083e081b07f807d507b20783071f06fe06dd06bd069d067d065d05f905d905b80597057705570536051604f504d304b1048f046d044b042903e003be039c037a03580336031302f002ce02ab02890266020f01ee01ce01ae014a012a010a00e900c900a700850064004200200000) else (if page < 13 then (0x2000fd07c83b01b80b59701fc0dc030017809801d7e07f01fc0e606e02f4b80fe06e01800bc05400efe04001fc0f406e02f00f80780380180082fc0fe03f81e80ec06e02f7f02000fe079037017807c03c01b80c00410003e01e00c005202000c804401c00c8003841bc0dc06782463805c01e007402801100676b07f03e01037007802000fe071036013c0234003f81c407c03c01c00a40417003c81c40dc06c03380c3fc1f40f607703780fd3401d80dc06a0059702b80dc06b01f00bc05a00ee10508078020005e3828409e01e00800174015a09d048823afc0fe07001cc0dc05e002c7007602000e806800b720b705adc82dc133e80b403be80ec03bf407a01d8101efa039b105682a6e4152099b905a82a7e41720a9f905c82de020fd07cd882a4123620ad048fa031e406302031f10588247c41620a9f105882b71010c08087f010fe031fc07b7a0b504ede82ec16b7a0b1bd05a82b6f41760adfd05e82b7f417a0bba104e826684132091a104f8246c41437a0a18103f81c6040e20618103c81c6fc16e09f,0xc420bf80ba10b570b000a760a1f0995091808ce0877084507e1077d072606dd06a0063c060005b6057a052304d904b70495047504550434041f040c03ea03c803a603840362033f031d02fb02e802d502c0029e027c025a02470232021f020c01f901d701b501a0017e015c013a011800f600d400b2009d00880066004400220000) else (0x1a00b00500244118088ec07582ec1600ad04600b2b810007f03b01b809e03e01800bc04c01fe3839c10fbc0cf05f027c134091d360f3067015f8e0cf043c780bc05b01d808003e00eed470307903900c90007f83f41d80db05e02740f90007e83e41d00d805a81e39f83f01e40f003e01c2e20fe04001fc0dc05e02d808003e00eb083f810007f03701780b602000f803a000ff079833c13e04fd8a16107f03c81e00e404001c40c805e02d01580a004f01f00c36285c01fc0f207803900d806402d01580a004f018742381839010007103601900a004f01f00f00700300104001e20eb0740340161e007103601840b805002780bc04001f80837813e096045807b781760a004f825811601ed6069b06b813bf810007f03d01b80bc05c02d812807c01abf03f810007f03d017809e02f8003f41f40ec06e02ec0f9c706b8326700fa06102e016c0a004f010007403400c8003fc1fa0ec075837015b0007e83cc1b80bbbf03f810007f03c819c0bc03ec900f304d00e805802200f7e83cc1d80dcfe03f81e80e206e02f00bc04c00ee847030e38390192064027c001fa0f307803901b80cce3839c1933c05e02e00ec04001f00e80380190007883ac1d00d005801c36283981c80d603901980c805a02b5e02c015a0aa0520232000fd07d03d01e20aded610007f83b81ce0de06d82040e3fe0fa07c03c81e20e606f035819f7e07f01fc0f4076038813c05fbbc2020eb03901c00c8060b803c00f2071037019c0a0030d005e8244116088d0058028012208b0447410b804041e407e037019c0a0030c900b901b00a2000ff075836c19e0beed617e07f01d80dc06102780bfa085c01e40f004001c80dc06802800c23c09e02f00bc04001f00d003ba11c0c2e00f007202000e206c032014009e030f1067828012208e0465800e206102e016c0a004f0106382c0140091046021c021e007103601840b805b028013c05e020f107703a01c2091fd07883b81d00b0056c700b602d00e80500230007f03c814004f01800b403a011,0x172d16e4168e160415e115981566154314ec14ad144913f213a6132812aa1260119210eb10370fed0f700f260ed00e9e0e140db00d590d360cac0c550c180bb40b5b0b2c0abc0a630a0c09e90979092208af0866081c07a9073906d5067c061805dc0593052004ee04a4043e03be035a02c00277021301bd0140010400bb00710000)))) else (if page < 16 then (if page < 15 then (0x39816c0ae053821804de40ea073039248114086bf03f80fe07903b017809e03e017dd009701fc0dc03001780980252c05601c40d603c01800bc05a00c97019c07c030017809801dd08e060e4037819009e02fd0048823811808800851027812f629a6c1e60bb04f81c00c005d00ef982ec13e09d01d5841fc08003f81b80ce05e01800bc01d940bb055027412208e045802ae804b80dc03e01800bc04c01200364807d02f81780aa04e822c075d60ca05d827411c08c045e4809d02e813c02f016807a000ff072035c19e0b7bf03f810007f03d018409e02fd8a0f307803900e1c0c1e40f007201c3f41e20e406b833c15bfa0f1072035c19e0b0e3835c10f74013809200e4e80e603e01e00ec055920c705f824411dae0c705f028013e09a00f5800fa06102d814009e020ba011e04f01780b604f017808804001db803c010007d03881b80a002dec05682a814808c0164780bc04f017808003e01aff077036c13e0960475702000dc03b01c00c005e02d010003b401920a9050024411d2e05701b807602f016803bfc1e20de06d833c1771e02b80f804001f00c803b4017e0910470223771b140be04f00feee36281cf771b1423c05e01f00ec06e02000f803bf81f007f03c81d80d006102f016009e03e01c0083771b142fc0fe04001fc0dc06102f01740b203e00ff7837c19f840be057dc05d828013a09a0466b831c17c0a004f823a7012003c0180074034011007003000be60be05e02ec1557e07f01fc0f407102f013c07dd00e07b141fc0e003f01823c09e02f00ec03e01d0077b02dc1640a604b00daf815c03fd08e060e403881bc0c802fb081b80bc057028013c09403e010007c01d7907f02000fe07603081780b004f01f0082e208003f81b80c205e02b814007c020f607103701840bc05b023008001d5c08003d81c40dc06b02800f805e00e,0x153214e914ba1498142713c1135012f912a01257123611c31187110910a610330fcd0f770f1e0ed40e700e310df20da90d600d3d0d0b0cc10c850c2f0bd80b580af40aab0a540a0b098e094508ee08a5084e081207d307ae072e068a05e305c105a00557050e0491045503f103d9039a034302fa02d9028001f5016a00ec007d0000) else (0x3a11c0c25c0e403f81ec0ee06e03200f806002f00747c10007f03701ac09e030017807c01d7e07f02000fe07c03901b80d406402f015c07c03a01174238185f81fc0e404001fc0dc06d03481900bc03eb803c010007103701b009e0118f015c07c01f00c803af807d03d01d00e206c01e7883b81ce0d006682c015a0a90387f83f41d60e106782fba11c0c38e0f207202840e0064027f0307903b81d00e406682840e12c05601b00780300168016000ff07e03d81e40ea07203781b40cfbf00e805c02c014c0880145f909702e815c07103701ac07c00e8003881b80d806102f01600a003fa701ec0d605e028013c08c00eed617c07e01e80d806100ef6b08003d81d00d805c01e2000fd07d037019a0ad03e76b0bf03f810007a037017807d0007e83b01d60dc05d81f2000ff07e83c41d60e406f035c19fb40ba04f026c12408f8003a41c80e106f036c1a00a0bf02000fe07a037013c03fc707f83cc19e0bbf305f02f017608b8003fc1f40e706382fae813c07a02f00f807803b019007c03a00ead050027412208e04400427c124091047de01f008003f81e40d005801bfd02f81780bb055026bfc19e0bb050027c12408b9003580c005a02400e804401c00c0045601b007602f016809804800eac036017006002d010007400bd40ae03d01b80d806b02500ec06002f0074700b803c010007400b7e07f01fc0f4071030816c05f6003881840bc05c0278083581a6c1ce04e8003fc1f40f607702fac008003c81840ae0500104001fe0f607903901bc0cf05f4001fe0fa07903901c20cf05f4001fe0e406b834019e0c604fc001fe0e406b833c14009fcf04f824811f0007f83901ae0cf05dc001c20d6068033c19209f04d024810c01e8003fc1d40e406f035c19e0bed006482b414009204882380219201ae0cf05000e804401ecf049024411f740b4e022f207883bc1c80cff205d02d0166092ff07903bc1c80cf9f04e826c10dd40ba05702b015602af205b02d0166092e605702a014e086,0x16de163715b91507146013fc13b2135b12eb12a2122f11c9117210f4109b10280fb80f540efb0ea20e4b0de50d8e0d1d0cd40c700c190bdc0ba00b560acc0a760a4709e3099a094408c7086408010777072d06c90672064005f6059f053b04d70473041c03ed03a3031802b4025101f801c901a40168012c00f000c10078003c0000)) else (if page < 17 then (0x7603901b80cf066832813a0910267f83c81c80cf05f02ec13a092048823ba083c81d80cf05f81c80e1ac01c80cc02701335881680ac054f1072033c19209d0490246000f207203841b60cf04ef2033c1920b004e82481230007903c41d00e406782c2bf039019e0bf0490230024010e4067832415a09d04902440210007203841ae0cf0648247901c20de067833416209d8003901c20de06d834018e0a00304001fe0e406b833c18c0be048c001e40f1072033c1920a00490244021e40cf05f027c12c092048823bb81c80de067832818c092048f2033c1600a00490244118010f2072033c17c0b004f82481220108003e41e20ee072033c1920b0f207883ac1c80cf06482c015a0a98003fc1d60e106d835819e0768003fc1fa0eb070837019f0007883ac19e0b0056f412e883c81d60e406783240e4031017c001e40f1072033c1920b0054c001f80f1075039c1c80cf06601c2020e407083681ae0cc04e72033c1920ad05002481220108003901c20d70678324141bb41e40e4068833c0e40700320182d01380950494001fa0f207883901a00cf05801c2000f107703b01c80cf05801c2000f1075839019e0cd05801c2d4808b4e04001e20ee072034019807002600a2e882b0059580a801600a3771ac6d3827804401ed620da02d01535883580ac054f907903901c20dd06c824ae813c03a00f7903841be0cf0497f83c81be0cf0496c4002f883901a20cfff07d83dc1e40e4065824b901c20d1067f2034419e0918003901c20de06e033c1410007203841bc0dc06782800c16809804a8248029e40e106f827c125c80cc0647903681ac092fc07003741b409c02e4001fe0ee0758378177fe0fd075837819e0be8003fc1ec0eb06f02f80fdf40bb05902a813403a,0x141f13af133212d9129a1268121211bb1165110e10a810450fee0f980f270ec30e450de20d7f0d1c0cac0c480bd80b740b1d0ad30a5309ef097e092708c4086d07fa07cb075a06f60692067a05fa05d505a6058e055c052a04f804a20473043703fb03e303b4035e032f030002a90245020901cd01ab017c013300e900a000490000) else (if page < 18 then (0xe406782a413c01e00c004000bd08e0612e072033c15c06601f00b400be40e4070833c1620a004ef903901c20cf050018003c0180080017c81c80e1067828013206000f004000b0007903901c20cf05002640c15c02e002f2033c16009d048dd008e04601bc0cf05d827013006102d80800320058e016c07602000e80163807d02e008003a005e0611d07f03f01f00f207202000fe07a03901c40dc06402f01739019e0a904c8246000e4070835c19e099e847030e383901ae064027f032e803c81c80cf05802440e006102e80179019e0b004c8247b59c0c1e40e406782c0102061f1072033c140099048c700c205b010007c03a005e4067832415a0a0048df809602b007603001500900192e05701c40dc03e01780a801dc0c1e608003f81e40e206c032017807602f015d7e079833c1600ad0500043b584001e60c905c01e38183f81e607ee060fc07981f32403cc15409a01d7c03641ac0c804c7203841bc0db06b03401900a004c55405602000dc06c02f00f007003001780b403e0190074001c20d7068031c1417003e81c40dc06801800b7a815c0ac055822b2402f81760a604b00e4053bbc16009104702200e20510278042c0071030815c0a004f00cfe83841b60cf048ec507f03c80c805f027807e7810005e01f00f0070030010007c02c00eb803c010007903881b80a0029bf014005882b410003e01e0080033b60be050027c12c08eb001c40c205e02c01400415809003600f006002d010004401c005ba00f206d833c17c091045808803d7401ae0c7058827410c02200f4b815c06e01780a804c00ede06382f814009f043807a3c05e017808003e0160076802b413a0910458223c01b60ce06601c33c19a09d04882200210007f83e81e40e406782fb9019e0cd056826412208e93fd07903c41c80cf05801c2000f907883b81c80cf054f160720017901a00b005682a41400910470043c41c80cf05002741240910470042000f2078839019e0b0056eb107201fc0ee07203501900b4054,0x16f0168d160d15b7153a14bd1459143713fb1354130a12c011f211b6116c11131086104a0fe40f9b0f440efb0e950e310d970d3e0cf20cc00c8e0c4f0c130ba30aef0aa50a4e0a1209b9094608ef08b3085a07d0076c06f906b0065905dc0569050304ac045603ff03b6037a033102da0284027c022601cf01aa013a00ca00730000) else (0xe0612f07e03cc1d80e806802b410006e03681ac0b604f01d8084022005ae043808400be40e406702800c001e00e006000bc20de06e028013e09d04d026411806000f00739415c021002d70084020005db06682a8134091047022c015fe0f2063828013e091e383fc1e40e406682800e206602b014409e005d006382c01400910438043a083fc1e40e4066831c1600910380016000f207883b81c80cd06382c0122070e383c81c809103781a80cc05602780bc00b0007883b81920c70585f81e40e4067028013e08e04001b80d406602b00f800bfe0f2063828013e08ece03501980ac04e002f1c1e40e407001980c0056002f9039018e0ad050027412204700e00432418e0b00500244118010f2072033813806a027807000be40e4066831c1600ad050027413408c045811c0395c06e03580b4042005cf057008400bc80cf05802700380180080017c819e0bb050027c11c01e,0xa9c09b409850915087e084f082007bd077406dc06860606058804fd04b3040103b8036f030b028e023801d5013100e800b900560000))))))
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
noncomputable def rootMask (i : Nat) : Nat := if i<4149 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000001008110000010000000020000000000100006800080080000800000200020020
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4150 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4150 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4150 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4150 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4150 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4150 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4150 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4150 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4150 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4150 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4150 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4150 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4150 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4150 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4150 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4150 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4150 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4150 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 26, refAt (1152+i.val)<4150 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1178) : refAt i<4150 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4150, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1178) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4150, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1178
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2338168808ce0466035d839180d7605b6035d846580d7606ba04b38238812ce0d7204b382b8812ce0c2a04b3816f812ce106a04b3819a812ce090a07b681aec17dc06bb08f301aec172406bb038101aec10b406bb042f01aec207c06bb04af01aec0da406bb010101aec123c06bb05e501aec18ec06bb075701aec0d74096705c30259c02d4096708d102594140e0bde050382fd811c2055b03810156c23cc055b042d0156c10bc055b081f0156c12bc055b03690156c0df4055b037f0156c1564055b03e90156c21e4055b01010156c089c055b048f0156c00ac055b00690156c0fac055b07350156c235c0669022d8326808b60582022d8476808b6003e022d8099808b6011600848103c0f34040f081f0103c12bc040f03690103c10bc040f042d0103c103c040f040d0103c0dec040f037d0103c135c040f03810103c136c040f06f50103c0d24040f02050103c0bbc040f04610103c12a4040f03f50103c0fbc040f05110103c081c045b02c10116c1934045b08ed0116c1724045b001f0116c04cc045b004d0116c022c0109020781558081e06fe020782ac8081e06ce020782398081e09ba0207822c8081e08ae020782478081e06f2020781b88081e06e6020781ba8081e068a020780d18081e0b6e020783608081e03ba020782cc8081e0d42020783dc80c0a02e702ab00b9c207c02e704af00b9c0da402e7037f00b9c156402e7042f00b9c10b402e708f300b9c123c02e7038100b9c0df402e7037900b9c0dd402e7019b00b9c15e402e7022d00b9c203402e7087900b9c040402e701730103c136c040f02ef0103c1184040f03f50103c0fbc040f05110103c0134040f02ad0103c0cd4040f05990103c165c040f07350103c01bc00ad01738447805ce045a01738406805ce085a017381c0805ce085e0173840f805ce095e017381b4805ce0ab601738281805ce044e01738479805ce06f2017381b9805ce0f3a017380b98081e00ca020780368081e07d6020781508081e102e020784388081e0e6e020784428081e0ada020782f98081e056e020781958081e0eae020784668081e0b1e02078078800f202e7088f00b9c1e7402e7038100b9c23cc02e7042d00b9c10bc02e7081f00b9c12bc02e7036900b9c0df402e7037f00b9c156402e7022d00b9c21e402e7010100b9c203402e701730103c0d3c040f05790103c1724040f019b0103c0aac040f055b0103c140c040f02270103c123c040f036d0103c1cd4040f03350103c05e4040f08d70103c0c0c040f03eb0103c1604040f01490103c0184040f005f0103c0acc040f004d0103c05c4040f05110103c081c0aff03b702bfc06c40aff05a1034b408b6111e022d82bc808b60582022d80cd808b60552022d81e6808b6085e022d8113808b611e6022d81b6808b607d2022d80bd808b6040a022d83ce808b603ea022d80b8808b60566022d83c2808b60b82022d80d4808b607fe022d832c808b607d6022d8117808b600ca022c8117c223c045f079d0117c207c045f04af0117c0da4045f042f0117c10b4045f03810117c0b74045f01010117c1364045f02ed0117c0ec4045f05110117c03fc045f020d0117c08cc06c5022d80bd808b611e6022d82e4808b60552022d8247808b606da022d839a808b6066a022d82e0808b60352022d81ff808b607f6022d832c808b602e2022d8181808b60566022d82c080182040b042d0102c1034040b04db0102c0fb405dd01738447805ce11e6017382bc805ce0b92017380cd805ce055201738155805ce103e01738257805ce06d201738247805ce06f2017381bb805ce06ea01738169805ce02e6020581128081602f6020580d4808160aba02058161808160b820205830f80816066a02058408808160b320205802480816125a0205802b80816045a020581178081600de020581a480816098608ca80b9c15e402e7081f00b9c12bc02e7036900b9c0dfc02e7055900b9c10bc02e7042d00b9c089c02e708f300b9c123c02e7038100b9c0df402e7080d00b9c21e402e7010100b9c15f402e7020500b9c05cc0aff017902bfc0fac0aff033502bfc01940e69057d81f7815f61032057d81778136a040b03810102c23cc040b042d0102c10bc040b081f0102c12bc040b03690102c0df4040b037f0102c1564040b08790102c0404040b080d0102c066c040b03cd0102c1034040b02270102c040c040b04db0102c0bbc040b03f50102c08140afb057b02bec019407d5010384478040e0556010383ce8040e0f32010381168040e0bde01b08080c0404020701030288415ee111e057b8150815ee0f82076e81f5c123c07d7037301f5c0dd407d7030301f5c1604000d020584478081611e6020582bc808160b92020580cd80816079a0205815580816103e020582578081606d20205821780816085a0205820680816091e020581c08081606da0205839a80816066a0205844c80816055a02058181808160a22020582c0808160942020580308081607d602058159808160f3a02058102805c20af3076901a240ab606fe02ad82ac80ab606ce02ad823980ab609ba02ad811380ab611e602ad824780ab606e202ad81b980ab606ea02ad815a80ab6113202ad836080ab6060602ad82e480ab6009a02ad82c080ab600c202ad80328001a044f088f0113c23cc044f037b0113c0df4044f04d70113c207c044f048f0113c0e04044f037f0113c0dc4044f02ad0113c1894044f06270113c18a4044f09050113c136c044f02ef0113c24a4044f057d0113c15fc044f057b0113c15e4044f092b0113c24bc044f040d0113c103c044f042d0113c10bc044f05590113c12bc044f06f50113c0d24044f034f0113c0c64044f03230113c12a4044f03670113c0da4044f04610113c11cc044f05110113c1374044f01010113c028c044f09070113c0cd4044f05c10113c24c4044f077b0113c0fb4044f07870113c05e4044f03ef0113c0fcc044f06c10113c06a4044f01330113c0134044f07b30113c089c126700610499c0b6c1265) (ReplayFast.packedGroup 3 0x37f01aec156406bb036701aec11cc06bb04dd01aec207c06bb04af01aec0da406bb045901aec115c06bb08f301aec123c06bb037901aec0dc406bb037501aec0d1406bb07bb01aec068c06bb080101aec232c06bb06c101aec0acc06bb01c101aec171c06bb059901aec193c06bb005701aec01bc00c102338447808ce06fa023381bf808ce0ab2023381f4808ce10f2023383ce808ce063202338155808ce103e02338257808ce06d2023381b3808ce08b202338207808ce08aa02338206808ce044e02338479808ce091e023381bc808ce06ee023381ba808ce0c9a02338156808ce0f6202338014808ce059e02338153808ce0206023381a7808ce019202338281808ce1192023380d8808ce0d7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b181e6806c6055601b1840f806c6095e01b181b4806c606fe01b182ac806c6085e01b18216806c6070201b181be806c606ee01b181ba806c607d201b1843c806c6020201b181ae806c60c9a01b18156806c6046601b183d8806c6005201b1840c806c6040601b18167806c6054e01b181a7806c6036204b380648140a06bb088f01aec0aac06bb) (ReplayFast.packedGroup 0 0x6c6111e01b18479806c6044e01b180b9806c6063201b18103806c60f3a))))
def a0 : List (Nat × Nat) := [(128,0x38183a81cc0e4037819009e02f), (129,0xe106b034019e0c9050027c134086), (185,0x79839015c0a004f8274116005), (216,0x7983901920ae050027c116005), (258,0x798338190086), (259,0xf3072033813e08b017808003a005), (275,0x2b8042005), (278,0x35816c07c03b015008003a005), (279,0xf3072034019e0ca04f81bc05e005), (430,0x1e60cf057028013e08b03700e803a005), (501,0x2200f304800bc040005), (641,0xf306e02fc0f8005), (700,0xf304f8274074005), (701,0xd004f8244118088), (702,0x7203841a20c9)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa90183c02e40ed5020782bc8081e0632020781a28081e0b6e0207822c8081e08ae020783048081e0b5e020783068081e03ba020781a78081e07d6020781538081e0056047680d8c223c0363019500d8c15e40363031900d8c05cc0363077b00d8c0aac0363081f00d8c12bc0363036900d8c10bc0363042d00d8c089c036308f300d8c123c0363038100d8c1bcc036304d900d8c04040363020700d8c0c1c0363051100d8c11c40363060d00d8c06c4092303eb0248c1884092306350248c019400c10471818c811c606e2047181bf811c60ab2047181b3811c608e60471826e811c609ee0471827a811c609e2047183c7811c609de04718113811c611e604718247811c606ea04718119811c608e20491815a8124606ba04918360812460606049181f581246054e04918032812460e36049183108018208e303190238c0dfc08e305590238c0d9c08e304730238c137408e3042f0238c089c08e303790238c0ddc08e303750238c0cd408e308bb0238c193c08e308c70238c153c08e302a70238c016c0051035d815080d760c6e08ce8183c223c060f08f30183c089c060f01950183c05cc060f077b0183c1bcc060f04d90183c081c060f03810183c10b4060f042f0183c207c060f04af0183c0da4060f01010183c1e74060f03450183c16dc060f048f0183c0ab4060f089f0183c0194060f006d0183c0fac060f060d0183c205c060f018b0183c08cc060f032b0183c0de4060f03730183c0104060f003f0183c164c060f00ef0183c0c1c06bb08db01aa4062e0542018b831c8062e02d2018a8156c0dfc055b05590156c0d9c055b04730156c1374055b04590156c1154055b02af0156c00d4055b00370156c1a6c055b01d7019f4081e0702020782168081e085e0207840f8081e095e020781b48081e0202020782bc8081e0632020781a28081e0b6e020781bf8081e0ab2020781b38081e08e60207826e8081e09ee0207827a8081e09e2020782078081e081a020781b78081e06ee020781ba8081e0566020784638081e0e32020781538081e0be2020783048081e05860207830b8081e0c26020783718081e0466020780148081e066a020784648081e1196020780348081e029a020780258081e0b12020782e38081e0982020783bb8081e0a22020781db8050a032b088f00cac05cc032b077b00cac0dfc032b055900cac0d9c032b047300cac1374032b081f00cac12bc032b036900cac10bc032b042d00cac089c032b08f300cac123c032b038100cac1724032b020700cac0c0c032b03eb00cac1604032b006500cac08bc032b06f300cac1364032b010100cac017c032b006100cac0134032b051100cac00d4032b003700cac1a6c032b033f00cac1804032b01950248408be11e6022f82e4808be103e022f8257808be06d2022f8217808be085a022f8247808be0702022f826d808be0692022f8080808be08c2022f8030808be009a05108103c223c040f02070117c0c64045f05bb0117c05cc045f077b0117c207c045f04af0117c0da4045f042f0117c10b4045f08f30117c123c045f03810117c0de4045f03750117c0a84045f07c10117c08bc055b04db0156c0d24055b02ef0156c0404055b04610156c0f4c055b05110156c1f0c055b004d0156c0cd4055b05990156c165c055b07350156c01bc00ad020784478081e11e6020782e48081e02e6020783bd8081e103e020782578081e06d2020782178081e085a020782078081e081a020781138081e06f6020781be8081e09ae020781c08081e0c9a020780d88081e040e02ad811780ab609b602ad837a80ab6069202ad825480ab608c202ad828880ab6009a022c8117c0a84045f03710117c0dfc045f05590117c0d9c045f04730117c1374045f04f70117c13d4045f04f10117c1e3c045f04ef0117c207c045f04af0117c0da4045f042f0117c10b4045f08f30117c0e04045f02330117c1bcc045f04d90117c0404045f02030117c0124045f03350117c18dc119d020784478081e11e6020781138081e0c9a020780d88081e0552020782e48081e02e6020783bd8081e06fe020782ac8081e06ce020782398081e09ba0207840f8081e095e020781b48081e085e020782168081e081e020782068081e06f6020781be8081e09ae020782478081e0702020781ba8081e0606020781f58081e0b020207838d8081e00ca0207800f8081e09520207837a8081e0de60207826c8081e0202020781018081e00be020780268081e0a220207801a8081e006e0207834d8081e067e020783008081e032a049080d8c17d40363060900d8c16bc0363060d00d8c0d3c036303eb00d8c00ac036307b100d8c0b3c036300c90238405ce044e01738479805ce02e601b182fa806c60bfe01b18304806c60b5e01b18306806c60b7601b183e4806c6069e01b181f5806c6063201b181a2806c6005601b18326806c60f6201b18167806c60192047080b9c223c02e7022700b9c23cc02e7017300d8c0c640363020700d8c1e74036301b10117c2034045f01f50117c08cc045f022f0156c0d74055b02ad0101408be103e022f8257808be06d2022f8217808be085a022f81c0808be0202022f8117812ce09b204b3840e812ce05da04b383ab812ce076204b3807c81442055b01f50156c0dc4055b037f0156c1564055b03670156c11cc055b04dd0156c13dc055b04f50156c13c4055b078f0156c13bc055b036d0156c0acc055b00490156c0cd4055b017d0156c05c4055b02a70156c1954055b002b0156c0fac055b02a10156c18dc119d023381b8808ce06fe023382ac808ce06ce02338239808ce09ba0233827b808ce09ea02338278808ce0f1e02338277808ce056e023382cc808ce0b020233846780cd2040708f30101c1724040703710101c0dfc040705590101c0d9c040704730101c1374040704f70101c13d4040704f10101c1e3c040704ef0101c089c0407048f0101c0de4040703750101c0184040700650101c01bc040703eb0101c2354040702a10101c18dc119d) (ReplayFast.packedGroup 3 0x6f50022c0d24008b02ef0022c12a4008b01010022c1184008b03d50022c0f5c008b03d90022c1444008b00a30022c081c008b04d10022c2274008b02a70022c0b44008b03070022c0a84008b04710022c0114015f00af0195c02a4065702c70195c062c065709210195c0cac08ef056d023bc0adc08ef0485023bc22e400810471818c811c6103e04718257811c606d2047181bb811c606ea04718014811c608ee04718013811c60c96047181a7811c6059e04718464811c60bce06c48183c103c060f040d0183c0dec060f037d0183c135c060f06f50183c12a4060f03490183c0c64060f081f0183c123c060f03770183c0dd4060f03030183c0fac060f002b0183c02b4060f04770183c009c060f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37f0022c1564008b03670022c11cc008b04dd0022c207c008b04af0022c0da4008b04590022c10bc008b042d0022c103c008b04550022c1034008b02270022c23cc008b037b0022c0df4008b04d70022c123c008b03810022c0de4008b03730022c0aac008b01730022c1dec008b01950022c0d14008b05790022c16dc008b01b10022c136c008b) (ReplayFast.packedGroup 0 0x22c223c008b))))
def a1 : List (Nat × Nat) := [(34,0xf307202b813e005), (197,0x1a00a9050024411c087), (257,0xf306782b814006e01d80c0054005), (279,0x9703cc1c80ce05700ec060005), (281,0x1e60cf05000c405e005), (342,0x1e60be03380bc04e005), (430,0xafc0f306782b4140091), (568,0x8e03cc17609c02d8080034005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f58156807d6009a051080cac0194032b006900cac0fac032b05bd00cac0c64032b001b032a405ce0bfe017382fa805ce085e01738216805ce08ae0173822a805ce05ba01738080805ce0f520173826c805ce1196017380d880bb201c3088f0070c02bc01c302c10070c23cc01c300450070c0c8c01c305c50070c207c01c304af0070c0da401c3042f0070c10b401c3040f0070c115c01c304550070c089c01c3048f0070c0e0401c300e100b9c136402e702ed00b9c1bcc02e7077b00b9c065402e7051100b9c013402e7017300fac080c03eb02a700fac1f4403eb03dd00fac0b7403eb00ff00fac03e403eb036300fac0d5403eb066300fac1a3c03eb02d100fac0fac03eb002d03494065606e2019581bf806560ab2019581b38065608e60195826e8065609ee0195827a8065609e2019583c78065609de019581138065611e6019582478065607620195825080656040601958032806560092019581f58065606ba033480b9c223c02e7037d00b9c0dfc02e7055900b9c038402e7087900b9c136402e706f300b9c1dec02e701f500b9c02bc02e702c100b9c10bc02e7045700b9c115402e708f300b9c0db402e7004d00b9c080c02e702dd00b9c03fc02e700f900b9c0d8c02e7035500b9c198c02e7059f00b9c124c02e707a900b9c17f402e7083b00b9c102402e7025f00b9c1e1402e100e180578038611e600e1802280386064600e182e28038606e200e181bf803860ab200e181b38038608e600e1826e8038609ee00e1827a8038609e200e183c78038609de00e1840f80386095e00e181b48038608b200e1821780386085a00e1822a80386044e00e1824780386070200e1808080386040600e1802680386009200e1828880386066a00e181ae8038607d600e180168038600ca00e1802f80386055e00e1815680386006e00e1819f803860e1e00e182d580386054600e184658038601c2089a8057c23cc015f00450057c0c8c015f05c50057c0dfc015f05590057c0d9c015f04730057c1374015f081f0057c12bc015f03690057c10bc015f042d0057c123c015f03810057c0d14015f01950057c0a9c015f08c70057c0acc015f01730057c0404015f00af0103c136c040f017f0103c08cc040f00610103c223c040f08f30103c02bc040f04db0103c0d14040f01950103c0a9c040f017f0103c08cc040f037f0103c1564040f03670103c11cc040f04dd0103c231c040f02b30103c0dc4040f04f70103c13d4040f04f10103c1e3c040f04ef0103c1164040f042f0103c115c040f02270103c0de4040f036f0103c0dd4040f00650103c01bc040f03eb0103c0a84040f035d0103c0cd4040f08bb0103c015c040f03df0103c0b0c040f086d00ee405fe08b2017f822b805fe0bfe017f830480772015f03810057c23cc015f042d0057c10bc015f081f0057c12bc015f03690057c05cc015f01010057c0dfc015f05590057c0d9c015f04730057c1374015f01950057c0a9c015f08c70057c0acc015f00450057c0c8c015f03450057c02bc02ff05c500bfc116402ff040f00bfc115c02ff040d00bfc123c02ff02ef00bfc158c02ff045f00bfc118402ff04a900bfc144402ff001d00bfc0e8c02ff03a100bfc0c6402ff05bf00bfc077402ff05ef00bfc17f402ff05ff00bfc169402ff08cb00bfc099402ff020700bfc234c02ff067900bfc197c02ff035500bfc160402ff033500bfc246402ff030300bfc05fc060f068b01024081e103e020782578081e06d2020784658081e085e020782478081e0166020780aa8081e0a56020780548081e0e2e0207816d8081e058e0207813580d5202e7088f00b9c0dfc02e7055900b9c0d9c02e7047300b9c137402e7019500b9c0a9c02e708c700b9c0acc02e7034500b9c23cc02e7004500b9c0c8c02e705c500b9c207c02e704af00b9c0da402e7042f00b9c10b402e7022700b9c123c02e7038100b9c0de402e7037500b9c136402e7034900b9c0bb402e707cb00b9c1bcc02e708cb00b9c1dec02e701c100b9c0cd402e7059900b9c06c402e7006100b9c019402e7006f00b9c0fac02e7005700b9c05cc040f064f018c406c6076201b1807f81442032b034500cac207c032b04af00cac0da4032b042f00cac10b4032b040f00cac1034032b08f300cac0dec032b037d00cac135c032b038100cac06c4032b04a900cac1bd4032b01950103c0404040f04d90103c0bb4040f07cb0103c1194040f08cb0103c03fc0a210195811380656091e019580228065606460195847980656068a01958057806560d2601958035806560062019582e28065608b20195822b8065606ee019581ba80656032a0207818c8081e0052020780138081e05860207831a8081e0c96020781678081e00c2020782818081e056601de80cac0dec032b037d00cac135c032b040f00cac1034032b01b100cac12a4032b06f500cac089c032b048f00cac0114032b032300cac23cc032b00af00cac1a4c032b05bf00ca406c611e601b18113806c6091e01b18022806c6064601b18057806c60d2601b18016806c607d601b18150806c6016201b18035806c6006201b182e2806c6103e01b18257806c606d201b18217806c6085a01b181c0806c608e201b182df806c60b7a01b180b9806c6020201b180ca806c609b601b18177806c608c201b18288806c6014601b1832f806c6015201b1819a806c6058e01b1831b806c602fe01b18490806c6121a020480cac23cc032b022700cac00b4032b03eb00cac16f4032b006b00cac0114032b032300cac1714032b037100cac0dfc032b055900cac0d9c032b047300cac1374032b04f700cac13d4032b04f100cac1e3c032b04ef00cac1164032b040f00cac115c032b040d00cac123c032b035d00cac23c4032b023300cac0cd4032b05fd00cac120c00c101738447805ce0b7e0173826c805ce069201738379805ce11e2017383bd805ce0bfa07c88057c103c015f040d0057c1c34015f04a90057c036c015f00dd0057c1364015f03490057c1f2c06c5) (ReplayFast.packedGroup 3 0xe18254803860a2200e1806d80386004200e1809980386009a00e183498038600d600e1804680386045e00e1831a8021201a300af0068c011401a303230068c207c01a304af0068c0da401a304530068c103c01a304570068c103401a302270068c23cc01a3048f0068c0dd401a300e10068c166401a305810068c170c01a302330068c0cd401a303030068c0d5401a305f50068c16f401a305ad0068c1ab401a303190068c0d3c01a308c90068c032401a306b50068c1c3401a300d1025440386015e00e1847980386008a00e18191803860b8a00e1840f80386095e00e181b480386085e00e1821680386044e00e1824780386070200e18070805ce0bfe017380b980656032a01f5802f807d600c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x45820680116081e0045821680116085e004582578011606d200458022802be064600af82e2802be015e00d181608034601a200e1826d803860dea00e181a48038608c2) (ReplayFast.packedGroup 0 0x4581138011611e6004581bd8011606fa0045826b80116103e00458247801160702))))
def a2 : List (Nat × Nat) := [(34,0x79839015c005), (191,0xf305d828413403a), (216,0x70307503981c807f037819008e02f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8581ba802160ace0085824c802160b7a008581128021604520085834f802161222008582828021602d6008582fb8021609a60085828e802160cee00858367802160956008580a7802160022089a8010c1714004302c10010c0084010b06f10042c04c4010b00490042c165c010b008d0042402be111e00af826d802be103e00af81bd802be06fa00af826b802be105e00af8273802be08be00af827f802be0e9e00af83bd802be05de00af8176802be03ca00af8406802be06e200af81b3802be08e600af826e802be09ee00af827a802be09e200af83c7802be09de00af81b7802be0a3600af80bb802be03da00af83be802be08c200af8444802be0a1200af8244802be04a600af826f802be0dfa00af8243802be09c600af8161802ba02e7088f00b9c136c02e702ed00b9c0bbc02e7037b00b9c0df402e704d700b9c207c02e7062300b9c0adc02e7063100b9c18cc02e7063500b9c166402e7058100b9c163402e705c300b9c05cc040f00af0103c081c045f03690117c20bc045f03670117c139c045f04730117c117c045f04dd0117c13fc045f04f70117c138c045f01e50117c1d3c045f01ed0117c13d4045f080d0117c1dec045f077d0117c137c045f017d0117c070c045f025b0117c185c0391020784478081e09b6020781768081e05de020781c08081e0eaa02078103808be045e02338406808ce0d6e023380f3808ce0d76023381fa808ce07de023381f9808ce0efa023383bd808ce0a2602338359808ce0602023382fa81a7a045f04db0117c081c045f04610117c117c045f07550117c0e04045f06ef0117c1c54045f01730117c0bbc045f03770117c08bc046705130119c0f24046703a90119c0c04046703430119c0ccc046703290119c246c046701f50119c060c0467091f0119c185c0467025f0119c1f5c046701c70119c055c046701b50119c12b40671022f8447808be09b6022f8230808be05de022f81c0808be11c6022f8285808be01c2022f837c808be086a022f821c808be04be022f83bd808be093a022f8136808be02fa022f82f8808be042a022f80e4808be038202fc8103c1d54040f04db0103c0bbc040f037b0103c0df4040f04d70103c0d1c040f04e70103c0c9c040f03310103c0bfc040f03410103c144c040f02030103c2034040f025f0103c0854040f01830103c1bf4040f077d0103c10e40fe1020381768080e0702020381bf8080e0d960203835b8080e1052020382328142a02e7088f00b9c136c02e702ef00b9c037402e7036900b9c1d5402e701730101c0c7c040703270101c0cc4040702ff0101c1f040407060d0101c221c040703ef0101c0854101901738447805ce01ba017381b4805ce09b601738176805ce05de017381c0805ce08fe0173832d805ce02e6020384068080e03ce0203835d8080e07ea020381f78080e0ef6020382898080e0d3e030080b9c223c02e704db00b9c118402e7045f00b9c1d5402e702ef00b9c0e0402e7037f00b9c0dbc02e7037100b9c05cc040705130101c238c0407050b0101c0384040708290101c10d4040704390101c097c040703670101c09b4040704730101c0854040704dd0101c146c040704f70101c13bc040704f50101c13c40f1d01738447805ce060201738199805ce0652017383e0805ce042a0886806ec223c01bb04db006ec0bb401bb02ef006ec0dec01bb037d006ec135c01bb081f006ec0dbc01bb0371006ec20bc01bb0367006ec139c01bb0473006ec11fc01bb045f006ec196c01bb04dd006ec13fc01bb04f7006ec079401bb074f006ec07b401bb04f5006ec203401bb077b006ec1df401bb04f1006ec137c01bb017d006ec1e3c01bb0487006ec13bc01bb05fb006ec146c01bb07c1038e402be111e00af826d802be05da00af8177802be06f600af81be802be09ae00af840f802be015e00dd81b480376105e00dd81b38037609ce00dd82398037608be00dd83968037609ba00dd827f80376032a00dd827b8037603ca00dd83a78037603da00dd827a80376101a00dd83bd803760efa00dd82788037609be00dd80be80376093200dd82e08121a015f04db0057c0bb4015f02ef0057c0dec015f037d0057c135c015f037f0057c1c54015f07550057c02bc01bb070d006ec05cc01bb01f5006ec139c01bb0829006ec21dc01bb01e5006ec03740407080d0101c247c069501f58168807d6103e01f581c0807d6116201f58396807d601aa01f5848f807d60b3e01f58274807d6101a01f582be807d60b5a01f581f8808da02e7075500b9c136c02e702ef00b9c207c02e7038100b9c0c0402e702ff00b9c144c02e7046100b9c22c402e706bb00b9c142c02e7059f00b9c203402e7043500b9c10e4093900af8447802be09b600af81c0802be015e01738205805ce059a01738070805ce032a017380b9807d6060201f5817f807d605e601f58289807d608c201f582e0807d60d7601f58285807d60fda01f58406807d60df201f58111807d6030a01f583bd807d6033e01a880b9c136c02e7013300b94065605560195824780656003601958388806560062065480b9c1d5402e704db00b9c0bbc02e7081f00b9c0e0402e7031500b9c0c2c02e7031700b9c117c02e7046100b9c144c02e706b100b9c1aec02e7043900b9c203402e7021503f8404ce05da01338177804ce055200d08070c136c01c3037f0070c0cc401c304df0070c117c01c304f50070c20a401c304f70070c0d9c01c30473026e402be111e00af8155802be058200af826d802be05da00af8177802be06f600af81be802be09ae00af8247802be070200af81bf802be06de00af81b8802be101600af8164802be03da00af83be802be05b200af805780386105600e183698038608c200e182a180386079200e181e580386060200e18199803860f8a00e18485803460b7a090e8057c136c015f02ed0057c0bbc015f048f0057c0e04015f03870057c1bc4015f05130057c00c4015f08e30057c23b4015f03310057c0bfc015f03150057c16f4121d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3710042c13c4010b078f0042c13bc010b072b0042c1454010b074f0042c1dec010b01fb0042c0dbc010b051b0042c0854010b091f0042c05dc010b02010042c02bc010b00850046c193c011b059b0046c1264011b0229028240216111e0085816780216103e008583958021609b6008581bd8021606fa0085826b80216105e008582738021608c2008584448021605da008581778021608be0085827f8021603da00858284802160a2a00858283802160efa0085816c80216123600858396802160b8a008581b88021606ce008582398021609ba0085827b8021609ea00858278802160f1e008583a7802160ef6008580f280216101a008582538021602e600858247802160702008581bf8021606de) (ReplayFast.packedGroup 2 0x10b088f0042c1714010b082f0042c0d9c010b04730042c1374010b04f70042c13d4010b04f30042c136c010b02ef0042c0bb4010b081f0042c0dec010b037d0042c135c010b04e70042c117c010b04ff0042c0794010b080d0042c07b4010b077d0042c1184010b08890042c1424010b04890042c094c010b))))
def a3 : List (Nat × Nat) := [(16,0x7f02f016c07602f016808003e00e), (66,0x37703c81c80ce05801c005e028010007c020005), (104,0xf2072031c15a09d048811c038010), (110,0x6ee079039019c0b00160078020005), (112,0xd606702b0058005), (153,0x71c1e40e40568274122010), (185,0x3c81c80ce01880bc040005), (202,0xbc03b010007c03a005), (250,0x3a083c81e20e406382c012207002f813c03e005), (257,0x1d08e066b10e38390192005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f30117c123c045f02c50117c17ec045f005f0117c121c045f00330117c137c045f04f90117c1cd4045f05b902714081e09ee0207827a8081e09e6020780358081e00da020780488081e035a020782fd8081e090e0207826f8081e039a0207827c8081e0066020782c880102039b05b900e6c1804039b05ab00e6c138c039b075d00e6c22c40de101ad827b806b609ea01ad8279806b6018601ad8020806b6007a01ad8019806b601e201ad827c806b609da01ad831e812da018702bf0061c1644018704b7027c402be111e00af81b8802be09ee00af827a802be09e200af83c7802be09de00af826d802be05da00af8177802be03da00af820c802be082e00af83a7802be11e600af8247802be06f200af81b7802be06e600af82b6802be0bfa00af80578030e0a3600c3831c8030e09e600c383c08030e096e00c3827c8030e0b9600c380198030e0b2200c382658030e00da00408057c223c015f04f70057c13d4015f04f10057c136c015f074f0057c1dec015f02ed0057c0bbc015f01ed0057c1064015f04170057c089c015f08f30057c123c015f03710057c0ddc015f03730057c0dd4015f02a10057c001c015f002b0057c0194015f00af0061c1914018704df0061c1a0c018707350061c1264018704e30061c22840187075f0061c0aac030d00af8447802be054200af81b9802be06ea00af8113802be091e00af8003802be00ca00af82fe802be0ada00af816c802be0ef600af827b802be09ea00af8479802be06e200af81b6802be09e600af83c0802be039a00af825b802be056a00af80e1802be09f200af80198157a010b088f0042c0dc4010b082f0042c0d9c010b04730042c1374010b04f70042c13d4010b04f10042c1e3c010b04ef0042c136c010b037b0042c0df4010b04d70042c139c010b04610042c2224010b02ed0042c0bbc010b081f0042c117c010b04ff0042c07b4010b05090042c1064010b04170042c1d3c010b08f30042c089c010b00450042c05cc010b048f0042c0de4010b036f0042c0dcc010b03750042c1224010b00850057c15b4015f05fd0057c18b4015f062f0057c13cc015f07810057c146c015f04b70057c001c015f04f90057c010c015f00330057c16440081008584478021609b6008581778021605da0085840f8021606f6008581be8021609ae008584178021609ce0085822f8021609fe008580f280216101a008580228021603da008583be8021608c200858444802160a12008582448021604a6008581138021611e6008580b9802160366008583958021606e2008581c08021605b20085829f802160a2a008583a7802160ef6008580fd8021606ce008582398021609ba0085827b8021609ea0085820880216094e008582478021606fe008581b78021606e600858057802160556008582e2802160e5a008580428030e056200c380d68030e030e00c381508030e042a00c3848f8030e123600c381008030e0a0e00c381678030e040e00c381548030e01a200c382de8030e044a00c381148030e09be00c3834f8030e122200c382828030e098e00c382fb8030e0b3600c382698030e054a00c3833b8030e0dca00c380728030e0b1e00c28103c207c040f037b0103c0df4040f04d70103c20bc040f04e70103c1cb4040f02ab0103c136c040f02ed0103c0bbc040f045f0103c13fc040f01ed0103c1df4040f02d90103c129c040f03770103c0dd4040f090b0103c15a4040f001d0103c00c4004d01b38447806ce06e201b38417806ce06ce01b38239806ce09ba01b3827b806ce09ea01b38278806ce0f1e01b38277806ce09b601b38176806ce05de01b3840f806ce06f601b381be806ce09ae01b38273806ce08be01b3827f806ce03da01b383be806ce05b201b383a7806ce0ef601b380f2806ce101a01b38253806ce091e01b381b7806ce06ee01b381b9806ce06ea01b380bb806ce02f601b380be806ce0a3601b38485806ce09be01b38003806ce0056068280d6c223c035b02ab00d6c0dc4035b04f700d6c13d4035b04f100d6c1e3c035b04ef00d6c1dec035b01fb00d6c123c035b037300d6c0dd4035b01ad00d9c0a840367000700d9c00b40367056900d9c1bc40367049900d9c1d7c09c501ad8447806b606de01ad81b9806b60a3601ad810a806b60ede01ad80c6806b60c1e04c68057c223c015f04db0057c0bbc015f02ed0057c207c015f037b0057c0df4015f04d70057c20bc015f04e70057c117c015f04ff0057c0794015f080d0057c07b4015f077d0057c094c015f03710057c0d9c015f04730057c1374015f04f70057c13d4015f04f10057c1e3c015f04ef0057c1d3c015f077b0057c1064015f04150057c0dbc015f047f0057c066c015f00af00d6c146c035b065b00d6c1f04035b021500c64066e07ba019b81ed804c60366013182ff806b2015f088f0057c0a84015f03730057c0dd4015f01730057c123c015f00070057c0164015f002b0057c136c015f037b0057c0df4015f04d70057c20bc015f04e70057c11fc015f02ed0057c0bbc015f081f0057c117c015f04ff0057c07b4015f077d0057c0b64015f074f0057c1dec015f01e50057c2034015f03670057c11cc015f04dd0057c13dc015f04f50057c1064015f04150057c129c015f03790057c0ddc015f008d0057c242c015f06830057c23b4015f04df0057c1bf409c5008d827b8023609ea008d8154802360b76008d80cd802360daa008d84848023609c6008d826f80236009208d48042c223c010b04db0042c207c010b037b0042c0df4010b04d70042c20bc010b04e70042c117c010b04ff0042c1d3c010b077b0042c0bbc010b02ed0042c0794010b080d0042c0114010b01ed0042c1df4010b01fb0042c0d9c010b04730042c1374010b04f70042c13d4010b04f10042c129c010b08f30042c089c010b01730042c123c010b03730042c0dd4010b02ab0042c1cb4010b00850046c0a84011b00070046c061c011b002d0046c15a4011b06f10046c1264011b04e30046c05ec0ebd) (ReplayFast.packedGroup 3 0x1af80b5806be0a3a01af800b806be001201af823f806be0f8201ae8132c1f9404cb069f0132c0b5c04cb02c7034a408ce057e023382e8808ce092e02338307808ce02d601968117c0bac045f06070117c200c0a0d0207831f8081e0c82020782768081e09c2020783018081e0bb6059c803ac223c00eb08f3003ac03f400eb077b003ac13dc00eb04f5003ac089c00eb081f003ac123c00eb0381003ac0de400eb0373003ac13cc00eb0781003ac081c00eb022f003ac030c00eb01ad003ac01d4046702330132c172c04cb0033002f408ce09ee0233827a808ce09f202338387808ce096e0233815c808ce0ae202338329808ce090e02338270808ce09be023382ed811b2045f04f70117c13d4045f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ef00d7c0dbc035f051b00d7c136c035f02ed00d7c0bbc035f081f00d7c0dec035f037d00d7c135c035f04e700d7c117c035f04ff00d7c07b4035f077d00d7c0b64035f04a700d7c1834035f065b00d7c16f4035f072d00d7c15a412150115844780456022a01af804b806be056201af81b8806be09e201af83c7806be06ee01af81b9806be04ca) (ReplayFast.packedGroup 1 0x35f088f00d7c0dc4035f082f00d7c0d9c035f047300d7c1374035f04f700d7c13d4035f04f100d7c1e3c035f))))
def a4 : List (Nat × Nat) := [(58,0xed664807b03c81d60e606682c015c0a804b023010c07102d813c060005), (66,0xddc0e406702b80e0005), (70,0x19202580f2072037819a0c7058027c13a096046022c08e030017809003c00c), (87,0xc9012a07803ac1ae0ce06502c415c08c037016c060005), (97,0x19201ec0be0530258072029), (138,0x7412fc071c2820f2078037817c0b805802a414c0a004b024411608003901b809e03801b80c0040005), (152,0x1bc09f04d025811c01e), (205,0x1bc09f04b023411601e), (214,0x76b32404a01ec0be054029812c07101800bc048008), (215,0xddc11e079039019c0a10178080020005), (217,0x37703c81c80ce04680c0040005), (230,0xd8a64809d04781e40bf05b81900b604f01780b404000e), (259,0x1dacc4014005c82a40e203e01c00c005a020), (279,0x1dac1ec0eb06f02f8102071), (281,0x2e8036015209604880e406e005), (306,0x7412fc05c01e40f005c02c014c0a0048822c11008003901b8060028)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75826b801d6105e00758273801d606ce00758239801d609ba0075840f801d609b60075822f801d6094e0075827f801d60e9e00758177801d6082e0075820c801d605da007580f6801d603ca00758406801d60efa00758395801d608c200758444801d60a120075828a801d6036600758042801d60ef6007580fd801d606e2007581c0801d605b20075829d801d605be0075807e801d6015e0075803a801f609ee007d827a801f609e2007d83c7801f609de007d829c801f60822007d8247801f606f2007d81b7801f606ea007d828d801f600fa007f82fd801fe090e007f826f801fe012e007f8035801fe00de007f8048801fe02aa007f80e6801fe09f2007f804d801fe09c6007f82db801fe0b4a007f823f801fe0a0e007f8458801fe00fe00a1835e8028607460692804dc137c01370049046a401fe058a007f8155801fe0e5a007f8394801fe0d26007f844d801fe09c6007f81d1801fe00fe009b82d28026e0cea0506804bc17fc012f02c5004bc15bc012f02b1004bc23cc012f00fd004bc0b7c012f0371004bc13dc012f04f5004bc13c4012f078f004bc1454012f0461004bc089c012f081f004bc123c012f0381004bc0ddc012f0373004bc0dac012f005f004bc1cd4012f02af004bc00e4012f04e3004bc08cc012f05b7004bc1694012f047f004bc141c012f08b1004bc181c012f06e7004bc0994012f016b004bc1474012f0009004bc005c012f002f044d401f6111e007d81b8801f6105e007d81b3801f608e6007d826e801f609ee007d827a801f609e2007d83c7801f609de007d81b7801f60a36007d8479801f606f6007d81be801f609ae007d8273801f6010a007d807e801f6103e007d8395801f6008a007d826d801f608c2007d8444801f605da007d8177801f608be007d827f801f603da007d8284801f60a2a007d8113801f602e6007d8247801f600fa009781578025e012e009b802f8026e0cfa009b82e28026e0a0e009b823f8026e0cb60924804bc223c012f08f3004bc089c012f0045004bc05cc012f082f004bc0d9c012f0473004bc1374012f04db004bc0bbc012f02ed004bc207c012f037b004bc0df4012f04d7004bc139c012f045f004bc13fc012f01e5004bc2034012f074f004bc1dec012f01ed004bc1df4012f01b3004bc0214012f00fd004bc129c012f01fb004bc1cac012f0371004bc1184012f0381004bc0b64012f053b004bc0b7c012f00af004bc1054012f0417004bc2224012f0509004bc1454012f022f004bc01f4012f02af004bc1dfc012f0419004bc01d4012f01b7004bc122c012f0097004dc13dc013704f5004dc13c40137078f004dc13bc0137036f004dc146c0137006b004dc01bc01370155004dc06bc0137009b0050c137c014300dd0050c04cc014302ab0050c1cb40143056904854026e11e6009b807e8026e05be009b816c8026e06f2009b81ba8026e056a009b80298026e00ae009b816d8026e01ee009b81598026e0092009b82828026e09c6009b83098026e0aca009b82bb8026e049e009b82d38099a012f04f7004bc13d4012f0227004bc23cc012f048f004bc0b0c012f0647004bc121c012f04df004bc1ce4012f05db004bc138c012f01cf0270401f6111e007d8022801f611e6007d8113801f602e6007d81bd801f606fa007d826b801f6105e007d8273801f606ce007d8239801f609ba007d840f801f609b6007d822f801f6094e007d827f801f60e9e007d8177801f6082e007d820c801f605da007d80f6801f603ca007d8406801f60efa007d8395801f608c2007d8444801f60a12007d828a801f60366007d8042801f60ef6007d80fd801f606e2007d81c0801f605b2007d829d801f605be007d807e801f6015e007d803a801f60562007d803e8025e09f20097834d812da00fb088f003ec136c00fb02ef003ec207c00fb037b003ec0df400fb04d7003ec20bc00fb04e7003ec117c00fb04ff003ec105400fb0417003ec011400fb02ed003ec07b400fb077d003ec1cac00fb0461003ec222400fb0509003ec145400fb0085003ec08bc00fb0371003ec0d9c00fb0473003ec137400fb04f7003ec13d400fb04f1003ec1e3c00fb04ef003ec0dbc00fb051b003ec23cc00fb0227003ec05cc00fb04a7003ec1d3c00fb0419003ec079400fb080d003ec06cc00fb077b003ec07ec00fb0381003ec0b6400fb053b003ec0b7c00fb00fd003ec02bc00fb0075003ec104400fb048f003ec172c00fb0233003ec01f4012f009f004bc0554012f059d004bc0b0c012f0487004bc137c012f0739004bc193c012f059b004bc138c012f0499004bc1414012f01c5004bc15940ec1007d8447801f611e6007d82e5801f609b6007d8177801f6103e007d81bd801f606fa007d826b801f6105e007d8273801f608be007d827f801f6082a007d820b801f6008a007d8176801f603da007d83be801f60e56007d8230801f61112007d8284801f60a2a007d8042801f6045e007d8113801f602e6007d81b3801f608e6007d826e801f6094e007d83a7801f60832007d80f2801f6101a007d80d9801f60ef6007d80fd801f606e2007d81c0801f605b2007d829d801f605be007d807e801f6015e007d803a801f609ee007d827a801f609e2007d8247801f611a6007d802f801f60566007d803e8025e0586009782438025e09be0097839a8025e0c9e009782cd8025e09c60097824c8025e0a0a0097814281d8200fb088f003ec136c00fb02ef003ec207c00fb037b003ec0df400fb04d7003ec20bc00fb04e7003ec117c00fb04ff003ec104400fb0419003ec0d9c00fb0473003ec137400fb04f7003ec13d400fb04f1003ec0dc400fb078f003ec13bc00fb036f003ec146c00fb0233003ec172c00fb0461003ec222400fb02ed003ec07b400fb0509003ec1d3c00fb077b003ec105400fb072b003ec05cc00fb0377003ec0dcc00fb059d003ec026c00fb0097003ec028400fb01af003ec045400fb0643003ec190400fb051d003ec138400fb0017003ec01f408d9) (ReplayFast.packedGroup 3 0x7d803e801fe1216007f8341801fe09be007f812d81bf200fb088f003ec01d400fb02a1003ec0dcc00fb0375003ec089c00fb08f3003ec011400fb0173003ec123c00fb0007003ec016400fb082f003ec0d9c00fb0473003ec137400fb081f003ec136c00fb037b003ec0df400fb04d7003ec139c00fb045f003ec13fc00fb04a7003ec0bb400fb02ef003ec07b400fb077d003ec1d3c00fb077b003ec079400fb080d003ec07ec00fb072b003ec0dc400fb0461003ec0e0400fb02d9003ec14ec00fb01b3003ec021400fb02df003ec03f400fb00af003ec106400fb0415003ec0de400fb075f003ec061c00fb02ab0046401d6111e00758022801d611e600758113801d602e6007581bd801d606fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d840f801f609b6007d81bd801f606fa007d826b801f609ce007d822f801f609fe007d8253801f605da007d8177801f603da007d83be801f60e9e007d83bd801f603ca007d8406801f603f6007d8395801f606e2007d8230801f60702007d816c801f60a76007d80d9801f6010a007d816f801f601fa007d8057801f609ee007d827a801f606ee) (ReplayFast.packedGroup 1 0x7d8447801f600ea007d8150801f606e6007d81ba801f6044e007d8479801f6008a007d80b9801f6091e007d8003801f60056007d8417801f606ce007d8239801f609ba))))
def a5 : List (Nat × Nat) := [(58,0xddc0e406702b8020005), (62,0xddc0e406702ec15c005), (77,0x2fc04b015803b01800bc04800c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x183c78000609de000180228000607020001803a8000606d200018377800060e2a0001847980006044e000180b98000609b60001817780006091e000181b78000606e6000181ba8000608560001816c80006010a00018000801e600f2007d8289801f6068e007d8045801f604b6007d8203801f60306007d80c2801f602fa007d81fe801f60a36007d83a6801f60ef6007d8003801f60c9a007d83a7801f607aa007d81eb801f60292007d803e802360e36008d8405802360566008d8153802360036008d823f802360262008d8168802360846008d8407802360462008d81278023605ba06568045c223c011700450045c0b64011700010045c01e4011705130045c0d1c011703c70045c0f14011703a70045c0e14011703c90045c0e1c011708f30045c1724011703710045c1e3c011704ef0045c0e04011700750045c0da4011706ef0045c1c54011702270045c05cc011704db0045c0bb4011702ef0045c207c0117048f0045c0dbc011703770045c0dcc011703750045c2034011706cb0045c079c011703ef0045c0fcc0117080b0045c1dec011701ff0045c070c011701790045c05d4011703db0045c1d340117051b0045c1934011700070045c1c6c0117002b0045c01cc0117013f0045c05240117001b0045c19b4011700710045c11fc011706190045c022c011b008d0049c12240127026d0049c11e4012702dd0049c09a4012702eb0049c051c09a9008d81678023605b2008d821580236008a008d81c08023600ea008d81b4802360dde008d84798023605be008d807e80236011a009382828024e0506009381498024e049e009382d38099a011b00c90046c160c011b04e90046c16bc122d008b816d8022e04b2008b812a8022e0a0a008b83f98225a00f30075003cc0da400f308f3003cc089c00f30045003cc05cc00f304db003cc0dec00f3037d003cc135c00f30381003cc153400f30461003cc023400f304e7003cc0c5400f30203003cc0614101900018479800060b92000180228000607020001803a8000606d20001837780006044e000180b98000609b6000181bd8000606fa0001826b80006000200798406801e600f2008b82898022e0d76008b81018139a00f3088f003cc136c00f302ef003cc0bb400f3080d003cc079c00f3077b003cc070c00f306cb003cc202c00f303ef003cc0fd400f302b5003cc0dc400f3078f003cc13bc00f3048f003cc0dbc00f30373003cc0dd400f303c9003cc0f1400f300790045c1264011705c10045c01fc011708990045c0724011700070045c0b6c011702590045c09540117013f0045c1414011708970045c161c0fe500798447801e6068e007981e5801e6078a007981e4801e60386007980ff801e6056a00798160801e609b600798247801e606de007981b9801e606ea007981b6801e60c9a00798002801e6010e00798153801e60036007980b8801e608fe007983e0801e60a3600798003801e600e60079809f801e600e20079830c801e603920079816d801e604b20079812a801e60a0a007983f98225a00e303cb0038c0f1400e303790038c0ddc00e30071019c40016111e000581b78001606e6000581ba8001606da000580448001601160005832a80016054e0005800d8001602e20005823f800160f82000582318146a0003088f0000c0ad4000302d90000c10ac000308f30000c1724000303710000c1e3c000304ef0000c01d4000303690000c089c000300450000c05cc000304db0000c123c000303810000c0dbc000303730000c0dd4000303e90000c096c000300010002c1d34000b064d0002c0234000b050b0002c144c000b03850002c0d1c000b00790002c024c000b01c90002c0acc000b074b0002c0184000b00890002c246c000b05470002c00140a35009381a38024e0796009381e28024e0792009383268024e05820093826d8024e05de009381bc8024e06ee009382fd8024e0c120093830c8024e0672009380388024e0126009780438025e054e0097800d8025e08fe009783a38025e09a203ec803cc0f2c00f303c5003cc0ad400f30379003cc0ddc00f30079004bc0244012f074b004bc0acc012f01c9004bc1864012f0071019c4023611e6008d82e48023609b6008d817680236044e008d81bd8023606fa008d826b80236091e008d81bf8023608c2008d82508023608ca008d82738023600d2008d8476821da010b08f30042c1724010b00750042c0da4010b02270042c0114010b01730042c136c010b02ed0042c123c010b03810042c0de4010b03750042c137c010b009b0042c0124010b05970042c01bc010b008f0042c1d2c010b04a10042c144c0a150001844780006085600018479800060b92000180228000607020001803a8000606d200018377800060e2a000181138000602e60001826d8000605da000182478000606fa000181b78000606ea0001815a8000604b6000182e080006090e000180e4800060ef6000181598000608a2000183a780006101600018111800060402000181638000600fe000181508000600020085803280216094200858285802160a260085803e80d1a00ff088f003fc0aa400ff02ed003fc0bbc00ff00d1028d401f611e6007d82e4801f6091e007d8032801f60112007d8030801f60986007d83a5801f601fa007d8283801f60b0e007d8244801f60b3e007d83638141200eb088f003ac23cc00eb0227003ac011400eb0173003ac136c00eb02ed003ac0bbc00eb037b003ac0df400eb04d7003ac207c00eb048f003ac0e0400eb0379003ac0dc400eb0373003ac0dd400eb082f003ac1cac00eb0367003ac139c00eb0473003ac117c00eb0461003ac137400eb04ff003ac129c00eb04f7003ac079400eb074f003ac07b400eb04f5003ac203400eb077b003ac1df400eb04f1003ac0b6400eb01fb003ac14ec00eb01b3003ac021400eb02df003ac03f400eb00af003ac01d400fb02a1003ec001c00fb002b003ec016400fb007d003fc138c00ff08ed003fc026c00ff0499003fc1704090d) (ReplayFast.packedGroup 4 0x216111e0085827880216000a0085824c80216068e008581d480216070a0085826d80216008a00858000802160efa0085837c802160ef60085835b80216101a0085816a8021606e2008583c78021609de0085803a8021606d20085847980216044e008580b98021605da008581778021606de008581b98021606ea0085803c8021600fa008581508021612360085806880216010a008b80248137a000b088f0002c0d1c000b03cb0002c0ea4000b03850002c0f24000b04db0002c0114000b00010002c1df4000b06b70002c2034000b02ed0002c0bbc000b01ed0002c202c000b06f90002c1dec000b01f90002c0b54000b08f30002c1724000b03710002c13c4000b078f0002c13bc000b00750002c0da4000b02270002c05cc000b036f0002c0dcc000b03750002c1934000b00790002c01f4000b091b0002c0214000b01770002c0acc000900858479802160b9200858247802160e960085804880182000b088f0002c1934000b02c10002c0db4000b00050042c021c010b02a70042c006c010b01710042c1f0408fd007d8447801f608c6051a803cc0f1400f303c9003cc172400f30381003cc1bbc00f30379003cc0dd400f30059003cc01cc00f30089003cc04fc00f3009b003cc01c400f3074b003cc0ad400f3017d003cc186400f302b3003cc072400f302db003cc097c00f30261003cc1d5400f307f3028240006111e000181b88000609e2))
def a6 : List (Nat × Nat) := [(0,0x2fc03ac1c80ce05802b8076005), (2,0x5f807203381600ae03980ec03a005), (56,0x13405a01cc078005), (58,0x6ee072033815c005), (60,0xe065f808883c81c80cd058022c0e603c01d80c005e005), (62,0x57e088024009e0300100048018008), (63,0x2bf071c1e40e40568274024010), (66,0x5f807203381600ae03980f0076005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f833e801fe058a007f82e2801fe117a007f81a5801fe0aa6007f836b801fe0a0a007f814080a6a00d308f30034c0f2400d303c70034c0d1c00d300b90034c03f400d3003d0034c169400d306a70283400f605b2003d816f800f6045e003d83a0800f60212003d8282800f605b6003d8142800f6049e003d8133800f605d2003d82d380a6a000b088f0002c1dec000b08f30002c0de4000b03730002c185c000b017d0002c121c000b05fd0002c1914000b078100d640006111e000181b88000609ee0001827a8000609e2000183c78000609de000180228000607020001803a8000606d2000183778000611e6000181138000602e60001826d8000605de000182478000606f2000181b78000606e6000181ba800060b9200018000800160be60005830d80016000600058002800f60a36003d8045800f60086003d802c800f6021a003d80a4800f60136003d8315800f60c8a003d83aa800f609e6003d8034800f60a26003d81a3800f60172003d807e800f600fe003d8323800f60c92003d82c3800f60bae003d8326800f6007a0087825c8021e0212008784568021e0a0a0087819c8021e09320087816b8021e0a0e0087816d8021e09da008783768021e0dd6008782088202a00ff088f003fc011400ff0375003fc0dcc00ff036f003fc0de400ff048f003fc23cc00ff0227003fc05cc00ff04f7003fc13d400ff0371003fc13c400ff078f003fc13bc00ff0001003fc000c00ff0075003fc0da400ff0005003fc022c00ff0059003fc026c00ff062b003fc1d5400ff0069003fc144c00ff0645003fc13cc00ff05c9003fc0d1c00ff00fd003fc017c00ff0033003fc0cf400ff0061003fc0acc00ff03cb003fc0f2400ff0149003fc022400ff0095003fc0b0400ff04db003fc0bb400ff02ef003fc0db400ff0087003fc0a9c00ff007f0046c2034011b06cb0046c1adc011b01e70046c0fbc011b03f10046c202c011b077d0046c1dec011b01ff0046c0234011f03210047c061c011f001b0047c05c4011f0179024c402360c16008d82fe802360be6008d81b88023609e2008d83c780236010a008d82588023608fa008d80c88023609d2008d828e802360c0a08aa8042c223c010b02d10042c203c010b0231032b401fe111e007f8153801fe008a007f81ba801fe06e6007f81b7801fe06f2007f8247801fe11e6007f8113801fe02e6007f827b801fe09ea007f81b8801fe09e2007f83c7801fe09de007f8000801fe0006007f803a801fe06d2007f8002801fe0116007f802c801fe0136007f8315801fe0eaa007f8034801fe0a26007f8322801fe09e6007f82e4801fe068e007f807e801fe00be007f8019801fe067a007f8157801fe00c2007f8159801fe0c36007f8305801fe0bfa007f81c0801fe0dde007f826d801fe05de007f803f802160efa00858042802360ef6008d83a78023607aa008d81eb802361016008d8454802360642008d800d802360932008d811180236030a01a88042c0fa4010b04db0042c0bbc010b048f0042c0db4010b03cd0042c07ec010b017d0042c0fb4010b01710042c1054010b04190042c12c4030d007f8447801fe09ee007f827a801fe09e6007f81ba801fe06e6007f81b7801fe091e007f8113801fe06e2007f8278801fe0f1e007f8277801fe0116007f8021801fe0032007f826d801fe05da007f8177801fe11e6007f81bc801fe06ee007f81b6801fe0df2007f821e801fe03da007f83bd801fe035a007f8405801fe03f2007f80be801fe0546007f80b8801fe030e007f80c8801fe0a3a007f82c98005a00d3048f0034c23cc00d302270034c011400d301730034c136c00d302ed0034c172400d304a10034c01d400d303690034c0e0400d3054d0034c1c2c00d3004d00304001606ea000581b98001606de000581bc80016091e0005847980016044e000580228001602e6000581b88001609e2000583c78001609de00058000800160006000582e48001600ea000581b480016070200058317800160c6e000583aa8001609be0005804d800160092000582cb800160e6a00058047800160e960005828981c2a000700650001c01bc0007008b0001c18dc0135000184478000611e6000182e48000606e200018278800060f1e0001827780006008a000181c08000600ea000181b4800060dde0001838a80006044e000180b98000609b6000181768000605de000182478000606f2000181b78000606ee000181b98000606ea000180008000e0efa0003816a8000e0d6e0003837c8000e03da0003821a8000e0872000384068000e0ef6000384058000e000a000382898000e0a9a000380268000e00fe000380428000e00c2000380328000e00d2000380378000e02aa0003804d8000e02fa00038001802360116008d8150802360266008d83a6802360052008d800d802360aa6008d83e0802360c1a008d80c680236122a008d8109802360a0e008d827480236025e008d830380236028a008d83ac802360e4204668045c223c01170007028d4000e111e000382478000e06de000381b98000e06ea000382448000e04be000381368000e058e0003810a8000e0006051a8042c1c54010b03810042c1dc4010b070b0042c03fc010b04890042c0d2c010b059f024e401fe101a007f80fc801fe06e2007f8278801fe0f1e007f8277801fe09b6007f81be801fe06de007f8161801fe0b2e007f82c3801fe0c9a007f826f801fe0a0a007f824c801fe02fa007f803f80216044200858130802160d0a008580cf802160542008580d4802160402008582d880216058e02168002c223c000b00450002c136c000b02ed0002c0bbc000b00010002c1df4000b01ed0002c202c000b06f90002c1dec000b06b70002c2034000b04f10002c0e04000b00750002c0da4000b06ef0002c0014010b04990042c067c010b017b0042c088c010b055d0042c0214011702c30045c165c011705870045c175c011701a90045c137c011705050045c0ce4011705f50045c0984011702910045c0744038d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3750047c0ddc011f02270047c13dc011f04f50047c13c4011f00010047c138c011f03730047c0dbc011f048f0047c23cc011f00450047c05cc011f03710047c1e3c011f04ef0047c022c011f002b0047c01a4011f080b0047c137c011f008d0047c0b34011f01490047c01cc011f03810047c01d4011f03690047c1bbc011f04db0047c0dfc011f02d90047c0a3c011f007f0047c117c011f04610047c150c011f03c90047c0f1c011f00870047c03f4011f00890047c0acc011f01db0047c1694011f06a7028340236111e008d8153802360342008d83a6802360c9e00288044c0194011300590044c23cc0113048f0044c0de4011303750044c015c0113062100304021e05860087830e801c200ff04db003fc0bb400ff037b003fc0df400ff04d7003fc0e0400ff037f003fc0d1c00ff04e7003fc144c00ff0829003fc11940a9900698447801a606ea006981b9801a606de00698247801a6044e00698479801a6008a006980b9801a606e20069827b801a609ea00698278801a60f1e00698277801a60116006980a4801a6021a00698032801a600860069828d801a6000200698271801a607020069803a801a606d200698377801a609b600698176801a605de006980f2801a60e9e0069820a801a6082e0069820c801a603da00698406801a60ef6006983be801a603f60069816c801a6038a00698002801a609be00698034801fe0a26007f82a6801fe0e16007f8471801fe0772007f8250801fe075a) (ReplayFast.packedGroup 0 0x47c223c011f))))
def a7 : List (Nat × Nat) := [(0,0xc900e406702b8076005), (1,0x5f82bf04bc16203b01800bc0480200090038018008), (2,0x1dacc9012807b03ac1cc0cd05d82b815a09604301c4060005), (30,0x76b0b803d81d60e606f03381940be05d82b8154071037014006002d), (52,0x32403901ae0ce05702400e2005), (63,0x38183c81c80d606701a809c005), (66,0xbf03c81be0db04f81cc0dc005), (67,0x13405e82ec0e6005), (68,0x8882b815806e01800b4054005), (69,0x57e08802400600200090038018008), (70,0x5d008e036c17609b016808002800c), (71,0x648075839019c0ae05602400e2005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa582f7802960bfa00a582ff80296014a00a9848682032014b088f0052c0a1c014b04f10052c0884014b07d90052c1b34014b071f0052c137c014b02db0052c1d34014b064f03f440286111e00a181508028609e200a1804b80286056a00a1831b80286026600a180e4802860e9a00a1816d802860c9607f2804bc137c012f00f7004bc166c0fd1000580228001607020005803a8001606d200058377800160a0e0005847980016044e000580b9800160002000580278001600d20005807e80016091e0005826d8001608c2000582a6800160a26000580488001602aa0005833c800160566000580a98001602a2000581e68001605be000582718001609ee0005827a8001605da000581778001603ca0005820c8001603da00058406800160efa000581338001603f6000580028025e09be009780498025e049e009781428025e0a0a0097807b8025e0b3607e88049c0b6c012702570049c1fa40127059b02824023e05de008f820c8023e082a008f81b88023e0aa6008f832d81b5200d3088f0034c138c00d304f70034c13d400d303810034c0da400d306ef0034c05cc00d304db0034c0bb400d302ef0034c0dec00d3037d0034c135c00d3048f0034c0dfc00d303470034c139c00d305130034c080c00d3070b0034c203400d300690047c01fc011f054d0047c143c011f040b0047c1d3c011f04150047c105c011f03b90047c0ed4011f082b0047c1dec011f01770047c023c012705070049c171c012706070049c19f4012701550049c050c0127039f00a34023e111e008f82718023e038a008f827b8023e09ea008f82788023e05d2008f82d28023e0516008f814d8023e0be2008f82f98023e0b4e008f83b08023e090e008f82828023e0e9a008f826f8023e018e008f807b81ed200d3088f0034c136c00d303690034c0d1c00d305130034c0dec00d3037d0034c135c00d304e70034c080c00d3080d0034c0e0400d3070b0034c13c400d306ef0034c05cc00d302ed0034c0bbc00d3048f0034c0dc400d3036d0034c0b6400d3077d0034c1be400d3043d0034c07b400d304390034c119c00d3077b0034c202c00d303930034c0e5400d3038f0034c05dc00d301a70034c01a4011f02e90047c0a34011f06630047c106c011f05a50047c223c011f02e90047c198c011f04f10047c1ea4011f05f10047c17d4011f02350047c169c011f01db0047c13a4011f05050047c1c7c011f01c10047c03cc011f074d0047c137c011f00c903da401a6111e00698283801a60b8e00698303801a60286006980a7801a602aa0069844d801a60cf2006982a9801a60566006983e08249a009f088f0027c0004009f04e30027c0dc4009f04f70027c13d4009f04f10027c1e3c009f04ef0027c0114009f03810027c01d4009f03690027c1bbc009f08f30027c089c009f01730027c136c009f02ed0027c0dec009f037d0027c135c009f048f0027c0dfc009f036f0027c0dcc009f03750027c022c009f002d0027c0524009f00690027c202c009f008f0027c185c009f004f0049c0d1c012704e70049c01fc012705130049c20a4012703a50049c03e40127050b0049c0e4c012703950049c0e3c012706f90049c226c0127077b0049c154c012701a70049c0704012705b70049c076c012702e50049c0a340127067502834013e111e004f80008013e09c6004f80478013e0c2e004f815a8013e008a004f80348013e1016004f81668013e06ea004f81b98013e06de004f82478013e044e004f84798013e02e6004f81b88013e09ee004f827a8013e09e2004f83c78013e09de004f80458013e0292004f80868013e015a004f80398013e00ca004f80158013e0a36004f816f8013e0702004f803a8013e06d2004f83778013e09b6004f840f8013e06da004f822f8013e0172004f80278024e05b2009383be8024e0d6e0093837c8024e101a009383bd8024e03f2009380d38024e0382009380be8024e02e2009380c38024e0b6e009380ed8024e050e009381468024e0a0a0093807981b7a009f08f30027c03f4009f04db0027c1184009f045f0027c0b34009f02270027c123c009f03810027c0dfc009f037d0027c0dbc009f03710027c0ddc009f03750027c0db4009f05430027c0244009f05a50027c0a34009f004f0049c0184012706210049c1714012705cb0049c01c4012705530049c0cf4012701a50049c073c03b9004f84478013e059a004f81598013e009e009380528024e019a009380ed8024e054e009382108024e0852009380d08024e034a009381c18024e0e9a009382a98024e0152009380138024e00520093806a8024e0c9600ca8048c0f1c012303c90048c1a9c0a0d008f84478023e008a008f80348023e1016008f81ba8023e06e6008f81b78023e091e008f81138023e11e6008f80b98023e06e2008f827b8023e09ea008f82788023e0f1e008f82778023e0116008f80158023e0002008f82718023e0702008f803a8023e06d2008f83778023e09b6008f81bb8023e09be008f80468023e011e009183be8024605aa0091804b8024600fe0091807e802460112009181598024601260091835b802460122080c804bc23cc012f00f9004bc012c0111009381668024e0292009380398024e11e6009381c08024e06fe009381b78024e06e20093822f8024e01fa009380448024e0096009382a18024e0792009381e38024e010e009380ed8024e051a009383538141a0123088f0048c0114012300690048c202c012304db0048c023c0123077d0048c1be40123077b0048c07e4012303750048c0ddc012302270048c13dc012304f50048c13c4012300010048c138c012303730048c0dbc0123048f0048c23cc012301730048c0dc40123078f0048c13bc0123008b0048c00ac012304df0048c0234012300650048c146c012303810048c01d4012303690048c1bbc0123036d0048c17bc012302c50048c17fc012305b70048c1694012301870048c141c012301710048c03ec0123017b0048c197c0123074d0048c1a0400fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x398458800e60ffa0039844d800e602be0039835e800e60cee00398085800e600760039803d800e2000b088f0002c0114000b03810002c01d4000b03690002c1bbc000b05070002c23cc000b02270002c0004000b004f0002c01a4000b00fd0002c136c000b04610002c138c000b04f70002c13d4000b01730002c0bbc000b048f0002c1534000b05130002c0f24000b03c50002c0244000b01550002c054c000b01570002c058c000b06790002c021c000b02b30002c00140143080b0050c02a4014300970050c05d4014100a980d3802a60a0a00a98143802a6014a00a980ed802a602ee00a981ed802a60e92080c8002c136c000b02ef0002c105c000900a5815080296034e00a581438029603b6) (ReplayFast.packedGroup 2 0xe6111e00398079800e6024e00398176800e605de0039816c800e60efa003980f6800e61016003980d3800e60d6e00398406800e6088200398303800e60b8e0039807e800e608c200398150800e605be00398099800e60382003983a6800e6124e00398325800e60f82003982a9800e60f9a))))
def a8 : List (Nat × Nat) := [(2,0x64807f039019c0ae04581c40d4005), (28,0x362974038e12607f03c81c80bb056824411607f03e81c40d606402780c005e0220100038014006), (39,0x19201c80ce05702400e2005), (52,0x37799201e40e406702440e204e01d00bc040005), (71,0x5d00e3835c17608b0278078020005), (72,0x1dac2fc0fe03981c409e02f), (73,0x76b09603b41d60cd05600c005a005), (75,0x17e02580ac03e81c4060005), (82,0x2fc04b01fa0e406d831c1780bb055024411808b03e00e8060005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f70027c13d4009f04f10027c1e3c009f04db0027c0bbc009f03e90027c0854009f02530027c2484009f077b0027c0fb4009f01c50027c05dc009f069f0027c105c009f04190027c0634009f03e30027c1f04009f01db0027c154c009f04490027c035c009f026d0027c0b5c009f024d0027c05ac009f01b90027c1474009f04b70027c1734009f04f90027c0024115d002784478009e0efa0027816c8009e0702002781b48009e0dde0027826d8009e0e2a0027801c8009e0a0e002782e38009e0912002783178009e0542002782718009e09ee0027827a8009e09e2002780b98009e05de0027840f8009e091e002781be8009e06e2002781bb8009e06e6002781ba8009e06da0027801e8009e101a0027810a8009e04a60027848e8009e0db60027816e8009e0892002782268009e0896002780138013e0e9e004f81ea8013e07a6004f84908013e1016004f803f8013e0e5e004f83048013e0b5a004f832d8013e059a004f825d8013e08be004f82308013e03ea004f82748013e0d62004f80468013e0bee004f80a6812d2004f088f0013c0854004f05070013c171c004f062f0013c138c004f04f70013c13d4004f04f10013c136c004f02ef0013c1dec004f03ed0013c05dc004f040b0013c0804004f02cf0013c009c009f08010027c05c4009f07c10027c013c00ef0553003bc076c00ef05ff003bc16e400ef06ff003bc22fc00ef04f9003bc1e0c00ef04e9003bc035c00ef05f7003bc01dc015302a90054c08a4015301ab0054c14140153018f0054c166c015304c70054c19cc015302490276401de111e00778167801de0a0e007783a6801de101200778327801de05ce0077814a801de0ce600778138813b2009f02cf0027c102c009f06090027c16fc009f06130027c22fc1011002784478009e0542002781538009e033a002781f18009e0346002783a68009e031a002782a98009e004e004f82d68013e0062004f82748013e01ae0692801ec0fbc007b03f3036d400e6091200398317800e605de0039848f800e60b3e00398406800e60d6e003981f7800e607e60039836d81df2000b088f0002c0004000b04e30002c13dc000b04f50002c13c4000b00450002c0e04000b00750002c0da4000b06ef0002c23cc000b02270002c05cc000b04db0002c0bbc000b03770002c0dd4000b004f0002c0014007305a5001cc00e4007b077b001ec01a4007b04df001ec00f400ef010f003bc044c00ef0097003bc141400ef0613003bc169c00ef0281003bc1f1c00ef077d003bc071400ef0761003bc076c00ef074d003bc0a9c00ef064f0014401a6111e006982d2801a60c2e006980e0801a600b600698405801a6034e006981468076a00b702ed002dc0bbc00b701e5002dc07b400b7080d002dc02940ef9003d8447800f60072003d83bd800f60002003d8271800f6000a003d82d2800f605d2003d8479800f6044e003d8022800f600ea003d8027800f600d2003d807e800f609b6003d8230800f608be003d81c0800f606d2003d8377800f602e6003d8176800f605de003d802d800f61016003d80f2800f6082a003d820b800f603da003d8406800f60efa003d80fd800f6038a003d8401800f6007a007782fa8248a00b7088f002dc1dec00b705a5002dc136c00b702ef002dc102c00b701a7002dc0a3400b7005b003bc203400ef06b7003bc0fd400ef03ef003bc1df400ef06a1003bc071403b5005b826d8016e08c2005b822f8016e05be005b81778016e07d2005b81f68016e0f8e005b81758016e0bea005b82d38016e1246005b82ca814120073088f001cc0004007304e3001cc0014007305a5001cc23cc00730227001cc011400730075001cc013c00730069001cc03f4007304db001cc1184007304f7001cc13d4007304f1001cc0e0400730369001cc1bbc00730173001cc0bb4007302ef001cc123c00730371001cc0ddc00730375001cc1d3c007306f9001cc0f54007303d7001cc079c0073080b001cc1df40073050b001cc20340073028d001cc144c007300a5001cc137c00730039002dc01bc00b7005b003bc01dc0153008d0054c021c015301db0054c0acc0153044d0054c01840153073b0054c17140aa500a5815a802960c6e00a580c18029604b606fc801cc137c00730097001cc024c00730505001cc169c0073022103ea40016111e0005847980016044e000580228001600ea0005800080016009e000580348001601fa0005826d8001608c20005816f8001609c60005827b8001609ea000581c08001606d2000583778001602e6000581768001605de00058247800160a0e00058002800e60ef6003983a7800e60df2003980f3800e61016003983be800e60a1600398133800e6101a0039816c800e603ee00398147800e60a2600398048800e602aa003980a9800e60cf200398159800e6049e0039812d800e6012604de8002c223c000b00450002c0e04000b00750002c0da4000b06ef0002c141c000b06070002c23cc000b02270002c0004000b004f0002c01a4000b00fd0002c138c000b04f70002c13d4000b01730002c136c000b02ed0002c0bbc000b048f0002c0de4000b03750002c0014007302d9001cc1df4007306b7001cc07b40073080d001cc202c00730177001cc07e4007302cd001cc069c007300390052c1414014b02870052c184c014b02210052c086c014b02d10052c0284014b00a50054c0acc015301c10054c137c015300f5002a402860a0e00a182e38028600de00a180a9802860cf200a181e081f5a0073088f001cc0014007303a9001cc136c007308f3001cc089c00730045001cc01d400730001001cc013c00730069001cc117c0073037f001cc0dbc007302ed001cc0bbc007302d9001cc1df4007301ed001cc202c007302cd001cc14cc00730381001cc0da4007306ef001cc141c007305c7001cc03f4007304e3001cc13dc007304f5001cc13c400730173001cc207c0073048f001cc0dc40073036b001cc0db4007300390050c137c014300970050c01bc0cbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x687001cc1fac0073049d001cc085400730177001cc069c007304e9001cc17bc007305f1001cc17940073026d001cc063400730505001cc0b6c00730405001cc0f940073059b001cc1fa40073071f001cc076c00730141001cc1d34007302e503ee4009e111e002781c08009e06d2002783778009e09b60027838a8009e0072002782838009e0b8e002782448009e0c5e002780b98009e05da002781778009e091e002781b88009e0efa002780138013e0aea004f81758013e0bde004f82f88013e0bea004f82f68013e0bca004f82f48013e09d2004f82828013e09da004f82cd8013e009e00778406801de03ce007781fa801de07de0077834f81dea009f088f0027c18bc009f02a10027c138c009f) (ReplayFast.packedGroup 2 0x4f088f0013c13dc004f04f50013c137c004f03690013c1c54004f04890013c138c004f04f10013c0e04004f06ef0013c05cc004f04db0013c0bb4004f02ef0013c0a84004f062f0013c009c007306b7001cc1be4007301ed001cc10d400730439001cc20340073077b001cc202c0073))))
def a9 : List (Nat × Nat) := [(2,0xc900e406702b80e2005), (19,0x37799201e40e406702b012207001d00bc040005), (30,0x2000f1075832418e0b0), (45,0x71c1e40e406b82ec15a091), (52,0x1c707f83c81c80bb056824411603a), (80,0xed612d07f02000dc06b02f00c005e00e), (82,0xeb06682ec15a091)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1180328004602920011801c8004609c6001181c0800460dde0011826d8004605da001181778004606f2001180088021e07f2008781ff8021e0802008781088021e09d20087803b8021e0b36008782c28021e0a9e0087802b8021e009e008781598021e0a0e00878043802be0efa00af8145802be04c6024e8043c223c010f05a50043c0bb4010f02ef0043c07b4010f07c70043c0a34101500778447801de0a0a00778366801de0faa00778143801de0efa007780f68202a002300750008c0da4002307150008c0114002300050008c1224002304f70008c13d4002304df0008c0dd4002303730008c0dbc0023048f0008c089c002308f30008c05cc002303710008c13c40023078f0008c13bc002300010008c009c0023008b0008c0164002300650008c0524002300390008c0064002304e30008c0e04002306ef0008c136c002302ef0008c0ddc002300770008c17fc002306090008c182c002300a90008c1844002305b10008c1474002304e90008c0044010f06470043c166c010f05db0043c004c010f05050043c1384010f00c10043c0974010f02290043c19fc09d90011844780046091e0011847980046044e001180228004602e60011826d8004605da001181ba8004606e6001181b78004606e20011827b8004609ea00118278800460f1e001182778004600ea0011800080046000a00118013800460116001180328004600ee001181778004609c6001181b4800460e2a001182448004609be0011802c8004602920011801c800460bfe00118304800460c1600118054800460b76001182a9800460b8a0011825080046005a00118308800460a3a00118398800460b62001182748004601ce0011804a800460a36001181bc800460a9e00118043800461226001182c280046016e0011806a800460b3a0011844d80046002200e28054c223c015303750054c0dcc0153036f0054c123c015303710054c1e3c015304ef0054c022c015300590054c00ac0153051b0054c0de4015303770054c1d340153064f0054c00a4015308a50054c015c015302a70054c0b6c015302b30054c09ac015301db0054c10e40153044903be401de111e0077803a801de06d20077838a801de008a00778002801de09120077827b801de09ea0077826f801de06ea007781b9801de06de00778247801de044e00778479801de02e6007781b8801de09e2007783c7801de09de00778000801de004e00778045801de00b200778032801de02920077801c801de005a007781c0801de0dde0077826d801de05da00778177801de06f6007781be801de09ae007781bf801de00ee00a98274802a6117e00a98405802a6059a00a9810e802a608f600a98267802a605a200a98115802a60aa600a9844d802a60a0e00a982e2802a6072a00a98250802a610ee00a98273802a6020a00a9832f802a60cf60542803bc223c00ef0075003bc0da400ef0715003bc011400ef0005003bc122400ef04f7003bc13d400ef04df003bc0dd400ef0373003bc0dbc00ef048f003bc089c00ef08f3003bc05cc00ef0371003bc13c400ef078f003bc13bc00ef0001003bc009c00ef008b003bc016400ef0065003bc052400ef0039003bc138c00ef0381003bc1bbc00ef04db003bc0bb400ef02ef003bc01dc015305050054c0974015300870054c193c015304990054c08a4015306cd0054c1f54015302870054c1df4015301ed04054021e008a008781c08021e00ea008781b48021e0dde008782828021e0e2a008780028021e09120087827b8021e09ea0087826f8021e06ea008781b98021e06de008782478021e044e008784798021e02e6008781b88021e09e2008783c78021e09de008780008021e004e008780458021e00b2008780328021e02920087801c8021e09c60087826d8021e05de008781bc8021e0a9e0087802b8021e056600878043802a60a0e00a982fb8013a010f025d0043c184c010f05a50043c0a04010f07c70043c0a4c010f077d0043c0fec010f02630127401de111e007781f4801de00ea007781b4801de0e2a00778022801de000a00778244801de09ee0077827a801de09be007781ba801de06e6007781b7801de091e00778113801de11e6007780b9801de06e200778278801de0f1e00778277801de000200778013801de01160077802c801de00ca007780a4801de00720077828d801de09c6007781c0801de0dde0077826d801de05de007781be801de06f2007782cd801de0b0a007782a7801de114a0077816d801de009e00778283801de0b4a0077803b8021e0b8a008782a98021e122a008781ea8021e0ef6008780d18021e07b6008781f38021e0e8e008781008021e1016008781f68021e083e07c6803bc223c00ef0001003bc138c00ef0045003bc0e0400ef0075003bc0da400ef06ef003bc0dd400ef0373003bc0dbc00ef048f003bc089c00ef08f3003bc05cc00ef0371003bc13dc00ef04f5003bc13c400ef078f003bc13bc00ef0005003bc009c00ef008b003bc161400ef0379003bc016400ef04df003bc166c00ef054f003bc013c00ef0507003bc169400ef02e7003bc1c5400ef0489003bc019400ef0149003bc00e400ef013f003bc01cc00ef0095003bc146c00ef04db003bc0bb400ef04a1003bc167400ef054d003bc0afc00ef0513003bc0f2400ef03c5003bc021c00ef0071003bc04f400ef0577003bc0aec00ef00c9003bc18b400ef0499003bc13cc00ef04c9003bc164400ef0671003bc0cf400ef0497003bc073c00ef018f00e94013e0292004f80328013e00ea004f81b48013e11e6004f81138013e008a004f80b98013e09b6004f81768013e091e004f81c08013e0b8e004f82508013e0a9a004f82898013e09720346801cc011400730381001cc01d400730369001cc1bbc007308f3001cc089c00730173001cc136c007302ed001cc123c00730379001cc0dd4007302eb001cc17940073059f001cc141400730507001cc166c007305c7001cc153c007304a1001cc153400730513001cc12e4068d) (ReplayFast.packedGroup 3 0x4f70008c13d4002304f10008c1e3c002304ef0008c23cc002302270008c05cc002304db0008c0bb4002302ef0008c123c0023036f0008c0ddc002303730008c0dd4002304df0008c009c0023008b0008c00ac002300590008c0194002301490008c00e4002300110043c2034010f06cb0043c1adc010f01e70043c0fbc010f03f30043c202c010f077d0043c1dec010f008d0043c1acc010f028f0043c0714010f05fd0043c186c03b50011803a8004606d20011838a80046008a001180028004609120011827b8004609ea0011826f8004606ea001181b98004606de0011824780046044e001184798004602e6001181b88004609e2001183c78004609de0011800080046004e001180458004600b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27826d8009e05da002781778009e091e002781b78009e06e6002781ba8009e05b20027812a8009e007a0027837e8009e101a002782038009e0806002780528009e00ee002781358009e0116002781318009e0a0e002782c48013a0023088f0008c01d4002303690008c1c54002300450008c0014002304890008c0004002304e30008c0dc40023) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2780088009e0c560027815a8009e0002002782718009e06e20027827b8009e09ea002782788009e0f1e002782778009e0702002783778009e11e6002781138009e02e6) (ReplayFast.packedGroup 0 0x27803a8009e06d20027838a8009e008a002780028009e0912))))))
def a10 : List (Nat × Nat) := [(8,0xc900e406702b8158005), (19,0x19202000eb072033815c005), (39,0x88839019c0ae04001fc0d4005), (59,0xed610007903b01c80dc06382ec0f8047), (84,0x2e804001e40f1072034018e0be05e02ec1600ac04e02400e003a01800b4040005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x110057c1d54015f05c30057c0dfc015f08290057c0e14015f05130057c0e04015f050b0057c1194015f077d0057c0014015f04d90057c1dc4015f080b0057c1bbc015f048f0057c141c015f07890057c2084015f048d0057c0a24015f029d0057c0b14015f05ab0057c1684015f02e10057c214c015f04e90057c1814015f07210057c021c015f08a70057c22d4015f038d0057c02bc017f0107005fc0444017f0529005fc226c017f0037018e402be0b8600af8247802be06ea00af8077802be075e00af83b9802be00d600af8032802be113600af82b0802be11fe031a8043c170c010f00eb0043c045c010f07730043c0ebc020d00758417801d606d200758008801d60eaa007582e1801d606fe00758414801d6070a00758289801d6070200758285801d6000a0075826c801d60ee200758377801d600ea008782838021e0b52008782d18021e09da008782748021e016a008783908021e0176008783518021e022e08a6803ac223c00eb05f5003ac17c400eb05ef003ac0bac00eb0575003ac20bc00eb0369003ac004400eb0755003ac170c00eb037f003ac20a400eb0385003ac144c00eb0381003ac142c00eb0465003ac1df400eb02d9003ac001400eb04d9003ac1dc400eb080b003ac0b3400eb06ef003ac123c00eb02e9003ac171c00eb0881003ac037c00eb0143003ac055400eb015f003ac058400eb04c3003ac1dcc00eb02b3003ac0abc00eb0035003ac00dc00eb03af003ac12f400eb0107003ac042c00eb00b5003ac0b6c00eb04e9003ac179c00eb05eb003ac141400eb04ed003ac116c00eb00f7003ac01d4010f02a30043c0e34010f01d50043c174c010f03370043c0c94010f032d0043c06d40395007580a7801d6091e0075844d801d60a460075805f823e2004f088f0013c1e44004f08d70013c1cdc1061001184478004606fe0011841480046105e001181b480046070a00118289800460702001182858004608ca001183be80046000a0011826c800460ee200118405800460dde0011838a80046091e001181bc8004606ea0011816f80046103a001183c6800460022002784068009e004e00758446801d60a0a0075803a8021e0aea008781758021e0bde008782f68021e0bd2008782cf8021e0d4a008782768021e0a0e0087822d8021e01a60087805d8021e023a008782e38021e0ef2008782918021e02aa008780ae8021e05460087823a8021e01ca0087805b8021e019200878043802be05ae00af81d7802be04da00af833e802be04aa00af82cc802be109a00af847080be2010f088f0043c034c010f011d0043c02ec010f07070043c1efc010f07270043c1294010f05cd0043c0abc010f09030043c0754010f0875017d401d6111e0075816f801d6111a00758282801d60f1a007583be801d6109e00758437801d6107600758425801d610ae0075816b801d605b600758222801d609da007582c5801d6023a0075803a8021e0a0e0087841081aa200eb02e9003ac171c00eb00df003ac050c00eb04a5003ac054c00eb0035003ac20c400eb0599003ac166c00a50027816c8009e070a002781668009e105e002782478009e0702002781bf8009e0be6002782fe8009e0c360027815b8009e0c5a002783178009e0d32002782838009e0b8e002784408009e01be002780278009e028600278013801d602aa007581d781dca009f05890027c17dc009f05050027c13a4009f02510027c087c009f0283014940046111e001183c680046103a0011816f800460efa0011816c80046105e001181b48004606fe0011841480046070a001182898004607020011828580046000a0011826c800460ee20011840580046059a00118377800460e2a001181f48004604a60011843d800460022004f82f98013e0c16004f830d8013e056e004f83168013e0c5e004f81378013e0d32004f816b8013e0a0e004f81268013e1102004f806f8013e004e004f82c48013e0bee004f82828013e093e04e88013c171c004f048f0013c0dcc004f03750013c050c004f04a50013c0524004f00350013c001c05ed001184478004605be001181bf800461052001181c280046105e001181b4800460e2a001183be8004604a60011843d800460f1a0011840e800460a26001181c0800460a1600118232800461016001180fe80046000a0011826c800460ee2001183778004606fa001184468004604da0011841c800460ad6001182828004605ae001182ba8004605d6001182f4800460b3e001183528004609da0011822d800460a0e001180698004602360011805d800460b8e0011834b800460e0e00118293800460f7e001180ae800460a4600118157800460f4e00118072800460546001180ea80046016e00118167800460192001181888004610fe02fa8002c20bc000b03690002c0e04000b037f0002c0bb4000b049b0002c1254000b077d0002c20a4000b02d90002c0e14000b04650002c144c0a9900018022800060702000181bf8000606fa000181bd8000609b60001803a8000606d2000180008001609ba000582a28001606ce000582728001608be000584148001610ee0005847180016070e05128000c223c000300450000c0e04000300750000c0da4000306ef0000c1c54000308f30000c089c000301730000c136c000302ed0000c0bbc0003048f0000c0dbc000303710000c0dcc000303750000c13dc000304f50000c13c40003078f0000c13bc000300010002c138c000b00050008c1224002300110013c0ad4004f062b0013c009c009f02eb0027c167c009f05070027c00e4009f077d0027c0b64009f02550027c013c010f06fd0043c022c010f00a50043c05d4010f080d0043c079c0ef500398447800e60c2e00398315800e6056a0039835b800e60df200398406800e60ef60039812f800e60382003980be80722004f00750013c0da4004f07150013c0114004f00050013c1224004f00110013c18ac004f04db0013c0bbc004f0027001cc1df4007306b7001cc10d400730439001cc12741019) (ReplayFast.packedGroup 4 0x37088f000dc123c00370381000dc20bc00370369000dc1bbc0037080b000dc0014003704d9000dc0dfc00370829000dc0e1400370513000dc1dc40037077d000dc142c00370011000dc1d54003705c3000dc01d4003700af000dc155c003700b5000dc13a4003700bf000dc21cc00370823000dc02e4003702c7000dc07f400370377000dc0dcc003700c7000dc0edc00370853000dc141c00370143000dc053c0037014b000dc05340037001b0066c033401a7065d0069c23e401a708f70069c08e401a702370069c133401a702cb0069c13b401a705cd000940336059a00cd8247803360e7a00cd83fa80336054e00cd848180336043600cd816780336043e00cd8475814120037041f000dc0a3c0037066f000dc204c003702fd000dc0bcc0037065d000dc006c0ca900c782328031e0efa00c782528031e0ee600c782838031e0a4a00c783c48031e051200c7817080a72017f03af005fc0eac017f0853005fc141c017f05c7005fc19f4017f015500a1402be111e00af8417802be06d200af8008802be0eaa00af82e1802be0efa00af816c802be06fe00af8414802be070a00af8289802be070200af8285802be000a00af826c802be0ee200af8405802be059a00af8247802be015e00bf8174802fe0b8e00bf8303802fe110200bf806f802fe028600bf80aa802fe02be00bf83b9802fe075e01068057c223c015f082f0057c0da4015f))
def a11 : List (Nat × Nat) := [(0,0x72033815c005), (2,0xd621c7079039019e005), (8,0xd620f207883981c80d606780bc040005), (13,0x35883c81cc0e406b033c16008001f00bc040005), (19,0x72034019e0c90500244058028), (28,0x38e0f107383901760ad), (39,0x76b37784001e20eb06d82f010207f), (58,0x1ac42020f207303901ac0cf05800bc040005), (67,0x2c20f004001c40dc06702800f805e00e), (87,0x1ac42000f207303901ac0cf02800bc040005), (95,0x1dac2000eb070836c1ac0cf04001b80d206702f00c005e00e), (99,0x1dac2000f207303901bc0db06782000dc06803381780ae03e01800bc04c00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67847a8019e009a0067828e8019e00c2006780338005201a7088f0069c168401a705a50069c17fc01a700450069c000401a708210069c1e2401a702e90069c23cc01a7082f0069c0da401a707150069c089c01a700110069c006c01a700d70069c0e0401a706ef0069c202c01a700b30069c0dfc01a708290069c0e1401a705130069c10ac01a7050f0069c001401a704d90069c1dc401a7048f0069c034c01bb041d006ec109c01bb05e3006ec205401bb029d006ec13a401bb0433006ec09cc01bb08dd006ec21bc01bb04ed006ec1d5401bb00bb006ec02d401bb00e3006ec03ac01bb0709006ec018401bb004d04124034e111e00d382d08034e0b5600d382d28034e0bfe00d380228034e000200d384108034e0f1200d384798034e105e00d381b48034e0e2a00d381138034e002200d3800d8034e01ae00d381c08034e0dde00d384058034e016600d381bf8034e105200d381c28034e0a2600d382158034e0a1e00d380028034e09b200d383b88034e091e00d3806980376009a00dd802580376077a00dd819d80376104a00dd819780376001a00dd844180376113600dd83aa80376022200dd8355803760fee00dd80848037605fa00dd816380376016a00dd842e8037610ca04e8806bc166401af058d006bc170c01af0489006bc21bc01af0883006bc0914106100d384478034e0b5600d380228034e000200d384108034e0f1200d381138034e11e600d382478034e06e600d381ba8034e00c200d380358034e00ca00d380698035e054200068069c223c01a705ff0069c033401a707910069c205c01a7085b0069c217401a707490069c248401a7080d0069c05dc0ef500cd82478033605ea00cd817d80336001a089a8063c223c018f00450063c0e04018f082f0063c0da4018f06ef0063c202c018f027f0063c1414018f04270063c0a34018f02e50063c0004018f08210063c1e24018f08f30063c089c018f00110063c02cc018f001b0063c0dfc018f08290063c0e14018f05130063c10ac018f050f0063c0014018f04d90063c1dc4018f048f0063c0dcc018f03750063c10cc018f02730063c09e4018f043d0063c21bc018f04ed0063c2174018f07550063c162c018f05c30063c03cc018f00bf0063c0bec018f02fd0063c173c018f05870063c1ecc018f076d036e402fe000e00bf808681fda0167088f0059c0b14016705c90059c171c016705cb0059c141c016708210059c1e94016708930059c09e40167028d019d4006e111e001b84798006e044e001b80228006e0002001b80088006e1016001b81c08006e105e001b81b48006e0dde001b82fe8006e0166001b800d802fe0b9200bf82e3802fe0b9600bf8283802fe104200bf83d2802fe112600bf813c802fe051a033a8059c223c0167060b0059c17f4016700750059c13a4016708190059c208c016702370059c2054016708270059c107c016707a30335401d60b0a007582fb801d60a0a00758283801d604fe0892800dc223c003702b7000dc182c003705fd000dc01140037037f000dc20a400370385000dc144c0037082f000dc0da400370381000dc23cc00370227000dc000400370011000dc10ac0037050f000dc0014003704d9000dc1dc40037080b000dc1bbc00370715000dc123c00370373000dc0dd40037001b003ac1e2400eb0821003ac1e9400eb0893003ac09cc00eb0279003ac10f400eb081b003ac107c00eb028d003ac13b400eb085d003ac205400eb04e9003ac1c8400eb00bb003ac01d4016700650059c03ac016700070059c1e9c016702fb0059c0bf4016700af0059c173c0e710075815b801d6044e00758479801d6091e007581b9801d606ea00758030801d60cbe00758026801d6015e0075817e801d601c6007580738001a003702b7000dc01140037037f000dc20a400370385000dc144c0037082f000dc0da400370381000dc23cc00370227000dc000400370011000dc10ac0037050f000dc0014003704d9000dc1dc4003706ef000dc1c540037048f000dc141c003700df000dc006c00eb04e9003ac01d4016701550059c056c0167015d0059c130c0167065f0059c0f0c016700af0059c02ac0167038b0071402be016a00af805b802be091200af8315802be0c5e02f8803ac123c00eb0381003ac1bbc00eb0385003ac144c00eb0771003ac0adc00eb0507003ac037c00eb00a1003ac1c5400eb0379003ac0dd400eb0759003ac1a5c00eb03bb003ac0f0400eb07ff003ac0e4c00eb00b3003ac1f7c00eb00b5003ac02dc00eb0489003ac18ac00eb062f003ac015405f1001b84478006e06fe001b84148006e000a001b826c8006e0702001b84178006e06d2001b83778006e0a0e001b806f8006e056e001b830d8006e0c16001b82fe8006e070a001b82898006e0022001b82158006e0a1e001b83b88006e1016001b82478006e05a6001b840c8006e1046001b84398006e102a001b82a58006e059e001b82108006e083e001b82828006e024e001b83eb8006e02aa001b80a68006e0986001b84758006e0566001b80268006e03b603128008c223c002300050008c1364002303810008c20bc002303690008c0dfc002308290008c0e14002305130008c1dc40023080b0008c0b34002306ef0008c123c0023077d0008c142c002302d90008c004400370755000dc170c0037001b003ac17cc00eb05fd003ac182c00eb00af003ac033400eb0699003ac0b1c00eb0557003ac02e400eb00b5003ac141c00eb04e9003ac23d400eb0607003ac220400eb0823003ac21cc00eb0815003ac230c00eb00bf003ac050c00eb054b003ac0b3c00eb00c7003ac053400eb015f003ac141400eb0035003ac22f400eb08eb003ac009c05e5001b84478006e105e001b81b48006e0022001b83aa8006e0efa001b84058006e000a001b826c8006e0702001b83778006e00ea001b80578006e016a001b82748006e019a001b800d8034e0b0600d383038034e0a0a00d382838034e043e08508066c0b14019b05c70066c1a640a0d) (ReplayFast.packedGroup 3 0x7550069c046c01a707790069c23a401a700f30069c052c01a7015f0069c058c01a708eb0069c19a401a7013b0069c240c01a7064700094031e091e00c7832e8031e0b6600c783fa80bc200cf088f0033c000400cf00450033c208400cf00670063c1e94018f00c704494019e111e006784798019e008a006780008019e105e006781b48019e0e2a006781138019e00220067800d8019e01ae006781c08019e0dde006784058019e0166006781bf8019e1052006781c28019e0a26006782158019e0a1e006780028019e09b2006783b88019e091e006781b88019e06ee006781b98019e0bfe006782d28019e0b42006780698019e0e1a006783908019e0722006781c48019e104a006784168019e09d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8190069c0dfc01a708290069c001401a704d90069c0e0401a703690069c1bbc01a705070069c037c01a700110069c02cc01a703850069c144c01a7042b0069c143c01a707710069c0ddc01a703730069c23d401a702370069c205401a7054b0069c1f3c01a702cb0069c209c01a702cf0069c141401a7086f0069c13b401a7066b0069c049c01a7) (ReplayFast.packedGroup 0 0x69c223c01a7080b0069c20bc01a704e90069c21cc01a7))))
def a12 : List (Nat × Nat) := [(8,0x6b107903981c80d606780bc040005), (13,0x1ac42000e406b02c415c005), (51,0x1ac42000ff072035815c005), (58,0x76b08003c81c80db06782f8102061), (87,0x3a083c8162061028813c058005), (89,0xed6100079039c1c80db06780fc05e005), (95,0xf004802000e206e036013c0600200088038018008), (99,0x8f038414209002b80f8020005), (102,0x23c0b604f02400bc0570178080020005), (105,0xd6210007f03c81c80de06b033c1600a003000bc040005), (107,0xe82100079039c1c80cf05800c405e005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381000dc20bc00370369000dc0dfc00370011000dc102c0037082b000dc0e1c00370513000dc1dc4003706ef000dc089c0037048f000dc0b64003700a3000dc04ac0037077d000dc006c00cf05070033c117400cf05c70033c036400cf06cf0033c055400cf014d0033c057400cf065f0033c019c017702df005dc20740177078d005dc17b4017704e9005dc0314017706d1005dc12fc017708eb005dc0a9c017700cd005dc02ec018f04c30063c14b4018f058d0063c0b6c018f02f70063c091404d900bb82f8802ee0bde00bb8159802ee009a00bb83de80bf200cf088f0033c0e0400cf06ef0033c141c00cf00d90033c04ac00cf02eb0033c1b3c00cf01630033c057c00cf014f0033c0b9c00cf05f30033c17bc00cf03870033c144c00cf07710033c123c00cf03710033c1d5400cf05c30033c03cc00cf06bd0033c1fdc00cf010b0033c178400cf02af0033c0b5c00cf00f10033c031c00cf08590033c02cc00cf00cd0033c20cc0e85001b81b48006e0b3e001b82d18006e0eaa001b82748006e016a001b80798006e018a06888008c0114002300010008c0014002304d90008c0e040023082f0008c0da4002306ef0008c089c002308f30008c0dfc002308290008c0e14002305130008c1dc400230011000dc10ac0037050f000dc006c00cf02eb0033c019c017705c7005dc141c0177059f005dc169c017705a9005dc168c01770755005dc1414017704ed005dc13a4017700b5005dc03cc017700bb0064c1c840fc1006784478019e0036006782fa8019e0be6006781758019e008a006781bf8019e1052006781c28019e0a26006784178019e06d2006781c08019e11e6006781138019e0002006780088019e0856006782878019e000a0067826c8019e0ee2006784058019e0dde006782478019e00ce00c9827480326103200c982f3803260bda00c982d1803260bd600c98411803260a0a00c983aa803260a0e00c9827680326024e00c98079803260b8600c9806f803260fae00c9835e8032602aa00c980af8032602c600c98157803260cbe00c98085803260cd200c982f08032605ae00c9807880326018e00c9846f80326004e08c28063c17cc018f05750063c0be4018f04a30063c0bdc018f01b500de4019e0036006781758019e008a006781bf8019e1052006781c28019e0a26006784178019e06d2006781c08019e11e6006781138019e0002006780088019e0856006782878019e000a0067826c8019e0ee2006783778019e00ce00c7816f8031e0b8600c7805a8031e01a600c782d38031e0b5200c782828031e09da00c780798031e0f4e00c7808b8042200cf088f0033c0dfc00cf08290033c1c8400cf02d30033c006c00cf05f50033c17cc00cf05f10033c17bc00cf02eb0033c011400cf03850033c144c00cf082f0033c0da400cf03810033c23cc00cf02270033c000400cf00110033c10ac00cf050f0033c001400cf04d90033c1dc400cf080b0033c1bbc00cf07150033c123c00cf04890033c207400cf088d0033c17a400cf059f0033c141400cf04ed0033c141c00cf01270033c046c00cf00bb0033c1de400cf07070033c12ac00cf014f0033c055400cf015d0033c174c00cf00c90033c197c00cf07a70033c1db400cf00a70033c02dc00cf05230033c0a8c00cf00cd0033c037400cf02b30033c013400cf006700634037602aa00dd809380376098600dd8296803760c6600dd809c80492019b05f30066c23c4019b00b301864031e094600c781798031e05fa00c780d08031e03c200c782588031e039e00cc8059c223c016705f50059c17cc0167085b0059c21140167018304064019e0846006782128019e0926006783de8019e065e0067817e8019e0cb20312800dc223c00370045000dc0dfc00370829000dc0e1400370513000dc20bc00370369000dc0e04003708f3000dc089c00370001000dc00440037042b000dc143c00370005000dc136400370771000dc202c003706ef000dc1c540037048f000dc006c00cf00b30033c035c00cf00670063c141c018f00df0063c031c01bb0823006ec13a401bb05f7006ec034c01bb0489006ec21bc01bb0883006ec0b5c01bb0245006ec090401bb0551006ec13b401bb0143006ec02ec01bb0155006ec1c9c01bb065f006ec163c106100d382838034e0bee00d3806f8034e044e00d384798034e091e00d3816f8034e016a00d383828034e0e0200d380848034e0fae00d381de8034e02aa04c28063c223c018f037f0063c20a4018f00450063c0004018f00050063c1364018f03810063c20bc018f03690063c1bbc018f00670063c141c018f00df0063c23cc018f07150063c089c018f00110063c006c018f00d70063c202c018f00b30063c0e14018f05130063c10ac018f050f0063c1dc4018f048f0063c031c01a705f70069c034c01bb02df006ec02d401bb0705006ec1c0401bb0109006ec1f5c01bb03bd006ec0554098500d384478034e008a00d381c08034e0dde00d382838034e11e600d380008034e0e2a00d3806b8034e016600d381c28034e0a2600d382158034e0a1e00d381138034e091e00d381b98034e06ea00d382448034e103a00d383c68034e10de00d3841e8034e110600d384248034e086a00d382a88034e03e200d380a18034e10ba00d380a48034e02aa00d380038034e0cbe02f88063c223c018f082f0063c0da4018f07150063c0044018f00d70063c0e04018f06ef0063c202c018f00b30063c0dfc018f08290063c0e14018f05130063c10ac018f050f0063c0014018f04d90063c13a4018f08190063c034c018f05b30063c031c01bb0489006ec21bc01bb083d006ec212401bb0243006ec090401bb021d006ec2314047500c782d68031e070200c783778031e0a0e00c7806f8031e070a00c782898031e0ee200c7838a8031e091e00c781b98031e06ea00c7816f8031e0c0e00c7806380376000e00dd805c80376017e00dd808680376029200dd83fc81a52018f05ad0063c123c018f065d0063c1ff4018d) (ReplayFast.packedGroup 3 0x5208051c0be4014708f30051c171c014705f30051c17c4014702eb0051c089c0147048f0051c170c014706bd0051c234c014700350051c0acc014702f70051c072c014701b50051c128c014705df0051c17740ced0067817c8019e02ba006782158019e05c6006781738019e0bea006782f98019e0be2006781758019e0aea006781698019e018a006783a28019e053e006780728019e0f5a006781638019e014e006783c68019e0596006780608019e04da006781788019e05ae006782938019e006a0067801b8019e05ee0067817d8019e10aa006780c98019e101a006780cb8019e030a006780dd8071a003702e7000dc17cc003702eb000dc011400370001000dc0014003704d9000dc23cc0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67826c8019e06fe006780088019e0816006784158019e0702006784178019e06d2006783778019e0a0e0067806c8019e0252006784798019e05d6006783678019e029a006780aa8019e070e006782898019e0036006782a68019e0232006782878019e0ee2006781138019e06e20067841b8019e0146006783528019e018a006780338029e11d6) (ReplayFast.packedGroup 0 0x6784478019e06de0067828d8019e008a006780008019e000a))))
def a13 : List (Nat × Nat) := [(8,0x6b1072035815c005), (13,0x35884041c80ae03e81e40d6005), (51,0x35884041fc0ec07202b812007d03c80b0020005), (89,0x2020e406782b4122010), (102,0x80839019e0910160070020005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d90053c0dfc014f00110053c102c014f082b0053c0364014f08f30053c171c014f001b0053c0e1c014f05130053c1dc4014f02270053c123c014f03730053c0dd4014f01490053c0534014f015d0053c058c014f00070053c029c019302d30064c02ec019305050064c04a4019307450064c0314019304ab0064c23ac019300c10064c031c019300af0064c240c019308830064c23c405f100c782fc8031e0b8e00c782cd8031e027a00c780908031e0b320676805dc0dd401770373005dc123c017708f3005dc089c01770149005dc001c01770155005dc171c01770045005dc000401770005005dc136401770381005dc20bc01770369005dc0dfc01770011005dc102c0177082b005dc0e1c01770513005dc1dc401770751005dc1d4c017702b7005dc18b40177062f005dc19f4017702f7005dc0be401770035047e4029e111e00a781ba8029e06e600a782478029e029200a780038029e029e00a783c68029e103a00a781c08029e06d200a783778029e09d200a784118029e014600a78053802ee0a9605048003c0a84000f058100034029e111e00a780a68029e029e00a780518029e108600a7840a8029e117e00a784068029e059e00a781fd8029e044a00a784758029e10ba02f28033c223c00cf00450033c0e0400cf082f0033c0da400cf06ef0033c141c00cf05f90033c000400cf00050033c136400cf037f0033c004400cf040b0033c20ac00cf00d90033c23cc00cf05c70033c006c00cf03870033c144c00cf07710033c089c00cf048f0033c0b7c00cf05c30033c019c014f06cf0053c053c014f01550053c0534014f015f0053c0584014f01630053c234c014f02b30053c029c0177054d005dc23f4017703bd005dc042c01770669005dc1a44017700f1005dc0b1c017700b5005dc13a401770823005dc028c01770843005dc152c01770815005dc203401770505005dc0b3c01770225005dc101c01770405005dc23ac017705e1005dc0c340177030f005dc0c2c017701b5039f4029e111e00a782e18029e05be00a782fc8029e05c600a7806c8029e070200a781b48029e070e00a782898029e0ee200a783778029e023200a780768029e0d4600a7825e8029e058e00a7805a8029e09d200a784118029e11ca00a780518029e108600a782a58029e046e00a7840a8029e101a00a782828029e059600a781678029e044a00a784758029e024600a782e680c12014705ad0051c16c40147065d0051c0bcc0147001d039e4019e111e006782e18019e0702006781b48019e0dde006782838019e0bf20067806c8019e0b8e006781c38019e0a26006783b88019e091e006781d18019e0736006780948019e025a006782828019e0a9a006780768019e0ece006783618019e0f5a006780a78019e02be006782748019e0e7a0067825e8019e1032006784118019e0cba054a800dc01140037037f000dc00440037040b000dc20ac00370387000dc144c00370001000dc0014003704d9000dc0e040037082f000dc0da4003706ef000dc23cc003702eb000dc17cc0037001b0033c141400cf07510033c169c00cf05e70033c18ec00cf07550033c141c00cf04e90033c13b400cf05c70033c036400cf00670051c1ebc014706c30051c04b40a99006784798019e008a006781c08019e105e006781b48019e0dde0067800d8019e0a0a006782d38019e0a0e006782e38019e0002006780028019e09b2006782f38019e09d2006782f98019e0022006783a88019e0eaa0067805a8019e0b860067831d8019e09da006781758019e06fe006782058019e1056006781c38019e0a26006783b88019e091e006780aa8019e02be006784698019e0212006783518019e077a054c800dc0bac0037037f000dc00440037040b000dc20ac00370045000dc000400370005000dc136400370381000dc20bc00370369000dc1bbc00370227000dc23cc0037001b0033c13b400cf05a90033c17a400cf05eb0033c141c00cf07550033c13a400cf00d90033c04a400cf06cf0033c02d400cf015d03a24006e05d6001b80228006e0002001b80028006e09b2001b84798006e0702001b84178006e06d2001b81bf8006e0022001b82058006e1056001b81c38006e0a26001b83b88006e0dde001b81138006e0036006782a68019e014e006782838019e01460067806c8019e0252006783678019e02be00678033802ee0b8606648033c011400cf00010033c001400cf04d90033c0dfc00cf00110033c102c00cf082b0033c0e0400cf082f0033c0da400cf06ef0033c23cc00cf02270033c0e1c00cf05130033c1dc400cf001b0033c153400cf00a70033c141c00cf00d90033c04a400cf02eb0033c1b3c00cf01630033c057400cf00a30033c143c00cf02e70033c1c5400cf04890033c1a9400cf05ed0033c031400cf07dd0033c12fc00cf013b0033c166c00cf0067005dc033401770255017c4029e06d200a7838a8029e05d200a782cf8029e0b4600a783aa8029e09d200a782e18029e016a00a7834e8029e022e07448051c0b6c014700450051c0dfc014700110051c102c0147082b0051c0e1c014705130051c20bc014703690051c0e040147001b0051c143c014702eb0051c0004014700050051c1364014708f30051c1dc4014706ef0051c089c0147048f0051c0dcc014703750051c141c014700d90051c04a4014706cf0051c05240147015d0051c058c014700a30053c019c014f02a10053c1604000d006784478019e008a006780008019e000a0067826c8019e06fe006780088019e0816006784158019e0702006784178019e06d2006783778019e0a0e0067806c8019e0252006784798019e05d6006783678019e029e006782f98019e0bde006781138019e06e2006780338029e10b200a780598029e019a00a7841981d0a014701290051c171c014702e70051c0bac014703870051c0da4014707150051c0e04014705990051c166c014700f70051c19dc014704890051c1a94014705ed0051c0314014700e50051c04840279) (ReplayFast.packedGroup 3 0xa78053803260eaa00c982e1803260e0600c9833e8032609d200c980358032600ca00c9840c80326104600c9839e80326000e00c9832e8152a014f048f0053c0de4014f03730053c0dd4014f078d0053c1d44014f088b0053c0adc014f062f0053c19f4014f00650053c01b4014f00070053c00fc05ed006780228019e0002006780028019e09b2006781bf8019e0022006782058019e1056006781c08019e105e006781b48019e0dde006782838019e01b2006784798019e0b8e006781c38019e0a26006782fc8019e00ce00a783678029e0d8600a780968153200cf082f0033c0da400cf07150033c011400cf00670053c1224014f03810053c1bbc014f05070053c17e4014f00010053c0014014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5890064c17dc019304890064c1414019304e90064c2104019307510064c208c0193021902da4029e111e00a781c08029e06d200a783778029e0a0e00a7806c8029e0b8e00a781c38029e0a2600a783b88029e091e00a781b98029e06ea00a783678029e028600a781d18029e025200a780968029e0a0a00a782a68029e076e00a781d58029e076a) (ReplayFast.packedGroup 1 0x193088f0064c0e04019303690064c1bbc019307150064c207c019304fb0064c181c0193))))
def a14 : List (Nat × Nat) := [(3,0x44005e0200088038018008), (13,0x6b1080839015c005), (51,0xd620fe07202b80f2005), (81,0x23c0e105081780b604f0178080020005), (83,0x1bbc2fc10007f03e41e40e406b833c10005b02780bc040005), (93,0x35885fc1fa0f107202b80fe005), (99,0x2f80fe07e01fc0fa07a03c81b80bc05c02c80bc05a020), (100,0xdde0f907903901ae0cf04081fc0e4005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f800d8007e00be001f80198007e09e6001f80da806f200370549000dc03f409110011827b8004609ea001181bc8004606e6001181ba800460eb6001183cd800460f2e0011827c8004609c60011822780046088a0011804d800460cc20011815a8004609c2001180e580046036a00118279800460066001182c880102000b088f0002c0004000b00450002c089c000b08f30002c0e04000b037f0002c20bc000b03690002c1bbc000b00050008c136400230011000dc102c0037082b000dc0e1c00370513000dc006c003f0067000fc2084003f00af000fc0b4c003f00cf000fc02b4003f05ff000fc182c003f0797000fc1e94003f08dd000fc10ac003f0805000fc0b84003f0417000fc09d4003f050b000fc1414003f04ed000fc0314003f001f0040c1604010300b702374007e018a001f82ff8007e10c6001f80678007e0f36001f83ad8007e06ea001f817d8007e05fa001f82e58007e006e001f82e78007e0102001f82dd8007e0f42001f81798007e058e001f800f81b22010302fb0040c029c010302f50040c0324010306110040c020c010302f10040c0024010100ad8447802b6008a00ad8000802b6000a00ad826c802b606fe00ad8008802b6081600ad8415802b611e600ad8113802b6105e00ad800d802b600ce00ad8057802b6019e00ad83cd802b60eb600ad81c0802b606d200ad81c3802b60a2600ad83b8802b6091e00ad81b7802b606e200ad81ba802b60f3e00ad80568037601ba00df817a8037e0a3600df817d8037e05fa00df80648037e0b8a00df82778037e00d600df83c78037e0e6a00df82788037e106600df806f80396110600e583aa803960b8600e583f180396099600e5801b8153201bf048f006fc0adc01bf0645006fc132c01bf0033017b40376111e00dd8410803760f1200dd806d803760bfa00dd83d280376082e0862806dc223c01b70817006dc1e4401b708f1006dc216c01b700d9006dc203401b701e3006dc1e5401b7085d006dc0f84098900d98447803660f2200d980bb8036607fa00d983bd8036603d6020e8069c223c01a7085b0069c0b7c01a708610069c20ec01a70409040640326091e00c9817a803260de202fc805dc1d44017707d3005dc17f40f2d00ad8022802b6000200ad8002802b609b200ad81bf802b6002200ad8205802b6105600ad8479802b6044e00ad8417802b6003600ad8033802b6015e00ad8067802b60f3600ad83ad802b6070200ad81b4802b6070e00ad8289802b60ee200ad8377802b6091e00ad81b9802b606ea00ad8150802b60b0200ad8231802b6016e00ad8016802b600ca00ad8056802ee01ce00bb83a2802ee0a0a00bb805d80326073a00c981cc803260e7a00c9805580326063a00c98412803260b9600c9803080326094200c98026815320177088f005dc208401770381005dc1bbc01770715005dc1eb401770469005dc1224017708dd005dc1f4c017705fd03cb402be111e00af83cd802be104200af83c4802be05d200af81c0802be06d200af81c3802be0a2600af83b8802be081600af8377802be0e2a00af81b9802be06ea00af8274802be103200af8051802be09da00af8057802ee0f3e00bb82a5802ee108600bb811b802ee102a00bb845f802ee101a00bb8209802ee044a00bb8202802ee07f600bb814c802ee0fce00bb842e802ee10f600bb8215802ee014e00bb816f802ee0b8600bb805c802ee0a1600bb8231802ee021a06a28057c223c015f07890057c2084015f08190057c028c015f04ed0057c2394015f079b0057c1d6c015f03770057c0dcc015f03750057c17fc015f05ad0057c16bc015f05b10057c1e5c015f07ef0057c1e94015f05050057c104c015f023b0057c0b3c015f00a70057c1604015f04630057c0064015f002b0057c23ac015f03050057c0c44015f03090057c1734015f0009000b4029e05ea00a7817e8029e05e600a7806d80652014702e90051c09d4014702190051c0a64014705ff023e4019e111e0067800d8019e06fe006780088019e0816006784158019e070e006780228019e0002006780028019e09b2006781c08019e105e006781b48019e0dde006781138019e11e6006782478019e06e6006781ba8019e0a0e0067806c8019e00ce00a382768028e019200a380538028e029e00a380a48028e000e00a380578028e09d200a3840c8028e104600a3810c8028e014600bb8266808f2015f00450057c0e04015f082f0057c0da4015f06ef0057c02ec015f05050057c0dd4015f03730057c123c015f08f30057c089c015f00010057c0014015f04d90057c0044015f037f0057c102c015f082b0057c006c015f00670057c13b4015f03870057c141c015f00c90057c029c015f01490057c001c015f015d0057c0554015f05c70057c144c015f07710057c1c54015f07450057c02d4015f04890057c1e34015f088b0057c02bc01a702d50069c1df401a700cd0069c0adc01a7062f0069c132c01a70035017b40336107200cd842b82032015f082f0057c0da4015f07150057c0114015f00010057c0014015f04d90057c23cc015f02270057c0044015f037f0057c102c015f082b0057c006c015f03810057c1bbc015f00670057c13b4015f03870057c141c015f00c90057c029c015f015d0057c02ec015f05050057c1d14015f00b50057c1224015f01550057c171c015f05130057c142c015f08fd0057c0904015f00af0437402ee06ea00bb81b9802ee091e00bb8479802ee044e00bb8022802ee000200bb8417802ee000a00bb826c802ee002200bb81bf802ee081600bb8415802ee003600bb81c0802ee06d200bb8377802ee00ce00bb8276802ee070e00bb8283802ee019200bb8053802ee029200bb8003802ee02be00bb80aa802ee029e00bb806c802ee0b8e00bb8289802ee0ee200bb838a802ee017600cd83aa803360b8600cd846980336099600cd80668034e016a00d3834a8034e021200d381d78034e077a054c8066c223c019b04e90066c2064019b08230066c028c0a95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3790020c0dd4008307a50020c224c008302790020c0a34008304f90020c138c008306610020c00cc0083009b0020c1384008304f30020c1904008301b500de4007e111e001f81ba8007e06e6001f82478007e11e6001f81138007e000e001f80398007e00ca001f802c8007e0086001f82c08007e008a001f80008007e1042001f80028007e06ce001f82398007e09ba001f827b8007e09ea001f84448007e06f6001f81be8007e09ae001f81bc8007e0ae6001f82fa8007e0bfe001f83048007e0c16001f83d28007e1126001f80088007e1016001f82468007e051a001f83be8007e09c6001f82198007e0f56001f813c8007e087e001f82e48007e0136001f84378007e09f2001f83308007e09c2) (ReplayFast.packedGroup 2 0x83088f0020c10ac008308210020c019c008307970020c01041015006781578019e09ee0067827a8019e06f2006781ba8019e0ade006782d28019e0b56006782718019e09f20067804d8019e0cc2006780198019e09c2006782798019e036a01bc8020c223c008302af0020c2084008304f70020c13d40083))))
def a15 : List (Nat × Nat) := [(2,0x358839015c005), (8,0x64809a04b025010007f83ec1c80de06b833c17c0bc05800c005e005), (13,0x1c5c1e40f0037813c05e005), (15,0x1fe0e40570284022005), (32,0x192026812c08003fc1e40e8073839019e0b001800bc04e005), (51,0x192026812c07f83a017e0b001800bc04e005), (81,0x8003fc1f20ee07083781ae0d0), (93,0x8003fc1fa0f107203781ae0cf), (100,0x11e05d027812005e02d8080020005), (102,0x10007c83c41dc0eb072033c160070), (105,0x2000f207883b81c80cf0580280122010), (108,0x7703781ae0d0067833412208d), (109,0x1dc0e406f035c19e0b0050024402000c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ab004ac21e4012b0509004ac1bcc012b077d004ac1224012b077b004ac0104012b0097004ac1414012b035f028a40136111e004d8166801360022004d82f9801360be2004d81b88013611e6004d8022801360002004d80028013606ce004d82398013609ba004d800f8013600ce004d81ba8013606e6004d824780136044e004d80038013600ca004d802c801360056004d82c0801361042004d83c48013609ee004d827a8013609e2004d81bd8013606fa004d826b8013606f2004d81bb8013600c2004d815980136009a0095826c802560f560095843c802560de6009583be8025603e6009583bd8025605b20095814480256049e0095802080256080a0095804d8025609be0095810d80256011a04e28026c223c009b03750026c0dcc009b048f0026c23cc009b02270026c001c009b00650026c0dc4009b00450026c0004009b00050026c0d9c009b04730026c1374009b001f0026c019c009b05810026c0184009b02b30026c0abc009b00110026c16a4009b059f0026c17cc009b05f10026c17bc009b02eb0026c15d4009b010d0026c00ac009b00950026c2084009b07890026c13dc009b08890026c029c009b00ad0026c138c009b004d0057c02bc018b00810062c00d4018b05550062c1224018b00b90062c22b4018b04ed0062c0d6c0a29008181ba8020606f200818479802060b02008181b980206091e0081811380206000e0081802c80206000a008181b38020608e60081826e8020609ee0081827a8020601360081827980206036a008180de80206037e008180408031607ee080c8057c223c015f02bd0057c16a4015f059f0057c17bc015f02eb0057c15d4015f02a10057c1e24015f048f0057c0dcc015f03750057c1e2c015f04e10057c075c015f05d70057c0a5c015f02790057c1674015f077d0057c1774015f01fd0057c093c015f03570057c0b6c017d00ad827a802b609e200ad81bb802b606ea00ad8160802b6051a00ad80ed802b603be00ad8153802b6034200ad80e7802b6093200ad8270802b60bb200288053c223c014f02b30053c0abc014f040b0053c0dd4014f03730053c123c014f00070053c0434014f00730053c0164014f002b0053c0ba4014f04f70053c13d4014f04f10053c0ddc014f04f90053c00dc014f00330053c13cc014f00830053c138c014f028d0053c076c014f06630053c077c014f008d0053c0b84014f07830053c137c014f027d0053c06d4014f043300de4020e09ea008382798020e0b02008381bc8020e06ea0083804d8020e009a008383308020e0aaa008382708020e0912008380da8020e0172008380838020e05ae01bc8008c223c002303710008c23cc002300450008c0004002300050008c0d9c002304730008c13740023001f0008c019c002303750008c0dcc0023048f0008c089c002300070008c0194002300590008c1604002308210008c13dc002304f50008c22240023037b0008c0df4002304d70008c0de4002300110041c17f4010707a50041c224c010700430041c138c0107009b0041c18ac010706450041c13cc010700830053c202c014f048d0053c1df4014f07ab0053c09e4014f001b0053c13e4014f0033002f4020e000a008381b38020e08e60083826e8020e09ee0083827a8020e0022008381ba8020e06f2008384798020e0b02008381b98020e091e008381138020e000e0083802c8020e008a008380008020e0bfa008384498020e0086008382718020e0136008383228020e09e6008383158020e06e20083800f8020e00ce008380328020e1112008381bd8020e06fa0083826b8020e0da6008383ad8020e00360083827c8020e0066005e8021c223c0087028d0021c1e6c1015001184478004606e20011847980046008a0011800080046000a001181b38004608e60011826e80046003e001180338004606ea001181b980046091e0011811380046000e001180328004600b2001182c08004610420011827b8004609ea00118278800461112001181bd8004606fa0011826b8004606f2001181b78004606d600118021800460022008383b18020e0036008384418020e0136008382718020e0e66008383cd8202a00cf088f0033c13dc00cf04f50033c13c400cf05c50033c172400cf05530033c138c00cf079d04804010e111e004384108010e0f120043827b8010e09ea0043826c8010e0f56004383698010e10f2004383798010e0efa004384058010e0ef6004384038010e091a004382718010e0bf60043804d8010602fa04868008c223c002303750008c0dcc0023048f0008c23cc002302270008c001c002300730008c0164002300430008c1604002300450008c0004002308210008c1e24002300050008c0d9c002304730008c1374002304f70008c13d4002308890008c0de4002300410008c1df4002308070008c138c0023009b0008c220c0023001b0008c019c002308930008c1a640023080b0008c1d6c002300110041c13e4010706190041c198409c1006781ba8019e06f2006784798019e0b02006781b98019e091e006781138019e000e0067802c8019e000a006781b38019e08e60067826e8019e09ee0067827a8019e0136006782e48019e055e006780398019e0ade006782fd8019e0b56006780338020e09f2008383308020e0066008382708020e09e6008380da8020e037e008380408020e07ee080c8020c223c008303750020c0dcc0083048f0020c23cc008302270020c001c008300730020c0164008305810020c0114008300010020c2084008307890020c0ba4008300050020c0d9c008304730020c1374008304f70020c13d4008308890020c0de4008300410041c10cc010702990041c17ec010705a50041c16ac010704e30041c13e40107009b0041c1984010700330041c1384010704f30041c06d4010702470041c2034010708830041c006c010702c50040c0dd4010303730040c123c010308f30040c089c010300070040c0194010305810040c0184010302b30040c1cd4010306af0040c10240395) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d827b8013609ea004d8278801361112004d81bd8013606fa004d826b8013606f2004d81b78013606ee004d81b580136059a004d80268018e0ec6006380318025600360095815980256077e0095826c802560f560095843c802560de6009583be8025603e6009583bd80256051200958127802560082009582028025601360095826f802560436009580468138a009b088f0026c0044009b05a70026c167c009b05f30026c17c4009b03750026c0dcc009b048f0026c23cc009b02270026c001c009b00590026c1604009b00050026c0d9c009b04730026c1374009b04f70026c13d4009b00010026c0114009b08890026c0dec009b037d0026c135c009b004d004ac006c012b03b3004ac1364012b) (ReplayFast.packedGroup 2 0x2b8447800ae0022002b82cf800ae0be6002b82f8800ae06e2002b8479800ae008a002b8000800ae000a002b81b3800ae08e6002b826e800ae003e002b8033800ae06ea002b81b9800ae091e002b8113800ae000e002b8032800ae00b2002b8015801360b02004d8410801360f12))))
def a16 : List (Nat × Nat) := [(8,0x2000ff07202b8022005), (21,0x1fe0e406d82b8022005), (32,0x1d60cd05e02c015a08b), (33,0x4001fe0fb079039019e0bb), (51,0x19201e40cf05000fc05e022), (64,0xe405e02e016a0b005702980dc03e01d80a0022005), (65,0x71731005c026812c07903c01700b005302000dc06602780ec06e02f01580a0022005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780198011e0a3e004784788011e0b7a004781118011e0c3601a88019c0acc006708f30019c1714006704f70019c13d4006702270019c123c006703790019c0dd4006701950019c138c006701c10019c137c006705990019c193c006700610019c01bc00ad001f84478007e103e001f81c08007e1162001f82e28007e1016001f81668007e09ee001f827a8007e09e2001f82478007e06fe001f81be8007e06f2001f81b78007e06e2001f81bb8007e06e6001f80b48007e07a2001f81e78007e02ce001f82798007e092e001f82c68007e0b26001f800b8007e09fe001f826a8007e06d2001f83aa8007e0c0e001f800f800ce0efa00338221800ce040200338167800ce043a00338274800ce016a0033837081eb2003f06ef000fc0b34003f02d5000fc10dc003f001f0019c0b94006704d30019c086c0067022102824005e0fea001780058005e005e0016800fc13dc003f04f5000fc13cc003f058d000fc1bbc003f0755000fc141c003f01ad000fc05440e2d001b84478006e06e2001b827b8006e09ea001b82788006e0f1e001b82778006e0542001b81b78006e10da001b83c88006e102e001b83b78006e1016001b81048006e0f1a001b840f8006e0702001b81be8006e06f2001b81bb8006e06e6001b81538006e0842001b81008006e0886001b83be8006e0876001b821b8006e0036001f83bd8007e02d2001f81e78007e02ce001f82798007e0186001f842f8007e092e001f82c68007e0aa6001f84588007e0e7a001f80178007e008e001f80098007e002e001f81c68007e09fe001f81b48007e0dde001f80d681d52003704f7000dc13d4003704f1000dc207c00370381000dc0dc4003708a3000dc069c0037019f000dc22c4003704e3000dc065409310019844780066102e001983c88006606f6001981be8006609ae001981b68006609b2001983d5800660da60019843c800660de6001983be800661016001980f8800660ef6001980bb800660032001b81068006e0886001b82268006e0402001b8210805c200330177000cc0df40033036d000cc10940033041b000cc249c00330447010040046111e001181b880046000a001181b38004608e60011826e8004609ee0011827a8004609e2001183c78004609de0011800080046008a001181bd8004606fa0011826b8004606de001183c480046104200118008800660a36001983c880066102e0019800c8006e0da6001b843c8006e041a001b80f88202a0033088f000cc0dc400330005000cc0d9c00330473000cc1374003304f7000cc13d4003304f1000cc1e3c003304ef000cc0dbc00330011000cc146c00330227000cc207c00330019000dc138c0037001b000fc16b4003f05bd000fc1834003f0499000fc154c003f0195000fc1cb4003f00d502744006e111e001b800f8006e11e6001b80028006e06ce001b82398006e09ba001b800c8006e09c6001b82e48006e06e2001b827b8006e09ea001b82788006e0f1e001b82778006e06de001b80088006e0a36001b80228006e0002001b83c48006e1112001b81138006e091e001b81bc8006e06e6001b81ba8006e005a001b826f8006e0b32001b80248006e0056001b80308006e0036003383178034a005b088f0016c2114005b06370016c2034005b0183042d400ae111e002b828d800ae00de002b8001800ae0136002b842d800ae108a002b80c182032003f088f000fc0014003f0367000fc11cc003f04dd000fc0064003f04e3000fc0dc4003f04f7000fc13d4003f04f1000fc1e3c003f04ef000fc0dbc003f0011000fc146c003f0001000fc0114003f0889000fc23cc003f048f000fc0de4003f0375000fc167c003f00b3000fc006c003f04df000fc1664003f0735000fc01bc013500198447800660002001981b880066000a001981b38006608e60019826e8006609ee0019827a8006609e2001983c78006609de001981b78006600220019828d800660f2200198022800661042001983c48006611120019847980066091e001981bc8006606ea00198160800660b4a0019843e8006609320019800c8007e1016001f83998007e051a001f800d8007e1126001f82f88007e0be6001f82fa8007e0166001f80338007e09be001f82cc8007e0c9e001f800f800ae03b6002b8159800ae00c2002b80378015a003f088f000fc205c003f01a7000fc10a4003f077b000fc248410b9001983cd800660be6001982fa8036a0023088f0008c0014002303670008c11cc002304dd0008c0004002300450008c2224002305010008c089c002308f30008c0dec0023037d0008c135c0023081f0008c123c002303710008c0dcc002303750008c1604002300070008c00b4002300650008c039c0023010d0008c007c002300670008c0044003302eb000cc17bc003305f1000cc167c003305a7000cc168c0033002b000cc202c003306d3000cc006c0033005f000cc0184003302af000cc0acc003300190019c018c0067004d0019c0ef4006707f70019c1d54006706e90019c0d34006703690019c02dc00670745027e40066111e001981ba8006606e6001982478006611e60019811380066000e00198032800660b02001981b880066008a0019800080066000a001981b38006608e60019826e80066003e0019803380066111200198008800660b3e001981bd8006606fa0019826b80066005600198405800660da60019800d8006600be001981578006600c2001982f9800660be2001982f78006605d6001982ba80066021a001980398006600b20019800c800ce09ee0033827a800ce09e2003381bb800ce09c6003380198020e09f20083813d8020e03ae0083825b8020e0f16008381518020e0326008380408020e092e008382c98005a006702af0019c006c006700370019c00cc0105006381608018e0516006383c98018e03b6006381538018e0e7a006383968018e01aa04e88026c1e24009b08890026c1df4009b050d0026c0b54009b02770026c07a4009b04890026c08fc009b00b90026c0b5c020d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4782868011e09120047807b8011e0e2e0364800fc223c003f080b000fc0b34003f04f1000fc207c003f048f000fc0e04003f0377000fc0dcc003f0189000fc05a4003f0167000fc230c003f04f3000fc125c003f0593000fc005c003f04ff000fc1354003f04e9000fc17dc0ced001b84478006e008a001b84058006e0002001b80028006e0032001b81048006e0e46001b83c68006e05ba001b840b8006e0f22001b81508006e0022001b81b88006e06ce001b82398006e09ba001b827b8006e09ea001b82788006e0f1e001b82778006e044e001b84798006e103e001b81c08006e06de001b81b68006e0ede001b84368006e0036001f837b8007e0aa6001f84588007e003e004783bd8011e02e2) (ReplayFast.packedGroup 2 0x7e111e001f840f8007e0702001f84588007e0b8a001f826f8007e0b32001f84058007e05ba001f84448007e091e001f81bc8007e06d6001f81ba8007e05ca001f82248007e050e001f83be8007e0876001f800f8011e02ca004781518011e11360047802e8011e029e004780298011e0a9e))))
def a17 : List (Nat × Nat) := [(8,0x7f839015c005), (11,0x13005701f00e004001f00c805001c008), (12,0x1ac01e40e4067824409c005), (13,0x7783901ac0cd0570244118005), (15,0x2fc03f81f60f207803bc1c80de06b03401900c605d82b012208e046821c09e03c017808003e005), (21,0x2fc15f825e0e4067828007603001780900400120080038018008), (22,0x1c80cf0568280122010), (25,0x64805702ac11606e02f007c03a005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8890024c123c0093073d0024c1d0c0093039d0024c147c009308f10024c21ac009305bd0024c23ec009304df0024c0d4c009306050024c02d4009307ad0024c1b64009300870024c03d40aa9001b84478006e103e001b81c08006e008a001b80008006e000a001b800c8006e0022001b816e8006e059a001b84058006e003e001b84588006e11e6001b82e28006e0556001b81c38006e0a26001b80078006e101a001b81508006e06ce001b82398006e09ba001b827b8006e09ea001b82788006e044e001b827d8006e091e001b83038006e0dca001b80098006e11e2001b84358006e0b7a001b831c8006e11f6001b826f8006e09e6001b800d801260e7a004981ce801260746004983d6801260e2e0049835e8012609d6004980aa80126006a08fc800dc181c003705c3000dc01ac0037014f000dc1c5c00370143000dc0e6c003707ff000dc1eb409d5001381b88004e0932001383a18004e0062001380a78004e090207168007c223c001f00010007c1c8c001f00450007c1e34001f02dd0007c0014001f00190007c205c001f07910007c0a84001f00110007c0d9c001f04730007c1374001f04f70007c13d4001f04f10007c089c001f08f30007c207c001f03810007c0dc4001f001b0007c102c001f02c90007c007c001f02ab0007c1714001f08b10007c003c002704df0009c02cc0027002d0009c18dc002706590009c2244002705730009c16b4002704990009c125c002701950009c138c002700a50009c1df4002704370009c10c4002700130024c1d0c0093002f0024c00c40093014f0024c23bc009304810024c1c4c0093071701a64004e103e001381c08004e09fa0013826a8004e06d2001382748004e0e2a001383778004e0eaa001382fb8004e016a0013806b8004e0dc2001382358004e05960013806081f6a001f081f0007c0e04001f00450007c0004001f00050007c0064001f00110007c0b74001f001b0007c007c001f08b10007c23cc001f05c50007c0b24001f040b0007c1e34001f03710007c0d9c001f04730007c1374001f04f70007c13d4001f04f10007c1e3c001f02270007c123c001f02b50007c1664001f002b0007c138c001f00490007c017c001f00610007c197c001f02b30007c004c001f04fd0007c1354001f03690007c1bbc001f07550007c181c001f00530007c1cf4001f089b0007c0a9c001f000f0031c0f2400c700910031c054c00c701570031c025c00c7035f0031c00dc00c706770031c193c00c7051f0031c16f400c701810031c08a40e3d00378151800de055e0037815f800de0c8e0037803d800de00e20037827c800de039e003782dc80762001f02a30007c0a9c001f081f0007c0e04001f04d50007c138c001f05990007c0b74001f04f70007c0dfc001f036f0007c0dc4001f036b0007c144c001f05430007c14bc001f004d0007c143c001f03b70007c00dc001f000f0031c193c00c704490031c050c00c704f90031c200400c701590031c073c00c7059d0031c175409c1005381bf8014e06de0053802e8014e029e0053804b8014e0cf60053838b8014e0a6e00468009c223c002702af0009c138c0027081f0009c0e04002708b10009c1714002702090009c1c8c0027078d0009c0b74002707910009c0a84002703710009c13dc002704f50009c13c40027078f0009c2224002704fb0009c0ddc002703730009c0db4002703870009c144c002700530009c1cf40027002f0009c00c4002700e90009c0164002708f10009c2254002707650009c17f4002706390009c219c0027077b0009c13cc002701670009c0f3c002700350009c22e4002704970009c15540027054d0009c004c00c704890031c145400c703690031c13ac00c705070031c17dc00c707ad0031c053c0e49005981bb8016606ea0059824c801660c9e0028802bc122400af0515002bc025c0a09005381538014e003a0053828f8014e11e2005382de8014e03020053838f8014e0b7e005382fe8014e0452005380ed8014e0892045c8024c207c009303810024c22c4009305c50024c0aac009307230024c1e34009302dd0024c0dc4009304f10024c1e3c009308890024c14040093037f0024c0de40093036f0024c0dd40093006b0024c01bc009301550024c1cf4009302a70024c012400a7051f0029c23c400a701810029c219c00a706570029c013400a703a30029c015c00a705bd0029c1c7c00a7022900294015e0b320057815a8015e012e005781ac8015e0b1206ce8029c0d9400a706e90029c1ebc06a1004d81538013606fe004d81b78013606da004d82988008a009301550024c01bc0093006b0024c1664009302b50024c193c009307430024c014c0093054f0024c13f4009304d50024c0da40093067b0024c1d54009305370024c03dc009307170023c0b940269002b8479800ae0b32002b815a800ae091e002b81bc800ae06ea002b839a800ae00de009a800fc0a84003f0371000fc0014003f0367000fc11cc003f04dd000fc13dc003f04f5000fc13c4003f078f000fc13bc003f0001000fc089c003f08f3000fc123c003f0379000fc0dbc003f0373000fc0dd4003f0553000fc1834003f0793000fc00b4003f04df000fc1664003f002b039a4006e111e001b81f48006e008a001b80008006e000a001b800c8006e0412001b83918006e0416001b83c68006e05ba001b840b8006e0f22001b81508006e0022001b81b88006e06ce001b82398006e09ba001b827b8006e09ea001b82788006e0f1e001b82778006e044e001b84798006e091e001b81bc8006e06de001b81b98006e06ea001b800d8007e0306001f80c08007e080e001f80bb8007e09be001f824c8007e0ef6001f82cc8007e003e004782a98011e0c1a004784808011e09c60047801581cd2003f088f000fc13dc003f04f5000fc137c003f064f000fc202c003f02cd000fc13c4003f081f000fc0e04003f0377000fc0dd4003f08b1000fc0654003f04e3000fc007c008f021b0023c0a9c008f008d0023c00c40e79) (ReplayFast.packedGroup 4 0x14c223c005300450014c00040053078d0014c2224005305010014c0e1c0053001b0014c145c005300110014c0d64005304890014c207c005303810014c0014005300190014c0b74005302cd0014c202c0053001f0014c22c4005308f30014c1714005303670014c11cc005304dd0014c13dc005304f50014c13c4005302270014c123c0053006b0014c0074005308f10014c014c005302b7033e40076029e001d80188007606ee001d81ba800760932001d800e800a6090200298014801260c9207d6800dc223c003708f3000dc0b7400370045000dc0b340037080b000dc007c003705c5000dc0e1c0037000f000dc203400370001000dc1e3400370005000dc006400370011000dc0d9c00370473000dc1374003704f7000dc13d4003704f1000dc089c0037081f000dc13ec0037048f000dc0e04003705c3000dc006c009305070024c1bbc009305150024c012400c700310031c01ac00c7005f0031c014c00c704990031c236400c704eb0031c211c10d1005384478014e001e005384068014e05ba005381508014e000a005381b38014e08e60053826e8014e09ee0053827a8014e0002005384448014e11e6005382478014e11e2005384358014e0c720053826f8014e09e60053832f8014e006a05548024c223c009303870024c141c009305150024c207c009303810024c22c4009305c50024c0aac009302a10024c0dc4009304f10024c1e3c0093))
def a18 : List (Nat × Nat) := [(7,0x1de0e406682b8122005), (9,0x5d007f027813807f03881780b604f01f00bc040005), (13,0x3bc1c80ae04881c40b6005), (14,0x3b5974023e0fe04e01b80bc05b01f008003e005), (15,0x3901ae0ae04881b803c005), (20,0x47c1de0e405702440b6005), (21,0xbf00ae03700ec05a005), (27,0x32404d017607301c809c02e005), (35,0x5e80f807b03901a80b403a), (38,0x1c80b405601d0070036005), (41,0xe8012e077839015c09d04880f804e005), (43,0xe825f809603f01e40f005601c8060005), (44,0x174023809c0168080034005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9816e800260012000d82a9800360c1a000d848080036005a000d827180036005604de8004c223c0013001b0004c003c0013080d0004c0114001300010004c1e34001302dd0004c205c001307910004c0a84001300050004c0d9c001304730004c1374001304f70004c13d4001304f10004c2224001302270004c23cc0013081f0004c123c001305c50004c0024001b002f0006c01ac001b000d000ac1224002b0755000ac0da4002b04a7000ac002c002b002d000ac1cdc002b04df000ac13cc002b0599000ac197c002b005f000ac00d40aa9000b840f8002e09f6000b81bb8002e06e6000b82d68002e0c1e000b82758002e092e000b805e8002e001600148006c0024001b00e90006c01ac001b005d0006c23cc001b05c50006c006c001b000f0006c2034001b00450006c0004001b00050006c0064001b02090006c1e34001b02dd0006c0044001b03670006c11cc001b04dd0006c13dc001b04f50006c13c4001b08890006c207c001b04fb0006c123c001b03810006c0de4001b03750006c170c001b005f0006c0034003f0507000fc1354003f0361000fc1bbc003f0515000fc014c003f0499000fc007c005305ad0014c183c005304eb0014c125c005300b5045a4007e111e001f840b8007e0f22001f81508007e005a001f839b8007e09be001f82798007e0c9e001f82a78007e006a05548006c170c001b014f0006c02c4001b006b0006c0174001b081f0006c0e04001b08b10006c1714001b02a10006c2224001b04fb0006c123c001b037f0006c0df4001b036f0006c0dc4001b036d0006c19ec001b06070006c1c5c001b05130006c1ff4001b01430006c1ffc001b03b70006c0da4001b05550006c14f4001b05430006c13f4001b03830006c0e4c001b00ab0006c02d4001b04eb0006c22cc001b05ad0006c00b400ad0009844780026103e000981c080026008a0009800080026000a0009800c800260022000984588002611e6000982e28002600360009800780026101a00098105800260f1a0009816e80026102e000983c8800260542000981b88002606ce000982398002609ba0009827b8002609ea00098278800260f1e0009811380026091e000981bd8002606ea0009839e800261136000981538002605460009800f800260932000980ca8002609c60009800680026094e0009826a8002606d200098377800260eaa000982e1800260c0e000980148002611be0009824b8002600120063827c8018e0b72006380328018e00c600738279801ce0e6e007380b7801ce0b5a0073845b801ce09d200738370801ce01c600738165801ce0182007380f7801ce049604ec8031c164c00c5006582dc801960bb2006580248019609c20065817280196039e00658329801960d7a006581578076200c706070031c170c00c700230031c199c00c703c90031c144c0061004982dc801260586004982ec8012603ba004980e7813820063009f0018c0564006307ff00a1400a6008a00298000800a60f1a0029840f800a60036002981ba800a6091e00298113800a6000a002981b3800a608e60029826e800a606e20029827b800a609ea00298278800a60f1e00298007800a611e6002982e2800a607020029800c800a6002200298458800a611360029839e800a6054e0029800f800a60932002980ca800a6001a00298253800a606d2002983aa800a609aa00298271800a605460029816e800a60bfa0029830d800a60c6e0029831c800a609be00298279800a60c9e00298011800a605ca002980ed800a6089a00298019822ea004706070011c170c004706bd0011c19dc004702af045c40036111e000d8271800360546000d840680036102e000d83c8800360542000d839880036001a0023828e8008e09f20023846f8008e0c1e002380b68008e0ca2002382dc8008e0c360023831b8008e0ede002380cc8008e098a0023841f8008e07be002380e780782003f08f3000fc123c003f0227000fc207c003f0381000fc0114003f0001000fc0014003f0019000fc0044003f08b1000fc226c003f05c5000fc006c003f078d000fc0b74003f0889000fc1404003f04fb000fc23c4003f05bd000fc0adc003f08fb000fc007c004706ef0011c0da4004704eb0011c1cac004704a70011c1454004705170011c0e34004706050011c02d40047046b0011c03ac00470053002f4007e111e001f81b78007e0036001f81138007e008a001f80008007e000a001f800c8007e103e001f81c08007e0022001f84588007e11e6001f839e8007e06da001f81538007e0552001f81b38007e08e6001f826e8007e09ee001f827a8007e05ba001f80078007e101a001f81508007e10d6001f826f8007e0056001f80118007e09c6001f84788007e0c72001f815b8007e0c36001f82fe8007e091e001f844d8007e0546001f82e28007e0f1a001f81bc8007e06e6001f82838007e003e00298244800a60c0e00298014800c602aa003180a8800c611a60031802f800c6056600318157800c603b6003180d6800c608920031821b81df20053037f0014c0dbc0053067b0014c050c0053039702984007e0b7a001f80008007e008a001f84788007e11f6001f815b8007e103e001f81c08007e000a001f800c8007e0022001f84588007e11e6001f82e28007e0036001f816e8007e09f6001f838a8007e06d2001f82758007e094e001f82fb8007e072e001f837d8007e0286001f80aa8014a0037088f000dc011400370001000dc1e34003702dd000dc001400370019000dc004400370371000dc0d9c00370473000dc1374003704f7000dc13d4003704f1000dc1e3c00370889000dc140400370227000dc23cc0037081f000dc13ec0037048f000dc0e0400370387000dc0b340037080b000dc007c003702ab000dc1714003708b1000dc006c005304890014c1d54005303590014c145c005300290018c1cf4006307430018c0e8c0063051f0018c23c4006305bd0018c0adc006308fb0018c13ac006305f70018c1f5c006301550018c014c00bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b81b88006e00ae001b82828006e00ba001b80378006e0226001b80508006e117a001b83fa8006e00be001b81d78150a002b088f000ac141c002b0599000ac0a84002b002d000ac1e44002b036f000ac0dc4002b078f000ac13bc002b0519000ac123c002b0377000ac0dd4002b0489000ac236c002b062f000ac2234002b0885000ac125c002b00d3000ac1414002b0499000ac0bac002b05e9000ac192c002b04ed000ac1734002b0677000ac1674002b08c1000ac04dc002b009900124003e120205528006c0414001b05490006c141c001b0361028a40026111e00098000800260f220009815080026000a000981b38002608e60009826e8002609ee0009827a8002609e2000980228002606e2) (ReplayFast.packedGroup 2 0x25839880096029e07fa800fc141c003f0607000fc1664003f00a103ba4006e0022001b80228006e0a2a001b82838006e0c0e001b816f8006e11e6001b80028006e06ce001b82398006e09ba001b827b8006e09ea001b826f8006e0b32001b82478006e0702001b81bf8006e06de))))
def a19 : List (Nat × Nat) := [(4,0xef07202b8122005), (5,0x7022e8046014209102b808003e005), (6,0x1c5c1fc0f2037813c05e005), (7,0x2e803c819e0bb050023804401e), (10,0x1dace825d007f03c81dc0e40678280122070037017807c02f016808003e005), (13,0xe820fc07202b815807203881b80bc05a01f007c032005), (15,0x3b583f815807103701ac0bc03c01780b401c00c), (17,0x32403f817c0bb04b01fc0f4071037017807c03c01780a404000e), (18,0xfe04001fc0f807203701a80c805e02b80f8074022010007c03200e), (24,0x1d08e0614107f039010007f03d81b80c805e01f00c005e00e), (36,0x31003e81760b704d00f407401d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1582cc8005600ce00158004800560f1e0015811380056091e0015800d800560792001581e3800560e56001581b0800560cea001581b480056029e001580aa8005602ae001580af800560dde0015844d8005600be0015803080056006e0015800a8008e05be002383038008e0cee002383278008e00a20023828f8008e0212002384788008e016a0023847d813a20037088f000dc207c00370381000dc011400370001000dc001400370019000dc004400370371000dc0d9c00370473000dc1374003704f7000dc13d4003704f1000dc1e44003702a1000dc00b4003704df000dc23cc00370889000dc00340037002b000dc138c0037000f000dc22c400370599000dc019c00370009000dc1e3c00370227000dc13ec0037048f000dc0de400370373000dc0dd400370513000dc145400370507000dc0054003702df000dc181c0037001b0011c147c004708f10011c17f4004706390011c23ec004704f30011c007c0047002f0011c00d40047054d0011c00a4004704eb0011c1c5c00470023001dc02d400770155001dc057c00770109001dc014400c100358283800d60c0e003582cc800d6014200358025800d601ea00548017c00d4005f00ef0017c19f4005f006d001f400a60c0e002982a0800a60a9a00298023800a609d600298372800a607360029805a81a32003f02df000fc23cc003f04df000fc1664003f0227000fc123c003f0097000fc03dc003f059b000fc0274003f006f000fc044c003f010b000fc1674003f003b002f4006e111e001b80088006e008a001b828a8006e0a0e001b84798006e044e001b80008006e000a001b81b38006e08e6001b826e8006e09ee001b827a8006e09e2001b80048006e1112001b800c8006e001a001b81b88006e00ce001b81508006e005a001b826f8006e0f22001b80158006e09c6001b80078006e103e001b81c08006e1162001b800a8006e0c0e001b816f8006e0556001b82cc8006e0f1e001b82478006e06ea001b81548006e0c9e001b80098006e003e001b800d800a60a3a0029846f800a611ce002982fe800a609e600298011800a60052002f8023800be012e002f807b800be013a002f8037800be0226002f8085800be0b3a002f801d8017a005308f30014c0e040053037f0014c0dbc005303710014c14dc005305410014c047c00530035037d4008e0e2e00238011800a6029e002981518226a00370375000dc123c003708f3000dc004400370889000dc01140037000d000dc001400370367000dc11cc003704dd000dc13dc003704f5000dc137c0037081f000dc0e04003708b1000dc14540037064f000dc007c00370227000dc13c400370507000dc0aac003702a9000dc004c00370607000dc0b7c0037002b000dc16640037037f000dc0df40037036f000dc0dc40037001b0014c0b9c005300250014c14dc005305350014c150c005300470014c1c5c005306bd0014c05340053015f0014c0ebc005307b10014c1a54005302cf0014c02d40195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x358458800d60b3200358033800d6102e00358113800d609f600358247800d606f2003581ba800d605be00358303800d6006a003782aa800de004600378014800de117a00378083800de0a0a0037805a800de09d600378411800de0bce054a8014c04440053015f0014c1b9c0053089b0014c050c0053039702534008e0756002381d781bea00370607000dc0b7c00370717000dc1af40037015f000dc0ebc02150015844780056103e001581c080056008a0015800080056000a0015800c800560022001581b88005606ce001582398005609ba0015827b8005609ea00158278800560f220015815080056005a0015826f8005611e60015844480056001a001580158005609c600158007800561162) (ReplayFast.packedGroup 0 0xd6001e))))
def a20 : List (Nat × Nat) := [(10,0xe820e40570280122005), (13,0xfe03f81e80e206e036019c0bc04f01f00c005e00e), (15,0xbf00ae05602000fa07103700f8052005), (17,0x2b810007f03701a40ce04f01f00c005e01f), (20,0x6ee36285c41fc08003f81b80bc03e017808003e00e), (23,0x2a00fe071037019c06002f014809001c008), (26,0x3b59d00e2e7023771b14c905d007f03c81c80cf05d82b81580a0049024411c07f03881b80c804f01780b4044005)]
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
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1178 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1178 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1178 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1178 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1178 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1178 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1178 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1178 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1178 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1178 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1178 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1178 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1178 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1178 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1178 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1178 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1178 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1178 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1178 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1178 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1178 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1178 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1178 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1178 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1178 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1178 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1178 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1178 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1178 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1178 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1178 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1178 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1178 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1178 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1178 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1178 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1178 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1178 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1178 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1178 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1178 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1178 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1178 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1178 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1178 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1178 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1178 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1178 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1178 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1178 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1178 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1178 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1178 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1178 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1178 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1178 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1178 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1178 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1178 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1178 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1178 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1178 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1178 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 57, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1178 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4153) : outRef i%2≠0 → outRef i/2<1178 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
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
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases he40_44 : i<2816
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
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
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4153 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4153 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4153 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4153 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4153 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4153 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4153 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4153 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4153 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4153 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4153 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4153 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4153 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4153 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4153 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4153 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4153 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4153 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 26, newAt (1152+i.val)<4153 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1178) : newAt i<4153 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
