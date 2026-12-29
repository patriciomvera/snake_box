import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x34d8d2e3464d103418d353460d2c345ccf71d68d2b3458d0e33d8d153434cf506f06a31a881b81a80d1419881231974652342cd0133cc4c606bc1ae13141ac13104c306ac11711641141158112115043f0b1c1a706982b90ae0106082020706541930648190063c18e057415c03e40f7 else (if page < 2 then 0x352078d1e387911e48d54351cd393470d1233f07271b646d71b8485b1b8085a21649421a4883220c09373518d38346cd0733ec8d5164c87d167858f21fc59f164088116748dc21f851d149451c21544af20b08cb0e8087934dcd1a33e82ce070080a04b412b202080504a47fc1fe8d42 else 0x20688192060b3c2968a592960a572958a55279c9e42e78a4e2930a4b2ce4a4a2924b372cd8a4828389dc2764a3d28eca8229f4a7c28d0a3228c4a2e28b4a2c272c9c73570d5b3568d573540d4a3514d4134f0d3334a8d1f344cd0a33fc8f13558d4934c8d1e34247c41f1c7c82380946)) else (if page < 4 then 0x1cc86e21aa466817b85a3149c4ce12c0462110c3b008581c305bc12e3114c472fe8bf832a4be12f80c9c2f7cc9b3268bbc2f04c842dbcb732db4ca42d50b533260b592d48c963254b1f3204ae22b84c9321bcc6f210ca672998a652990a63321ca623214817205881d205481c206c814 else (if page < 5 then 0xff83f90f803d30f4034d0d303470d283440d0033d0cd832a0ca03250c783190c5c3120c303060c142fd0be82f30bb42e803740da03600cf03140c202e00b402ac0a9028809f022808726c09ab267497925bc94a251c93f24648f323a08e200048d3229485c20cc7f41f687c91e94756 else 0x1ac06ae1a0868119f867c19d467219c066e190c64218e863018b06261884616183457215bc56b159c5621560552153854b151454014f053513e84f913e04f513cc4ec13a04e613944e413804dd136c4d51240489120447d11e847611c046910b842c10a8427108c415103c4091014402))) else (if page < 9 then (if page < 7 then 0x20a8624183860718184040f243c50f101be06c01960650191049811804240fd03e807c01e83e7048010035c0991261095624b892924108fe23e87b91ee07b61ed07b01ea87a91df877c1de87791dc87621d847091c1c7031bfc6fb1bd46f11bac6e71b246c71b206c41b0c6c11af06b4 else (if page < 8 then 0x28fca3e28f0a3528cca3028ac9e927809de27549cd27289d025d89741aa06a62108665195092b2498924190463e251463d24f063c24a8925248c4cd13284cc132c8d9118480d118080c11088b822c4428107841d23448b722c0215084883a05b416c05a47ff1ff48b60320858031c82f else 0x24c08b919180652c080892e18c0f0b480be02840c403700c919645de005480e1028c1b3394ce4338cbcf2f38cdd2f34cdb3368c753378cd63354b412d00cc32cfccc132fcb0d31cccc632e0cb52a1ca863264a853250c922a10c893220c86284cc822844c6e31b4c6c31f4a5b293ca4d)) else (if page < 11 then (if page < 10 then 0x7181c709245dd22b08c421e093314c024d07d40060148005004400c002046b13f04fd124c494255097125c097225a493226149a335d4d7423048c8230882435a871835a0685359cd663594911244887321287661b38019008c81f000c28d07781ef2210b2f2ae81fd2a54101339c0d3 else 0x3338ce020fc7691d9c4a31e04498126849f1c6871b16047192d30b4f2b1cb48309cbf12d98b192d2cb602b50c282fc8ceb33b0c3f333cb6833846d31b3c3891b486d0128468f0e206901a286871a30914263499c1ef491525ac38d0d943850d6c3720e48b7530e0b9030d8c37304857c) else (if page < 12 then 0x143051214507d91e6c7a42ec8b1a2ed8bb82c74cea2b5cada1d3874d1d54add2f6450114185e6179c5e817b4bb32f58adc2fbc5841fc85e91d3c7d43084b4e3080c132f68bdb2d44bdc30f8b172afcacd2e4496c244c96a2d8cb923050c561ef898e2458b963058c57319cccc3334cdf else 0x12d036e2aec5cc2a30d6b05682b109b89f932948ce29c89b42a74b4a2f0c36612c864435c84ab286c59c12dc8cf0470107228012c014c0e5256c4450eccb5b09b085617d86d50758ca021d00693320a452ff050d27d09f301301d800d828f088cae62b941d126b80b92a38ad80968b1b)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xf08d6c200c54824c452b2d083b221747171d946051a106cd19a88ad1dc077f1eec52f153c0e0323cb450414a191ff837d1fa4a612d5439600f03860d185912dc47d20f50c622aa060426f49c00edca930e5052400f84ea33986380420a280f8c89a1efc56622647141a7469810d0261 else (if page < 15 then 0x26e8c7a28849b532c4146106806121a8a0029b801417cc3ad2d84be821c406226bc84633886b82fcc5cd3238a1e2908586054001b2d10ac429445971f44a382b3c0df2974a5c29f80c607dca9f04e02bf269035f261c9a226509990828aa92a5829c00980572868a9414b42180170961 else 0x11449732789a72c4c3331298492262c0161d4097a2a8c42f25704e915805e52b28ac02b0493421c8ab72ad08002bdcc652f8ca1c259884522f04fe191c70a0b6094801285f71c5482022fcab832409622dec2ee2484ab524883c3246891c0b68ab93298ca1327cb802b90caa2f48cd0)) else (if page < 17 then 0x2980ce830103aa0e609a812c4c9d27c85eb02343a610c498a22989091960a52265876405a8c9728a499e050c82200c8bd10c7096508d81fc289827d0a043990e7823e259092f0d640e60e5c78b1cf40e40b282d425f896e266848e17404580d605943190b67191431329e83ca133c2f4 else (if page < 18 then 0x2c00a182858a1529eca17288cbc62894cc92cd0cba31f09f62cb89c126eca923244a1f2880a242888b472d18bd42f4cbd52ec02cb0af02be0b340d92bc4b9c134822705c8017088825e1554883314c7c61f907dc0884a53106cc4f31004032a20bd0104042b300094f08a82322f7486e else 0xa1c292072013f175c5d9226c5db1128246091c25b1f2825f0870c061d082831888c2d291caae2dfcb9a2e90aa63150c522e20beb29dcc343154a682a94aa430d4b312cccaf0289ca7329e4a0528049f82f08b302f14a912a642882ab4cae3038c113040b852874b323328aec2bb89b3))) else (if page < 22 then (if page < 20 then 0x3138c4a2b489972f5c97b10c843517045be16e85b816d05b316d87f831a07f521c07801ef0d692a28c63334422c0a8029b2df0135077c74507e07cf1a784b912e07ce1f4c8e411301e31fb47e712f44bb10ec43907c81f1053c14d1e5c44d1140148092014a1fa01471d187471d28657 else (if page < 21 then 0x142cc0a3014a2a28e4bf41e3cb270d883a807985a1297875e1f141712ac876c05f4b2a2db02c82698a9a039cb260af4a2f2940ad127589fb3174b292ef8a6d29509d22b142fb0d146c524188952910a6b2fa4b4329b08ec22ec9202becafe27103500ae83512b084192cb00de2d24b5a else 0x7641ca1f3073908781bf1b5818b0804202114c90b0e3c35d0e88293053036f040878c0ab8a410d382c11e9c95e094c9b7275c9e22b8ca402e4c35729a86691b703782df42842f78afd312011f12a45d6095429a15d83530d50b2827c4a5f27f0ca72744bf625745192624cac290ca3a)) else (if page < 24 then (if page < 23 then 0x1e401580a74224010c14b088027b008810e00e407b16b052c16b421b087c198169c17b09b47e312d459902d8a461c2cac6170c1a2257c7351c702290e385ec076c36b01981cf0a602190eac71112fc69428d8bc411241e92c543a71728a371b6c4b30d7057b15cc44f1f0c72b1c78259 else 0x231c4661ac48870e8c5d40a3871609086b919e02b71b303a40dc47ba13ecb64268422511b0bf70e108800e0c3b113b84d12fec02b22144630104b2500a82d9208c844212475704f025100fc27e00bc03112e8013016c18500dc058092c26009e45ea125473b079402516c85ae049c45a) else (if page < 25 then 0x6dc0461f049aa2b30ad6054c9d8120c32b26e0b1808e043021d88680f8801d08b88911bcc7c205cc5a20d7825c2b205411b285771fc40762b3851717185d30bfc391259cc310e403a50a9c16e0898230081881e08f002c08c437f26603320b6cad90e1c04d2dd84ef139c4f613b438a else 0x35d8040011c01a08bc19c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2c0cbdc2f700e52f70b0029a4bdc0de438729a09f317d08d70e18385275c3af1c343841c54572000001a0e089e824a4aef095491e08142ea2c9021e06988b3009c22d256076400641fd22e8a02007889a220c0cb229838305288ea111014d11049bb1b08323281c3200c844a52f4c001 else (if page < 2 then 0x226c87f27c09f124c8bdc24e0bdc2f70bdc2f70bdc2f703352f70bdc2398667239cbdc23a002c2f708f52f70bdc2f708f32f7089f2f70bdc2790bdc2f7089e2f708a12f708c02f70bdc2f70afb2630bdc2f7093b2f70bdc2c04bdc2f70bdc2bfcbdc2f70bdc2f70bdc2f709272f7098b else 0x2f70bdc2f708d123d08f622ec8bd22f0afc2f7075222888a021f488b2f708bf22c8bdc2f708af2f70bdc2be488c2304a7622b88ad220488a21f887b21e887924cc8b022c4a752c2873a21d092f065c9e32f70bdc2c18bdc24f0bdc2bf49f22f70bdc2f70bdc2c14b042c50bdc227089d)) else (if page < 4 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2a40bdc2f708772f708872f70bdc2f70bdc2f700211d04a9122d4b11299cbdc2f70bdc2f70bdc2f70bdc22e09962850bdc220893a22d0bdc2f7088024f4afe2f70bdc29d0b092c20878223488e23488d0233cbdc2f70bdc24c4bdc2f70bdc else (if page < 5 then 0x2f70bdc22e4bdc2f70bdc2f70bdc2f70bdc0140bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc1888bdc207cbdc1214bdc2250bdc2f70bdc2f70bdc2f7087020d8bdc2788bdc2f70bdc224cbdc2f70bdc2220bdc2f708992f70bdc2f7086f1218bdc else 0x2f70bdc2f7076620c49732634a5b11488912f708b622946d22f706232f7089228b0bdc0ce475f2f708352f70bdc01448862f709032f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70a152f70bdc2f70a732f70833234cae52354bdc2f7086d22a088521d4bdc233873c2f70bdc))) else (if page < 9 then (if page < 7 then 0x2f708d42f70bdc0768bdc2f70bdc2f709342368bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2c409222f70bdc2f7097b2f70bdc2f700a02f70bdc21f0bdc2f70bdc2290bdc2f708842f70bdc2f70bdc2f70bdc2f70bdc2f70bdc1220bdc2f70bdc2f70bdc0e8cbdc2f70bdc2f70bdc else (if page < 8 then 0x2f70bdc2f70bdc2f2cbcc2f70bdc2f70bdb2f703b92f7084c2f70bdc1cec7402f70bdc2f70bdc2f70bdc2f70bdc2f701f42f70bdc2f70a722f70bdc21b82ee1fa08a72f708762f7040514589ca0f68bdc2f70bdc2f70bdc2b903542f700142f708322f70bdc2f707a30300bdc2f70bdc else 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc)) else (if page < 11 then (if page < 10 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc) else (if page < 12 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else (if page < 15 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc)) else (if page < 17 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else (if page < 18 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc))) else (if page < 22 then (if page < 20 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else (if page < 21 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc)) else (if page < 24 then (if page < 23 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc) else (if page < 25 then 0x2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc2f70bdc else 0x2f70bdc2f70bdc2f70bdc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x13b097cec25b3b08fcec23b3b08ccdc25f3708fcd425b3508fcd4223d80dc06a0339784b65e11f9784765e11196847e5a11d968447580bc05600bd603b01780af580ec05a02bbc05a02b005f602f01680ae5211fce037017809f7017809c00fb80bc052027d405a029012c7c23b1f08cc7c2236c07601f00ddb00f806c017d807c03600bb603b00e806fb00e806c0176c03e01d00df601f00e806fe01d00d802eb80dc02e007ae03700f805f700f805c00f5c06e01900bee01900b801f700f806402fa80740320159e02f00f803e780bc01e00b9e01f007802e7807c02200fbc03e011007cf008803c00f3403a011006da01d0088036680b401a00b9a01d006802ed00e80340173402200d005da011006802fa011006802e480a402200992019008802648044012007c8044012007,0x971095b0945092f0919090308ed08d708c108ab089508680852083c0826081007fa07e407ce07a007720744071706ea06d406a60679064c061f060905f305dd05af05810554052604f904cb049e04720444041603e903bb038e03610334030602d802aa027c024f022101f301c60198016a013d010f00e200b60088005a002c0000) else (if page < 2 then (0x17909df7033815c06ffc0ee05701bff03b819c06ffc0f207701bdc42c37109ddc425f7108fdc423b71088ff037813c05ff40da04d016f1036813405bf40e206d016fd03881b409bf40da06b016fd03681ac09bc40da06b026fd03881b40d7c40d2049014f903881a4093c40d2067024f903881a40cf6109dd8425f6108fd8423361088c081840ba059fe05f027807ff817c0ae04ffe05f02d807ef816c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02d807ff81840be05bc205f02d813fe817409a01dfa06102e80770817409a01dfa06102e8137c81840b2019f205902b8127c81840b2057e20510278047881840a204fa784be9e11fa784468813c08e00f9e04d025802f3c18e04f023e3819c08e007c7027811c00f8e067027811f1c0ae04f023e3812408e007c702b812408f8e04f024811e76137,0xa0909f309c509970969093b0925090f08f908e308cd08b70889085b082d07ff07d107a307750747071906eb06bd068f0661064b0635061f060905f305c405960568053a050c04de04b004820454042603f803ca039c036e0340031202e402b60288025a022c0216020001ea01bc018e015f0130010100d200a30074004500160000) else (0x73832418e047d7064831c08f9e0c9063811ef41760ab04df582ec15608beb05782ac117760af055822fac15a0ab045dd82b415608baf05682ac1176e0af053821ebc1520a7043da82b41520a5db05d826c117b609f04d822eec13e09b045ed82ec13a09bdb04e826c1177609d04d822f6c13e09d04ddd827c13a09b9f04e826c117b209904b8226dc13e097043cf826412e087af04f823c1175e091047822f3415a09d046e682b412208dcd04e824411b9a0ad046822f3413a08d045d6827411a08bcd04882341175a091046822e7412208d045d4826411208799048822410f7f0bedfc2f37f0b8dfc2c37f0a7dfc2777f09bdfc26b7f097dfc25b7f094dfc23f7f08edfc2337f088c081fc0ee05fbe8586fa13bbe84b6fa11fbe8467f81ec0b603bfe07b03580eff81f40f603bfe07d03d816ff81f40f606b,0x9c709980969093a090b08dc08ad087e084f082007f107c2079307640735070606d706a80679064a061b05ec05bd058e055f0530050104d204a304740445041603e703b80389035a032b02fc02cd02b702a1028b0275025f02490233021d020701f101db01c501af019901830154013e0128011200fc00e600b8008a005c002e0000))) else (if page < 4 then (0x5780beb405b5602ba7013d080867c03f3a01d9b00dcc80665c02f2a01591008c680362c0171200987003fd83ac1b60bbff07d836c177fe0ef06782bfc41de0cf057ff83c41de0cffd076833415be20ed06682b7f41e20ed066f683ac19a0adfd07683ac19be20ed0758337c41d20c9054fc83c41d20a9f907883a4193fe0df067827ffc1be0db04ff0837c19e09fff070837c19ffa0dd0668277841ba0cd04efe83841ba0cdfd06e836c13bba0db0668277f41ba0db066f083741b60cde106c8324133f20e106c8327c41a20cd048f0834419a091f1070834419bdc0de068033c19408e02777833c1960c7db065822c097d60db065822fac19e0cb045ed833c19608beb066832c117b60cd065822fac1b60cd065e7833419608bdb0678334197ce0c7043811f5c18e087023f3835c18e047cf063821c08fce0cf063811f5c19e0c7023e4831c10e047,0xa470a320a1d0a0809f309de09c909b4099f098a09750960094b09360921090c08f708c80899086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a40375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x2b80ca02e009f982b0058013f304f0078027e609c00e004e700ca01c009ff03cc12007e0087e03cc12007c0087e02400f80730087c03cc1200780087983c01200700087982400ca010f307002400c0010f30480154021e60ba04800e80217409003980e8021e60b604800d8021e60ae04800b8021e60ac04800b00215809003980b0021e60a804800a0021e60900118042400aa02300867024009c02300879827812001e00879827012001c00879826012001800879824002601090032804c021fc0f303f0017e01e6078002f983c00e0005ce039813800be60ba01d0016e80e603a002f982d0068005f305600b000be609e00f0016780e601e002f982700380059c039807000be60900080016400e6010002c04103fe07ffd03ef981cfc40e3da06deb035f481a7840c3be05fdd02eed816f640b3ae057d1028e68137240937e03fbd01edd80eee407362031,0xa620a330a0409d509a60977093b08ff08c30887084b081c07e007b10775073906fd06c106850649060d05de05af0573053704fb04bf049004610432040303d403a503760347031802e902ba028b025c022d01fe01cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3cc16c0ac01b00b3cc15c0ac01700b3f81e60a803f00a3e01e60a803c00a3cc1e00a803800a3cc1c00a803000a3cc1740a801d00a3cc16c0a801b00a3cc1680a801a00a3cc15c0a801700a3f81e607e011fc03cc0f0023f30700180047e60ba01d008fcc16c036011f982d0068023f305700b8047e60ac016008fcc150028011ff03cc13c07e00f7c03cc13c07800f7983c013c07000f7982780ca01ef307002780c001ef304f015403d9c09e039813803de60b604f00d803de60b404f00d003de60ac04f00b003de60a804f00a003de609e011807b3813c04e011807bf81e609c03f0073f813807e0398073cc1e009c0380073cc13806500e79838013806000e6702700e604e00e7982e813803a00e7982d813803600e7982d013803400e7982b813802e00e7982b013802c00e79827004601c9c02a808c039e609e04e0078039fc0f304c01f8031e60e004c0180031e60ba04c00e8031e60ae04c00b8031e60ac04c00b0031e60980118063cc13c09800f0063cc13809800e0063f81e607e009fe03cc0f8013f807981e0027e60f0038004fcc1c0060009e7019409c013f305d00e8027e60b601b004ed00ca034009f982b805c013,0xdae0d720d360cfa0cbe0c820c460c0a0bce0b920b560b270af80ac90a9a0a6b0a3c0a0d09de09af0973093708fb08cc08900861082507e907ad07710735070606ca068e0652061605e705ab056f053304f704bb047f0443041403e503a9036d033102f502b9027d024e021201d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x2a81273011d60239c0472808f3009ec0277009d40272c05600bac03600b9600d005d600d005ec01a00b8e027003c700b801e3803c00f3802400f7004801f400b20058c0271801ec00fc08ddffc0fc07981f80f9fc0f807981f80f1f00f307801e00e1fc0f303f0197cc1e0070032ff03cc1c007e0307983c01c00700307983800ca060fe07982e80fc03af807982e80f003af307802e80e003af305d0194075e60e005d0180075e60ba02a80eb3817407302700ebf81e60b603f00dbcc1e00b603800dbcc16c06501b79838016c06001b7982d80aa036fe07982d00fc034f307002d00c0034fe07982b80fc02ef807982b80f002ef307802b80e002ef3057019405de60e0057018005de60ae02a80bb3815c07302700bbcc1740ae01d00bbcc16c0ae01b00bbf81e60ac03f00b3f815807e03980b3e01e60ac03c00b3cc1e00ac03800b3cc1580650167983801580600167982b00aa02cf305d02b007402c,0xaf20ade0acb0ab80aa50a920a7f0a6d0a5b0a490a280a0809e709c709a80987096609450925090608f508e408d108be08ad08950859081d07e107b207830747070b06dc06a00664062805f905bd058e0552051604da04ab046f0440040403c8038c0350031402e502a9027a023e020201c6018a014e011200d600a7006b003c0000) else (if page < 8 then (0xcb047822eac11e08b9b047822f2c11a08bab046822e6c11a08b8f046822f1c14e087c704b821e9c12e087c7047821e9c11208797044821e2c10fec0e7dc0e7ec0d602bda06b015ed035812f4819c04f9404bd40cbb40cba40cbcc047ac047cc0d79c047cc0cf94047cc0cbac0cb9c0cbec0b601bb604b00ddf02d806ee816c0377c0ba05bee05700bdf02b811ec815c02f640ae047aa015ea055ba055e6013b6013ae013e6057e6055b6055da04d006cd025803768134097a4092009b2049004c902380274812408f64092047ca0559a005ca04d92005ca049,0x6c806a6068406620640061e05fc05da05b80596057405520530050e04f904e504d104b0048f046e044d04390425041103fd03e903d503c103ad039903850371035d03490328030702e602c502a40283026202410220020c01f801e401d001bc01a801940180016c014b012a010900e800c700a6008500640050003c002800140000) else (0xd34065d34055aa8023aa812e037013c07c03b01800bc05a004f605f02e016e0b204b6d0358120010002c001c20de06c03401410007883b01d00d00585f027803f681ac0b601b0017681ac09c00e0017681ac0ba01d0017f81b40d603f0017901a80cc05602700166c07601f00e006e03201358010006102f01700a0020aa800a00300133815c08f3603b00f8070037009f982cfec1e7ee0f3f5079fd83ac157de0eb055fd83bc1d7da0eb055fd83b41d7de0ed075f4839c18fe60ebf3073f5839fec1b609bdf06d826fec1be0dbdd06d826fec1ba0dbdf06e836f5c18e097df06b831fcc1b7e60d7db06bf6833411bba0cd046f6837419ba20cd046f6834419bba0d1066e6832c11bda0cd065ee8334197a20cd065ec8324113d20d9064e4831c113d20c9063ec832418fa20c9063e683272c15608bcb04d822eac13608b,0x9f009d809c009a8092808df08a30859080f07ee07b20776073a06fe06b6065f060805d605b5056b05560541052c051704f504d304b1048f046d044b0429041403ff03ea03c803a6038403620340031e02fc02da02c502b0029b027902570235021301f101cf01ad018b016901470125010300e100bf009d007b0066004400220000))) else (if page < 11 then (if page < 10 then (0x4400a0029010004401c00c88014005e020008803801974023c09e02f008804001a00b003ac007103081780b80500106b107981537601680ad7c0a204fe80717035019ae8027804401e8f017807c02000f805801d2c03580f006002d0120033901a80cc06401100480140060027203201680ac0540260120024004e405a02b015004401200500180097501100480140060024ac04401200500180090d01100480140060025a804e0260038018b5057f04e0072d302700396a0afe09800c5a604c0063a083c81e007203876a3a083c80e5da0e7e0f203974307901cba183c00e1d08e2e0ea07301a80cdda41fc0f803f01e3b583f80fdda8e87da0e83b141b40d602d015b771b141ac056ddc0da06b01680ada68190048d34673c400ae0176202fcdf805400a2fc1746e816a6d315ff811bb41c0060dde0e00306b034d833809da6819804cc400b401a5f805600b2aa021800c004aa808a00500134d0130091900a804c024008802400a00300125c06e01f00c005e02600747007802000e804c0192c01e00c005a0230066c506d03580fe05f027f5836c17c0bc05d82a8135a20cf047cb00ca03c01800b4019bc0be050027c12c08e88011c060020008803000fbb8d8a0f3da06b01680ac005,0xe5b0e040dad0d3a0ce30cbe0c990c780c460c140bbd0b660af70a880a1909cf0985093b08fc08ca08a50873084e080f07dd07ab07860761071506d606b1069906810642061005d105ac0594056f05570532051a050204ea04b804930461043c041703f203c0038e036902fa02a30259020f01c3016d014b010100b80061003c0000) else (0x8083f41c30107e83c73c19604f025fa03b01af203701af203700cf901c80de100e8066100f806708084033f80dc05ff80ec05ff80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82defc1760afbf05d827f84142099e105082778414209fe10508247fc17e0b7ff05f82be020ff07cc041fe0fdff05f82ee020ff070ff82fc13f0107f83c7e80f405b880bc05b880b4023e80ec05bc406202de4052019e406e029c4052011f2039014e202f014e202d014f101880a6040f20618103e81e6040fe07dfa03d01dc081f40c30207d038e202f008c201d008e10108046100c8046100f8047880c40230005f02f01700b0050404173720a1bd05cdf82e6e41638404201f,0x8480825080207d307b30793077307520732071206f106d106b106910670064e062c060a05e805c605a405820560053e051c04fa04d804b604930470044e042b040903e603c503a50385036503440324030402e402c302a3028302620240021e01fc01db01b90197017701570136011600f600d5008b00750060004b003600210000)) else (if page < 12 then (0xf405a01df407601dfa03d00ec080f7d01cc080e6c415a0a9b90548266e416a0a9f905c82a7e41720998083f41f3620a9048d882b4123e80c79018c080c7c4162091f105882b6100f80770808403b880879010fa02181010d882bc153620af056d882bc123e20b1057fe03b00fc080fff010fe031fc07bfa0bd05ade82d413b7a0bb05ade82c6f416a0adbd05d82b7f417a09dfd05e82b7f417a0bba104f826684132091a104f8246f41430207f038c081c40c302079038df82bc13f7e0a1bf058df82f7f80fc0770207f03cc081fc0c301050c041630105ec0417f010788386020f9070c041f20f1,0x7400720070006df06ca06b706a20680065e063c061a05f805d505b30591057e056b05560534051204f204d104be04ab049804830461043f041d03fb03db03c603b303a0038d036b03490327031202f002ce02ac028a026802460224020201ed01cb01a9018701650150013b0126010500e300c100ab0095007f0069004600230000) else (0x8f017809e02f010007c0356003e81840bc04f00e8047bc19e08fb001f40c205e0280134041a00c9054828012208ed88673a701b80bc04f025012401c009a701b80d205e027812809200e9781b80bc05b028013c08c03e010007c01da00bf0488238111de0df067e102f815f701760a004e8268119900b905a822410dae0c705f028013e08ee106d83601a009f04ef982f81780bb0555f809602b007802300e80467403e01d808c03a01ae060f2011f40381d8010006102b814009e019cc05e82ec11a08abe05700fce807c03c01d808c0359cc1b406502bc780bc037010007c00ff007801ee008003881b80ca050ae047003da604e021c03e01b0026502d015802400a0037f03c00fc0708c0160092029010006402d74013c01e0094001fa0f307602763c05e02d80ec04001f00776b08003e81e809d030817409b38056026808ae007f038813c09a02d8003881b009e04d017808002200cef068833f581a6c1ae04eaa817e0a704b81fc07f03381780a004f02500bc009fa0f30760372020de057827c13408b8003c41dc0e806802bfb583f80ec06e030813c09a02f00ee802f412208b0446802c01400910458222bf024002000488014009e02f010004401955025c11e037017806002f010007c01c0049701fc0dc030017809801d1002800b403a0110074001c20de06e033c1230007083781b00cf048c700b803c00e805002200ced60fe07c02066803b01b80d400bdc0be057829812208eee06782f815e0aa048c0017807c03c01c00c004001f00d003ae416a099,0x11b81161110a10e81091104810300fcc0f680edd0ea10e7f0e5e0e150dd90d900d470d0b0cb20c680c430c2b0bd40b980b770b2d0afb0ab10a920a480a2709db09930964090d08db089e084707e107b2076806f806d606a405fd05ce0584053a04c7048b0442041003b9032c02d5028b024101f701a0016e013100e8009f00220000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x18802000f106782bc1400910096ec34dec402c813008f5c09e017007b620196d3836c19e0be050023811602200f4041c20de06d03601a00cc04e55504f008803c012d880ce02a013afc82b805d7e4168034b52022ba20a80145d105600b2b015002c0146c434d8152e816c03a01b62105b00db1082e807569c13c02200f5d027807401ed880058083fc1ba0da0667e03741b40cc04e6e02f00dc06002f010007c01c0078003841bc0cf056027011a08ace049023ff03d01c40dc05b028013c09804a00f8047b585f81fc08003d01b80bc03ef305f02f017608bfd07983b019a09df307802f817009f03800d8023d08aa811e07981900bc037010007c01c004f307801c00420118083cc1e007000874207981900be04f00fff83e81e20cf04fdf010007d03981b00791c02e00f004001d009c001fe0fa07b03b817dd60be05802bc14c08eba05a70114f8274136086e605702a014e086ba012e03f81b806002f013004aec13e09d04b023b1002ec062011d8a69b07982ec13e070030017403bb14aa811e07982780bc03b010007c01c004f304e013009001cddc69b079f981680ac023bc01e007eb06502ec13a08e046022e3c05e01f008003e013b002000c205e02a8142fc08003f81b80b604f01de702780ca01eddc673067013f1002ec15a02e9d016c07c03c01d80c80552c03280f006002d0156ee34d804ee8047813c05e01d808803a00e,0x10310fcb0fb30f810f520f3a0ec70e630e240df20dcd0da80d900d6b0d460d170cf20cc30c9e0c790c470c180c000bc30b870b180ab40a930a0a09a40968092c08c9083c080007c30777073b06f106a7065d061405ef05c00584051e04e204b0043d03b00374034f0320030002aa0260021601bf0190015e012c00d5008b00660000) else (if page < 15 then (0x1ac0b604c025c10d980c8da05d027813608a8a0437903681ad69823009802c0080026008ce60ce027804f3983981ac0c803501980c80480110013c01ac0ce06601c009db00b8050026412c088ec070836c19a0ca0488233501980c804c0240088014006002788338058022ed65d007f03c41d60e106d833415a06c02a8047ac1b60bc05d82a813ffa0f307882b739833819004eddc0ce035013809802200276b07f03f0103bb81ac0ce0270133b51c0c1e5ac0ce06402b009c02cff07883381900afd3616006d03580fa06102f01580a004f0107e03801ba0da06679036819e09f04e0244115dc0e106782f815e091045eef07001fc0f406e02f01700b003e00fca006a02d01480980115f822009002800b404000e0040013801ba0da0660273841bc0da06c033c19809c048fd02f81760aa04e822efc07f03e81e80dc04f00fda60be03f01760a0046022c0fa07a0360184079a00b004e824411c08bd706382bc13e091ae002f5833417e0ad045f583341780b0056822fb81bc0d7068033c19a091046cd016807301e0016fc04b015803b01800bc04800cff079031c14009f0474802000e206e034018402200c00457013c04401f009003fa183f41e60ad04081ff8183f41e60ad04001fc0c804f01f00ac03e01a008f6b08003cc1920b803c70307f03cc0fdc0c1f20f306e02b40f9c0c1f80f303e55404500b402200dee05f02c015e0a60476d82c413e0960475f909702b80dc03b016803abf02400dc05001f00bc054020007003000955029c11e04f01b80bc057028013c07c02000f80133016209c046822b6c17c0a004f825811d7401e40db06782f814008b011007a3c07f02f007c02c0110075d006802741160880308088042004f006d8338198070,0x13fd13c113ac1370135b133912e012ae122e11e5119c114610d710a8100e0fc50f960f640f0b0ed90e9a0e750e2c0df00d630d270cd10c7b0bfb0bb10b3e0b020a9f0a5609ff0965091c08e008cb088f084607e307a6074006f70687063e05f2054b04ff04cd0481044f041003c7038b033202a501fe01c20179010600af003c0000) else (0x155025c0fe05702000fe06702f014009e03e01800bc01c004ddc160070027010006102f014004402000e80677c1a20cff8079838010207ff90798380142098fe079838019e0b6050827c13407f02f0140021f00f305b00e40337401e609800c70307c03cc0f17e0aa80d0067833415c0a9050824411c04f01800bc03e01d008003800c004e005702b0150060018eee34d81cfc81e20ee074834015e0a104750804e000f207883b819a0c705802440e1e40cd06382c015a0a004e826811808b02380738419e0a004f827412206000f6782c015c09101700873c16009d048e782a4132091cf0580264123e00dd06d833813a066d886b0066013b6817409e04d823e7c12208fe8470306381a8092047a104f8257841b60cf06682fe000f2078833c15bbc0da050027c138096047022b6283cc1e0070d600cc0270133681ac06a03301900b4056ba009c00e57e011e20079033c17c0ad047022c05d5f819e0bf04600480210007903c41bc0db067833016008e0365f8067832414002c0110040009ac0cf02b01340457e41e40cf05f02b405d9cc1cc0da06b02700ac048e840ea07303580c805a02b67827c11f0007e83cc1e00dc0664001f80f1075039c19e0cc0384001c20d70678324141e60e006803241400700300078030010e8470307503980c99e091047f163768192bf1554025c0c1d40e603501980c9d08e060e60330192bf0240024010cf057823ffc1e40df067f8834419fc20d1067ff83841b80cf05068833c123fe0f2077833fc01da0ea06602b3c81d40e6,0x11b110f0105610340ff80fbc0f250ee90eb70e850d900d470d220cbf0caa0c390ba20b3f0af60ac70a980a690a2009ee09b209900944092208e608a90846081407e2078c0767074f06e9069d061f05b9057d053104d8047f045d041303af036502e802a902870262023d01f101b20180015e012f010d00eb00af008d005e00220000))) else (if page < 17 then (0x1e60ee05d82bc117bb01e7f20f1077033c1920b0b002000c205e02c0140023f808003e81e80d806102f016c0b005001e00474d83cc1e208103ff983700f804c01f00ec04601d00d79833bc41a009d048822c1117e03f81e80dc05e010c400a0011002f032fc05c02000f304001fc0e206e033013c023a6c1e6013e060f307403600f1e60518003841bc0cf06682740c174025c0f3067827410c07f03701840be055018009bb01c20d0066832813a08be06100079838419a0bc03e62007982c4148034aa80860238027f41e60f106e0337701760a004e8230117c0c2000f3067827c0fd880aa80f305f02c4122086037013809801200700233983cc190048d8a55407981fc0fa06e032017804001f00c8038009e60be05e02ec15c0acf305881c005c010d360f307801c2e804781e60be05d82740fe04f01d008802200ee0617e09603cc10007f03701900bc03c01b80c005a00c8083cc115d081fc0f307002000fe06e03201780ac05002780f806e0200075fc1c008003701840bc05b028013c09202000776b38185841fc0f304001c40dc06402f014009e03e008f030b803f01f00f307802000c805002780476284041fc0f303881b80ac05002780dc02200eaaa0f307801c2e815541e6065ba00f3070833c17c0a00438084024011ba00f807981e002400a00369b08083cc0dc06002b814009e037008df81fc08003f81b80ae04f01bf030b803cc1e008003e81e40c805002780c3cc120010005001bcc15c04f00f803fcc15c090027803f8b01cff017e081038f0307e01f38197401e40ec06f033c19a0bf05481f80f807800c73f36285801e40f006e833413a070028013c041c08d8a6210b003c019e0cd05f81780b4050010007c02fc0cdde6c5097833c17e072027812404401f00900476283cc0be04f00ff8839c19a0c705ff903c419e0bf04fe9b079808ee8833c17e0b2050024411c06e01f00dc05e02a0086802a41400910470237c819e0cc05f013003c01c009dd0079033c17c02200f0072d30284030010,0x172116e516cd1684162d1596155714e714d21489143f140f13751350131112fc12a511fe11a8114f111010de10a21059100d0f660f340e8d0e440e080dd60d3c0c880c650b970aff0a4b09be092408f208c0084007e7076707030676063a05fe05c205aa057b055604af0415036102ba027b023f020301de013700ee008b00320000) else (if page < 18 then (0x7b02dc1640a604b6602b013808d04566027012008d04556027012008d0456602b0138090046e602b012008d0457502b81580ab0457502e815c0ac055f502e815c0ab0457e83e81e80ec06e6d02e813c09c04dfc83d81e80e806c7c03c01d20e606468024411c08c0447d02ec1640aa04d7302d81500a70436b02d813c0970436f027c1340960477e03c01da0ea0666d027813809b0456d02e813809b0457502e81580ab0455d02b81580ab0457e03801ba0da04e7e03801ba0cc04e7e03c01da0cc0567e03b41d40cc0567e03c01da0ea0567c03a41cc0c8054554027807c01f55005e011007d54027804401f55009e02f007f4107801c000b3809804ad602a014b7401fe0f30278078039fe0f302780b403e0110075c41e60e004001780b804f01f00c003e011007002aaa03cc0bc02f016807c02200e0030013cc09e02d00e804401d1e02f00ec03e01d0077f83cc13e09a027807a000f306e02800fe05f027c001fa0f306e02f3b585f81f807f0370178077b142fc100079837017807f032017807d9cc2fc100079837017807f032013c07de60bb02780b403a0110077982f81760af04f822fcc09e0138083cc177fa0f306682efcc12202f009fe83cc19a08df305d82c415c0ac9d01fc0fa03b009c001e60bc03e004e000ff07983b815fe606faa80ac04501b00a003c01800b4054020008803aaa04401fc0f307883a40fc048010004401d0007883b81a00cd056ff03cc0fc04e,0x10b31077103b0fff0fc30f870f4b0f0f0ed30e970e5b0e1f0de30da70d6b0d2f0cf30cb70c7b0c3f0c030bc70b8b0b4f0b130ad70a9b0a5f0a2309e709b509830951091f08ed08cb08a9085d0807076206e20699064f060605af057205190499041903c3037a03580335030602d702a8026c022f01f201b501a001060079002f0000) else (0x25c03e01800bc0540260074b80dc03e01800bc05400e88014006002000880380191002800c00400110070022c006102f01700b005001058010006102e01600a0020b002000c205e02e01600a16004001840bc05802800823c05e01f008003e01a00b47807c02000f806802c00e8f017804001f00d005801d1e02f00f804001f00d003af808003e81e80aa03c8f017807601f00e803a20050014806402200e8003c41dc0e806682c2e007103701940a00309700f806002f011803a5c06e01f00c005e023ff07d03b81ce0de05bfd02ec1640af04d022f9c18e0be05802bc11d0007083781b80cf0507a02f01700b50590293d817c0b805b82c814ddc0be05782a814c08e8003f41f40f406e02f2000fd07d03b01b80bc8003841bc0dc0680283f81e00ef075039815dd80bc05802b415408c8003e41ec0f406c02e2000fd07d03d01d80bcd0058028012208e0467702c015e0aa053023af81600af055029811d0007c83d81e80e805c7d02f81780bb059026be81bc0dc06d8328135e80bc05c02d4164094ca055026811c08c045ee02f014009d04d0233b01b80d00668328119d00b805802a414c088b805802a414c0a40446802c01400910470223e817c0bc05d82c8155f40be05e02ec15409afa07703b01d60ca0555f028013e09a04b023b7817c0a004f826811d2e03700bc0540260077702f81600af055023a000f107703b01d00d0f107703b01d00d00584001e20ee07603401610007883b81d00d00584001c20dc06c03401419c0ae04f024011e08af305f02f017609aff07d03d81dc0decd0588274134094f405a82c8148094c80540260112086,0x12ba1263120c11b5115e110710b0105910020fab0f540efd0ea60e5c0e120dc80d7e0d340cea0ca00c570c0e0bc50b7b0b320ae90aa00a560a0c09c20979093008e6089c0853080a07c10777072e06e5069c0653060a05c10578052f04e6049d0454040b03c20379032f02e6029c0253020901bf0175012c00f000b40078003c0000)))) else (if page < 22 then (if page < 20 then (0xfd07983b0177fa0f306e02ef3c15a0a0048fe03380f9760af056eb1039d54009eb1009dfc10003e01e00e0060020b8820007c03c01c00c00413504000f807803801800825a08001f00f007003001046410003e01e00e006002088820007c03c01c00c00411f04000f807803801800833808d9c0c69c046c602767205b00db3902e80759c8c435a09d048823a000ff07982fba003a81cd10024811c060020008803a5c06702380f806002f0074b80dc06b01f00bc05a00e8003841bc0db06803341411002780c004001100600223803c01000740340140065c00e206e03601a00a00309601b007803001680a80197c04001f40f406c02e00f27407a01f00f00760320154e80f403e01d80c805401a9d00f807803b01900a80357c04001f40e806c02e00f2f808003e81e80e806c01e5f010007d03d01d00d805c9b00f8070037019009802d1c02e00f004001d00d0032fc08003f81e80ec06e01f5f810007f03b01b80bc03e9d01e807c03c01d80c80353a03d00f807803b015006a6807401e00d406402400a4d007803801a80c80480149601b006002d01500900192c01e00c005a02a01200325006801c00c00520240044a00700300148098048008bc02000f207603401600713603b00f806e032013005a6c07601f00e006e03200b4600b002000c80580280088f017807c01f00d005801d1802c00e004001900b0022fc08003f81e80dc05e01f46007002000c8058028008b802000e206c03401400617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc054026,0x11f411c51196116711451123110b10f310db1084102d0fd60f7f0f280ed10e7a0e650e500e3c0e270e020ddd0dc50d960d660d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 21 then (0x9601ac09a02f0168076000f107703b019e0b08003c41d60cf06682c36c19e0aa04f8230117dc0be05782b411c08bfd078834019e0cd057de00fe079034016006fbc0cf057828013e09a8f01fc09e01f00d0046e007f03881b009e0118e017007601f00e8032fc07f03b01b80c201feb06782f81600af045dd00f007503201500697c03f81f40e805c01dc3009802c00e0034015dc0de068032818c08ebe01f40f407903600d65406a01d00b005600ae106782f813e09a8003841b80cf04ff9824005e01f007e9b079833410207fde05b827c13a08ef30700180014006ed06682fc13a09af304f013c02200fde04f825811a08bde057827c13a08bff079031c13e091d00548280122087cf06682741220888003fc1f40cf05f79033c16209f04d7c83c41dc0cf054f0833c16009104675833c15e0a1045e7833012208c043e782c014009d048f0828404401e00874107802400e0010e820f005601c0059d041fc0e003f0182000ff079827c09f0106f027c12c08bcf058028012208cfd07d03d01e20ad8083841ae0cc04e78833c1400910465f80fe073037017b800ca06002d015b6283f80fc07303270833c13e09a04b70833c17c09f04b73035819c0c8043555079824002155003e011007dd00798240021e20cf04c82473013804e009f982ec14209ae820fe03f0017cc17609f04efe83cc1c209d,0xfb00f660f1c0ed20e890e400df70dad0d640d1a0cd00c860c3c0bf30ba90b5f0b150acc0a820a3809fc09bf09830944090808cc08900854081807dc07a00764072806eb06af0673063705fb05bf05830547050804c9048a044d041003d40398035b031f02e202a60267022b01ef01b30181014f011d00ee00bf0090005e002f0000) else (0x554088014005e020008803220071028008002200e0065f00fa07a03881b00b803cb801fc0e20670280124061700a002d00e806802200e9701fc09e03001780b40177003f81c40dc05002680b6e204a015006801c00c005c740d805c028013409400c8f81b00b805002681280197f03b01780b0057023005bf41c20de0680334140060b801fc0e206802780c00231c04e017005a01d00d0046c008003081780b804f008cb80fe04f01800bc05400e8c015c07003500e80640116003e81840bc04f00e804620050014808002200e003df810007f037015c09e037a701b80bc050025011801de20cf066828012208bcd05f824411c0880084f013c05e022009003fcc1740860270130075c0c1ce0cd06382840e11e02f00dc03e0190076f027c13a096048821b4018e0b0050024410fbc0c705f028013e0878003c41dc0eb06682478419e0ad0500244117f20f2078833c19a0a1afc0f305802b4140010c906382c014009104667832414009101600a2e007d03881b80a002d88013c09a02d00f8047fc1c20db06803341412e03700c005e0230074001fa0fa06e033415bc20cf05f028013e0968003f41d80eb06e02ef4d03cc09e047011001ec00800308178092019b001e40c205702800823c05701f007c03200e9701b807602f016803bc819e0be04f827403d9e0af0500274122010f1067828013a0910086b831c17c0a004f826b701a009d048822c111f40db05e02ec15e08bd006782c013e0910447f83e81ec0f1070833f1c1600a0048823010f0007883b01a00cf057c001c20dc067827c0e16003f818409e04d00ef6b07983c41c20c903c7f83cc1c20de06c0343781760a004f8258117dc0bb05802bc11c08b,0x137f132612cf1278122111cc1175111e10c7107010190fc20f6c0f150ebe0e670e100db90d620d0b0cb40c5d0c140bcb0b820b390aed0aa30a5a0a1109c8097e093508ec08a00857080e07c4077a073106e7069d0654060a05be0574052a04e00496044d040403bb0372032902e00297024e020501bb0171012700db009200490000))) else (if page < 24 then (if page < 23 then (0x7030bf03cc0fe07d03701900bc037d3416004001840bc04f008803401355025c0ae03700ec06e030017803aaa044012004f02480c003a01100755409702b80dc03701780b401c0049804001840bc04901b806402c008dc05001d80c005e02d00e804401d0006e01d80e006002f016808001d55025c06702780f806002f00500125c11003f814009e02f010004400f5f823c05e01d80dc04001f00700127012003c01800740340110060017881b00c205c02d814009e02f0105d006d833c17c0a0047022c04401ee206c03081780b805002780bc04155022005001800b4040019008803aaa04400a0030014808003a0110075e02800f805a01f00d004401c00b8003700f006e03001780a8052020d4066032016c09c04c011002a000fe06e02d80ec04001f0076c50bf03cc0fe07d032017807db807c03c01d80c005e02300d4001fc0f206e030815c0a001fed612c07683ac19a0300168017e81da0db067833415409a045ff83b81b60bb057823811602eff079038419a0c70500274123c40dc06102f012408e0300104b815c06e01d80c005e00e005f883b81ce0d006682b41520708003e81c40ca05c02800f00617e03f81e40ec05e02780f805f55022005002680a40400110075800e206102f013c09a02f008da606782c0140091047018404355022005002780c00400110064001fc0f2050013c05a01d008d5409701b809e03b01780b4009780b803b010007c03a00e0064b80fe04f01d80c005e02d007554088014006001d00c804401d6003e81840bc05b0280047c41c20cf057828013e02e9d01fc0fa03e01d80c80357004001e40e206e02800a76c19a0aa04d024411c08bfa07883ac19e0cd06502aa3c04f01f008003e01a00b4b00d803001680a803a00ce106e034019e09f04e8266e008003881b80d804f008d8010006102b8140092020ca05d82a813a091047022ee008003e81c40dc050016c001840aa05001e007403555022004f02680c0032011b001c40c205c027808003fbc0be04f827413208e00f4d80fe07901f00dc04c016bf02000fe06e02f016c0777e03f81e80ec07102780befc08003f81e80bc04f017c780bc02f010007c03400e,0x18db186817f51782170f169c162c15bd154d14da146913f61386131712a4123511c2114f10e01070100e0fab0f450ee30e800e1a0db70d540cf10c8f0c2b0bc80b650b010a9b0a3709d1096b090708a1083f07db0775071e06c80671061a05c4056e051704c0046a041303bc0366030f02b90260020901b3015c010500ae00570000) else (0x7981fc0fa07b033015a000f307081f00f001c00c5f81fc0f305602000fe05e02780dc0597e079838017408003f818009f6004001fc0c205c0278046c00f8079838013809804001fc0f004f0105a709703cc13e04f01800bc04c00eb4e0f305700bafc04401e60a804c004401d7e07f03cc1740ac040013c0597e07f03cc1740a8040013c051e609f027807802200fb4e0f305600b33985802000f305e02000c205e0278047cc09e02d00f0046d383cc17403aafe0f304e0073fc1e60af04fda707f03cc0fde604f016807802200eafe100070833c13a0700110078031e20ec070833c15f6007f03f41e60af04e81f80c204f0100047a103cc0c806102f813ec00fe07e83cc17808003f01840bc04f0100046e803cc17601e00e004afc0fc07982b813807f0320178039e606501d0078039fa0f9078833c15fa68afc554088014005a0200088038009bb81e607f02f813ee803cc1c20a004f8078038018ce65f92aa04b81fc0f3057019009e030016808401c0048003e41e60e104ceb033995f8aa8110079813c05a02000880380096a0aaa09000900435819cc190048ce60ce0660138099ac0ce60cc0264e826c0be05d02c015e08e03d01d807c03c01d80e006e032ba05a6077033c17c0af054024405a0290120030011b10d365a62aa02700fe06102f008003e01900755409781b80bc057028013c07c02000f80380096004001fc0dc06102b814009a04601f008001d2e05701c80dc06401d80dc06002f0090038009698aa811e04e017807c02000f806401c004ba04001fc0f406e02f00f807803b015006a7406b02b015007803b015007c01400600269a2aa033c1980b004882240c204f0100012280d805c028013409402a00d003801800bafc17f037017806002f010007c01c004aa8171037015c0a004f01f008003e0048002f00f8078038018008003e01600757e2aa044012004f02480c004001d00757020007c03c01b80bc054029010003bf810007f03c81c40dc06702f01400433808002e00f80780350180074034019e0617007f02000e206c032014009e030e004001840b805002780ec03e01d00655403701780a002f00f804401c00c0024001fc0f406e02f00f80780380180082000fe079037017807c03c01b80c0041d80dc05702780f807003701800bc00ffc08003f81b80c205702800f8040017,0x1abb1a721a1b199d193918e2185717e417b2175916f51691164816161596155a152814f614c71495144c13d9139d131212c6122e11e21171113510f91079103a0fd40f200ee30e490e0a0dd80d990d670ca80c010b670acd0a35099d0910088607fb076e06e4066405e4056704e7046a03ed037002f0027301f3017600f9007d0000)) else (if page < 25 then (0x11e07982a013c09003f813c076028005d5407982bc15009e04c824010c08003f817809e03b0070012fc0f304001fc0bc04f01df982dc0ffe60b70570278123e60b705882a01237442500b405600a404c008f305b82bc122087f304f027013007f01d8063cc18e09f04c021808e010cf064027c1300910437982dc13e0999701fc0dc02f013004401d69c1e6013ce6554079813b3983cc0d404efe07a037017807c03b010007c027e60ba04301300740120088024009100798138060020008803b1085f81e60ba03f813efc0f305d02b80fe04f0176730bf03cc0fe04f01dc401e609c016808002200e0057982f81760ad03f807fcc0fe02f015007c034011bf81b80bc03e01780a803e01a0076782b413a091f305d827805c02c00f7982f817609f04581fc0597401e609e00f7981fc07f9ccaa80f30270013cc17c0bb05782b013e091f303f81f40c205e01f00771004701e60b005002440b803c0105801e608003e81e40c205e0278083cc16009e0308084021c0cdde12f08003fc1e604f01800478183cc1e00708003e41e60c905c7030b804001e60bf04001c409e030008f030b804041fe0f3078019009e011c4255409703fc17e06e01800bc01d55019e04e004e9b0bf83cc0ac04901f00c004001f008803b4d15502fe0f3018008002200eaa817f0798178092030010004401c00dce60f30260122e8155022010007883a41c20cf056818009e049018004401d5502e20f302f013c092030010004401c004c400f907982e410007d01f008002200ed3416008003cc10007d0308178044020008fe03cc0f9e20e1067824409e010afc10007f83cc1c20910090043cc1760b105602474d15501e6071030817809e022008d7e07983841600ad0080013c41d80e106783241600a08003f41e60e103e01e00bc01cf307081fc0f805b01b80736203cc1c207c0350198039e60e103e01680ac01cbf04001e60e105f02000fe05e02780dc05a011,0x163915bb14fa14a314811445140913b01374131e12c8127f125011f911d411a2117011011091103a0fee0f970f4b0ee70e9e0e480dd70da80d5f0d090cd70cb50c760c200bca0b570ae60a9d0a2a09f809bb093b08c8085508230796073006b0067e05bd053004b00423040103b80352031602a3024a01f40190013a00e100980000) else (0x33983cc1700a9050026412c05902455407982e015e09e04c824010007f02f013c07601f0070012aa03cc17c0b8057827813209004001fc0bc04f01d803800955023c0f304f01fc0bc03b00f804401c0070026732aa05fc1e606d02f00c00400110074001e60be057826412008003f817809e03b014807c01c00b,0x3ce035b029a01d9013f00bf0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1606 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3446 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000010002010240000000000000020001000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3447 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3447 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3447 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3447 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3447 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3447 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3447 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3447 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3447 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3447 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3447 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3447 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3447 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3447 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3447 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3447 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3447 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3447 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3447 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3447 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3447 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3447 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3447 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3447 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3447 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 6, refAt (1600+i.val)<3447 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1606) : refAt i<3447 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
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
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3447, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1606) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3447, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1606
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x738288801ce16ae0073825f801ce0dee0073837d801ce0dc2007383df801ce0756007381d3801ce075200738083801ce0192007384c8801ce09aa0073803980b5e094e02d7805c81d2200e70c430039c21c400e705550039c0b5c00e7007301a8c2c2406a307ef01a8c160c177902d7810d80b5e09da02d784b680b5e043202d780f880b5e006a02d783de80b5e028202d7843080b5e037202d782c4824b2019308890064c2d5c01930c430064c218c019300450064c032405af010b016bc25b405af0975016bc298c05af0035016bc300c094d02d5823d80b56096602d5825780b560d5a02d5825580b5610e202d584ed80b5613ba02d580bd80b560efa02d5852980b560d3602d5862280b56041a02d580c380b560ef202d5861480b5613e602d5844480b56085a02d5821580b5603d202d5809e80b560f6e02d5842780b560fb602d583eb80b56144a02d5851c80b5618de02d580fb80b56094e02d585ab80b56017202d5825f82eb20003047b0000c081400030c790000c21c4000301370000c000405ab05c9016ac1f6c05ab07d7016ac31bc05ab0169016ac15bc05ab08c5016ac07bc05ab0047016ac047405ab0c59016ac31ec059305c90164c07a4059308710164c08ac059305f90164c163c059305a10164c148405930c170164c0b2405ab0c15016ac2f1c0ff102c9843880b26068202c982a780b26147202c9861d80b26112602c9810b81e9a03df056f00f7c1a7c03df0acb00f7c19d413b101698438805a60fae016983ed805a618de0169809b805a6040a01698114805a6188a0169836c805a6054a01698257805a60956016982fe805a60966016984ea805a618b20169825b805a6025a016980b4807be058e01ef80f780b260b4202c9843a80b5203df012d00f7c311403df04af00f7c12cc03df09d500f7c15c403df0c7900f7c0b2c03df057500f7c07a403df013700f7c310c03df087100f7c27bc03df053500f7c0b5403df0c1500f7c0b4403df0a8900f7c2a9c184101698169805a6088601698220805a6188a01698257805a60966016984ea805a6096e0169834d805a6069e016983cf805a6098601698438805a60fb601698152805a60ae2016983eb805a603d201698431805a613f601698606805a60fee01698168805a605ae01698305805a6014a09708000c04dc000300310000404de085a01378215804de018601378247804de188a0137833a804de095e013784ea812ca00630a4b0018c231404a1000184388000608a60001822b800060002003180f7800c6006201378115804de0b1e013782d0804de0a42013782c8804de182e01378051804de1446013785e3804de0616013783fc804de04de0137845782ff2014703410051c2ef40691000181028000610e20001843180006000200a380218028e023a00a3862c8028e18f600a382598028e045600a382e78028e0bbe00a382c78028e0b4200a382908028e0b2200a382578028e182e00a385068028e0fe200a385f78028e165a00a385b08028e181200a3824f8028e005203408000c31e4000300010051c2764014702610051c0b2c014706750051c14440d3d000180008028e096600a382578028e188a00a3856581fc2000302050000c275400030c590000c19d4000300010051c1a7c01470acb0051c144404990001809780006022e0001808e8000618f2000184388000604a20001862280006052e000181658000617c600018257800060a2600018051800060dca000182598000613aa00018000804de03ca0137841f804de00520137816a804de0a1e01378641829b20053078d0014c0764005306230014c220c005301c903be400060b9a000182898000618f20001816580006024e0001808b8000610e2000183c8800061886000184318000609360001822f8000602da00018000800a60052013784bc804de0a1e0137816a804de03b20137851d804de12760137816b804de03f20b088051c04dc0147045f0051c05a4014700a30162405a615960169864280932026f0c7f009bc028c026f0acb009bc00f4026f0a6f01264028e10c600a381288028e12c602968018c31ec0063012f0018c04a4006301270018c0474006302050018c21c4006307910018c31e400630c430018c2224006308630018c114c006304570018c00c4014702030051c140c014705050051c142c014705eb0051c1804014705f10051c31f4014703e50051c126c01470c7f0051c3204014702510051c3114014702cb0051c0b5c014702c90051c2f8c014700f70051c2c94014705790051c01ac014706e50051c0b5401470bb10051c288c01470105060b400c618f600318099800c6025e00318096800c618f200318621800c6111200318438800c610c600318220800c608a60031822b800c6190e003182c3800c60b2a003182cb800c60b3200318644800c604a200318622800c60596003185f1800c6095e00318372800c60966003184ea800c617ca00318168800c60f16003185de800c605ae0031807b800c6006200a381a88028e093a00a38051804de0dce01378592804de05aa01378511804de03b20137853e804de182e01378311804de04420137828f804de020a01378463804de137a013780d6804de042e090c8051c15cc014701310051c049c014701690051c04dc014709270051c24a4014701670051c0874014702c90051c265c0147006b0051c084c014709930051c07b40ed90031863c800c6191200318165800c6190e003182c3800c60b2a0031863d800c6025a00318128800c6188a00318257800c60966003184ea800c617ca00318168800c6177a0031816b800c601ee0031825b800c60d36003181a7800c617c600318372800c6059e0031827b800c605a6003182cc800c60b2e0031823d800c6025e00318438800c610c600318215800c609360031822f800c607ca003180b6800c611be0031863e800c6006200a383d88028e176600a3842d8028e028600a381138028e128600a380e9820da006306450018c00c401470aeb0051c028c1915) (ReplayFast.packedGroup 3 0x5cf0122c0814048b011d0122c3164048b04b30122c12bc048b00670122c011c048b08890122c2f8c048b0b330122c2834048b02c9025a4090e10e20243839a8090e048a024385e38090a019301370064c047401930c7b0064c177c01930c790064c3154019309d90064c019c019308890064c000401930b7b025a401ce08f60073863c801ce188600738444801ce10e200738216801ce0856007384ed801ce13ba00738620801ce1852007380c3801ce02f6007384ea801ce13b2007383bc801ce093a007383be801ce0966007381b0801ce011e007381af801ce0c8a007381b1801ce010e00738106801ce095e0073825c801ce188a00738356801ce0d3600738529801ce069e0073816a801ce141a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc982598032610e200c982298032608ae00c98115803260b1e00c982d0803260a4200c982c880326182e00c98121803260192024580fa80916048a02d5824f80b560b5a02d583b080b56127e02d581a080b56069202d580ea80b560f1602d582a880b56037e02d583be80b56035604728122c1684048b05910122c1484048b0c170122c090c048b) (ReplayFast.packedGroup 0 0x326040a00c9808e8032618b2))))
def a0 : List (Nat × Nat) := [(0,0x2aa03cc15e09e03f813c076004), (20,0x2000f106782bc15a0a9), (24,0xaa80f304f024009e00f), (57,0x15501e609e03f8138076004), (81,0x4001e60f004c81e00e0060), (100,0x2aa047c1e608103f813c07600e), (155,0xf304f01fc0be04f), (180,0x1e60b004f02440fe04f01d808803c004), (247,0x155023c0f305b02780bc03b00f806401c004), (289,0xfd07981e00e0005), (356,0x62008e03cc15e09104081fc09e020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7900b4c1b7402d3024300b4c11ec02d300c900b4c222402d303ab00b4c1bb402d3034900b4c22fc02d306e500b4c2dec02d3076100b4c176c02d305d500b4c178c02d3051900b4c14ac02d30c1700b4c1b9c02d3010500b4c15e402d3069f00b4c05a404a1057983b0815e6182e057984b3815e609ee057982ed815e6085a05798215815e60cea05798247815e6096e0579834d815e610e205798431815e603ea05798281815e6041a0579833c815e60efa05798253815e61462057980df815e60b0a05798605815e612a605798110815e6042e09bc8281c07d40a0707610281c305c0a0705db0281c21c40a07078d0281c12dc0a07069b0281c0d3c0a07042d0281c10ac0a0706750281c123c0a070c210281c2ecc0a0701d30281c0fb40a0704a70281c28c40a0701bf0281c16140a0704730281c11c40a0702130281c08740a0701c70281c29cc0fdd03ed843180fb6085a03ed821580fb6162e075081d5c21c40757078d01d5c12bc075704b301d5c27540757035101d5c12dc0757069b01d5c081407570c5901d5c04cc0757024301d5c1e44075705c701d5c07640757000101d5c166c0757071501d5c0eac07db0a7701f6c1de407db083f01f6c1d8407db03ed0281c2a340a0708830281c305c0a070a150281c08840a07077d0281c147c0a0701050281c129c0a0709bd0281c082c0a0700a7061040eae095e03ab818581b9206a3038301a8c0e1c1841030b843880c2e1112030b810280c2e0966030b862c80c2e0246030b81a480c2e03b2030b82e380c2e13aa030b825b80c2e0d36030b81a780c2e085a030b821580c2e0cea030b824780c2e024e030b863c80c2e0dba030b862180c2e0452030b843180c2e0886030b822080c2e03ea030b83d480c2e17c6030b818580d460b360351838a80d46122e035180fc80d4611aa035181f280d4608020351847080d460fea0351851d80d46123a035183f780d4603da0b0881a4c1cd406930b33037640c2e03ea030b85f180c2e08f6030b844480c2e10e2030b821680c2e0856030b851880c2e182a030b823a80c2e1666030b859481bb2048705a10121c090c061704af0185c12cc061709d50185c12dc0617087504224090e0a420243860b8090e0b22024382d08090e0b1e024381158090e0486030b81a880d220487030b0121c11ec048706ad0121c12ac048705a10121c1644048705210121c305c0487024301d5c173c075700c901d5c226c07570c7901d5c04dc07570c4501d5c1c940757069f01d5c2dac0757067504ec40d260a420349860b80d260b22034982d080d260b1e0349811580d2608f60349843880d2603ea034981d580d260612034981a080d260692050385f18140e0f16050385188140e1516050380df8140e036e050382398140e0356077c81d5c07d40757030b01d5c16840757059101d5c148407570c1701d5c090c0757058f01d5c17e4075705df01d5c173c0757088901d5c21c40757045301d5c115c0757087501d5c12dc075709d501d5c12cc075704b501d5c127c0757005301d5c2ccc07570be301d5c01940757006901d5c2834075705a501d5c177407570c1501d5c2a6c07570a1f01d5c30ec075702b701d5c079c0757021701d5c2c7407570221047640c2e0b42030b82c880c2e0a42030b860b80c2e0486030b82c780c2e0456030b863c80c2e0882030b822180c2e139e030b843880c2e0002030b80fa80c2e0592030b85f180c2e06a2030b851680c2e178e030a81a8c21c406a3045301a8c115c06a305ad01a8c1d8406a3093f01a8c0d0406a3034901a8c075406a3078b01a8c154406a301bf01a8c1df406a301ab023940b260b3602c9843880b260f2202c980ff80b26085602c9850680b26108e02c982d280b2613f602c9854e80b260fae02c9851280b26112602c9847e80b2607ca02c981fa80b260efe091c8064c226c019302050064c310c019300470064c019c0193011d0064c3164019304b30064c12bc019300c90164c11bc05930c7b0164c173c059305df0164c1684059305210164c164405930c170164c0b5c059308bf0164c2304059304b50164c0b24141902d7844480b5e10e202d783cc80b5e106602d7825580b5e0d5a02d784ad80b5e05d202d785e382fc2019302050064c047401930c590064c12cc019304af0064c019c0193089b0064c08a4019308890064c21f4019308710064c110c019304410064c032405af0799016bc20c405af04ab016bc1e6c05af06ad016bc0dec05af0379016bc0f2405af03cd016bc246405af04c9016bc1e5c05af0bf1016bc130c05af034f016bc2f0c05af0c7b016bc229405af05a1016bc182c05af0bc7026540326040a00c9808e8032618b200c9825980326095e00c9863c8032618aa00c984ec8032600ce00c9811480326111200c9843880326085a00c9821580326019202d7841480b5e18f602d7834780b5e043202d7806180b5e178602d7805a80b5e026e02d7824080b5e094e02d782a880b5e05ae0351824f80d4617c60351859980d46141a0351825a80d460b920351854e80d4614e20351851280d4607ea08d6816bc047405af00c9016bc31ec05af0137016bc02d405af0bc3016bc129c05af0551016bc21c405af078b016bc0d3c05af042d016bc10ac05af048f016bc1bdc05af0c79016bc315405af09d9016bc222405af0229016bc20a405af068f016bc120405af047b016bc1ec405af0205016bc316405af04b3016bc12bc05af010d016bc03bc05af0043016bc226c05af0225016bc114c05af0457016bc27ec05af0a0d016bc0b5405af0223016bc288c05af05db016bc161405af0a8b016bc305c05af0217016bc147c05af0105016bc26f405af0967016bc088405af04e7016bc2f5405af0471016bc12d405af0519060f40b56111202d5843180b5608a602d5822a80b56186602d5828780b5614da02d584c280b56044202d5810e80b56048a02d5841b80b560b0602d585de80b56126e02d582f682fba048b04530122c115c048b057f0122c16b4127d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3ab821680eae085603ab824780eae096e03ab834d80eae026603ab809680eae025203ab863c80eae0dba03ab812180eae188603ab843880eae08b203ab822980eae0a1e03ab82b280eae0a4e03ab837680eae0dce03ab800080eae0b3603ab81a480eae075605798610815e607da05798253815e614b2057980f8815e6164e05798035815e60dd6057982d9815e60bde057980b3825420757087101d5c218c075700e101d5c19e407570afb01d5c129c0757021701d5c02b4075701bf01d5c295c0757024f01d5c291c107d034982d2827ea02d304af00b4c12cc02d309d500b4c0d4402d3042d00b4c10ac02d3067500b4c123c02d3020500b4c316402d3013300b4c04c402d3012d00b4c048c02d3) (ReplayFast.packedGroup 2 0xaf3088902bcc218c0af3064702bcc12dc0af3069b02bcc0d3c0af3022902bcc110c0af3044102bcc2e340af300e102bcc03640af30c2102bcc2be40f2d03ab843180eae095e03ab825980eae13aa03ab833a80eae02d203ab83e180eae040a03ab862c80eae025e03ab844480eae156e03ab837280eae020a03ab828f80eae06a2))))
def a1 : List (Nat × Nat) := [(100,0x11f07981fc09e03b), (180,0x1744aa80f307881fc09e03b), (289,0xaa80f304081fc09e03b), (290,0xfd07983b01c20ad), (356,0x2e803f41e60b6057827c0e0010), (362,0xe065f80b804401e60f007082b410007f032013c02200e), (363,0xba055509703f41e607803800f8060012), (389,0xbf255407983c415809f03f813c07602d), (420,0x6782b413e091), (424,0x19cc1e6005), (469,0x5d12aa03cc0fe07d02780ec062020), (502,0xd3616007982000fa06102f013c092020), (641,0x6b033985e02c00f307882b415209f04001fc09e04c01b8088040010), (700,0x6730b803cc10007f03e81c409e030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4590056c114c015b05090056c07dc015b05a30056c19e4015b00d10056c1544015b05a50056c1574015b05a90056c1f2c015b02690056c1ef4015b04d50056c24c4015b00ad006bc005c01af060d006bc0094064500d184448034610c600d1838683112014302430050c10ac0143047b0050c21c4014307b10050c030401430c7b0050c04bc0143012d0050c04ac014301190050c0e1c0143020d0050c0354014306ad0050c032401430c430050c2224014308630050c10b4014300a10068c175401a300d1006bc035c02d308c100b4c088c02d3016901d5c1634075705a301d5c229c075702ef01d5c1c34188902ef82a880bbe0aba07428111c310c044708890111c218c044708790111c0eb4175101698050805a601aa0169823d805a60d5a01698215805a610e2016983d8805a6048601698060805a618f60169808c805a6025a01698097805a601a20169806b805a60a320169829c805a60bc6016982ea805a60236016981c3805a6041a016980b48088e0ec2022381a08088e063a022385008088e0afe022380008088e0f7a022383d38088e0b360223852c8088e002e0223810b8088e03e209ac80b4c21c402d3030900b4c0c1402d302fd00b4c2ca4000100d782f08035e040200d781068035e0efa00d784388035e08b200d782298035e141a00d783c38035e0f3a00d783ed8035e0fae00d783de8035e09aa00d7845d8035e151200d7806b805a613f60169833b805a6124a0169845c805a603c601698072805a612060169856f805a60a5202ee8072c0c2401cb00db01824035e085a00d782c68035e0b4600d782a78035e0e8608a68068c080401a3020d0068c1df401a308710068c10b401a302230068c18c401a3050f0068c149c01a30a0d0068c2ae401a307db0068c163401a3054f0068c1d0c0f4d00a1812180286085600a1823d8028610e200a183d880286018200a1863d80286025e00a1809680286022e00a1806a802860d5a00a1825580286045200a184448028610fa00a184318028608a600a1822b80286014200d1825b8034613aa00d182598034601ae00d1831880346130600d1806880396093e00e58110803960b5a00e5812280396127e00e58254803960b1600e582c680396181e0abc806bc090c01af00d5006bc10ac01af047b006bc21c401af07b1006bc030401af0c7b006bc045c01af012d006bc04bc01af00a1006bc12dc01af09d5006bc035c01cb04b30072c046c01cb01230072c083401cb077d0072c0e1c01cb0c790072c222401cb0c330072c039402d306bb00b4c1e9c02d3021700b4c05a4075701f701d5c1ecc07570b3301d5c0c74075702c90000405a6141a01698259805a608f601698444805a610fa01698438805a610c601698230805a6095201698500805a60a9e016983de805a60f66016982fe805a6166601698423830ea01cb08c10072c1af4184900d782598035e048600d782158035e08f600d784388035e0f6200d780608035e18f600d780918035e070e00d7806a8035e18f200d784448035e08a600d7822b8035e044600d785118035e093e00d785998035e096a00d780008035e03ea00d785f180b220143042b0050c11ec014308710050c1ec4014300c10050c08340143077d0050c0e14014306ad0050c08a4014308630050c110c014304410050c114c014304570050c1a6c0143034f0050c1e7c014304c30050c0344014308450050c15f4014300d70050c0394014304a70050c2a24014300a100b4c18d40f7900e5843180396140200e583de8039601b600e58460803960a2e00e5800b825ea01b70871006dc3054141900a18050825ca01af034f006bc218c01af07ef006bc2a1c01af071f006bc129c01af05eb006bc195409a900d181c280346111200d1843180346088600d182208034608a600d1822b8034608aa00d184c280346171a00d1810e80346044200d1806d803460f2e00d180688035e0fde00d782f48035e126e00d78283824fa01ab0243006ac081401ab0229006ac222401ab0863006ac110c01ab0441006ac114c01ab042d006ac115c01ab042b006ac12bc01ab04b3006ac275401ab0c59006ac12dc01ab0675006ac04bc01ab069b006ac123c01ab034f006ac05a401ab07c3006ac191c01ab03ab006ac305c01ab05f1006ac175401ab0985006ac2e3401ab0221006ac035401af0c21006bc039401af00db006bc1b9401af0797006bc16b401af0b91006bc24fc01af05e903f740356043a00d5825780356096600d584ea80356096e00d5834d80356069e00d582298035608aa00d5806b8035601aa062783738189e0fde062782f48189e0bda093682f8c0eac0be30c1702f8c22240be3086302f8c090c0be3020502f8c12bc0be304b302f8c31640be3012f02f8c27540be3067502f8c05a40be307c302f8c191c0be304b702f8c1a6c0be3034f02f8c10b40be3042b02f8c123c0be3012d02f8c08a40be305f10313c2e340c4f02210313c189c0d1f02170347c11840d1f04a70347c09140d1f01b70347c1b940d1f077d0347c2bcc0d1f020b0610417c6075605f1860b817c6095e05f18259817c613aa05f1833a817c602d205f183e1817c606a205f18216817c6085605f18247817c6096e05f1834d817c6040a05f1862c817c6025a05f18121817c608f605f1863c817c610e205f18431817c6040205f18287817c60aca05f1829a817c60a4e05f18376817c60dca05f18373817c6000205f182d6817c603ea05f182cd817c6069205f18133817c609ee05f182e6817c6176605f183d8817c60c4605f18453817c6042e05f18230817c6094e05f18500817c6146205f1852c817c6142a05f18286817c611ae05f182f881a3e07ca077e8311c0d3c0c4708630311c15fc0c4705e90311c129c0c470aa503f7417360b5a05cd82298173608ae05cd84498173603aa05cd849f81736128605cd80b6820fa075704af01d5c12cc075709d501d5c19d40757016901d5c1f0c0757020501d5c31640757012f01d5c090c0757057901d5c17540755) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdd85f180376167a00dd806b803760f1600dd80df80376023200dd852b8037608e600dd810b80376035a00dd84de8037609aa00dd81108037601c200dd81ca8037601ba01698587805a615ae01698100805a608ba01698605805a6099604c8808cc21c4023301bf008cc1e2c023307a9008cc1df40233042d008cc10ac02330587008cc20fc0233091b008cc121c023303e5008cc05540233077f008cc06b40de500d784388035e0f5200d782538035e060a00d7817a8035e090600d7834d8035e0cea00d786128035e13aa00d7828c8035e0a1e00d7825a8035e068200d780ec8035e0b3600d780148035e14ee083e8056c10ac015b047b0056c21c4015b07b10056c0e1c015b06ad0056c218c015b) (ReplayFast.packedGroup 2 0x8cc07d402330871008cc10b4023307df008cc06fc0233011900b4c1b440c2100dd80968037610c600dd833c8037603ea00dd809980376025600dd808b8037610fa00dd81c2803760f3600dd8106803760efa00dd82158037608f600dd8438803760f6200dd844480376088600dd8220803761182))))
def a2 : List (Nat × Nat) := [(80,0x15501fa0f303f813c09a03b), (86,0xba05540b0053823c11c07982840fa05e027813407c03c), (104,0x2e8155029c11e07982780bc05702780f8040004), (106,0xba255407981fc09e03b), (107,0x15502fe0f3070027c0c002c014008002200e), (109,0xba00f3078838409e010), (110,0x2d315502fe0f305b028013e08003e81e80bc04f02680f0040011), (114,0x2e803cc158070030013c058010), (140,0xfc07983841980b6050027c122060), (375,0xdd06d033014209f), (742,0x1fa0f306682c015e0ad), (785,0x1bbc2c010107e83cc0ae020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x750056c090c015b02050056c31e4015b0c430056c08a4015b0c590056c3154015b0beb0056c1284015b09d90056c14cc015b00490056c01ac015b00250056c27ac134100a780f48029e00ea00a781218029e040a00a7863c8029e045200a782c58029e0b6a00a781008029e0b9200a782ee8029e0bce00a780518029e014200a780788029e025e00a7862b8029e17da00a7845f82cba014702010051c1104014704430051c273c014708890051c28b4014708470051c0bdc0147032d0051c14dc0147005305ad401d608f60075806a801d60d5a00758121801d6188600758220801d60886007584e7801d6111200758438801d603ee007582ea801d600ea00a3805a8028e0a2a00a382b68028e0bae00a382808028e18f600a385068028e0fe200a383de8028e188a00a380918028e025e00a383ce8028e069200a3859c8028e141600a3854e8028e0b1600a382da8028e0e6a00a380508028e145a00a3823c8211a014308890050c218c014304530050c115c014309830050c08840143093f0050c305c01430ab70050c15e40143049f0050c27540965007582ea801d603ee0075806a801d6048600758064801d6111200758438801d610c600758229801d608ae0075803a80286014200a3809b8028e188a00a3863d8028e118a00a384568028e0a2200a380978028e0f7a00a385068028e130600a383ed8028e13f600a381108028e0b1600a382da8028e127e00a3860b8028e156e00a382bc8028e093e00a384ea812ca014300750050c07dc014300010050c0354014302430050c0814014308710050c10b4014307a90050c028401470a0d0051c1e1c014703490051c028c014f07bd0053c15c4014f07f10053c1f5c014f058b0053c165c014f05c90053c029c015b01bf0056c2964015b0a150056c183c015b08d70056c0fd4015b015304724029e048600a781028029e111200a785fc8029e060a00a7818c8029e024600a7845f82a82014708710051c035401470a0d0051c0d24014701f50051c090c014702050051c222401470a9d0051c1f7c014703190051c2fe4014703050051c22fc0147012305504028603ea00a182ea8028603ee00a1811480286111200a1843e8028610c600a1822180286088200a18460802860a2e00a1828980286178200a1819f8028617f200a1825380286095200a1809580286025e00a1834d80286178600a185c680286130a00a1824c8028601a600a183388028607b60796803ac175400eb01f7003ac000400eb00d5003ac090c00eb0205003ac31e400eb0871003ac028400eb01f5003ac1ea400eb00750051c0d2401470a0d0051c2304014705170051c144c014706bd0051c2f040147078d0051c2fe4014704a70051c0ca4014701230051c1a6c014702230051c128c0147059b0051c076401470a770051c20fc110500758050801d603ea007580fb801d601aa0075803a8028e17c600a3828b8028e0a2600a385e080c1200eb00a1003ac07dc00eb00d5003ac31e400eb0c43003ac110400eb0443003ac273c00eb0889003ac21c400eb0a0d003ac039400eb00a7003ac1ef400eb0571003ac1fc400eb07d7003ac282c00eb07d9003ac162c00eb0597003ac211c00eb08bd003ac0d0400eb00a3003ac0bdc00eb032d003ac2ccc00eb0a15003ac012c00eb00750056c07b4161100a780fa8029e10e200a7854d8029e0fbe03408050c07dc014300d50050c090c014300c90050c2224014308710050c04dc01430c450050c31ec014308c50050c22b4014305110050c048c014307bd0050c283401430c4b0050c2a74014307db0050c0394014307350050c2ccc108d0001806a8000604860001823d8000601920001844d800061886000184448000610e20001821580006070e000183d88000601820001863d8000602460001809580006025e0001805080006182e0001805380006188a00018000802b601a200ad8392802b6115a00ad8280802b60baa00ad8288802b60f7a00ad8191802b6141a00ad8625802b60fb600ad8072802b6166608468053c310c014f00c90053c0354014f042b0053c11ec014f08710053c1ec4014f00c10053c090c014f0c7b0053c046c014f012b0053c04b4014f00a10053c305c014f051f0053c02b4014f01050053c04cc014f012f0053c1104014f04430053c273c014f00dd0053c1754014f03230053c0464014f0c3d0053c029c01cf05150073c1ef401cf09bd0073c283401cf0c4b0073c2a6c01cf00e70516404660486011982158046608f601198438804660f62011980608046618f6011980978046601420119860b8046601aa0119828f80466020a011986218046601920119808d8046602560119809680466015a0119806e804660baa01198191804660ba6011980fa804660252011980938046602460119863c80466023201698460805a617c60169828b805a60a260169835e805a60f7a016983f8805a6178201698253805a6065201698182805a609060169807d805a60446016982b1805a60cea016984ea805a2064708890191c218c064700e104c14088e1112022385bd80c6202d305db00b4c21c402d307a900b4c081402d301d900b4c166c02d30bb100b4c29dc02d3006b00b4c20fc02d304a100b4c18040a19011981218046601aa011982158046608f601198438804660f62011980608046618f60119805080466182e0119828f80466020a011986218046601920119808d8046602560119809680466015a0119806e8046603ea0119809780466024601198106804660efa011981c38046618f2011984448046610c601198506804660f0e011981a480466023201698182805a6166601698579805a6108e016983d0805a60fb6016982b881ef201bb0871006ec1ea401bb0c17006ec04b401bb042b006ec11ec01bb07b1006ec030401bb020d006ec1df401bb06ad006ec31e401bb0c43006ec218c01bb0679006ec037402d30a0d00b4c1e1c02d3034900b4c19dc02d3011900b4c0ca402d3030500b4c0bd402d3053100b4c14a413dd) (ReplayFast.packedGroup 3 0x59b0072c076401cb078d0072c29d401cb09170072c305c01cb08d50072c0fb401cb04010072c2964060900ad8438802b60f5200ad823d802b601aa00ad8356802b608b200ad8229802b603d200ad83c3802b60b4a00ad8053802b60fb600ad83eb802b6144a00ad83de802b609aa00ad845d802b6100e00ad845c802b6120600ad80568039601ba00e580728039e0a5200e782588039e061602f68072c037401cb0c790072c310c01cb00e50073c1b8c01cf00b50073c30f401cf052b0073c305c01cf02c9017e403760a6a00dd829381b8a015b0c790056c0344015b05fd0056c01d4015b02430056c0814015b0c430056c08a4015b09ef0056c02b417d900d182ba803460a6602f08056c17f4015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe5850680396118200e585f18039617da00e5818180396093e00e5808b80396025a00e5827b80396096600e584ea803960cea00e5861080396176600e582478039601ca00e78611825ea01cb01f50072c2f8c01cb049f0072c12cc01cb09d50072c12dc01cb08710072c1ea401cb04430072c080401cb05190072c143c01cb02fd0072c0c2401cb) (ReplayFast.packedGroup 1 0x2b603ea00ad803a802b6000200ad806a802b6048600ad8102802b6045200ad8431802b6085a00ad8215802b6015a))))
def a3 : List (Nat × Nat) := [(0,0xaa80f303f813c09a03b), (58,0xaa80f303f813c076021), (80,0x2e010007982f015808003f81c409e030), (81,0x3cc1e00b605882b015008003800ec040010), (83,0x2aa03cc1620ac04881fc09e03b), (86,0x15501e60ac04f81fc09e03b), (104,0xf305b02a0072019), (110,0x5602a00e2031), (273,0xaa812e079838015c06001d80dc06000e), (401,0x5c01e608003e81c409a030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa385f38028e0a6e00a380538028e095e00a382598028e13aa00a3825b8028e101600a383748028e0d3600a381a78028e0cea00a382d28028e00ea00a382378028e0f3a00a383c38028e025e00a380968028e18f200a384448028e10c600a382168028e085600a382308028e12e200a381db8028e042600a3825f8028e154a00a3858b8028e0caa00a383f78028e10ca00a386108028e109a00a3826b8028e15e600a3833b8028e038a00a3805181f5a014f01290053c049c014f089b0053c0004014f07990053c12ac014f0c790053c310c014f02290053c2224014f087d0053c21c4014f08630053c110c014f04410053c1ab4014f08310053c0dec014f03790053c0df4014f03c90053c0f34014f02e30053c193c014f06870053c1e5c014f01f10053c1a64014f00fb0053c118c014f09950053c174c014f05f50053c07b4014f0b810053c285c095100758438801d6000200758508801d60f3a007583c3801d6023e00758091801d61136007583cc801d6095600758444801d608b200758229801d600ea00a782d28029e069200a785f38029e0a6e00a785508029e17e200a782e48029e153a00a782cd8029e0fae00a785128029e124a00a7845d8029e03ce00a784038029e03c600a7845c8029e120600a78053802b60d5a00ad81bc802b605b600ad83a380b82014f01210053c047c014f04af0053c1b9c014f06eb0053c14a4014f0c730053c0124014f01f90053c2674014f01fb049c401d610e2007583ce801d6113600758000801d60f3200758255801d6019200758444801d6026e0075803a8029e095e00a782598029e13aa00a7825b8029e101600a783788029e115a00a785ef8029e13a600a783ed8029e0dca00a782e481c4200eb0889003ac21c400eb06ad003ac311400eb037b003ac0de400eb08ad003ac246400eb02a9003ac2fc400eb05c903ed400060192000186218000610e2000181218000601aa0001803a80006000200a7809b8029e188a00a7863d8029e118a00a784568029e12d200a7808b8029e0f7a00a7801e8029e015a00a785068029e0f3a00a784e98029e014e07da8056c218c015b086b0056c321408bd0001803a80006000200ad806a802b6048600ad863c802b6188600ad8438802b608b200ad8229802b6015a00b581a4802d6141a00b58460802d601ca00b58100802d60a5e00b5828c802d60a1e00b58073802d6025200b58096802d6016a00d786198035e099600d7817b8035e065a00d784228035e068a00d7818e8035e096e00d782518035e093200d782cd8035e13aa00d782e68035e182e00d7806b8046614b2011980f880466164e01198035804660942011982d9804660bde011980b38254201af034f006bc2f0c01af0c43006bc08a401af0889006bc21f401af0863006bc12a401af0b17041e402d6048600b5806a802d610e200b58056802d6069200b58506802d601ca00b5828c802d60a1e00b58073802d6026600b58098802d6025a00b58297802d60bc600b58100802d6118200b580fe802d60f5200b5803a802d6000200b58621802d608a600b5822b802d6144600b5860b802d6020a00b584b3802d609ee00b5808c802d601ae00b5805a805a60cfa0169861c805a60f7a016982b1805a602a60169818f805a605f2016982cd805a603b201698014805a614ee083e80a9c218c02a7087900a9c084c02a7045300a9c115402a7058100a9c2f9402a7094100a9c2754183501198438804660f1a0119863c804660aa2011980df804661652011982c280466096a011981888046605da011982398046613aa01198109804661766011980e98046608e20119810e80466038e0119853980c7a01cf02050073c21c401cf0c7b0073c315c01cf0bc30073c02d401cf034f0073c129c01cf0c330073c1544165100e5806a8039610e200e5805680396069200e5850680396118200e5803a8039608f600e5835680396048600e5863c80396188600e5822180396088200e5821680396085600e580728039e043200e782478039e178600e7805a8039e017600e780608039e0dee00e7833a8039e069e00e782538039e0f5600e784ea8039e13b200e783c58039e0aa200e782618039e096600e78073804660232015386198054e02a60169860b805a6180601698574805a6048a016982bf805a60bfa016983be805a6044201698239805a6035a01698536805a603560169826a805a60fe609ec80a9c01d402a7047b00a9c035402a706ad00a9c090c02a70c4300a9c222402a7051f00a9c041402a709ab00a9c03dc02a700f900a9c1fbc02a7058300a9c2ef402a7086900a9c135402a7057504f64046608f601198356804661886011984448046610e2011984318046608a60119822b804661446011982c280466182e0119828f80466020a011984d58046601ee01198543804660fde011983be80466177a011984308046609aa011983de804660aea011984f282cb201cf042d0073c10ac01cf00e50073c123c01cf06750073c275401cf04b30073c2f0c01cf00b50073c129c01cf034f0073c1bdc01cf00d50073c21c401cf00ad0073c0d2401cf0a0d0073c230401cf00750073c090c01cf04530073c115c01cf01170073c04bc01cf01330073c309401cf02d50073c1b8401cf0a230073c0e9c01cf03a90073c298c182d00e5806a8039610e200e5805680396069200e5850680396118200e5803a80396000200e581218039618f200e584448039610c600e582298039608ae00e5822a8039618f600e5808b80396025a00e5809780396184a00e584bd803960d3600e5861180396069e00e586108039613aa00e584ec80396096600e580728039e186600e785368039e130a00e783238039e044200e7810e8039e05aa00e782538039e17ee00e7843c8039e042e00e781098039e11da00e78474820da01cb0c430072c222401cb04530072c115c01cb04550072c288c01cb0c170072c147c01cb09ef0072c2e1401cb02030072c14c401cb07ef0072c12c401cb05810072c071c126d) (ReplayFast.packedGroup 3 0x833005ac1684016b05350050402b6025a00ad8091802b6188600ad8431802b60b1e00ad805a802b608c200ad8311802b6042e08a68051c226c014700010051c1e64014704ab0051c21c401470a110051c0d2401470be70051c14dc014700a70051c12bc014704b30051c2754014704b70051c1a6c01470c790051c1b74014705a50051c048c01470c430051c07c4014700ad0051c129c014700b50051c163c014500b58255802d6111200b58438802d60baa00b582eb802d6130200b585ef802d6153a0bf08056c12bc015b05a50056c21c4015b079d0056c2224015b04590056c06fc015b0a590056c29c4015b080903764028e113600a380008028e0f3200a382558028e10e200a385088028e0692))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5370051c029c014704af0051c12cc014709d50051c12dc0147069b0051c19d401470c790051c1b74014705a50051c01d40147046f0051c04bc014701290051c310c0147042d0051c10ac014700a30056c2694015b09b70056c0414015b01090056c01ac015b0c170056c12fc015b06eb0056c16ec015b00ad005ac129c016b0c15005ac15fc016b) (ReplayFast.packedGroup 1 0x147089b0051c0004014707990051c12ac014708710051c2844014703490051c2f9c0147))))
def a4 : List (Nat × Nat) := [(0,0x55407981fc09e03b), (58,0x5fc1e607f02780ec02000e), (81,0x17f079827c0fe04f01d80a804c010), (83,0x2e805fc1e609f03f813c07803b), (169,0x2c00f907983c417808003e81840bc04f01f008002200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7990015c12ac005701190015c10b40057002b0053c029c019304af0064c12cc019309d50064c12dc0193069b0064c047c019305170064c144c019305150064c032402cf0bdf00b3c01d402cf04a700b3c193402cf01bf00b3c035402cf059b05854047e1136011f80008047e0f32011f82558047e003e011f80528047e03ea011f85f18047e17ce011f80158047e014e011f808f8059e095e016782598059e13aa0167825b8059e0d36016781a78059e17d2016784318059e022e016784358059e025e016780968059e0256016780918059e18f20167808c8059e10e2016784bd8059e12f2016780908059e01ca016782538059e0aa2016780b3805a61842016981c0805a607260169806a805a615ce016980ff805a616520c3280b3c007c02cf00a500b3c154402cf04b300b3c275402cf04b700b3c1a6c02cf034f00b3c07d402cf0be900b3c218c02cf011700b3c21ac02cf012f00b3c048c02cf0c7900b3c226c02cf000100b3c1e6402cf04ab00b3c046402cf087100b3c0e1402cf039900b3c035402cf0a6d00b3c07fc02cf0b29061940486096e01218405804861112012184388048610c60121821580486072201218610804860f62012181cb80486075a0ad6808fc12bc023f04b3008fc2754023f04b7008fc1a6c023f034f008fc21c4023f07a9008fc14bc023f0519008fc143c023f06e7008fc2fc4023f0c33008fc166c023f01d9008fc00a4023f0a77041f4029e003e00a780528029e024e00a7863c8029e113600a780008029e0f3200a782558029e023200a786218029e0d5a00a780538047e06f2011f81be8047e0bee09ae8015c007c005700a50015c07d400570be90015c04b4005701170015c31e40057089b0015c0004005707990015c12ac005701190015c218c0057002b008fc039c023f00c9008fc047c024309d50090c12cc024304af0090c1ab4024300a70090c202c024305e30090c17e40243051f0090c17f40243097b0090c25e402430c070090c2df405cd011f80158047e0192011f844d8047e0002011f83cc8047e0956011f80738047e0736011f827b8047e03da011f800f8047e014a011f80fa8047e17d2011f84318047e022e011f84358047e0246011f863c8047e0232011f84448047e10e2011f82158047e096e011f834d8047e1016011f83568047e0f62011f82578047e1842011f85d98047e0702011f85298047e01aa011f82cd8047e142a011f841d8129a01ab0889006ac089401ab06ed006ac1464174d00c9844d80326000200c983cc80326095600c9807380326073600c9827b80326003e00c980528032610e200c98215803260ba200c9828b803260a2600c9828a80326014e00c985ef8032600ea00c9825780326096600c984ea80326096e00c9834d80326101600c98253803260f6200c983c580326163600c980dc82eca005701ed0015c007c005700a50015c07d40057012f0015c04b400570c790015c226c005700010015c1e64005704ab0015c0464005708890015c21c4005708630015c0ecc005703af0015c0394005700c90015c03540057002b008fc12bc023f05cf008fc1754023f0517008fc12cc023f0bdf008fc2754023f04b7008fc1a6c023f080b008fc20ac023f034f008fc129c023f0bd7008fc30bc142901198171804660dba0119835680466096604ae8073c10b401cf042b0073c1a6401cf04bf0073c1ab401cf06750073c12bc01cf09d502594035603da00d5800f80356014a00d5809680356113600d58000803560f3200d5862180356045200d584448035610e200d5843180356088600d5822080356085a00d5807d80356005600d581d78035600ea00d5806480356095e00d582598035613aa00d5825b803560c9a00d5834d80356069e00d583cf80356098600d5806a8039e01ca00e782538039e105600e7850a8039e177a00e782cd8039e0fde00e783058039e0dda00e7828c82e1201cb058f043c40356188600d5811480356111200d58431803560bf200d5828f803560bfa00d585c080356182e00d585ef80356140204a68064c007c019300a50064c049c0193089b0064c0004019307990064c12ac01930c430064c1ab4019300a70064c0de40193037d0064c17dc08c500a5844d80296000200a583cc80296095600a580648029618f200a5809b8029601ae00a58525802960a2200a58382802960c6e00a5805180296096600a58257802960d5a00a5817180296005e06988051c10b40147042b0051c2754014706dd0051c19d40147002f025f401d60532007583748135a003f012d000fc04a4003f089b000fc0004003f0799000fc12ac003f0863000fc2844003f0075000fc11bc003f00a3000fc0354003f01f7000fc157c003f054f000fc169c003f0c6f000fc1fdc003f07f9000fc2fd4003f00d7000fc1924003f001f0052c293c014b00a504b84035e058606d8806ac000401ab0a11006ac226c01ab0799006ac12ac01ab0c43006ac21c401ab09fb006ac2f9c01ab0537006ac035401af02c3006bc193c01af0823006bc00d401af0a9d01544035608de00d5800080356142200d5844d803560f3200d5825580356019200d5863c80356188600d58438803560de200d58356803560e4a00d58257803560b9200d5854e80356096600d583eb8035618de00d585ef803560dba00d582b780356004e00d5801a825ba014708710051c000401470a110051c1e74014707870051c226c014707990051c12ac014702050051c31e4014705a50051c0d2401470be70051c14dc014700a70051c12bc014704b30051c1b74014700ad0051c028c01ab01f9006ac02d401ab06ed006ac012c01ab06e7006ac19dc01ab07d9006ac290c18d500b58438802d6069200b582d2802d60f3a00b58221802d60b9200b582cd802d6127200b58512802d607ee08d48056c21c4015b03490056c2f9c015b05a50056c1e74015b07870056c1104015b01fb0056c014c015b0bf10056c1724015b059b0056c24e4015b0a250056c2494015b03e90056c201c11c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f84058007e0f36001f82648007e0f2e001f825c8007e0986001f81a78007e010a001f84528007e0906001f825d8007e044e001f80db8007e180a001f801d821ca000302050000c310c0003089b0000c0004003f0799000fc12ac003f002b000fc007c014b0c590052c31ec014b04b30052c08ac014b05df0052c17e4014b058f0052c1684014b05210052c1644014b04af0052c20cc014b0c170052c1ab4014b07610052c0b5c014b037b0052c0ddc014b02e70052c2f9c014b00690052c2674014b00db0052c00541811002b805d800ae018200e6800fc007c005700a50015c07d400570be90015c21c4005707a90015c218c005701170015c21ac005701230015c31e40057089b0015c00040057) (ReplayFast.packedGroup 2 0x52c21c4014b00010052c276c014b09dd0052c05ec014b077d0052c310c014b08890052c12dc014b0c610052c294c014b010704c54007e10e2001f80008007e13b6001f84ee8007e02f6001f83be8007e041a001f86218007e1112001f843e8007e0886001f82208007e085a001f82158007e078a001f81e48007e079a))))
def a5 : List (Nat × Nat) := [(0,0x7981fc09e03b), (15,0x5f81e60e103f8178076023), (21,0x5a707981fc0be04f), (58,0x2bf83cc130018), (81,0xc420f305b016803e017), (82,0xce617e07981fc0bc03b), (86,0x169c1e60b604f824407602b), (90,0x1e60ba057829813e091), (106,0x17e425c0f30570190076037009004401c004), (107,0x2d383cc13c01e), (114,0x5800fe06102f01600a0011), (115,0x2d383cc0b4056), (140,0x2d383cc16c036), (144,0x33985381e605e02c803801a009)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6d003cc1dfc00f30bdf003cc285400f30a17003cc197400f30595003cc165c00f3040104a1401de10e200778000801de13b6007784ee801de02f60077803a801de0972007781c1801de030e00778043801de093a00778365801de18f20077825b801de13b20077823f801de003e007781d8801de188600778216801de0856007783cc801de0746007781b9801de06ea007783df801de020e0077803b801e60bea007982fc801e6022a0079822d801e6010209a6803bc21c400ef0001003bc276c00ef09dd003bc05ec00ef0075003bc12e400ef0383003bc061c00ef0087003bc127400ef0799003bc12dc00ef09d5003bc029400ef024b003bc11fc00ef042b003bc007c00ef03b1003bc10b400ef06cb003bc0e8c00ef07bf003bc041c00ef04b3003bc12bc00ef07bb003bc1ab400ef038d003bc0e2c00ef038f003bc31e400ef09d9003bc310c00ef0889003bc26ac00ef00f7003bc0a3c00ef00a7003bc01dc00f300f3003cc030400f3028d003cc160400f300790064c0a2c01930bbd0064c13540193051303ba401e600ea0079823f801e6085600798000801e613ba0079800f801e6076200798216801e610e2007984ed801e602f60079825c801e60d96007981d1801e60f7e00798083801e618f20079825b801e613b200798621801e61112007984d5801e601ee00798147801e6014e00798067801e613aa00798052801e604960079825d801e6069e00798259801e607160079810c801e60efa007980c3801e610c60079805c801e60a2a0079813d801e600f209748060c2224018308630060c143c130900a781ba8029e06e600a786218029e111e00a784d38029e052200a781038029e0bd2088c803cc21c400f307a9003cc1f9400f30779003cc085c00f300790053c09e4014f06ab0053c0504014f092d0053c165412350079810b801e60a2a007981ba801e606e6007982fe801e60156007984d3801e60e360079803c8029e093e00a7800a8124a014b07e50052c21c4014b09db0052c2774014b017b0052c1df4014b01870052c1de4014b013d0052c2254014b0a250052c1724096900758000801d613ba0075800f801d607620075810c801d610e2007584ed801d602f6007583be801d6041a007580c3801d60ef200758621801d6111200758221801d6088200758216801d608560075834d801d6101600758433801d614a6007581a7801d6014a007581e0801d6020e007583cf801d613560075803a8029e01ce00a782408029e097e00a782558029e0cea00a7837d8029e0dc200a783cc8029e13aa00a781d38029e075200a786148029e00e600a7824e8029e096600a780fa8029e06be00a7805380306094e00c18060803260f2600c9863680326027a00c983eb803260f6e084e8060c0004018308630060c114c018304570060c07a4018305150060c25d4018300c70060c044c01830c5b0060c1d1401830a630060c143c0183049f0060c305c01830a2302654029e043600a6803ac0d3c00eb0219003ac21c400eb0001003ac276c00eb09dd003ac05ec00eb077d003ac061c00eb0c79003ac310c00eb0459003ac114c00eb042b003ac02fc00eb00b1003ac0ee400eb03b5003ac129c00eb078b003ac029c00eb0799003ac1bc400eb04ab003ac154400eb0119003ac1ab400eb0ae9003ac03dc00eb04af003ac305c00eb07ef003ac147c00eb0583003ac2ef400eb0861003ac22ec00eb00750060c31b40183077f0060c2f7c01830a150060c1414018305950060c166c018309310060c1bb4018306eb0060c1464171d00a784388029e000200a784ed8029e13ba00a780bd8029e0efa00a780c38029e0ef200a7863c8029e111200a784318029e085600a786318029e13aa00a784ec8029e096600a7807b8029e095e00a783f78029e0d5a00a786228029e0b0600a785de8029e10c200a7852b8029e18da00a783bf8029e09b200a782128029e084600a7850a8029e142e00a782ca8029e0b2e00a782cd8029e080200a7839a8029e096a00a784a18029e093a00a7834b8029e0a3200a785b98127a014b069b0052c0d3c014b08710052c0004014b09db0052c2774014b017b0052c1df4014b0a530052c219c014b080b0052c007c014b03b10052c0864014b01870052c31e4014b0c430052c2224014b02250052c110c014b04410052c3184014b09d50052c2764014b04b30052c12bc014b06ad0052c12ac014b07990052c30a4014b00a50053c02fc014f01090053c02c4014f03b50053c3114014f09ab0053c129c014f00f70053c03e4014f078b0053c1544014f07ef0053c1e5c014f04650053c2ba4014f05830053c0f4c014f03d50053c1274014f0c170053c2ef4014f04730053c26c4014f03610053c1354014f0c6d0053c084c014f010b0053c144c014f057504c64029613b600a584388029613ba00a580c380296088600a5822080296085a00a5821580296090200a5825f80296093a00a5837b80296011e0796800fc21c4003f0001000fc276c003f09dd000fc05ec003f077d000fc31e4003f0c43000fc2224003f042d000fc10ac003f00a5000fc2764003f001f0053c294c014f0b070053c262c014f09a90053c041c014f00fb0053c03e4014f04bf0053c1bdc0f7d001f80528007e13aa001f82598007e095e001f800f8029e0d5a00a782558029e10e200a780008029e13b600a784ee8029e02f600a783be8029e030e00a786218029e045200a784448029e088600a782208029e085a00a782158029e08fe00a7825c8029e070600a780428029e010e00a783658029e093a00a783cc8029e074600a783d58029e0f7e00a782618029e020e00a784528029e10da00a783638029e18be00a781158029e0b1e00a7813d8029e051600a780db8295a003f0871000fc0004003f09db000fc2774003f017b000fc2224003f0443000fc1104003f042d000fc10ac003f03c5000fc0f24003f03cd000fc202c003f001f0053c1e5c014f04b90053c0b9c014f034f0053c0214014f058f0053c2c1c0975) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x758630801d6109a0075834d801d614a600758508801d600b2007581c6801d6094e00758060801d617e2007582a8801d616520832800fc21c4003f0001000fc276c003f09dd000fc05ec003f077d000fc061c003f0779000fc31e4003f0c43000fc10ac003f001f003ac086400eb03b1003ac01d400ef04b7003bc12e400ef09d5003bc276400ef038b003bc0e3400ef04b3003bc12bc00ef0077003cc12ac00f306ad003cc039c00f3037b003cc0df400f300bf003cc042400f300b1003cc0ee400f309b9003cc0b0c00f302e7003cc01f400f300ff003cc1e2c00f30551003cc29cc00f30ae9003cc0ba400f30c17003cc160c00f3051f003cc251c00f30bbd003cc218400f30425003cc108c00f3) (ReplayFast.packedGroup 2 0x758000801d613ba007581d8801d601ce0075805f801d601ae007581dc801d601620075800f801d6025e00758094801d610e2007584ed801d602f6007583be801d618f200758621801d6134a00758327801d6015a00758356801d6095e00758259801d613aa0075825b801d618c6))))
def a6 : List (Nat × Nat) := [(15,0xbf03cc0fe03b), (58,0x169c1e607f03d017c07803b), (83,0x4e81f20f303f81e8076013), (96,0x2e00f304001c40d0011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34f0039c1e7c00e704c30039c01cc00fb0821003ec1bb400fb0075003ec1b1400fb0505003ec155c00fb0251003ec01e400fb0b7f003ec305c00fb0897003ec1df400fb071f003ec03dc167d00798026801e6023a00798091801e60c96007982ea8185200eb0a0d003ac12bc00eb06ed003ac284400eb04b3003ac275400eb0c63003ac208400eb0675003ac10b400eb042b003ac123c00eb026b003ac31e400eb0261003ac000400eb0265003ac310c00eb0889003ac16ac00eb05b1003ac305c00eb025d003ac2d5400eb012305bb401ce141a00738257801ce0966007384ea801ce0cea00738216801ce085600738508801ce18c600738247801ce04d6007380f2801ce104a0073863c801ce04c200738000801ce04ca00738621801ce08b20073822b801ce0ab20073844e801ce12ae00738362801ce04a200738018801ce03e2007382d5801ce005a0073860b801ce131e0073808e82d52003f0871000fc1164003f042d000fc115c003f042b000fc1cd4003f023f000fc11d4003f09f7000fc1564003f0957000fc1b14003f0c11000fc0fd4003f05a305124000618f2000184388000610c60001822c8000608a6000180008007e13b6001f84ee8007e030e001f80bd8007e0ef2001f83be8007e041a001f800f801ce022e00738092801ce00ea0073803c801ce18420073825c801ce13b200738433801ce00e6007d839a801f610d6007d8304801f60476007d83c8801f60f26007d83c3801f6027a007d8472801f60b92007d8332801f60fae007d8512801f60e72007d82d1801f6117609308039c21c400e700010039c01d400e709db0039c277400e7017b0039c01e400e704b90039c219c00e707990039c30a400e7077d0039c083400e70c210039c275400e701870039c1de400e708890039c127400e70073003ec0d7c00fb007d0053c1e4c014f013d0053c1694014f0a250053c1edc109d007d8000801f613b6007d84ee801f6003e007d808b801f610e2007d80bd801f60efa007d8106801f600f2007d8610801f613aa007d8259801f600ea007d825c801f610ce007d83cc801f600e6007d80c3801f6093a007d81af801f60d36007d81a7801f606c2007d8093801f618f2007d84ec801f61886007d81b1801f61612007d83f7801f6014e007d8215801f6085a007d8322801f600fa00ad825f802b60f5200ad8529802b6025e00ad8096802b6024600ad8444802b610c600ad8229802b608aa00ad8633802b6096a00ad82cd802b6015a00b1849b802c60bd200b182c1802c6182e00b18253802c601620b2a8056c21c4015b04410056c0874015b00c10056c2114015b01d90056c171c015b01c70056c23840e2900a784388029e030e00a782f68029e0bd600a785f7831b200fb0871003ec000400fb09db003ec277400fb017b003ec01e400fb04b9003ec1a6c00fb034f003ec01d400fb0867003ec1e6400fb0187003ec127400fb0361003ec007c00fb0127003ec31e400fb077d003ec083400fb0c21003ec276400fb0c43003ec0d8c00fb0b09003ec1fbc00fb0073003ec275400fb04b3003ec12bc00fb0a53003ec04cc00fb012d003ec048c00fb0889003ec218c00fb06fb003ec1b8400fb03a7003ec0ea400fb0a63003ec305c00fb05e9003ec01f4014f04a70053c1a44014f09750053c1754014f05d70053c217c0d39007d80db8295a00f30075003cc007c00f30131003cc04a400f30001003cc276c00f30871003cc277400f30187003cc31e400f3042d003cc10ac00f30383003cc0e0400f3038b003cc021400f30087003cc0e3400f306cb003cc127400f30799003cc0e8c00f30285003cc1efc00f30a73003cc041c00f300a70147401de10e2007780bd801de030e00778632801de014a007783cc801de0706007780438127200eb0871003ac000400eb09db003ac277400eb017b003ac12ac00eb00a5003ac021400eb00e7003ac042400eb0c79003ac12ac00eb0119003ac007c00eb0131003ac000400eb09dd003ac21c400eb09db003ac05ec00eb00a5003ac0e2c00eb038d003ac29cc00eb0085003ac039c00eb06cb003ac021c00eb037f003ac0e0400eb0383003ac1df400eb0077003ac04cc00eb012d003ac04a400eb0187003ac1de400eb01e5003ac310c00eb0075003cc01e400fb0c17003ec148400fb007d0056c0dec015b037d04dd401f600ee007d8255801f618ca007d8438801f610c6007d8112801f60d5a007d8274801f609c6007d8257801f60966007d84ea801f6096e007d834d801f6069e007d83f7801f600fa00ad801d802b6008200ad81db802b617be00ad806b802b612e600ad8253802b6037e00ad82c18218200fb09a7003ec269400fb006b003ec0f7400fb0a6504d9401e6095600798000801e613b6007984ee801e610e2007980bd801e6014a00798042801e601ce00798365801e6010e007981c0801e60706007983be801e600ee00798632801e6003e00798094801e6030e007983bc801e603ca00798621801e6044a00798449801e600f2007d85ef801f60076007d84d2801f60c9e007d803e802b603f600ad8274802b617ce00ad802c802b60b5a00ad80ea802b617e200ad82e58250a014b077d0052c0834014b0c210052c12e4014b09d50052c202c014b04b30052c12bc0d59008184448020610c6008181108020603a200818422802060a6a0982803ec21c400fb09db003ec277400fb017b003ec1df400fb0077003ec12ac00fb09a5003ec193c00fb0057003ec1ab400fb0c61003ec12bc00fb09d50259401e610e200798000801e613b6007984ee801e602f6007983be801e6112600798255801e600ee0079803a801e6003e00798094801e6040a00798621801e61112007980dd801e60b5e00798361801e6114e007980ea801e60456007982c6801e617ce00798496801e603e2007985d1801e60c9e0079802b801e60d5a00798630801e6095e007984ea812ca00ef04ab003bc147c00ef05fd003bc14dc00ef0c17003bc2f7c00ef0be7003bc07540d85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7d8221801f60882007d8216801f608ae007d8215801f60fae007d839c801f60efe007d803e8029e027600a781fa8029e07ee00a7809e8029e11c600a783be8029e0dbe00a784eb8029e17c200a781438029e066e00a7814f8029e056600a781808029e041600a7825b8029e095600a782b88029e184200a783d68029e0d3600a783cc8029e01f600a781a78029e093a00a786318029e0f3e00a782618029e014e00ad836b802b60b4a00ad848e802b6142e00ad82cd802b6066a00ad831080c4a014f00010053c275c014f06750053c10b4014f042b0053c0a1c014f0be10053c12ac014f07990053c318c014f048f0053c12dc014f0c790053c1b7c014f0c430053c08a4014f08890053c218c014f0b990053c192c014f0af30053c0474014f03390053c21d41051007d8438801f60f0e007d83ce801f60e72007d83eb801f60002007d863c801f61112007d8431801f60882007d8216801f60856007d8512801f61472007d8472801f60b32007d82d1801f60b4a007d83fb801f603c6007d8362801f60dae007d83fc801f60676007d836f801f613ae007d814f801f6066a007d8013801f616a2007d805c801f616ea07ac8039c000400e7001f0039c079400e70c790039c310c00e708890039c110c00e704410039c10b400e7042b0039c099400e702610039c209400e70a110039c283400e7026b0039c226400e704af0039c12cc00e709d50039c12dc00e706750039c318c00e7069b0039c123c00e7) (ReplayFast.packedGroup 1 0x7e10e2001f83bc8007e00e6001f83ce8007e0f0e001f80008007e003e007d863c801f60452007d8444801f608b2))))
def a7 : List (Nat × Nat) := [(0,0x3cc0fe03b), (15,0xf305802180fe010), (57,0xf3048022c0fe010), (58,0x3cc17a0ae04801fc020004), (59,0x5a72bf03cc18e047), (60,0x17f03f81b80bc037017807c01c007), (64,0x34d85c01fa0f3076833410002d), (82,0x2d383cc190048)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8970058c305c016305210058c02c40173053d005cc14e4017300ad005cc01cc01730889005cc218c017304b3005cc12bc01730831005cc02e4019305590064c21fc019306c50064c0764019305b70064c20cc019304a10064c2adc0193057704f6402e6003e00b9829c802e610e200b984ee802e613b600b980bd802e60efa00b98106802e603d200b983bc802e603ca00b98621802e6111200b98216802e6085600b9839a802e6096a00b9852a802e618b600b98031802e6156200b9830a802e6139200b984e5802e606c600b985ac802e60ed200b9804281efa016308710058c2774016309db0058c05ec0163077d0058c225c01630c170058c14f4016305390058c02b4016300730058c2224016308630058c318c01630c290058c283c016309d50058c25e4016300630058c2794016305770058c1284016305b70058c1b14016305590058c1cd401630b77025a402b604f600ad8161802b6188a00ad8378802b6095e00ad8631802b613aa04b28039c07dc00e705150039c144400e7004b0039c0b4400e7015b0039c050400e701b90333400b60032002d800f800b6005a0073803e801ce00e600ad8288802b617c602c6803ec007c00fb0779003ec07d400fb0557003ec2f8c188d00738016801ce003e00738039801f617c602c68039c04dc00e7001f0039c292c00e7002d0039c226c00e700190039c1de400e70c430039c222400e708630039c116400e704570039c01cc00fb015b003ec238c00fb0957003ec07ec00fb0735003ec01f4015b05390056c02b40163049d0058c1e64016304ab0058c2fc401630c4f0058c25f4016300670058c018c016301230058c13b401630ab50058c00bc016300e70058c19bc016303bd0058c0eec016306c90058c273401630b030058c20cc01630875024c402b60a7200ad8444802b610c600ad8325802b60d9e00ad8021802b6096a00ad84bc802b6156a00ad84ea802b600060c20803ec1cd400fb0889003ec2f9c00fb02fd003ec12ac00fb0519003ec1e6400fb06cf024e401ce026e0073800f801ce149600738016801ce11360073800c801ce045200738026801ce0f3200738039801f6093e007d811c801f60966007d824e801f613aa007d8325801f6096e007d808e801f60d36007d85fd801f6069e007d82d0801f610ea0c328039c1de400e701e50039c10b400e7042b0039c227c00e70c530039c11ac00e700430039c192c0939004d82558013617be004d844f82f9a005b089b0016c0064005b001f0016c1de4005b01e50016c0004005b08890016c1164005b04570016c07f4005b09f70016c16c4005b016f0016c1cd4005b06c50016c238c005b05970016c155c005b01f10016c056c005b03f50016c04dc005b09430016c0884005b004b0016c00b4009b049d0026c1e64009b04ab0026c2fc4009b00d70026c313c009b067f0026c0dec009b00ef0026c0474009b04e10026c29b4009b0a5b0026c20cc009b03df0026c1d84009b073d060b400b60096002d8110800b6026e002d80f4800b613ee002d8410800b60b62002d80fe800b61132002d8621800b610c6002d8216800b6009a002d8016801ce0e0a00738021801ce00ce00738077801ce023a007385b6801ce14da0073825a801ce06360073818e801ce13aa007383b0801ce03a60073836882282009b03530026c012c009b089b0026c07a4009b08890026c218c009b06f10026c3114009b0c490026c0a94009b04af0026c1464009b004d0039c12cc00e70c670039c275400e700630039c2bfc00e70b790039c005c1841004b828b8012e0a2202a4800cc007c00330001000cc10b40033042b000cc275c003306db000cc2f8400330333000cc0a1c00330469000cc12cc003304ab000cc13dc003304af000cc1e640033049d000cc318c003300190025c012c00e703010039c01cc00fb06d7003ec029c00fb007d0056c07dc015b05170056c144c015b05150056c2f04066900a780008029e13ae00a7833a8029e085a00a782158029e050e00a785f08029e095600a783cc8029e18c600a782478029e066e00a782218029e088200a7825b8029e0d3600a781a78029e0f3e00a781148029e111200a784318029e08a600a7822b8029e01d600a7808b8029e16fe00a7860b8029e144600a782d68029e0e4600a7819c8029e105200a785368029e106a00a78110824fa00fb0001003ec275c00fb0675003ec10b400fb042b003ec0a1c00fb0be1003ec12ac00fb0799003ec318c00fb048f003ec007c00fb0469003ec127400fb0019003ec1de400fb0889003ec218c00fb007d0053c0c4c014f05190053c2bfc014f0b6d0053c25e4014f009b0053c215c014f0c5d0053c0e5c15ad007d8438801f60f52007d84eb801f6050e007d85f0801f60956007d83cc801f618c6007d80f4801f610c6007d82cd801f614ee007d8335801f603b2007d8523801f60672007d8159801f615fa007d8287801f616f2007d800b8308200e700010039c275c00e7042b0039c10b400e704690039c2f8400e704ab0039c0ccc00e704f70039c0a1c00e707990039c012c00e703010039c19d400e70c630039c123c00e700190039c0cdc00e704430039c110400e704b70039c1a6c00e7034f0039c1e7c00e706db0039c0b9400e702290039c222400e708710039c218c00e7002d0039c1c1400e705110039c010c00e700670039c047400e70adb0039c2db400e70b7f0039c0bcc00e704b50039c305c00e705f30039c173400e707230039c2ecc00e7082903d84012e0cea004b82168012e0856004b86318012e091e004b800c8012e17c6004b80168012e0e0a004b82888012e00860bba800fc1de4003f0001000fc31e4003f0889000fc01cc003f001f0025c162c009705b50025c0804009705c90025c1774009705e50025c179c00970c110025c0c4c009703390025c0bcc009706df0025c275c009706db0025c2f84009702870025c16840097004b003ec12cc00fb04ab003ec12bc00fb0799003ec1a9c00fb0c63003ec03c40141) (ReplayFast.packedGroup 3 0xbf005cc2f9c017306ad005cc262c017309f7005cc12bc017306ed005cc146401730a550613402c6005a00b18056802c60ef200b1800f802c6003200b18438802c613ba00b184ed802c602f600b183be802c600e600b1844b802c6182e00b18290802c6041a00b180f2802c6188600b18444802c6044a00b1829c802c60a7a00b18058802e613aa00b9825b802e606a200b98610802e618c200b98405802e610ce00b981c0802e606fe00b98042802e6010e00b9806f802e6020200b98272802e609c600b9805f802e6170e00b985c2802e6131600b982bb802e6026600b98532826ca01630c430058c1de40163001f0058c00640163002d0058c21c4016309dd0058c276c0163017b0058c1df40163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x779005cc007c01730019005cc21c4017309dd005cc276c0173017b005cc1df401730073005cc225c01730c17005cc14840173020d005cc07a4017301e5005cc310c01730889005cc0894017304b7005cc0d4401730c21005cc318c01730c61005cc202c01730867005cc0dfc01730085005cc021c01730101005cc1e64017304e5005cc12ac0173) (ReplayFast.packedGroup 0 0x5cc02c40173002d005cc02b40173))))
def a8 : List (Nat × Nat) := [(12,0xf305d02180fe037), (15,0x7982180fe010), (22,0xf304301fc09e037), (37,0xf304f0270042011), (38,0x2bf83cc1760ac04e013c02200e), (57,0x3cc19a0bb04f022c042011), (62,0x1e60bb04f82180fe04f), (83,0x8883cc1740ad03f80dc02200e), (86,0x79827809c01e), (88,0x1e609e04301fc06e02d), (92,0xce60f304f02180fe037)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9805c802fe09ba00bf8127802fe026a00bf83ce802fe18220924805cc01cc017309d5005cc12dc0173069b005cc004c01730501005cc129c017305d5005cc173c01730675005cc07f401730c43005cc280401730c17005cc02e4017f0c11005fc2244017f0a11005fc09ac017f01ff005fc318c017f0847005fc04dc017f0579005fc04bc16a900b9800c802e607ca00b980fe802e60ac200b98058802e603e200b98039802e613aa00b9825b802e60d3600b98009802e60a0200b98253802e6140200b9860b802e610e200b983c5802e60ade00b982ea802e60b9e00b980fb802e6069e00b981a8802e60cea00b9841f802e618f200b98621802e6045200b98431802e60fb600b98508802e6141a00b98135802e6049a00b98631802e6118a00b98257802e6177a00b9809b802e604de00b985aa802e6023a00b98091802e6025e00b98099802e6131e00b985df802e6104e00b98051802e60ab200b98546802e6020600b98286802e6044200b9852e802e60c0206ea8009c01cc002709d50009c07f4002708710009c00cc00270013005cc30440fb50013800c8004e07ca001380fe8004e00e6001384ea8004e0066001382b08004e0162001380f88004e0cea0013841f8004e03c2001386218004e10c6001384128004e1422001381338004e04d6001386318004e118a0013827b8004e026e001384b48004e023a001385aa8004e11460013860b8004e042e0013844b8004e13fe001385d98004e0442001380498004e00260aec8058c1164016304430058c115c016308e30058c2424016305590479400ce096e00338433800ce06a20033833a800ce0032003381f2800ce111200338438800ce08b200338221800ce085a0033822b800ce11b200338503800ce11c600338479800ce0ab20033849a800ce0b6a003382d5800ce182e00338019802c617be00b1815c802c6049e00b183cc802c60fae00b18631802c6118a00b1814a802c6026e084a8019c12dc0067069b0019c0d44006706750019c0064006701e10019c310c0067007d0019c186c006708250019c28440067026b0019c12ac006700330058c318c016308c50058c00ac016309690058c047416a9007d8438801f60f22007d800c801f607ca007d841f801f61886007d83c3801f6144a007d8492801f6158e007d847e801f607d2007d84ed801f6084a007d8303801f6026e007d8335801f6187a007d84a38129a00e701fd0039c00b400e700190039c0f9400e70c430039c21c400e704590039c114c00e7042d0039c12cc00e704af0039c311400e70a0d0039c1e1c00e7079d0039c304400e707d70039c1f6c00e707f10039c22ec00e708d90039c1ef400e705710039c15d400e700270039c281c00e705ff0039c290c00e70a250039c249400e708b90039c12c400e708fd0039c078c00e709030039c14a400e708970039c128400e70c170039c009400e705210039c279c1311002d800c800b607ca002d8000800b618f2002d8621800b61112002d8438800b6085a002d8215800b613b2002d836f800b605c6002d836e800b6064e002d8236800b6050a002d8195800b60232002d8165800b60cea002d8259800b609ee002d8255800b60f32002d8631800b6118a002d8247800b6003e002d824f800b6005a00738130801ce1822007383eb801ce0fb60073826a801ce11b200738158801ce0ae2007385d2801ce109600738503801ce0bfe00738023801ce182e0073861d801ce042e09fc8016c12cc005b04ab0016c318c005b08c50016c19d4005b042d0016c10ac005b048f0016c007c005b049f0016c0064005b01e10016c117c005b04af0016c0004005b0c430016c218c005b05110016c2d74005b08b10016c2eec005b06430016c12d4005b00430016c15641085001f800c8007e03c2001f822f8007e1112001f84318007e18a2001f83448007e0b2e001f82cc8007e157a001f85c48007e06ce001f81b28313a00330001000cc31e400330c43000cc222400330459000cc110c00330441000cc10b400330457000cc10ac00330779000cc007c003300190016c2764005b06df0016c1b74005b03270016c11b4005b02850016c0cac005b01190016c12dc005b06750016c1a8c005b04f70016c12ac005b069b0016c1e64005b034f0016c318c005b08c10016c1e7c005b007d0016c123c005b02cb0016c1444005b002d0039c0bfc00e7016f0039c1a2400e708e30039c2e6c00e701f10039c2d5400e70c4f0039c305c00e707230390400b60a22002d8631800b61182002d8255800b60d46002d8444800b608b2002d822b800b6113e002d85dd800b609b2002d8021800b600c6002d80ad800b60c2e002d84ab812d20033001f000cc1de4003301e5000cc310c00330871000cc218c00330225000cc11640033042d000cc115c003300190016c00b400e709db0039c277400e7017b0039c1df400e7020d0039c225c00e701910039c305c00e705210039c01cc016307a90058c155c01630a030058c2274016301610058c1b1401630c470058c2964016307350058c281c016308e30058c081c016305b70058c23440163091b0058c07ec016303f70058c0864016307fb0058c24ac016302210058c02c4017309d5005cc12dc01730c21005cc31840173069b005cc202c01730867005cc0dfc0173038b005cc021401730087005cc0404017304a7005cc21dc09c900b1829c802c6096600b18250802c6095e00b182bb802c60f7a00b1828b802c6002a00b184f4826fa00e707790039c21c400e7002d0039c277400e709db0039c05ec00e7077d0039c064400e700190039c007c00e701e90039c310c00e702290039c116400e704430039c110400e704570039c01cc016300ad0058c02c4017300b9005fc2754017f04b3005fc1a8c017f049f005fc27dc017f05b1005fc05bc017f0143005fc3144017f0689005fc238c017f0597005fc2954017f01f1005fc0fec017f0943005fc316c017f041f005fc074c017f0043005fc2514017f0969005fc08640345) (ReplayFast.packedGroup 3 0x7380fe801ce07ca0073841f801ce188600738438801ce056600738321801ce0bb2007382ff801ce001e007384b4801ce008e0073808e801ce135a007385aa801ce042e0073860b801ce1142007382d1801ce0b6a00738512801ce112608fc8009c07f4002700190009c0f94002708710009c1164002704430009c10b4002704570009c01cc002709d50009c12dc0027069b0009c004c00fb0251003ec304400fb07db003ec236400fb02a5003ec281c00fb08e3003ec02c400fb08f3003ec165400fb05ab003ec01f4182d001380398004e13aa0013825b8004e1016001383748004e0d36001380fe8004e0032001384388004e002600b980fb802e60ade00b98280802e60bb200b98253802e60f16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7990039c318c00e7045f0039c04dc00e70073003ec1f6c00fb055f003ec2a6c00fb05b5003ec080400fb05c9003ec0ce400fb0313003ec168400fb0af5003ec03c401410073800c801ce03c200738000801ce085600738216801ce08d200738143801ce17c200738255801ce0f320073822f801ce13ae00738631801ce118a0073833a801ce066e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x190009c0f940027083f0009c0784002700010009c21c40027042d0009c10ac002700130039c275c00e70be10039c0a1c00e704690039c099400e706d70039c12ac00e7) (ReplayFast.packedGroup 0 0x9c07f40027))))))
def a9 : List (Nat × Nat) := [(9,0xf304f01fc05a010), (12,0x3cc10c07f), (15,0x1880afc55407982ec15a07f02f007c01c004), (22,0x7982780fe036), (25,0xce60f305d82b013c09c03f808003e010), (88,0x1e60bc05d82b013408a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f705f04007e0026001f825b8007e0d36001f81a78007e1016001f833a8007e0016001f84388007e0032001f803e8007e026e001f80168007e1136001f80008007e044a001f822c8007e08ae001f82158007e003e003f83cc800fe0956003f85f0800fe17ce003f84fb800fe18a2003f85f8800fe0b32003f84fd800fe1422003f8288800fe0a32003f801f8028614de00a183828028603e200a180178028611c600a183d88028603f600a186108028610260ae0801fc1464007f04b7001fc202c007f069b001fc0d44007f0675001fc002c007f0871001fc0064007f007d001fc04dc007f089b001fc0784007f03e5001fc0004007f0c43001fc2224007f0863001fc1164007f042d001fc115c007f0043001fc019c007f0099001fc032c007f011d001fc1864007f0979001fc25f4007f0121001fc07ec007f0367001fc0394007f08e3001fc1384007f04a7001fc2364007f0a5b001fc2804007f03c1001fc2d54182d001f80098007e06a2001f825b8007e0016001f84388007e0032001f803e8007e026e001f80168007e0452001f82208007e0886001f84e78007e0142001f805c8007e003e003f801f802fe023a00bf805f8032617f600c982d08032610ea0a2c805fc0474017f0675005fc21c4017f0019005fc01f4017f0137005fc02fc019309f70064c0c6c019303170064c13dc00e5003f8050800fe0172003f800c800fe03c2003f8009800fe06a2003f822f800fe0cea003f8438800fe00fa003f809b800fe005a003f8216800fe0856003f8537800fe0e0a003f801f80326005e04be805fc0004017f0337005fc21c4017f0019005fc01f4017f03e5005fc20fc017f0c43005fc114c017f0457005fc03bc017f011d005fc2d54017f0c17005fc288c017f05ad005fc24fc017f0339005fc088414d900b98255802e6002600b981a8802e6001600b98438802e6003200b9803e802e6026e00b98016802e6000200b98621802e6111200b9830d802e6017200bf8019802fe13f600bf82cc802fe03ee00bf82a7802fe0b4e00bf83fb802fe18a200bf84b4802fe066a00bf819d802fe023a00bf807b829a2006700130019c002c006700010019c21c4006703010019c3044006707db0019c0aac006705d90019402e6003200b981f2802e6000200b98438802e603e200b98321802e6189600b983ed802e6060200b982da802c2014300190050c0784014300130050c0d440143045f0050c12dc0143069b0050c0d3c014306750050c002c014308710050c01f4014301370050c000401430c430050c2224014308630050c10b40143042b0050c2f8401430be70050c27dc01430c510050c2fc4014305990050c27ec0143001f0050c099c0143026b0050c13dc014300730050c0474014301230050c04ac014300a1005cc00fc0173036b005cc12fc01730ae1005cc17540e1900a1809180286023a00a1800c8028603c200a1822f8028610e200a1803e80286188600a1811480286111200a1843180286088600a1822080286189a00a1833f8028600b600a182e7802860baa00a183ff81e5a00e704b70039c1a6c00e7034f0039c110c00e704410039c1e7c00e7080b0039c19d400e708710039c006400e7007d0039c04dc00e7002d0039c310c00e708890039c10ac00e70b550039c305c00e708970039c1c8c00e70bb30039c2b640f61001f800c8007e03c2001f822f8007e1112001f84318007e1712001f81b38007e06ca0c4e8009c002c002708710009c00640027007d0009c04dc002700010009c2754002709d70009c12cc002704af0009c127c002709f70009c1cd4002708230009c004c003f047b000fc007c00e706ad02554004e13aa001380008004e13ae001382598004e095e001380058004e093e001384388004e18a2001382cc8004e13f6001385068004e0d46001382888004e00320013803e8004e13ee001384118004e0d120013809b8004e005a0013844d8004e1886001381148004e11120013843e8004e0886001382208004e085a001382158004e0f32001384188004e0956001383cd8004e0d5a001381bd8004e0792001381e68004e12b6001386278004e0992001380338004e0246001382618004e09da001380178004e0f7e001381de8004e16060013839181d6a001708710005c00640017007d0005c04dc0017002d0005c226c001703e50005c20fc00170c430005c08a4001708890005c21f4001708630005c110c001704410005c07f4001700130005c14e4001700730005c292c00170be30005c22bc0017000b0050c1444014309d50050c12cc014304af0050c1ef4014305610050c02c4014301f10050c29bc01430b5d0050c010c014300670050c032c0143011d0050c21ac01430ab50050c25e40143049b0050c1e64014308310050c12ac0143079b0050c1ab4014303c90050c0f340143080b0050c256c014304c90050c1264014304a30050c2fc4014304c30050c0e44014308970050c1564014300e50050c1d6c01430c010173401f613b6007d80c382772001704b70005c219c0017069b0005c0d44001706750005c004c001705110005c01cc001705390005c07f40017002d0005c0064001703e50005c20fc00170c430005c218c00170a4b0005c04dc0017000b003ec126c00fb0799003ec013400fb0561003ec02c400fb01f1003ec29bc00fb0043003ec026400fb00cb003ec047400fb0ab5003ec25ec00fb0979003ec308400fb0121003ec0e0400fb020b003ec039400fb08a3003ec1df400fb01b902534002e0a22000b829c8002e10c6000b82168002e0856000b85ae8002e0016007d801f801f612f6007d825f801f60086007d8017813b200e700130039c006400e701e10039c000400e70c430039c222400e708630039c10b400e7042b0039c275c00e70be10039c0ccc00e702870039c11a400e706d70039c19d400e704ab0039c13dc00e705110039c1e6400e70c630039c231400e7045f0039c04dc00e70bbb0039c2d7400e700430039c025c00e7003f0039c1c34097d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8710005c00640017007d0005c226c001701e10005c0f94001700010005c310c001708890005c110c001704410005c00b40017000b0009c004c004306d70010c0b0c00430c450010c08dc004302c70010c0b3c004302d30010c1bc400430c490010c12bc004304f70010c117c004300210019c12cc006709d50019c12dc006700730019c1a6c006701230019c0d3c0067001f0019c0944006705190019c319c0067097d0019c013c0067005b03cb4007e10e2001f82168007e0f3a001f84fd8007e13a6001f846c8281a002708710009c00640027007d0009c226c002700010009c004c003f04b7000fc202c003f001f0019c231400670a4b0019c1c94006707990019c2844006704ab0019c00cc007f) (ReplayFast.packedGroup 2 0x10c21c4004300190010c01f40043042d0010c10ac004306750010c123c004304b70010c310c004308890010c03c4004301230010c004c00430c170010c148400430b550010c262c004303bf0010c193417fd001384388004e00320013803e8004e08a60013822b8004e13fe001385118004e044200138536821120017))))
def a10 : List (Nat × Nat) := [(5,0x3cc13c07f), (9,0x34d85c01fa0f305d82b40fe011), (15,0x1e60bb056827812208a), (16,0x19cc25e0f305d82b40fe011), (62,0x33c10e04e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3384fb800ce187e0033812e800ce104a003380078093a004300130010c21c40043000b0010c1ea4004300010010c0994004303130010c1e1c004305a50010c17241279001380058004e03ea001384388004e00320013803e8004e1136001381f28004e107e001380f08004e0002001386218004e10c6001382168004e0856001385f18004e17d2001380098008613ae0021836d8008617c20021819980086066e002182348008606020021825b800860cea002182558008609ee0021834d80086091e002183cc80086069e0021822f80086004200338159800ce0aba003382b1800ce007e0033801980136001a004d85d98013614a6004d80268013e096a004f82cd8013e0b96004f82e68013e0a1a004f860b8013e16aa004f860d8013e025e004f841b8013e0f1a004f80e982a32009b00010026c004c009b09d70026c0064009b01e10026c10ac009b042d0026c11a4009b08710026c01f4009b089b0026c2f84009b04ab0026c1e64009b045f0026c00cc009b000d0026c3084009b03690026c0d9c009b003f0026c19d4009b048f0026c31e4009b06df0026c002c009b01f50026c2fa4009b0be30026c0c04009b00a70026c2224009b08630026c1464009b002d0026c25e4009b009b0339400ce007e0033863c800ce000200338009800ce0dbe00338005800ce03ea00338438800ce00320033803e800ce17d2003385f1800ce060200338053800ce10c60033827e800ca007f000b001fc0004007f0013001fc0084007f02b3001fc1574007f06db001fc12cc007f04af001fc07d4007f0513001fc1454007f0bc1019a400ce0016003380fa800ce10e20033800c800ce00fa003385f1800ce000200338009800ce060200338010800ce0566003382b1800ce0aba0033819b800ce088600338220800ce13ae0033825b800ce0d36003381a7800ce0f3e00338261800ce0db600338259800ce095e00338216800ce08560033833a800ce091e0033863c800ce0dbe003385f4800ce014e0033844d800ce07ca0033841f800ce188600338114800ce111200338431800ce096a003382cd800ce0066003f819c800fe0b42003f841c800fe15fa003f85f2800fe105e03348019c0004006700130019c1b6c006704b50019c002c006700210019c0acc0067055d0019c31e4006706df0019c07d4006708710019c00640067007d0019c2fa400670be30019c0c04006700a70019c0f940067083f0019c218c006700290019c2ca4006702f30019c0cd400670515027f400860032002180f08008600020021821580086085a002180098008608d2002184388008600fa0021844d8008617c200218255800860f320021822f8008618f20021836f800860016002180fa8008617d2002185f180086060200218053800860db6002181f280086107e00218431800860a2e002180048008609fa0021827f8008615fa0021825a8008605e60021801480ce20027000b0009c07d4002708710009c00640027007d0009c2fa400270be30009c226c002701e10009c0f94002704430009c10b400270a030009c004c0043049f0010c0c1c004302390010c0134004302ab0010c12cc004307990010c27540043045f0010c12dc004306750010c0024004300210019c1bb40067003f0019c013c006700b10019c07c400670033002dc305c00b70897002dc27f400b709ff002dc1d0c00b702ef002dc2ca40f05004f84388013e0032004f803e8013e085a004f82158013e093e004f82598013e13aa004f833a8013e091e004f80058013e1406004f81558013e0aae004f86218013e0b56004f80bc8013e182e004f852c8013e187a0304801fc002c007f01f5001fc21c4007f0019001fc01f4007f0be3001fc280c007f0013001fc0aac007f01e1001fc08e4007f089b001fc2fa4007f004d001fc1e64007f045f001fc0024007f049f001fc12cc007f09d5001fc19d4007f04b7001fc0c1c007f0557001fc1164007f0457001fc238c007f065f001fc07c4007f05ab001fc00cc182d002180058008603ea002184388008600320021803e8008617c60021800980086093e002182598008613aa0021825b800860d36002181a780086085a00218215800860cea00218247800861406002181558008603c20021811c800861136002185f480086009a002183cc8008608be00218004800860a2e002181838008603d200218621800860452002184448008610c600218221800860882002183878008615fe0021802d8008606da0021803180086012e0021808b800860c5207968009c002c00270a030009c155c002701f50009c21c4002700190009c01f400270be90009c226c002703e50009c218c002704590009c115c002709f70009c16c4002707350009c248c002701fb0009c004c0043049b0010c1e64004304ab0010c2f7c0043002b0010c2fc4004305170010c14640043002d0010c018c004300cd0010c0084007f097b001fc25e4007f09d5001fc005c007f04b3001fc12bc007f06ad001fc202c007f0499001fc0014007f0391001fc1fc4007f00e5001fc16a4007f014f001fc2ab405cd001380058004e0aae0013822b8004e08b2001382d88004e1246001380fd8004e03ea001384388004e00320013803e8004e17d20013844d8004e10c600138009800fe13aa003f8259800fe0d12003f8351800fe095e003f8016800fe179a003f8031800fe0012003f828b825ea0027000b0009c155c002704570009c1164002705b10009c248c002701fb0009c24d4002701f10009c27dc00270a030009c07d4002708710009c00640027007d0009c2fa4002704b70009c19d4002700210009c00b40027031b0009c0c5c002702ad0009c13dc002700090009c00cc00270c170009c225c00270013001fc2ecc007f00930578400ce0a2e00338438800ce00320033803e800ce085a00338215800ce091e00338005800ce03ea003385f4800ce188600338431800ce16aa0033861e800ce0bf60033808b800ce02360033857e800ce0d4209ac8016c146415c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d82e48013607d20924801fc21c4007f007d001fc0f94007f0863001fc225c007f05ab001fc27f4007f09ff001fc2ecc007f00b1001fc085c007f0221001fc024c007f01f1001fc2bbc135900338009800ce04d600338221800ce088200338506800ce095e00338259800ce13aa0033825b800ce0d36003381a7800ce0f3e00338261800ce0cea00338005800ce188600338114800ce139e00338444800ce10e200338431800ce182e003383ad800ce187a003385aa800ce094e00338097800ce165200338589828ba004300130010c002c004308710010c079c004300210019c00cc007f025f001fc0d24007f0c11001fc1694144900338005800ce1406003382ab800ce00260033800c800ce03c2) (ReplayFast.packedGroup 2 0x27c002c009f004d0027c155c009f00130027c21c4009f00190027c01f4009f042d0027c10ac009f048f0027c00ac009f06d50027c19d4009f04ab0027c2754009f061b0027c1a24009f0c3f025a401360026004d8438801360016004d83d4801360032004d80008013604ca004d8189801360f0e004d82d280136016a))))
def a11 : List (Nat × Nat) := [(9,0x3cc0fe011), (16,0x7981fc05c00d), (22,0x4b80fe04f01780a802200e), (25,0x1f80f3057828012007f02f00b805a01d), (31,0x35819cc1fa0f305d82b010e03c010007401800b), (38,0x7982e80fe02e), (39,0x7981fc0be02e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10009c21c4002709b70009c01ac002703250009c004c00330a25000cc179c003308b9042c4004e10e2001383ce8004e0f0e001382fc8004e0b9e0013822c8004e08a6001380f38004e100e001384e18004e1172001380f58240a001f089b0007c21c4001f079d0007c1e1c001f01e90007c177c001f05cf0007c170c001f022b0007c0004001f04570007c31dc001f000f0009c0c84002706f90009c12d400270bf10009c0c4400270a3f0009c208c002700350009c25a4002709d50009c12ac002705970009c1664002707b70009c0114002700470009c019c002707990009c304c002707d70009c079c002708070009c29ac002702230009c0a74002702ed0009c02a4002700c50009c009c0027063d06104003e18ee000f82e78003e0022000f806b8003e0596000f82558003a002308890008c208c002300350008c19fc0023006705504003e00a6000f844d8003e0e6a000f84388003e0f3a000f80f48003e0b86000f81158003e0002000f84448003e08b2000f822b8003e0f76000f83cc8003e15a2000f85bb8003e00ce000f84568003e0d02000f816c8003e147e000f82cc82022001705cf0005c170c0017022b0005c0004001708890005c21c40017042d0005c115c0017042b0005c0cf4001709d70005c2f84001702870005c11a4001703010005c28fc001706750005c12ac001705970005c152c001705410005c1534001707990005c1f5c001703130005c1b5c001706df0005c318c001708c50005c2ddc0017029f0005c20440017006705d24000611120001843880006085a000182158000618f2000180008002e0032000b80f08002e00fa000b844d8002e0016000f80098003e0042000f80ff8003e0e6a000f80088003e0dbe000f84eb8003e0db6000f85f08003e066e000f81328003e096e000f833a8003e0966000f82558003e0692000f834d8003e091e000f824f8003e0f32000f81a78003e0a76000f822f8003e117e000f85bb8003e00d2000f80918003e0056000f81598003e0bfe000f8007800ce1082003382d0800ce10ea03388015c21c4005700190015c01f40057042d0015c10ac005700010015c0044005709d70015c19d40057048f0015c0cdc00570c430015c0084005701ff0015c1cd40057000b0015c004c005702650015c0d24005706db0015c12cc0057049f0015c31e4005706df0015c22240057089b0015c2f84005704ab0015c1e64005708bf0015c2ddc005701230015c2d5400570c170015c03c4005705a50015c12dc005703e50015c20fc005704430015c2a6c005706390015c0ce4005707830015c16840101001180108004603fe001180058004603ea001184388004600320011803e8004607ca0011841f800460002001182ab80046140600118008800ae0f0e002b82d2800ae0692002b8608800ae1092002b83eb800ae1526002b8512800ae0b56002b8329800ae07ce002b860b800ae041a002b8212800ae142a002b8290800ae1152002b8015800ce1792003385e5800ce052a0033834e800ce056e0033809682a9a005708710015c00640057007d0015c0f940057083f0015c002c005700110015c1694005703490015c304400570a250015c0084005701ff0015c155c005708490015c194c005704250015c22a4005705ab0015c305c005705210015c1e1c00570a930015c0f9c00570a150015c081c005707d70015c290c005701e10015c31e400570c430015c222400570c3d0015c0c1400570a4f0015c1fac005702f50015c0a84005703290015c01540057057105ad40046001600118501800460026001184388004600320011803e8004611360011862180046085a001183c980046049e0011825580046005600118008800ce04d20033861e800ce182e0033844b800ce0e8609fc8008c002c002305570008c280c002300130008c093c002300330008c09ac002304430008c110400230a0d0008c12bc002304b30008c2754002304b70008c1a6c0023034f0008c1e7c002304c30008c19d4002304570008c1164002300210008c07fc002307350008c01d4002309230008c07ec002309090008c07c4002308710008c00640023007d0008c226c002307930008c12ac0023002b0008c2124002302670008c13dc002302570008c0784002308250008c208400230c790008c0984002307a90008c0f940023083f0008c310c002302290008c10b40023078b0008c154400230a570008c06fc002302170008c2b1400230011001fc305c007f075b001fc1b44007f05fb001fc2d54007f020d001fc105c007f0b93001fc04b4007f0131001fc297c007f0259001fc140c1289001184388004600fa001181f28004610c60011844b8004613fe001185d9800460442001180498004600220b9c8019c004c0067000b0019c0064006708710019c175c006705710019c09a40067024d0019c053c1429002180098008600160021843880086088600218026800860aae0021850180086009e00218010800ce03ee0033801f800ce13ee0033861f800ce04ba00338127800ce0066005b82eb8016e112e005b84ff8016e04d2005b859481e0a007f0021001fc0134007f0013001fc002c007f0871001fc097c007f07dd001fc0d2418210021802780086001600218026800861406002182ab8008600260021800c8008607ca0021863c80086188600218438800860042003f812f800fe0dda003f825a800fe0622003f818d800fe055a003f83c3800fe0b4a003f81a4800fe1486003f824f800fe13aa003f8608800fe1092003f8258800fe0bfe003f825b800fe0cea003f8512800fe0b56003f8329800fe0a52003f8298800fe182e003f8529800fe13de0b548010c013c0043000b0010c013400430a030010c155c00430021001fc004c007f0019001fc0784007f0c43001fc27dc007f0c3f001fc2834007f025d001fc2094007f0267001fc093c007f04af001fc17fc007f04f7001fc12cc007f09d5001fc12dc007f003f002dc1a6c00b70c17002dc00cc00b70c3d002dc1544094d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x79d000cc1e1c00330001000cc116400330453000cc079c00330807000cc1cac003302fb000cc22e400330049000cc240c0649001384448004e1136001380008004e17b6001382558004e0f32001385998004e01360013803f8004e00d2001380328004e09060013833a8004e13aa0013845f8004e0d36001380298004e10fa001381a38004e0f36001382628004e0986001381758004e10e2001383ce8004e0bea001382ef8004e0b86001384318004e0886001382208004e085a001382158004e0026001980f88006600720019801d8006609360019822f800660976001985548006617060019856b8006601fa001982bd800660992001984978006614fe0019809e8128a002705f90009c170c0027) (ReplayFast.packedGroup 2 0x13839a8004e0bbe001381158004e03e6001380008004e1112001384388004e1136001380078004e1452001384288004e0b4a001385ed8004e0642001381a78004e0956001382418004e0f320013833a8004e1666001384ea8004e00d2001382598004e0026002b8197800ae18d2002b845d800ae0032002b8512800860bce0c74800cc21c40033))))
def a12 : List (Nat × Nat) := [(0,0x1e607f), (5,0x3cc1740ac04e024410203a), (7,0x1e60ae04f024410205e02780ec05a01d), (8,0x1e60ae02f013c07602f016808003e01d), (9,0x3cc15c0ac055024410205e02780ec05a01d), (12,0x5f809603f81e60ac050025012208d01d80c005e02d), (16,0x7982dc162091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1982158006605260019844080066061e001985ed8006608ce0019819e800660956001983cc80066001e0019813a8006600760019816c800660b4a0019802d8006606420019859980066003200658032801ae01e2006b82c5801ae0bba006b82f3801ae0bae006b82b8801ae0c7e006b817d801ae1456006b8151801ae164a006b85de80d2a00b705a5002dc21c400b7079d002dc1e1c00b705c9002dc02d400b70a93002dc24f400b703e9002dc1de400b703f5002d401960002006581498019617b600658255801960f32006581878019611020065844480196117e0065829d8019616e20065800c801960042006582f380196065e0065829880bea00330001000cc220400330293000cc2f6c003304ab000cc1e640033042b000cc10b400330467000cc0c3c00330889000cc2ccc00330069000cc14ec00330871000cc1e7400330787000cc1c740033034f000cc120c00330675000cc2754003304b3000cc1f5c0033093d000cc22ec0031005b82d28016e0f3a005b83c38016e0b92005b82cd8016e14e2005b849e8016e0cd6005b81fb8181200770001001dc22040077030f001dc003c00770275001dc0a4c00770bdb001dc12ac00770799001dc14dc007704c5001dc130c0077071d001dc0d3c00770347001dc0bac007701f3001dc222400770871001dc218c007705d9001dc1ae400770035001dc2314007708ad001dc011c00770067001dc032c00770aa1001dc0c84007705c9001dc1f5c007702a3001dc00940077054f001dc1ff40685002580008009610e20025844080096061e002580078009604ea002583eb800960546002580f9800961176002583ce800960f0e0025822c8009608a60025849e8009603ce002584038009613860025845c80096004a003b848180c92001f0be30007c0074115d000b80008002e0016000f8007800ee04ea003b8440800ee061e003b85f1800ee003a08ae8007c002c001f05df0007c173c001f022b0007c07cc001f08710007c0894001f04430007c10b4001f04570007c1154001f042b0007c28fc001f054b0007c1504001f054d0007c1cd4001f08f10007c23ac001f000f001dc086400770907001dc00ec00b7089b002dc208400b7005b0032c0c0400cb049f0032c2f9c00cb02dd0032c0c1c00cb03030032c097400cb02c70032c0bfc00cb00d50032c12ac00cb06510032c02f400cb00630032c1e6400cb0b950032c1ec409cd005b80278013200770871001dc075c0077067b001dc08ac00770457001dc28fc00770599001dc276c007709dd001dc01f40077017b001dc068400770779001dc1df40077092f001dc224c00770425001dc1e240075004f83288013e1136004f845a8013e017a004f83c98013e01ce04aa8026c02b4009b0be301284003e0456000f822b8003e10e2000f851f8003e0a82000f82a58003e0016000f82e78003e0b86000f800780136008a004d80568013617c602508022c00fc008b00450026c275c009b0be10026c0a1c009b02650026c12ac009b08af0026c1e6418c5003f852a800fe0502003e8022c00d4008b001304b4400fe0e6a003f8438800fe0c92003f8411800fe14aa003f803e800fe17e2003f824e800fe095607988009c019c002700430009c2224002708630009c1c44002706130009c12bc1419000f81158003e08ae000f84388003e147e000f82a58003e0e6a000f82a68003e0a82000f80058003e0b9e000f82e18003e0602000f824f8003e060e000f812e8003e04fa000f817e8003e058e000f817f8003e006a000f852a8003e12d2000f803380352001705df0005c173c0017022b0005c07cc001700010005c2224001708710005c115c0017000b0007c00ac001f089b0007c004c001f000f001fc2f9c007f030f001fc12ac007f0a3f001fc28a4007f0799001fc152c007f054d001fc0b1c007f02fd001fc0bfc007f0823001fc00d4007f067f001fc019c16f5001384388004e0f3a001383c38004e0456001382218004e08a60013822b8004e08aa0013810c8004e0026003f851f800fe120e003f82ca800fe0b2e003f82cc800fe0cda003f80eb800fe144a003f8019800fe0076003f849f800fe11260782801dc305c0077081d001dc1474068100338438800ce150a003383c4800ce08260033821281df2002702190009c08ac0027002b0009c21c4002707870009c07a4002700010009c1104002704430009c273c002704c50009c0d1c002704c30009c1ae400270bd10009c0b6400270a2b0009c169400270a570009c3054002704730009c18fc0027059d0009c146c0027034b0009c305c002701ab0009c06dc0ef9000f80f98003e0016000f80078004e002600338019800ee0b92003b8000800ee0e3a003b81a7800ee0906003b833a800ee13aa003b8259800ee095e003b85ed800ee0456003b8015800ee1136003b8438800ee0f3a003b83c3800ee0882003b8221800ee139e003b822c800ee08a6003b83eb800ee1176003b801c800ee144a003b8492800ee0dfe003b80f3800ee100e003b80f1800ee0c7e003b817d800ee1172003b82ce800ee0b3e003b828d800ee1206003b81a5800ee1456003b860b800ee064a003b8449800ee0092003b83be800ee175e003b80d5800ee0cd6060e801cc000400730441001cc110c007309cf001cc13040073054f001cc1fdc00730343001cc1494098d00338000800ce0e3a003381a7800ce09060033833a800ce13aa00338115800ce00560033844d800ce17b600338255800ce0f32003380f4800ce0b9e00338438800ce0b2a003382cc800ce0b36003383db800ce0dfe0033816c800ce03ce0033831f800ce118a00338598800ce103a0033810b8229a0027022b0009c00ac002701f30009c002c002704430009c23c40025000f81158003e0056000f84388003e08ae000f851f8003e1452000f82a58003a005700010015c21c4005704570015c276c005709dd0015c22040057007d0015c05ec00570a3f0015c1de40057077d0015c165c005705990015c04f41449) (ReplayFast.packedGroup 3 0x2b0032c1e1c00cb079d0032c00ec00cb093d0032c201c00cb09250032c1f5c00cb000b0032c019400d705d90035c208c00d700330035c004400d703010035c0a6c00d706e30035c17f400d700350035c034400d7052b0301400461046001182ec800460bfe0011829d800460022006b836f801ae053e006b8013801ae01a20b968019c10b40067042b0019c0864006706510019c02f4006700b70019c00cc00d704a7025d40196041200658438801960f3a006580f48019611120065822c801960dae00658622801960596006581638019600a60808801dc21c400770457001dc162c00770597051f400660016001980f980066000200198220800660886001984e78006611120019843180066085a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b849e800ae100e002b8492800ae0fae002b8005800ae08ae002b851f800ae005600658104801960a82006582a68019600ca006b8189801ae05fa006b837c801ae0fba006b814e801ae05da006b82fe801ae006a006b8411801ae0066006b8068801ae0a5206028032c006400cb04570032c21c400cb0a3f0032c153400cb05410032c082400cb) (ReplayFast.packedGroup 0 0xae10e2002b83c3800ae0f3a002b800c800ae0076))))
def a13 : List (Nat × Nat) := [(5,0xf305d02b010201d), (7,0xf302780b403a011), (8,0x1e60ba05b02b8150098040017809e03e01780b403e01d), (9,0x8f83cc15c09001d80b403a00e), (12,0xfe07982e815801d), (18,0x2380fe07982c01580a001e008003a01a), (21,0x8003cc1740ae056028012201d), (25,0xff079834014008d044817c09e01f), (28,0x1fc0f30508260122081), (29,0x3fc1e60b1), (31,0xf3057024003e00f), (34,0x1e60ba05702400bc03e016808003e01d), (38,0xf304f024005a01e), (39,0x7f83cc12005f02780b403e00e), (45,0xf305d02bc13e091)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1380088004e0a820013800980116009a02c68009c10b4002701f30009c1504002708eb0009c110c0027054b0009c23c4002707350009c1534002702090009c00ac002700110009c17640027003f0009c004c008b03070022c0c04008b027d0022c127c008b025d0022c0bf4008b02ff0022c00d4008b04b30022c0354008b05190022c2754008b00670022c018c008b06750022c25a4008b0811062d4004e007e001382ec8004e0056001384388004e10c60013822b8004e08aa001380228004e0432001380278004e120e001384ed8004e13ba0013803e8004e0cf6001380d08004e02f6001380938004e0256001380b48004e07b60013808d8004e159e0013860b8004e0f120013801a8004e0026036184b680d8606c203f9841280fe6149e03f9805582bda07db04c101f6c0fb407f303e5026740fde07e603f7832c81ba207eb06e901fac0f1407eb04ad01fac12bc07eb04b301fac275407eb04b701fac1e6c0df903f3837480fce095a03f3825780fce096603f384ea80fce101604b681c4c0e2407e7047d01f9c1e6c0df903ed822180fb6088209ce81f4c0e8407d303a3027a40e1e0706038781c38126207cb03cb01f2c207c07cb03c702784007e07ca001e81f3c17340ef903df820382ed207bb040705d940f6e1126077c81e4c0f94110d03c1844181df2077b077d01dec2b540ef103bb843781de207730ad303be40ede10c2077c81dac1de4076b085d03be40ece10aa077c81d8c214c0ef103af81f2820fa075b081903be40eae102e077c81d4c29340ef903a7840a81df20737080f03be40e66080e080481cac1fb40ef90391856681df206fb040701bec0f940e15037781f281c5a06db072f03be40dae07ca074c81b4c101c0e850353820381d3a06a3076b03be40d06169e077c819dc29240ef10333852381de2065b07790196c2c8c0ef9031b83be80c6e169a0778818bc1c1c0ef1030b82038282205f3040703e940bde0fc6077c817ac101c0e8102f3856181df205e30b2103be40bbe0ef202ef83f081df205db0ac103bc40ba60ef202e9839981df205cf073f03bc40b960e7607788170c2d2c0ef102dd83a581de205b70abf03be40b5e0eca077c816ac101c0edd02d1820381c02059f0b4903be40b2e0e0607788164c1ce40ef102c5852081df205530ab303be40a86155e077c814fc1b140ef1029d85a181df2053703e5036640a660f92077c814bc0f940f890291854b81de2051f0a3703bc40a36162a07788145c1a540ef102878203828d2050b040703e0409ee152a07788135c101c173d024383dc81de2047f040703da408ee0dea0778811bc289c0ef10229830f81de2044f040703d24088e080e0a20810dc2a0c0ef10213854081de2041b062503bc408160c3a07788101c2d940ef101eb853d81df203cb0a7903bc4078614ee077880eac0f94093501d382038128a03a3096103be4073e0efa01cf839881de2039b040703694072e080e078280e3c255c0ef101bb853381de20373090503be406de138e077c80d9c0fe40ef101b1820d81df2035f040503bc406a607ee077880d3c109c0ef901a5820c81df2033f01cf03be40676039a077c80cdc072c0ef9019981f981de2032f03fd03bc4065607fe077880c9c101c032703e5047e40646080e019181f2823ea031f03e5047c4061e080e08f680bcc101c02f303e5047a405de07ca08f280bac0f9411dd017383be805ce0322077880b8c1df402e3019703bc405be0ef2016f80ca81df202db019303be405a6041a077c80b3c100c0ef10165820081de202c703f503bc4058607f6077880aec06640ef1015b80bb81de2029b014d03bc4055602e2077880a1c1df40287014303bc4053e031e077c80a5c06740ef1014980ea81df2027f013f03bc404ee0276077880a3c05bc0ef1014580b681de20273013903bc4050602960778809ec1df4027b013d03bc404de028e077c809ac05cc0ef1013380ba81de2026301d303be404be03a2077c8096c067c0ef1012b849781de20253092b03be4049e03ca07788092c101c0da1011f821181df20237042503be4045e082e077c808ac06ec0ef9010b80db81df2021301b103be4041e080e08da8081c056c0ef1010180ae81de201ff015503bc403f60efa00fd80a081de201f701b303be403e60372077c807bc05140ef900f380a481df201bf03e5046c4036e07ca08d6806bc0f940ef500d181f282352019303e504694031602c60778805fc101c119d00b980b081de2016b016503bc402c6033607788054c10540ef900a780d481df20143042103be4026e083e077c8049c10740ef9008180d381df200ff01af03be401d6034a077c8039c101c1199006b82038232a00cb03e50485401160bb200448015c21c4005704570015c163400570599051f4004610e2001183ce800460f0e0011800c8004600760011849e800460022002b82a5800ae03b6002b84e8800ae0c0a002b81fb820fa002308710008c1e1c0023079d0008c00640023003b0008c24f4002308070008c079c002309250008c1f5c002301e90008c002c002308890008c1164002304410008c11540023042b0008c00ac0023050b0008c161c0023083f0008c150c0023053f0008c151c002306bb0008c0f94002303f50008c305c002300dd0008c2404002306a90008c17ec0023040f0008c253c002309db0008c1dfc0023091d0008c0194002300110035c1b5c00d702cb0035c0b1c00d702970035c0b1400d700530035c15c416b5001180058004610e2001183c3800460f3a0011800c8004600760011849e8004603ce00118015800460a86001182a380046182e00118492800460fae0011840380046107e001181f2800461202001182078004613b6001182c38004607ea00118215800460a160011822c8004608aa00118220800460d52001184a7800460efe0011848e8004600ca001182ec80046104600118019800460ace00118008801ae0602006b8182801ae01560b308032c218c00cb03130032c1be400cb03190032c02ac1715) (ReplayFast.packedGroup 3 0x4d00bdc0c0c02f7023900bdc09f402f7049f00bdc2f9c02f7025d00bdc0b1c02f7030900bdc13dc02f704b300bdc12ac02f7051700bdc1ea402f701c300bdc2f7402f709d500bdc1e6402f7090700bdc246c02f702fd00bdc310402f7062d00bdc058c02f7016700bdc04a402f703dd00bdc038402f7001703174013608ae004d843880136147e004d82a380136182e004d829f80136075e004d8015801361112004d84318013608aa004d8026805ee0f52017b80e1805ee17ba017b8483805ee1236017b839a805ee0c5a017b80b1805ee02ce017b8094805ee008a017b8410805ee17b2017b8132805ee1422017b812f805ee04da017b8599805ee01e20b128022c276c008b017b04ee4004e0056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17b8184805ee060a017b8259805ee0956017b8055805ee13aa017b83cc805ee0cea017b8507805ee1882017b8408805ee161a017b806582592009b042d0026c07cc009b04570026c21c4009b00130026c28fc009b05430026c151c009b08d10026c14fc009b04430026c2324009b0c170026c0ebc009b002b0026c0044009b000b0026c1154009b) (ReplayFast.packedGroup 0 0x5ee0bb2017b811c805ee0602017b813e805ee093e017b85f3805ee04ba))))
def a14 : List (Nat × Nat) := [(8,0x1e60ba056028012201d), (9,0x1fe0f305f82e815801d), (15,0x1e60bb0568278122087), (21,0x3fc1e60a1), (34,0x33c19204e), (38,0x1fe0f305d02b003c01d), (50,0x19c0ae04f024011e087), (53,0xfc07683a81920ac), (57,0xfc07803b41920ac), (58,0x7883841a20c8), (63,0x7083741b60c8), (64,0x708344190091), (73,0x3741a20c8), (77,0x3b41a20c8), (80,0x34419008d), (83,0x788344190091), (84,0x3441960c8), (88,0x75833c196086), (90,0x6d82ec136086), (92,0x5d827c136086), (95,0xfc070037419209c), (98,0x6d827c136086), (100,0xba05702b0156087), (104,0xea05d02b0156087), (107,0xda05d0278136087), (109,0xda05d0270136087), (111,0xda04f0270136087), (121,0x6402b413a08d), (123,0x64027412208d), (124,0x70837419009d), (125,0x6e836c19009d), (126,0x64027411a086), (127,0x4f8274136086), (128,0x6d8274136086), (129,0x5d8274136086), (131,0xfc07803b41d40c9), (132,0x7e83741b60c8), (133,0x7e83841ba0c8), (138,0x7e837419009d), (139,0x3741960c8), (141,0x37419008d), (143,0x3b41ba0c8), (146,0xfc06e836819209c), (147,0x10c00b), (148,0x1d80dc068032819008c), (149,0x1940aa04d0238118086), (150,0x6d832c10c04b), (151,0x7e83c41da0c8), (152,0x7883b41900ad), (153,0x7582bc156086), (154,0x5d82bc156086), (155,0x6402b412208d), (156,0x4e824411a086), (157,0x56824411a086), (158,0x64024411a086), (159,0x56827411a086), (160,0x57824411e086), (161,0x6402b411a086), (162,0x5782b4156086), (163,0x5d82b4156086), (164,0x7e83b41900ad), (165,0x75836c196086), (166,0x57827c11e086), (167,0x6d833c1960c8), (170,0x7582b4156086), (173,0x7582ec156086), (174,0x6d833c196086), (176,0x26c11e086), (177,0x26c11a086), (178,0x2ac136086), (179,0x32c136086), (180,0x19004d), (182,0x75836c1960c8), (183,0x6d832c190086), (184,0x75832c190086), (185,0x67832c190086), (186,0xea05d02b8156087), (187,0xea05702b0156087), (188,0xc9056024011a087), (189,0x1e60f007002e815809003e80b003e01d), (195,0xc9056027012008d), (199,0xac04e024011a087), (200,0xc904e024011a087), (201,0xc9056027011a087), (202,0x32c11e086), (203,0x2ac11e086), (204,0x23c11a086), (205,0x7883b41d60c8), (206,0x7e83b41d60c8), (207,0x7683ac1900ad), (210,0x3b41960c8), (211,0x3b419008d), (212,0x2ac11a086), (215,0x32c156086), (216,0x32c19008d), (217,0x32c11a086), (219,0x4001c20de06d83401900a0), (220,0xc80588274134094), (221,0x1d60cf05f02c015e086), (227,0x1f40bb05902bc134086), (229,0xf007683a81920ac), (230,0x10107f83741b40c9), (231,0x1d60c805e02c015a086), (232,0x2000f107703a01900b0), (233,0x1a6819204c), (234,0x2aa021c014004), (240,0x1dc0be05782b411c086), (242,0x1b60cf055027c118086), (245,0x2000f1075833c1900b0), (257,0x5d006d833c17c0a0047021804401e), (258,0x1a00b00500244110086), (262,0x2020de057827c134086), (265,0x1dc0bb05802bc11c086), (269,0x1bc0bb050027c12c086), (273,0x101070835c19209c), (275,0x8003f01e20ea073833c192070), (276,0xd005e8244110086), (283,0x10106f027c12c086), (285,0x5a706d833c17c0a0047021804401e), (287,0x2000f207883781b60cf06482c011c06c), (289,0x31003c819e0be056823810c02e), (309,0x1a68aa80cf06482c0122089030813c040004), (317,0x1f40db05e02ec15e086), (322,0x358032409c04c), (323,0xcf0648244118087), (325,0x3ac1940bb04e8238118086), (326,0x3281760aa04e824411c086), (327,0xeb06782bc142086), (328,0x1b80d004e8244110086), (331,0x6f036814009f04e025811c087), (332,0xe106d833c1900bf), (333,0x8003841bc0cf056027011a087), (334,0x7883b81ce0d006402b4152070), (335,0xf305f02f0176086), (336,0x2000fd07d03701900ad), (340,0x1fe0e106d83401900a0), (354,0xcf0640274122088), (356,0x1a00b004e824411c086), (357,0x5d006802741100860308088042004), (359,0x7f83c81c20c8063828013a091), (360,0xf006d8338192070), (362,0x1e00d606703240e004e), (363,0x3b597401fc0f107583841b60c805681b00aa011), (365,0x1f20f2078833c1900a1), (366,0x3b81c20cf05f02bc122086), (368,0x7f83b81b60bb057823810c02e), (370,0x2d305f01f80bb050023010c07d03d01b00c203c), (371,0x1f40be05d82a813a086), (372,0xeb06402fc15a086), (374,0x1c20cf0568280122086), (375,0x79032018e0b0056828013a09a046021808e01c), (376,0x3e81e20eb06783281900aa), (377,0x2000f107703ac190091), (378,0x7083781b40d80678324138091), (379,0x10007903c41dc0c806382c0122070), (380,0x3621ac019204e), (389,0x64827009c013), (395,0x5d0079036c19e0be050021804401e), (397,0x7d03b41b60cf06402a8134086), (406,0x36c1900aa04d024411c086), (409,0xde057827c13a086), (413,0xde04f825811a086), (416,0x3b584b01da0eb06400c005a005), (424,0x3b01c20db065032012208c), (425,0xfc07003741b40c9), (436,0xe006e836819209c), (437,0x3c81b40cf04f8270122087), (438,0x7703781ae0d0067832012208d), (443,0x55404380b402200d), (446,0xc9058827011a087), (451,0xd34005), (452,0xe2c055), (456,0xe060e7064031c142070), (458,0x17e0aa80d0067832015c0a9050824411c04f01800bc03e01d008003800c004), (460,0x79033c1920be0260078038013), (461,0xf1073832018e0bf), (467,0xe046c531085801e00cf06402fc0bc05a028008003e017), (468,0xed06402fc13a09a), (469,0x39f9b142c00f2078037419009d038014009e020), (470,0x7032e803c81d80de067832017e0a903f01f00f0018), (471,0x4041e6087), (472,0x1b80bb0500274118086), (473,0xfd07983c41b80c8), (474,0x3b01c20d0065032013a086), (475,0x4001c20de067832013a060), (476,0x1900bf0488238110010), (477,0x1e20d004e8244110086), (478,0x1e20cf0640280122086), (480,0x2000f107703401900ad), (484,0x2aa02b010e06c02800f006002d015008002200e), (494,0x35819cc19204c), (495,0x673067032409c04c), (498,0xe80073), (499,0x1fa0f306402c015e0ad), (500,0xdd8013), (502,0xed073f), (505,0xb520f3), (506,0xe2c5a9), (507,0xe065a9)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17003bc0e0400ef04b3003bc308413a90051844d80146005600518438801460016005184fd8014613ae005185f080146009e0051825581e62009f09d10027c152c009f003f0027c1654009f00cb0027c010c009f05d90027c21c4009f04570027c1154009f04b70027c19d4009f08110027c012c009f05df0027c143c009f0be50027c2114009f0a9102534012e10c6004b84bd8012e16f2004b800b83082008307350020c2224008302250020c1464174d0033844d800ce005600338438800ce0016003384fd800ce07e600338159800ce0f7a00338119800ce05720033826d800ce049e00338257800ce0f3200338525800ce009600338259800ce13aa0033825b800ce0cea0033834d800ce10220033834f800ce069e00338033800ce01de00338008800ce13a2003382a5800ce0a9a0033806a80ac20023053f06164002e0076000b80158002e07e6000b84388002e08b2000b82218002e0882000b82298002e001600118008800ce0f3a003383c3800ce144a00338492800ce1466003383eb800ce03ce00338403800ce03c600338159800ce0f7a00338119800ce04f20033815c800ce09b600338155800ce00ae0033814a800ce117600338373800ce117200338257800ce0f320033829b800ce0a6600338294800ce120600338259800ce055e003384ea800ce00920033825b800ce0cea0033834d800ce069e00338020800ce054a003380198013e0ade004f84628013e0d3e004f80288013e00c2004f84cc8013e1336004f82758013e07b207968020c07d400830a290020c22ac008303af00b14004600160011800880106009e004180fa8010617ba004185148010611560041845b801061042004181d78010601fe00418372801060082024e8027c0044009f08710027c115c009f004f003bc292c00ef0041003bc0c1c00ef0239003bc0c0400ef049f003bc0b1c00ef00cf003bc12cc00ef0511003bc275400ef04b7003bc19d400ef069b003bc204400ef069f003bc0d3c00ef00770059c03bc01670a3f0059c14fc1859004f80088013e0016004f801d8013e1112004f84388013e10c6004f822b8013e04ba004f81328013e141a004f85088013e04a2004f81278013e095e004f80188013e0966004f8027802ce13aa00b3825b802ce0d3600b381a7802ce0166017b851f805ee0456017b829f805ee0a86017b82a3805ee0a92017b8422805ee04d2017b860b805ee0fde017b861b805ee156e017b807a830e201670a0d0059c12bc016704b30059c2754016706750059c094401670a110059c08bc0167002b0059c2224016708710059c152c0167054d0059c1c44016700670059c1a7c016701ef0059c14040167024d0059c09a4016701bd0059c1e2c01670a850059c06b400990085807c824b200ef054b003bc1cd400ef054d003bc222400ef0041003bc0c0400ef049f003bc2f9c00ef02c7003bc033c00ef02fd003bc0bfc00ef04b3003bc12ac00ef0511003bc146400ef0c2b003bc019c16d50041845a82f8a0023000b0008c00ac002308710008c276c002309dd0008c01f4002300450008c049c002301690008c092c00230acf0008c0044008303830020c021c0083045f0020c033c008300570020c0134008300130020c0104149d005784ee8015e13b6005781f98015e09b20057826d801da008308710020c01f4008301270020c276c008309dd0020c01140083024b0020c1454008305370020c14e4008303830020c021c0083045f0020c0214008308890020c10b40083042b0020c02b4008305c50020c015c0083034f0020c120c008304bb0020c19d4008303a30020c0104016700b300bdc275402f7079900bdc2d1c02f704b300bdc12ac02f7083300bdc12bc02f701d700bdc14fc02f706ad00bdc222c02f70b53016f4033e04fa00cf85f38033e09560798802bc1b2c00af0381002bc110c00af0441002bc1e5c00af05c5002bc145400af037f002bc0e0c00af0871002bc115c00af0455002bc14dc00af00570067c033c02f7037300bdc0dc402f70ba100bdc01ec02f7069300bdc25b402f7021900bdc00fc02f701db04834033e0d9600cf81c08033e088600cf82208033e0f2e00cf802b8033e0a6e00cf829c8033e079a00cf828a8033e070600cf822f8033e071600cf81bf8033e111200cf84318033e044a00cf83cc8033e09ca00cf82558033e0db200cf85d08033e016600cf8067805ee12ee017b85a3805ee1656017b810b805ee1066017b81d981c62002707a90009c070c002705410009c03fc12350011843880046008a001180b4800460056001184448004608ae0011822a8004609720011805280046109a0011834e8004610ce0011834d800461016001182558004613aa001181a7800460f320011825980046095e0011824f800460a720011802680046094e0011828a80046002600118008805ee108a017b8031805ee03ae017b835b805ee0a7e017b8358805ee09de017b8445805ee0a9a017b8507805ee0e6a017b825a805ee16ee09d88026c03e40f110013829c8004e1112001384318004e08a60013822b8004e0a2a001382cf8004e0022001380758004e1626001384c18004e0e32001381108004e0b5e001382a3824fa002308710008c01f4002309dd0008c218c00230c5b0008c21ac0023035f024e4002e0056000b84448002e10e2000b84318002e08ae000b80f98002e0016001180088004e0026004d851f80136075e004d829f801360a86004d82a380136024e004d860b801360bf6004d8026805ee02f601a180d080c0e13b6030384ee80c0e008a030380b480c0e159e0303801a80c0e04960303829c80c0e002a030385b480c0e06060305825c80c160d360305842280c16094e0305858980c1601560305807682b92060708890181c021c0607038d0181c0e3c0607045f0181c293c0607072704194092e0496030383c980c0e104a0303825580c0e010e00a480d0c17640343088900d0c218c0343000f00d0c09b40343026900d0c2c4c034300ab00d0c03d41619) (ReplayFast.packedGroup 3 0x5185bd801460aca005182958014604da0051812c8014603ae005183c680146121e005180e480f02009f002b0027c21c4009f000b0027c27ec009f09d10027c152c009f003f0027c1534009f00670027c226c009f004f0028c120c00a306f70028c19d400a309d50028c275c00a309d90028c01040969004f80158013e10e2004f80058013e13f6004f84e88013e0a96004f801f8013e0a9a004f81048013e00f6004f80338013e0bb2004f844d8013e1112004f80288013e006a004f832d8013e00ee004f82558013e0f32004f8027802ce13aa00b384ec802ce096a00b3828c82dea00ef0067003bc010c00ef089b003bc218c00ef0bf1003bc046400ef06ad003bc186400ef0041003bc12bc00ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f80338013e0056004f84388013e0016004f84fd8013e0076004f84448013e13a2004f82a58013e0a9a004f801f8013e009e005181328014614220051812f8014604c2) (ReplayFast.packedGroup 0 0x7782a1801de10fa00778254801de067e00108028c09a400a3026f0028c02dc1871))))
def a15 : List (Nat × Nat) := [(5,0x7f83cc1740ac), (8,0x38185c02020ff079819009e011), (9,0x1fe0cf050027c13a086), (25,0x7f83cc17409e04e013c03e01c), (32,0x25c0f30570190076037017804802200e), (37,0x19ccaa8110079824009e030010007402200e), (38,0x1fe0e1067832014009d), (39,0x8f84001fe0f305d013c03e01d), (40,0x5801f00f3070024010007d027808003e010), (43,0x79827009c01c), (59,0x5c02020ff079818009e011), (66,0x3841900bc050027413408c), (293,0x3cc1900c7048011c02000a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780178009e00660027844d8009e0016002780518009e03fa002784448009e10e2002784318009e044a002782158009e0b8a00278013800f60086003d8033800f60132003d8077800f610d6003d801e8012e0096004f828c8013e168a004f830c8013e12b6004f824a8013e12fa004f84bc8013e06ba004f802c8013e09be004f85308013e070a004f83d88013e072e004f82748013e08ba0ad68025c002c0097002f0025c00cc009700310025c292c009705110025c1714009700270025c012c009f00ef0027c00f4009f00cb0027c0264009f00430027c158c009f00a30027c218c009f004f0028c305c00a3051d0028c118400a308790028c30e400a302170028c01440167050f0059c0c7401670153018f4028e10e200a3822b8028e0f2200a382a58028e03b600a3851f8028e075e01e08028c002c00a305630028c00ac00a308710028c218c00a3042d0028c25e400a3097b0028c079c00a301210028c24b400a309d50028c1f4400a300d70028c12d400a3054b0028c076c03c1004f84318013e08a6004f822b8013e1446004f82a38013e1296004f84e88013e042e004f82a58013e09f2031c8025c03bc009700670025c010c009705630025c226c0097003b0025c00ac009708710025c110c009704570025c1154009700770025c27440097054b0025c15340097004b0027c06f4009f078b0027c2804009f0a910027c2a14009f004d0027c305c009f01070027c06ac009f051f0027c013c00a303110028c0c7400a3031f0028c15cc00a3050f0028c207413c5004f84448013e10c6004f828c8013e0c32004f84be8013e03ce004f80fd8250a0097033f0025c0c64009700410194400f6016e003d803b802ca004f05110013c002c004f042d0013c10ac004f0027001ec00d4007b003d0025c1944009700b70025c129c0975003d8288800f6006a003d82e2800f60ac6003d844d800f60056003d8444800f610c6003d84b4800f609da003d80f8800f6007a004b80f68012e0096004f80518013e0966004f82578013e009e005184e8801460a0a005182a5801460e6a0051825a801460a320051806a8014600c6005184bc8014606b6005185278014600a200cf86188033a01ab095b006ac185c01ab06ad006ac12ac0f3100cf84318033e00c600cf80668033e12f200cf84bd8033e06b600cf80f38033e105a00cf84968033e0a4a00cf810b8118200a309d10028c158c00a3003b0028c00ac00a308890028c218c00a304530028c115c00a300f30028c0ea400a3092d0028c24fc00a309430028c085c00a30c170028c07ec00a3051d0028c25f400a300cd02304013e0ac6004f801d8013e0056004f84448013e085a004f81158013e075e004f82a38013e027e004f84968013e042e004f81a98013e023e004f84a18013e03f6004f80a28013e096a004f828c8013e12fa004f84598013e019a004f8571801da009708710025c1164009704570025c11540097054d0025c11dc0097050b051f400d6017a06368013c1714004f05110013c226c004f002b0013c21c4004f02250013c115c004f04550013c10ac004f01bd0013c1e2c004f05430013c2a14004f004d0013c241c004f09d10013c02cc004f020b0013c06b4004f01db0013c1534004f06370013c13b4004f07350013c028c004f04b30013c12bc004f07f10013c009c006b0aa3001ac0cac006b0327001ac0b8c006b07b10273400c6005e00318019800c6005600318438800c60016003184fd800c604ca00318117800c6141a00318508800c60b8a00318257800c6006200358259800d613aa0035833a800d610220035801a8012e0096004f834f8013e1546004f82808013e049a004f81348013e037a004f83c58013e150a004f80d6801320097002b0025c21c4009709fb0025c2834009704af0025c12cc009709d50025c12dc0097069b0025c2844009700310025c00ec009700670025c032c0097004b0027c08ac009f05430027c151c009f05490027c129c009f0c170027c30dc00a1004b80158012e10e2004b84fd8012e1422004b801d8012e1112004b84e88012e0a96004b82a68012e04be004b81308012e16f6004b82b28012e0a56004b81368012e04b2004b80eb8012e0f1a004b84878012e039203c0801ac00ac006b0871001ac27ec006b0a0d001ac12bc006b04b3001ac2754006b0675001ac2044006b04b7001ac1a6c006b0a11001ac00c4006b0267001ac13dc006b022f001ac095c006b0563001ac00ec006b0863001ac114c006b042d001ac115c006b042b001ac1ec4006b03dd001ac0134006b04a7001ac30dc006b069f001ac032c006b0751001ac09cc006b0149001ac151c127d002f844d800be0056002f8438800be0016002f84fd800be0bb2002f8027800be005e00358132800d60f2600358508800d60b8a0035801a8012e0956004b80188012e12d2004b83288012e017a00e68017c013c005f05d90017c10b4005f042b0017c292c005f004b0017c2744005f02090017c1534005f00b30017c2594005f04ed0017c25a4005f09d70017c1b7c005f002f0067c00dc019f04bf033a402ce13a200b382a6802ce0a9600b3844d802ce111200b38438802ce085a00b3822b802ce08aa00b38215802ce043200b38328802ce102200b3805e802ce120e00b3837b802ce0cea00b38073802ce097600b380eb802ce0d7200b384ea802ce13ae00b384ec802ce095600b381a7802ce099600b3825a802ce0f3200b38287802ce186a0b7a8025c013c0097002b0025c21c40097000b0025c27ec0097042d0025c10ac0097053f0025c150c009705470025c305c0097004b0059c1944016700b70059c02f4016704a7025d4012e0bb2004b844d8012e12ca004b84eb8012e17c2004b819c8012e066a004b82558012e0a1e004b856e8012e0f32004b80638012a009f05d90027c00ac009f08710027c002c009f09fb0027c032c009f00ef0027c013c0167022b0059c150c016705470059c152401670c170059c0144016700770059c02dc15b9) (ReplayFast.packedGroup 3 0x1180138004610420011831d8004605a6001181618004604a20011836b800460df200118257800460de20011828c800460ad2001182598004613aa0011825b800460d36001181a7800460022003184be800c6168a0031802c800c616de07968013c226c004f000b0013c028c004f07350013c2224004f08630013c00c4004f0a4b0013c1444004f00270019c0cdc006706db0019c275c00670be10019c0c4c006704b30019c12dc006706750019c12ac006705670019c1464006704af0019c1a6c006708110019c1e6400670b890019c0044006700d50019c00bc0067004304bc40046069e001180788004600220c348017c1254005f097d0017c0d74005f0367022f4009e0062002782888009e1496))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8890013c0894004f042d0013c10ac004f05190013c316c004f00630013c1254004f097d0013c256c004f09cb0013c0d8c004f00590013c117c004f0c610013c2754004f04b30013c12bc004f08310013c13a4004f0b590013c0e840f7d001180058004601460011839a800460056001184388004613f60011844480046088600118220800461136) (ReplayFast.packedGroup 0 0x4f08710013c0114004f01690013c01f4004f01270013c2774004f))))
def a16 : List (Nat × Nat) := [(8,0xff07982e813c04f), (19,0xf302700f807602f010004401c004), (23,0xaa812e03700f806002f0070034012004), (26,0x4780b604f01d808003e00e), (81,0x7f83cc15e0ad), (106,0x5d009704780dc05e01f00c005e02000f804801c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x984318002603aa000980048004e05b20013835c8004e0a22001385c48004e06ce001381b28004a001300010004c001c001302470004c0a4c00130bdb0004c12ac001307990004c07540013000b0004c0044001302750004c1464001308810004c22fc0013071d0004c0d3c001304830004c19d4001309d50004c12cc001304af0004c2224001308630004c1164001304570004c1154001301f50004c2f3400130be30004c145c00130009000fc0c3c003f0b37000fc16c4003f0063000fc248c003f01fb000fc1c3c003f0919000fc15ac003f01f9000fc0cbc003f0151047f4004e0002001380038004e1102001381498004e17b6001382558004e0f320013845f8004e098a001382618004e068e001384448004e0d72001382b38004e0cfe00138033825f20023000b0008c07fc002300110009c004c003f05a3000fc1694003f001f04244004e0016001380ff8004e0022001380098009603e20025800080096000e00258123800960526002585ed800960956002583cc8009603aa00258438800960f0e002583ce800961486002584fd8009605f60025818780096112200258424800960a520025802a800960fb6002583eb80096127a00258103800960b6e0025815f800960546002580f380096064a002582b8800960092002580128009e00be099c8009c21c4002704590009c110c002704570009c281c002708e30009c27ec02ed00118438800460f0e001183ce8004608b20011822b80046053e001182d1800460b6a0011849e800460352001180b18238a001700010005c001c0017071d0005c0d3c001704830005c19d4001709d50005c21c4001704590005c115c001703210005c1a24001707910005c002c002302750008c1e1c00230c3f0008c1724002300110009c0a7c002701c70009c168c00270163049e4004600020011800380046061e00118438800460b92001183ed80046057e001182ff8004605b2001182ec800460526001185ed800460956001183cc8004611020011846280046068e001182628004609860011835c80046048e001182168004601be00118638800460c860011850380046065e0011801280046008e06be8005c0004001700070005c1c740017034f0005c120c001706750005c2754001706890005c0c3c001703210005c12cc001704af0005c0a4c00170bdb0005c12ac001707990005c1a6c001704c50005c130c001708810005c0bac001703470005c091c001708630005c1164001704570005c11540017000f0005c2f8c001705110005c283c00170bc50005c0afc001701f50005c1ae4001700430005c1584001706bf0005c0a7c001709350005c0cbc001701f10005c05ac001708ff0005c07b409f5000780038002e1132000b82a282742000f003b0003c00ac000f08890003c21c4000f04430003c115c000f000b0003c27ec000f00a30003c0044000f07a90003c1adc000f01c30003c1504000f091b0003c28fc000f01f10003c08ac000f05890003c0ebc000f05430003c151c000f00130003c058c000f01650003c305c000f09430003c0884000f01070003c009c000f089b0003c2084000f00070018c097c006304b50018c2fc40063031d0018c0ab4006309d50018c12ac0063050f0018c2c640063084d0018c1e64006300eb05bc4001e0056000784388001e0016000784fd8001e01460007822b8001e00220007835b8001e0a82000783d48001e03860007848d8001e03e20007851f8001e0456000781d78001e0a86000780098001e0a8e0007860b8001e0b12000780b18001e0076000780b28001e1286000781108001e0886000780838001e004e0007844d8001e10c600078003800c60f2600318127800c604da00318134800c6095600318055800c60bae003185b1800c616ce003183348039a000f003b0003c00ac000f08710003c002c000f09fb0003c0044000f04570003c1adc000f05410003c28fc000f050b0003c08ac000f03af0003c004c000f05890003c1ea4000f01c30003c246c000f01630003c0594000f09430003c0884000f05470003c110c000f01070003c1104000f05490003c239c000f00a30003c07c4000f05430003c305c000f00270003c2084000f00070018c05a4006307350018c00cc00630031001ec1454007b0517015b400ce0a320033801d800ce005600338438800ce0016003384fd800ce00220033822b800ce0d6e003382a0800ce147e00338285800ce0456003381d7800ce0026003382c4800ce0f52003380e1800ce1236003380b1800ce02ca003384a1800ce0442003382a3800ce088600338083800ce0882003382a4800ce11ce00338051800ce03e2003382a1800ce182e00338013800ce104200338003800ce111200338431800ce00ee003384c1800ce06720033815d800ce099600338360800ce068a003385e8800ce16f600338066819f2006305190018c226c006308890018c218c006300eb0018c03c4006306190018c25e40063002f0018c15a418b90007844d8001e07e6000784448001e10c6000785088001e1066000783cc8001e0a320007858c8001e09560007826d8001e01d6000780788001e014a000785f98001e0a2e000784bc8001e156200078003800c603f2003180f1800c60d5a0031849481b9a004f01690013c049c004f07350013c2224004f08630013c276c004f09dd0013c015c004f0acf0013c092c004f05170013c17f4004f00310013c1464004f05690013c009c006706970019c2d4c006708c30019c293c006708330019c2c44006700ab0019c2d04006709830019c03b4006700f50019c1acc006709750019c0e2c092d0031839a800c605020031825a800c617e2003184ea800c60956003183cc831020023000b0008c028c002307350008c00ac002308710008c27ec002300110018c276c006309dd0018c01f4006300450018c02b4006301270018c05a40063003f0018c092c00630acf0018c1444006305c50018c009c006302810018c12d400630bf10018c2754006304ab0018c1e641881) (ReplayFast.packedGroup 3 0x2a30007c2ddc001f05d90007c019c1749000b80008002e000e000b84408002e068e000b82628002e0986000b80048002e0aae000b816c8002e0d72000b82ac8002e1046000b81908002e0ab6000b81978002e0412000b81498002e17b6000b82558002e0f32000b81238002e1112000b84318002e0a32000b82888002e1712000b83678002e0d7e000b822f8002e00ce000b81b3825f2001300010004c001c001308810004c0044001302750004c00240017029f0005c1584001705b10005c0afc0017000f01874002600160009800080026000e000980088002604ea0009828c800261102000981498002617b600098255800260f320009845f80026098a0009826180026068e00098123800261112))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10004c001c001302930004c2f6c001304ab0004c1e64001304c50004c130c001308810004c0d1c001302470004c2224001308710004c0024001702090005c165c001705990005c155c0017055b0005c1564001702d90005c0cbc001703210005c208c001706b90005c002c001f02750007c2af4001f07db0007c1f5c001f030f0007c0afc001f) (ReplayFast.packedGroup 0 0x13))))
def a17 : List (Nat × Nat) := [(3,0x1fe0f3), (4,0x1e60bb)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ab000bc1e64002f000b000bc2304002f0009000bc0cf4002f071d000bc0d3c002f069b000bc1314002f04c3000bc0d1c002f0247000bc2224002f0863000bc10b4002f042b000bc2f8c002f0bc5000bc07d4002f06b9000bc1714002f0043000bc025c002f070d000bc00d40975001380038004e0002001381908004e0b8e001384388004e0f1a001380ec8004e001e0013815f8004e1102001381498004e17b6001382558004e0f32001380058004e1182001380048004e067a0013838e8004e069e0013834d8004e05d6001384318004e08a60013822b8004e0856001385118004e002e0013800f8004e069a001380148004e121e001381e08004e0a3e0013817d8004e038a001381058004e03a6001382978004e0696001384428004e0f62001382968004e018e001384f28004e154a001382e28004e06860013816c8004e0aa60b288007c0004001f00070007c2204001f02930007c2f6c001f04ab0007c1e64001f000b0007c2304001f00090007c1c74001f034f0007c1a6c001f02eb0007c21c4001f08630007c114c001f042d0007c115c001f042b0007c07cc001f00190007c172c001f000f0009c004c0043063f0010c07640043078d0010c288c0043001f0010c00a40043090f0010c0f04004302fb0010c0714004301d30010c0494004304110010c14bc00430b5f0010c0d2c004307b10010c2434004300c70010c2a940685001f84388007e0f22001f82c38007e075e01e08009c004c003f000b000fc0004003f0007000fc1c74003f034f000fc1a6c003f04c5000fc130c003f087d000fc0d1c003f079b000fc2204003f0889000fc110c003f0441000fc143c003f0011000fc03ac003f0b19000fc0304003f0221000fc007c0043034d0010c0384004300d90010c1264004300d302644007e0012001f80038007e0032001f82e58007e03e6001f82298007e085a001f822b8007e07ce001f81228007e06d208ec8009c0024002700070009c0064002700010009c2224002708630009c114c002704570009c11540027022b0009c177c002700110009c03ac00270013000fc005c003f063f000fc146c003f059d000fc167c003f034d000fc0d2c003f0343000fc16b4003f093f000fc06ac003f08e9000fc0884003f021d04e04005e0026001782e58005e000e001780008005e10e2001782298005e08ae001780ec8005e14460017843d8005e069a0017829180d2a0027022b0009c172c002700070009c0004002708710009c0f9c0027034d0009c146c0027063f0009c07640027078d01e040046000200118003800461102001181498004617b600118255800460f3200118005800461182001180f4800460e3a001181a7800460d36001184318004612f6001185bc80046002e04988007c0004001f00070007c2204001f02930007c2f6c001f04ab0007c1e64001f000b0007c2304001f01e90007c0024001f033d0007c1c74001f034f0007c1a6c001f04c50007c130c001f03470007c218c001f000f0008c177c002300110009c0b64002706b90009c2594002700430009c25ec00270b790009c005c093100118003800460002001182a8800460b52001181a1800460fee0011829280d2a001f058d0007c0024001f00070007c0064001f00010007c2204001f02930007c2f6c001f04ab0007c1e64001f000b0007c2304001f071d0007c0d3c001f04830007c19d4001f09d50007c12cc001f069b0007c1314001f04c30007c0bac001f03470007c21c4001f00110007c0b64001f05510007c16a4001f03430007c2f44001f0c0f0007c003c0027063f0009c031c0027002905f7400460b1a0011800480046000e0011800c80046000200118440800460526001185ed800460956001183cc8004600160011846080046067a0011838e80046069e00118241800460cea001184ea80046096600118262800460986001181a38004610e200118431800460d72001184b28004600860011806580046001e001181a1800460aaa001181518004617de0011859680046005200118287818fa001f05a30007c1634001f000b0007c0004001f00070007c1c74001f034f0007c1a6c001f08810007c0bac001f0c190007c2f3c0699000b80038002e0002000b80048002e067a000b81498002e17b6000b82558002e0f32000b838e8002e069e000b82628002e0986000b84408002e05d6000b81a38002e048e000b84388002e10c6000b813a8002e0016000f81908003e0b92000f802d8003e0fb6000f83eb8003e05b2000f815f8003e0546000f835c8003e118a000f800c8003e0bb2000f84b28003e13f6000f86068003e0196000f801c8003e0ffa03428005c0004001700070005c09d4001700090005c0cf4001702930005c2f6c001704ab0005c1e64001708810005c091c001708890005c21c4001708630005c114c001704570005c002c001f01f70007c173c001f05d50007c27ec001f030f0007c0064001f0b330007c0afc001f00f10007c28cc001f0a9b0007c162c001f05b50007c18fc001f0ab70007c260c001f034d0007c0884127d000b80008002e000e000b813a8002e0012000b819e8002e0526000b85ed8002e0956000b83cc8002e1102000b81238002e1112000b84388002e10c6000b80058003e05b2000f81a48003e0b4a000f81878003e0032000f829b8003e0a76000f80298003e1666000f815f8003e01e2000f85198003e1536000f80108003e0bce000f831f8003e065e000f817d8003e156e000f85ad8003e069a000f82cf8003e140203428005c0004001700070005c2204001702930005c2f6c001704ab0005c1e64001708bf0005c07fc001708710005c09d40017079d0005c00240017033d0005c1c740017034f0005c1314001704c30005c0bac001703470005c091c001708890005c218c001701f50005c1ae400170c770005c0cbc001706bf0005c019c001700cb0005c2ccc00170b7b0005c0c3c001702010005c177c001709fb0005c274c00170c0d0005c2004001702bf0005c1ff40685) (ReplayFast.packedGroup 3 0x1f84608007e0e3a001f81a78007e0d36001f82628007e0986001f81a38007e048e001f84448007e10e2001f84318007e03a6001f824c8007e0006001f81c98007e093a001f84c28007e075e001f860e8007e0432001f85e88007e076e0342800cc002c0033050f000cc000400330007000cc1c740033034f000cc1a6c003304c5000cc130c0033087d000cc0d1c0033079b000cc220400330889000cc110c00330441000cc031c003300eb000cc0064003f034d000fc146c003f0323000fc2c64003f00c1000fc1264003f00d9000fc034c0991001980038006600020019800780066057e00198005800661102001985008006617a60342800bc0004002f0007000bc2204002f0293000bc2f6c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x63f000cc143c00330863000cc0064003f097b000fc079c003f0979000fc003c003f02bf000fc005c003f030f000fc158c003f05cb000fc091c003f0443000fc0d34003f051b000fc007c004301690010c0034004301070010c07540043014504a14007e0016001f82878007e0002001f80038007e1102001f81498007e17b6001f82558007e0f32) (ReplayFast.packedGroup 1 0xcc000400330007000cc220400330293000cc2f6c003304ab000cc1e640033000b000cc23040033))))
def a18 : List (Nat × Nat) := [(5,0x1e6010), (7,0x7982bc04001d), (8,0x11007980c004001d), (9,0xf307882b405c020), (11,0x3cc05a020), (12,0xfc07983c015e020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31803e800c6008a003180c1800c6030a003180b9800c60eee003183c0800c6006200338019800ee0892003b821c800ee086a003b8228800ee087a003b801d800f60916003d8050804aa0077007d001dc011400770173001dc068c007701990094400ce00fa00338022800ce0062003380b9800ce0066003b83fd800ee0876003b8219800ee0072003b818d8247a007301a9001cc112c02510033803e800ce008a00338018800ce02e600338019800e612660039808f800e601260039848f800e6032e01a28019c01f4006700450019c05cc006701610019c0594006701a30019c026c123d003180b9800c6088e00318335800c60c5a00318227800c60cf600318226800c60062003380b1800ce086e01288018c24cc0063011b0095400ae02e6002b805a800ae02b6002b80ef800ae0636002b848f800ae0cd6002b833d800ae1266002b808d804aa005301c10014c0774120d002780418009e011a07688012c0004004b078f0012c28fc004b07850012c1624004b09590012c2484004b015b03c040086074a002181e780086047a0021836d80086093a00218259800860f3200218257800860d5a04aa800fc0774003f0561013d4005e0002001784ef8005e0412001781e18005e073a0017800b8007e059a001f815a8007e062a001f83778007e0aba001f800c8007e029a001f81998007e0e52001f83318007e1432001f83bb8007e0b26001f821c8007e0662001f809a80b9a002f09e1000bc277c002f0209000bc020c002f0021000bc005c003f0735000fc08d4003f0231000fc007c004b055d0012c08b4004b00190012c1f3c004b07370012c1724004b01390012c2554004b0abb0509400860002002184f08008613be0021810480086079e002183748008613ea002181e180086074a00218378800860f32002182558008609b600218356800860aba0021825780086003200218259800860dda002180a6800860666002184ea800860e5200218331800860cea002185db800861432002183bb8008602fe002182c9800860872002183c0800860db6002180ad80b9a003f0001000fc277c003f05c1000fc16fc003f05bd000fc0824003f03e5000fc0d64003f0357000fc1cd4003f0235000fc08c4003f09c5000fc1574003f006d000fc1cb4003f05b9000fc0064003f014d000fc0ccc003f0729000fc198c003f0a05000fc1ddc003f0593000fc10e4003f027b011e400660002001984f08006613be001981f78006607d6001980c5800660e120776800bc0004002f09df000bc2784002f008d000bc020c002f03cb000bc0f1c002f03c3000bc0e94002f03cf000bc1274002f03f1000bc0fbc002f03eb000bc0604002f018d000bc062c002f0771000bc1e04002f0777000bc2754002f04b3000bc12d4002f04af000bc1abc002f0713031d4004e0002001384018004e095e001383d781b92002300010008c1e3c002307a90008c1504002305a9048d4003e01760b068006c027c12bd000b803f8295a00130669059d4001e00020007810a8001e0eee000780b48001e0f46000783e38001e0952000782698001e015e0b3a8002c0004000b04d10002c2a7c000b05410002c2034000b04c50002c134c000b05a10002c02ec160d000380008000e09a2000383ab8000e069e07e88000c115c000304530000c218c000300010001c001c000703470001c0a4c000702eb0001c13140007071d0001c220400070bdb0001c130c0007034f0001c12ac0007069b0001c1e640007000b0001c2304000700130001c005c0007000f0001c0c3c000705190001c0014000700630001c0334000706190001c25e4000700110001c000c001303430004c2f4400130c0f0004c2df40013063f0004c147400130a2301a64001600160005800980016001e0005828c80016000e000580008001600120005819e800160ad2000580ff800161102000581498001617b600058255800160f320005846080016098a000582618001610fa000581a3800160f360005812380016111200058221800160882000584be80016168a0005802c8001616de04c88001c002c000700130001c003c000705190001c0004000700070001c005c0007030f0001c2204000702930001c2f6c000704ab0001c1e64000708c10001c00240007071d0001c0d3c0007069b0001c1314000704c30001c0d1c000702470001c2224000708630001c10b4000702bf0001c158c000705530001c0014000702d90001c1ae400070b890001c079c0007000d0001c074c000704990001c0214000701f10001c035c00070b010001c1274000700430001c000c12f1000d8005800360002000d8003800360526000d85ed800360956000d83cc800361102000d84608003610c6000d844480036048e000d800980036001e000d81a380036098a000d8261800360d72000d85c4800360a32000d800480036067a000d82b48003610fa000d83cd8003605d6000d8438800360886000d8220800360856000d83d880036001a001985d58006616de001984be8006600b204c88002c001c000b00010002c0afc000b05530002c002c000b00130002c003c000b05190002c07fc000b08810002c0a4c000b0bdb0002c12ac000b07990002c2304000b00090002c0cf4000b071d0002c0d3c000b04830002c19d4000b09d50002c12cc000b04af0002c1a6c000b03470002c21c4000b08630002c07d4000b07a90002c2f04000b01bf0002c2944000b032f0002c0104000b00630002c25e4000b0b0f0002c00140931001380058004e0002001380038004e0e3a001381a78004e09060013833a8004e13aa001382598004e095e001380fb8004e0a2a001382888004e0a2e001382898004e0686001385e080b62001f00070007c0004001f03210007c002c001f02930007c2f6c001f04ab0007c1e64001f071d0007c0d3c001f069b0007c1314001f04c30007c2204001f02eb0007c0d1c001f000f0009c0afc002700170009c0c3c00270013000cc18fc00330019000fc2804003f0343000fc2f44181d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10025c0f3c0097039f0025c18cc009707670025c0f1c009703c30025c2784009709df0025c009c009707350025c08c40097022d0025c1d4c009705c70025c1f9c009709170025c161c16690049820480126081a003e801ec03a4007b01ff001ec1cd4007b00c3001ec2874007b011d001ec048c007b0a6f001ec2c04007b003d0024c07dc0779004782b28011e07c2004781f18011e160a0047809182b82008b00010022c28f4008b05a505124010e057a0043830980c320083025b0020c09c40083053d0020c038c0d69003f8489800fe0b160914801ec0f3c007b06e9001ec0e94007b0bb9001ec096c007b0b330131400ee013e003b828b818620067094d0019c165c127500318000800c613ba) (ReplayFast.packedGroup 2 0x97013d0025c0284009701990025c06a4009701270025c2784009709df0025c0f3c0097039f0025c0e94009709f50025c18cc0097004b0028c129400a302410028c1d7c00a304990028c275400a300870028c12cc00a3049d0028c12bc00a307990028c1ab40955004f82e38013e122e004f82c3824420097))))
def a19 : List (Nat × Nat) := [(0,0xf3), (1,0x1da8e8269b), (2,0x1d042fc0cf04f82740e406e02d813c07601e), (3,0xe8270237685802000cf05682800e405b027813405e011), (4,0xb001c40c2057027813405e011), (5,0x2000e106d833c19009f), (6,0x5c00e206e032813c060011), (7,0x5f810007f037016c09e03b), (8,0xff067827c134099), (9,0x33c17c02e016008803c01c), (11,0x19c07301f80b803c01c), (12,0xce05f028013e087), (15,0x1fe0db05d82bc13a086), (16,0xba04301cc074006), (18,0x7f83e819e0be05d82dc134086), (19,0x18e06a033019009e04c0238088014004), (20,0x1fe0f6077036c17609f), (21,0x1d60db0678320176086), (24,0x33c18e04e), (25,0xee05782a814c08e), (28,0x3ac1b80d00650320156086), (29,0x4400e204f017807402200c), (30,0xf106783201740ac04301fc0e604f017807c03400e), (31,0xf107703b01d00d0), (32,0xbe03f015809004001cc0e2010), (33,0x11007f02b013807e039814002200e), (34,0xcf04f826812208c), (35,0x1fc0e607102780bc05400e), (36,0xf107703b01920c7), (37,0x1e20ee074833819009c04682180e606a), (39,0x3c41dc0ec06802bc15408e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8000801be03f6006f8144801be0ee6006f802f801be13c2006f84ef801be00d2006f8036801be0eee006f807d801be0866006f80c0801be02fe006f8199801be0f02006f813f801be00a6006f84eb801be0ac207628036c000400db047f0036c1a0c00db034f0036c1d5c00db02890036c1dcc00db09e10036c277c00db018b0036c10bc00db04310036c2a6400db021b0036c150400db004f04eb401a60002006984f0801a613be0069808a801a6036a006980be81dda00cf00010033c081c00cf053d0033c14dc00cf05ff0033c206c00cf09d70033c136400cf01570033c155c00cf092d0033c2a6400cf01b503bb4018e0002006380388018e021e006384f08018e13be006383f28018e0742006381d18018e07aa006381e98018e00ba0063802f8018e125a0063810b8018e00c2006382048018e02fa006382058018e0eee006383308018e036a0063850d8018e13f20063828e8018e0a7a09b48030c1f9400c3092d0030c085c00c303a10030c0e8c00c303d50030c0f4c00c300850030c045400c30a1b0030c27e400c3051d0030c14f41369005f80008017e13c2005f84ef8017e02b2005f807f8017e03160776802ec0dd400bb036f002ec0f5c00bb03d5002ec081c00bb05b9002ec268c0505001d80008007601f6001d802c800760492001d829c800760512001d83b98007613aa001d825980076095e001d823f800760d06001d81a7800760eae001d83f280076078a001d80f380076034e001d807e80076031a001d81f78007607d6001d83c08007600ba001d800e8017e09de005f83528017e0032005f83948017e02b2005f84eb8017e0b0e005f82ca8017e11ba005f80278017e08720948802ec0f5c00bb03d3002ec122400bb099f002ec081c00bb053d002ec14dc00bb01fb002ec206c00bb09d7002ec2aac00bb015f002ec161c0919001d800e801760a22005d81b88017606e6005d80308017600ba005f84b58017e09e6097a802cc000400b30289002cc0efc00b3005f002cc1ddc00b3005b002cc03dc00b1005f80008017e0512005f81d08017e06e2005f81b98017e0746005f81ea8017e07a6005f80c58017e085e005f80c48017e02fa005f82188017e0f02005f85648017e0d1a005f802f8018e042e0063808a8018e01f2006384fc8018e14360063829e8018e0a3a006382808018e016e006384da8018e021a006380898018e12d60063804a8118200bf0001002fc05c400bf0139002fc0a2400bf0773002fc11fc00bf0683002fc0d3c00bf0657002fc1f9400bf03c3002fc0ec400bf09d7002fc017c00c704d30031c066c00c700a700944017e0b8a005f81448017e0742005f81b88017e06e6005f81d18017e07a6005f81e88017e0a6a005f802f8018e033a006380948018e041e006380408018e1436006382cf8018e0a02006384c38018e01de0b1e802fc000400bf0535002fc171400bf0289002fc11fc00bf0683002fc0d3c00bf0757002fc1f9400bf03a1002fc0dc400bf0373002fc0e8c00bf03d3002fc0f4400bf09f9002fc013c00bf051b002fc0b3c00bf0a1b002fc140400bf009d002fc2c7c00bf00ef04c34016e0302005b82048016e081e005b81dd8016e0faa0290802cc000400b30091002cc1dcc00b30375002cc0dc400b30373002cc0dbc00b30089002cc1bdc00b30429002cc12f400b3034f002cc1d5c00b30215002cc0f5c00b303d5002cc157c00b300fb002cc012c00b309d7002cc14dc00b30057002cc013c00b30a45002cc0b3c00b3068d002cc286c00b305c5002cc140400b30b1f002cc01bc00b3007b002cc268c00b309b7002cc0a0c00b30053002cc16e400b3027f002cc24b400b305c9002cc2a3c0201005780008015e01f6005782af8015e0b5e005784968015e02020057821e8015e031a005785478015e0f02005782c58015e033a09488027c1314009f03d50027c0f4c009f09f90027c1d6c009f053d0027c223c009f01050027c04441365004b80af8199a002b09df000ac2784002b0089000ac022c002b008d000ac020c002b0359000ac012c002b0027000ac0d54002b03cf000ac139c002b0255000ac0054054d004b83208012e0492004b800a809da006f0001001bc05a4006f0759001bc1d54006f075f001bc0d3c006f09d5001bc1964006f04b3001bc12bc006f07bd001bc1ab4006f0015001bc12ac0c35002380008008e13c2002384ef8008e0046003783c0800de088a003780bf800de034e00378050800fa004700010011c0664004701630011c06a4004701e70011c277c0047043f0011c087c004704490011c012400470a130011c02840047013d0011c10c40047003f0011c013c004701430011c03f40047004b0011c13340047042f0011c2374004707350011c284c004702110011c05a4004701270011c2784004709df0011c006c004700830011c02340047008b0011c1274004700550011c1ba4004707670011c1da40047068d0011c015c004704af0011c12cc004706ed0011c27540047053b0011c159c00470023001bc1dcc006f0799001bc1904006f0bb9001bc136c006f00bd001bc00dc00b30517002cc17fc00b30969002cc01840911005783de8015e0d5a005782ff8015e0bb2005782558015e0c36005783cc8015e0a72005782498015e00be0488802ac000400ab037b002ac0d5400ab0379002ac196400ab034f002ac1a2c00ab09d5002ac12cc00ab04b5002ac12bc00ab049f002ac14ec00ab04ad002ac1ef400ab063b002ac2ee400ab05ff002ac007400ab0567002ac197400ab006904bf4006e0e6a001b80b48006e0ebe001b84ea8006e0966001b825a8006e095e001b824f8006e0a76001b83de8006e0bfe001b80288006e0922001b81298006e0582001b80348006e0036005582b38257200a305ff0028c278400a309df0028c1d7400a306ad0028c13bc00a3034f0028c12ac00a305d90028c1f3400a3061b0028c126400a3062b0028c27c400a307990028c117c00a304850028c023c00a3005d0028c12240f29) (ReplayFast.packedGroup 2 0xa7047f0029c1a0c00a7034f0029c1d5c00a702890029c1dcc00a7005f0029c278400a709df0029c016400a702490029c14e400a706850029c01bc00a7092d0029c199c00a705950029c16bc00a709d70029c006400a7004f0029c014c00e307290038c053404fd))
def a20 : List (Nat × Nat) := [(10,0x19c09c04801a80b404f02600b401a00a), (13,0xe840e606b83381900ae0560278138090035013801800a), (14,0x1b60ce064031c13a08d032811c05a013), (17,0x1f60f1077033811a086), (27,0xd6067032015809c048013801a004), (37,0x1b80db05d828013a08c), (39,0x3b583f81f80ce03280ec05a013), (40,0x7422e803981ae0ce04f02400d404e02600c005a02200e8030014004), (41,0x4b01e40ce050027c13a08c03280f005a013), (42,0x55506702b815809e04e024009e023), (43,0x7e836c1900c704e8244118047), (44,0x67031c13a091032811c05a013), (45,0x6d83381920c704e82440cc047), (46,0x13405e82740ca013), (47,0x67027c13a09b), (48,0x2f80ce06402f013a09a046019405a013), (49,0x96833813e09d046019405a013), (51,0x703339169818e0a004f823007a02d), (52,0x7e837419c09d), (54,0xfc06b833814009f04d019405a013), (55,0xdd067028013e09d03280b4056013)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1606 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1606 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1606 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1606 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1606 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1606 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1606 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1606 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1606 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1606 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1606 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1606 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1606 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1606 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1606 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1606 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1606 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1606 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1606 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1606 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1606 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1606 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1606 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1606 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1606 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1606 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1606 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1606 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1606 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1606 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1606 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1606 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1606 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1606 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1606 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1606 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1606 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1606 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1606 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1606 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1606 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1606 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1606 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1606 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1606 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1606 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1606 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 28, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1606 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3036) : outRef i%2≠0 → outRef i/2<1606 ∧ newAt (outRef i/2)=i := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
        · by_cases he12_13 : i<832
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
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
          · have h := routePg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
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
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
        · by_cases he27_28 : i<1792
          · have h := routePg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
      · by_cases he30_33 : i<2112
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
        · by_cases he33_34 : i<2176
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
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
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
        · by_cases he39_40 : i<2560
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
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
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
        · by_cases he45_46 : i<2944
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3036 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3036 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3036 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3036 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3036 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3036 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3036 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3036 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3036 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3036 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3036 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3036 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3036 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3036 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3036 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3036 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3036 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3036 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3036 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3036 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3036 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3036 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3036 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3036 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3036 → wantedMask (newAt (1536+i.val))=get4 s21 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 6, newAt (1600+i.val)<3036 → wantedMask (newAt (1600+i.val))=get4 s21 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1606) : newAt i<3036 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_13 : i<832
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
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
