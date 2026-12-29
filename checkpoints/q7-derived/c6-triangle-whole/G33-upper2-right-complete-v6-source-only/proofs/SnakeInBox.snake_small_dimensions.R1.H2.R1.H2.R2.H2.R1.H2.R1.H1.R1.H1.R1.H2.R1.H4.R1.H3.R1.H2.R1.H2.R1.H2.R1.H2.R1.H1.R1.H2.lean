import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1d8475b1d5435714303531438355144050d0c0430213d454913d02d1136c53f092024709082431d5019b13044bf13a00f413080a913004bd029875f119475e1d4c11a03c43fe03240a30f643d71d4811803a40e70260097025819f0678114044c0db03680d9031c0c603140850210083 else 0x1b046bb19485fc17ec5fa19e867917e462317b878d1e2c7881e107811ddc7651d74757155057b1e2878715444a115e4495153049615345771e24786121854211f85441e147831e0077a1dd47621d70756110c51b110451c146451a105441913e84f913e05740fcc4e0137c4de1e08774) else (if page < 3 then 0x9a4268099c2660994261098025d09705a0167c59d165c593162457c15e857815c8571157c555154854e151c54514a04e1112c41a10083dc0f483640c102ea0ac025506b811e033c0ac1c0c73c1c146f81be46fb1bf06e71b986d91b306821c904d0133c4ce18407111bcc6071b08606 else 0x3980561e6858e15fc557122c47110bc42e10b442c10a44281098420107841d1028409101c40610144040f8c3e20f803df0cd83350ccc32f0cb832d0cb032b0ca83200c7c31e0c7431c0bb82b90a502930a482910a4028f0a1028209fc27e09f427c09ec27a09e427709b826d09b026b)) else (if page < 6 then (if page < 5 then 0x179858f163458c0ffc40110004ec15d43db15b83da15b0566159456415d82e715282af0ab42a014bc52e0a5428e0a34543150028c047411c046c4e603580ce03344dc12e407c019006214c405f13dc05e13744da1354281097825b09680f2037c0dd03700a5026c0990228088021804b else 0x24008001c2f30bd02c00b0459e167053d14f85481e644d41e504361e483e71e4478f165855d157840c00604d2001024f095c1751a344a419e064314e4511117856f01441ad06b006313187481b0c71b1c687191d107451a506951ce867b1c6067c1c5c7351c947131c485fd17bc5ea) else (if page < 7 then 0xbe82fe0bfc74d118045f11dc34c1184485128048f11ec34f1ad86f11c2470e1cfc74000047411d284ea11a84690b284740d2c2cb10e843b10f03491d3874f1d0874b104422a10403f108a43f2123823208f86ff03e00f90e345080c4414a0d6850a01100060e98005003400c002c00a else (if page < 8 then 0x11c848c1e6031014ac52a0c9c06705f421303803e5065430312b413c0af435c0ea45a309c030014900250e1029813a41520b545920e08795031019a0d645411a6079b156420e0d78162027809d0e1c06a160c15f040822508842200e8041304004a518d443e0fe4101049c22c0538058 else 0x6203eb048c039059044f07e853416405180bd43a1145c36b194c43315802591588561195072a1ca42710a2c27309c861800c039f003839c0e745da00644b10198158063c447192404302d82c70e2c1210d44148083c7371e5832315a4529095832110d44670ea83e6102c3dd14b446f)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x12ac2dd0b7029d12042a912b0459116845d05e40fa02b80b30e2838c051814f04946fa01506b81afc6b418dc47f120c6c01a4067218cc61d186861e1a386ce190417402b464b195473e1b1472217481a019cc6b91d304940a14055171c0b4032c454108447a144c15d0a5c59b154c4a8 else 0x18102100e2027512603f4153c6be0d5847d07e436301d40d201a00d1193846c01ec0d516040591c042f90cdc55a10ac535158c5e41c0059a1bd05910a6437b0de83790de03770dd83750dcc3710dbc37212cc70f11cc48d1e4c45504c018706000bd126c3fb127c546120029c04144a6) else (if page < 12 then 0x5781900250033059c16803fc2a30da444d04b826f03942860d7437d03f413307e013204b423408ac214009c10303f8122191013e0b784b0047c17c19f84aa09441990e044160d1421103284a310f40fc1264106115c4a9114811104402e003080c1030007e08f425005ec1fd065c0d4 else 0x17545d713b45a403dc7211ca05c016b8601180c5c2171063e1b486d104e425404e04d300d412c0e000fb04e818d065008d058417f00b417811e019c00c80360d9814905441310bf41f711d434a0db4196114c10f009036a00a813b0bf02ac030c34e01381f20acc2fb02e820d06300c8)) else (if page < 15 then (if page < 14 then 0x8ec4d1044842414505d11740228011c4d60b081fc111036200885161a8453c0510141159c72f1aac01f16f82eb08f0797006802b18c429b13bc5a60454726172449d16145dd16f069716f40211764727177063d16bc5a916e45f217844fb17145c316b05b717605b816c05e51b5c5ad else 0x10fc5880cf032211382410c3833b1b1c6d5193c5210118582110859910d023f11706dc1a2c4581558446147843215a829615cc56b1628595166053815f857d162c5940d006af1cac72c1cb46e41cb87431cc816a05700b202c4354023c08c024c028022c155055046e056c37f176c3de) else (if page < 16 then 0x807a01e423601b812f0a1c04f01dc04d007806108e423a050c21207c4587060804c086c3d80d0418a04906da082451f183449008bc344156c20c000c2e60b9416c004c026050806f08e01290d604761b6c4250ea02ec12b83e105683650e3c1691e7030d1a9431219185800194331 else (if page < 17 then 0x35c1ef087821a08dc21f07cc30f04983ed08901340ce01700da019111402220930264092c619086451d088c60204a051504d802904d40e108cc21d11445200ce418911145c605e826318bc3e416d4309143c12004ac48a020824d05bc1f408b4185092424a08601fe1448632172c536 else 0x1e7420708085e00e1438310c4216080c2060810201093813f05ac20506481f008982000c185ca059837c07d85a808545de17385cc00745df0e4804214dc5cd)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc37705e45ff17fc30717fc5ff059c5ff17fc3d017fc5ff09e429317fc5ff02b841c1060253005c5ff17fc5ff0c98275063c3cd09f818817fc3700a48309018436d0e6c5ff17fc5ff02f436e10745ff17fc00105cc27405d8172 else 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff03d85ff17fc5ff17fc5ff17fc5ff17fc5ff17fc36f032c5ff17fc5ff17fc32517fc5ff17fc5ff17fc5ff17fc5ff0c205ff17fc5ff17fc5ff17fc5ff17fc5ff17fc31d03e05ff17fc5ff17fc5ff17fc5ff) else (if page < 3 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc0cd17fc5ff17fc5ff17fc5ff17fc5ff17fc22c17fc5ff17fc5ff17fc5ff else 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff0c445ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff11b05ff17fc5ff17fc5ff17fc26117fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff)) else (if page < 6 then (if page < 5 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff else 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff) else (if page < 7 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff else (if page < 8 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff else 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff else 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff) else (if page < 12 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff else 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff)) else (if page < 15 then (if page < 14 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff else 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff) else (if page < 16 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff else (if page < 17 then 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff else 0x17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff17fc5ff)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xb0847ec211db08447f817c09e01ffe05f02b813ef816c09e01ffe05f02d813f0817c09e01ffe06102f813f0817c0b604ffa05d0268077e81840ba01dfa06102e8137e81840ba05bc205d02d8137c81840b2019f206102c8127c81840b2057e205102780470814409e011a204f02480468813c09a011a784469c0ce03701780a004f025003b3c0de04f023e7817c09e047cf02f813c0973c09a04b005e7831c09e047c7027811c00f8e067027811f1c0ae04f023cf024811c00f3b08ff603701a80ce5e11f978447680b405600dd602f015802f580bc05a02be4052027004e7017809c00f9c06e02f013e701780a404f1f088dd00e806c01b6c03e01b005f601d00d802eb807c02e007dc03e017003fc032017003cf017804401f3c03e011007cd016804401b3403a011006cd00880340176804401a00be804401a00b92029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xaf00ada0ac40aae0a800a520a2409f609c8099a096c093e091008e208b408860858082a07fc07ce07a007720744072e06ca069b066c063d060f05e005b1058205530525050f04e204cc04b60488045a042c03ff03d103a30375035f0331030302d602a8027b024f022101f301c501970169013c011000e200b400870059002c0000) else (0x5b82bc1520a7b505682a414bbe09f04b823f5c13e097043eb826412e087b704c825c10fae09f04c825edc13e09904bcf826412e087c90548264113920a9044821efe17dbf85c6fe161bf853efe13bbf84befe11fbf8476fe111fe07b03b817ff81ec0ee06fbe85c6fa161fa0750368177e81ec0ba03dfa07b03a81b7f81ec0d603bfe07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161f207702c80e7f81dc0ce057fe07903b80dff81e40ee057b88586e214fb884eee2135b884bee211fb88476e2111fe06f02780bff81bc0d604fe206f02780bff81c40de04fe206f033813f881bc0d604ffa06d02680b7e81c40da02dfa0710368137e81b40d604de206d0358137e81c40da06be206902480a7c81c40d2049f20690338127881a40ce049b0853ec212f,0x9630934090508d608a708780849081a07eb07bc078d075e07480732071c070606f006da06c406ae0698066a063c0626061005e205b405860558052a04fc04ce04a0048a04740446041803ea03bc03a60390037a0364034e03380322030c02de02b002820254022601f801ca019c016e0140011200e400b60088005a002c00160000)) else (if page < 3 then (0xe004f018003c013b604f00d803c013b404f00d003c013ac04f00b003c013a804f00a003c013b404e00d00380139e04e0078038013e004c01800300139e04c0078030013808207fc0fffa07dfb03dfb81dfc40e3de06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ceb815f440a392049af017d680b6ac0574e027a5012cf807e7403b3601b9700bc880463c01f1a00d89004c3801ffc1f60db05dff83ec1d60dbfd07d83ac177ee0e706b82dffc1ee0d705bff83dc1ce0b7ff07c83dc16ffe0ef07582bfc41de0eb057f883b41d60adf10748324153b20d70648267841b20d7064f3835c18e047e7064831c08fae0c9063811f3c1920c7043f3833c1920c7bb05b82d4167ce0a9053821f9c16e0a9053db82a414e087,0x8dc08a00864082807ec07b00774073806fc06c006aa06950680066b06560641062c0617060205ed05d805c305ae05990584056f055a05450530051b050604f104dc04c704b2049d04880473045e04490434041f040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4c0173002f02377ff03e00fc078039fc03c00f00730387803800e607003078038017407003000ebc01c00b6038018006dfc0fc05701f80f802efe07c02b80fc0780177e03e015c07c03c00bbf01e00ae03e01c005df80e005701f00c002ee005701cc0c002ee005701940c002ef005d02b80e003a0177f02d815c07e01b00bbc016c0ae03800d805dfc0ac03f01cc059f00ac03c01cc059c00ba056018007402ce005b02b00c00360167f02b815807e01700b3c015c0ac03800b8059f00a803c01cc051e00e005401c00c0028fe05702a00fc02e0147802b815007001700a3f81f009e03f01e003df80f804f01f00f001efe04f01f80ca01efe07002780fc06000f7e038013c07c030007be01c009e03c018003dc009e039818003de00e004f01c00c001ee004f01940c001efe05602780fc02c00f7802b013c070016007b8015809e03000b003de00a804f01c005001ee005402780c002800f70027813806000f0073f813c09803f0078031f807c032804fe00f0065009ff03800fc060009fe03800f8060009f803800e0060009f001940c0013f005d01c0074013f005b01c006c013fe05701f805c013fc05701f005c013f005701c005c013e0057018005c013fe05601f8058013f005601c0058013e00560180058013f005401c0050013fe04f01f803c013fc04f01f003c013f804f01e003c013f004f01c003c013,0xfe70fd50fc30fab0f6f0f330ef70eae0e650e1c0dd30d8a0d410cf80cbc0c800c370bee0ba50b690b2d0ae40a9b0a520a0909cd0984093b08f208a90860082407db07920749070d06c40688063f05f605ad0564051b04d20489045a042b03ef03b303770348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 6 then (if page < 5 then (0x23c112087f6073ee073ea073d604b015fb03580af681ac057b40d604bf606d035f7033809fb81bc0cfa40ce027de069033f5032ed032e9032f3035db025806fd81740b7dc0ae017ae04700bd500add02ad902af3009db009d7009f302bdb02bd5009ed0268036e813401b3409600dda04d025d2819406a02d013009600ad2049004d9024802748164093a4092047a303180cc056024011c00d9400b5400b940ab3400b9409b2400b9409354093340939804f6013b804ea0139602b005cb006802eb006802f600d005c7013801e3805c00f3805c00f1c0120079c012007b802400fa005,0x71606f406e006cc06b80697067606550634061305f205d105b0058f057b05670553053f051e04fd04dc04bb04a70493047f046b04570443042f041b040703e603c503a40383032c030b02ea02c902a80251023d02290215020101ed01d901c501b1019d018a0178016601540133011200f200d300b2009100710050003000110000) else (0x11b011004801400600243404401200500180090901100480140060025a82bf827003969813801cb5057f04c0062d30260031dac1fc07eed60fc03e6ee36283580adbb01ac056ddc6c506d016b761b174d0320091a68ce788015c02ec405f9bf00a80145f82e8da62bff6b07c01e3811bb41c0060dde0e00305f805600b2aa021800c004d3404c0246402a0130090022009002800c004d340510278047f81f40f606603201580a80220094b80dc03e01800bc04c00eeb06d82f81780bb055026afc08003f81cc09e03ef605f02e016e0a604b6f02f814009f04b023b771b140b4056de05f027dc01000710370194061fc0de067f002ef027803ef813c01fc80d406602d015800b9c0ae047fb07683afdc1ce0a7f7073831fbc1ce0c7e9073831fdc1d20e7eb073ed832c137ba0db04dfd83741b7ae0c704bfb835c18fb20d704bec835c18fb60d7e906c8327641920c7d1064831e9c12e087c7044821e5c112087,0xb010ab70a6d0a2309f109cc099a09750950092b08f908d408a2088a0865084d0828081007eb07d307bb07960764073f071a06e806c30654062205b3055c050604bc0473042a03f803d7038d036c035b033a031902d102b0028e026c024a0228020601e401cf01ad018b016901470125010300e100cc00aa00880066004400220000)) else (if page < 7 then (0xf405a01df407601dfa03d00ec041fa0f9f4063c80c7f01d80dff01d807ff018fe039fc07bfc07e03bfe03f01bff01f807e020a18082c6020bd8082fe020f1070c041f20e18083e41e30107e8386020fd078e7832c09e04bfa03d01af901c80d7901b8067c80e406ff80dc03fe4072019fc06e02ffc07602ffe03f017fe02f00fc041fe0f98083fc1fb0107f8386020ff078fd01e80b710168047d01d80b7901b80a710148047c80e4053f407a03bc405e011e2031008c041731002800a4040011007003220050017808002200e0065800e206102f01700a0020be051027dd004f008803d1e02f00f804001f00b003b76017c09e01fde051027f203501980c80540260120044004e406a033019004401200500180091703901a80cc0640117202d01580a8022009002800c004a5808802400a00300128e022009002800c00495808802400a00300124e022009002800c004,0xa880a680a480a270a0409f109de09be099e098b0978096509440923090208ec08d608c008aa088708640841081e07fb07cc07ab078a076a07490729070806e806c806a7068706640641061e05fb05da05ba059a057a055a0539051804f804d704c1046a041303bc039b0369031202e002bf025001e10197012800de0094004a0000) else (if page < 8 then (0x62105b00db1082e8075bb8d6369c13c02200f6b106d01680a9ac41ac05602a5d027807401ed880058003881b80d605e028013c08c030015803bf81e80e206e02d814009e04c025007c0233c09004001840bc05002480f804001f00c804401c00bbf00e805c02c014c0880145f909702e815c07103701ac07c00eed617c07e01e80d806100ef6b0bf03f810007a037017807d4f04001840bc05002480c002200eba00ae04c00b80317e04001fc0f406e027807ee8169c045900a8048022410d1e02f00f804001f009d8010006102f014009a01dddc673067013ebf044012007102780c004000e0060012c007d030816c0a004f0106ee34d804f7813c09774023c09e02f00ec04401d0074780bc04f017808003e01add8073b001f40c205e0280134041b10ce74e037017809e04a02480380134e03701a40bc04f025012401dbb8d8a05f027807f0817c0afc20db06c034013e09de80703d8a0fe07001f80c110027812405201f008df02b807ec206e02f015c0a004f02500f804001f0074780bc037010007c00f61038817809e02f010007c00f6003081780aa0500106502d015802400a0037f03c00fc0708f01780b603b010007c01d61036017009e04d018008002200ccf03e81c409e04d0258080023fc0e2061027813405e020008c001c40ba04f02680bc0400119c02b01340457003f81c409e04d016c001c40d804f02680bc04001100676b0bf03f81f007302780faf01600ad0550290119dac2fc0fe03b01b80c204f017cb819e04f02580f806002f0154400a004f017808002200c88014005a01d008803ae007f03e81c409e02d008c0017807c03c01c00c004001f00d003a3803b0100074034005,0x135b1336131112f912c7129512631234121c1192110910580fff0f8c0f330ecd0e5c0e1d0dc60da10d650d1b0cc40c920c120bbb0b960b750b0f0ab80aa00a490a3109cd0969092a090908c008a80869081f07fe0773072906c5067b0633060405ad053c04d90477041403e5039b032b02d20289022301bf0168011e00c7004a0000) else (0xe847030b803f815c07f03881b40cc06402f014009e03e01800bc01d9cc1fc08003f81cc0e206e02f014006002d014c001c40ca061014808003201100755409703f815c08003f819c0bc05002780f806002f0070013771b1423c09e03d81dc0bc03e010007c01dd08e0611f07f01fc0e206402f014009e03e0187f027810007f03e81b80bc04f01d807c03a011ddc6c502aeee34d81cfa11c0c0fe06f032013ee80270039ac0cf02b0134045d08e06071037819009fd08e0608003881b00c805002780f807803801800833c13e08fc400ee06782f81600aa01774238181a80cc064afc55500974238183a80d4064e8470307301980c99e0af047f8834419fc20d1067ff03e81e80dc05e027808003e013ce60ce027804ee8033813809003e81840bc03c010004e3c07f02f008003e013d805c028013209604457e07f02000fe07a037017806002f010007c01c004ddc69b2aa83200b404f023808b501980c804c024008801400600267032015802c01178833805802280839819c0c8056821abf0440120050016808001c00800262105d02d807f5c005e004001840bc05b02800f8078038018008003e00eb083c0100071037019c0a003e017803bb585f81fc073038813c05fdc0be05802bc14c08eaa814e08f02780dc05e02b814009e03e010007c0091004801c40c204f00f804401155013c080030815c0a004f01f007c0336003881840bc05802800823c07f02f007c02c0110075800e206102d813403f1e02f00bc04001f00b003a000e206e028013c09a02d00f8047dc1d20e006ceec34dd7027805c01ed88065d6205a02b0152aa827804401e0095f9077033c17c0b004f00e806c02e00f5f905700bafc82d00696a4045744150028ba20ac0165602a0058028d8869b02a5d02d8074036,0x146c139112f7128711c61139109f10080fe30fbe0f720f4d0f110ec50e1e0dfc0da30d640d3f0d000cc10c9f0c7d0c5b0bec0bba0b3a0af00aa70a00099a092b08ef08c00876080307d107bc0718069a064105f8055104ed046d041603bf0375031e02ae027f02670238022001ee01af012f010a00e500cd00a800830054002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xbf02000fe076037017807d3a03d00f807803b019006a7407a01f00f007602a00d4d007803801a80c8048014bc02000f207603401600713603b00f8070037019005afc08003f81e80dc05e01f5c010007103601a00a0030b802000e206e03401400617004001c40dc06c02800c25c06e01f00c005e02a0074400a0030010004401c00c88014006002000880300111002800c00400110070022c008003081700b005001058010006102f01600a00208f017804001f00d005801d1e02f00f804001f00d003a20050014806402200eff07d03b81ce0de05bc401e00a8010004400be80bc05c02d41640a4f605f02e016e0b20537083781b80d80680283b01780b005682a81197804001e40ec05501c5e010007903b0194071ec0ee074039c18c0a6fa06f03701b60ca04d7a02f01700b50590253701780a004e8268119d00b805802a414c088b805802a414c0a40447403601a00c90630223e817c0bc05d82a8135f40ee07603ac1940aabe050027c1340960474b80dc02f015009801d10028004401c00c0047702f81600af055023bc01c00d10670320121fe0fa07b03b81bdf00f00748398151f00f00748398191cc0b6054029c10d55009e011007ce026012b580a8052fe03e01ebdac2fc0fc03f81b80bc03b9d01fc0fa03b009c400a0011002e502bc15a09f04e821b5814009a03b01800b402200e004554043011c0137007801e40e2067028013c0617441dc08e03e80f405dd00ddc6730bf02000fe05e02780f806fbb8d8a07f02f813f7604780bc04f01f00ec06e02000f803b77169c027c0c1f807ced67422fc85f81f80f8077033c17c0b004f02000fe07b03701a80bdd08ce617e04001fc0f206e03501780b403e,0x138c133512de1287123011d91182112b10d4107d10260fcf0f780f210eca0e730e1c0dc50d6e0d240cdb0c910c480bff0bb60b6d0b230ad90a900a4709fe09b5096c092308da0891084807ff07b5076b072206d9069d0661062505e905b705950573055104f804bb048b044203d303a1033d02f10271023201b2018d0168008d0000) else (0xde06382f814009f043c4009e04d016807c0236003c81840ae0500104d807c03801b80980277c04001f40ca05c01e5c00f207103601400537c04001f40e606c02e64831c1700b0054829b6283f80c805f027807ef007f03c81a00b00378f01fc09e01f00d0046fc07f03b01b80c201f8b015806c01800b801a3405a01d007003600a840120050018004801a1804c016007001a00aee06f03401940c60475f00fa07a03c81b006b2603300d80500270034a80d403a01600ac015bb41f00f003c01c2f00ec03e01d002fe03ec1d40da05d5a02b013404401de820fc04f01f003dd041fc0e003f0182d3838015c0600177001940c005a02b6c507f01f80e6064e606b0338190086fc07d83a81b40bafc06701f2e816c0b3d62073d62013bf820007c03c01c00c00417904000f80780380180082e208001f00f007003001058410003e01e00e00600209d820007c03c01c00c00413704000f807803801800825e08001f00f00700300104a410003e01e00e00600208e820007c03c01c00c00411104000f807803801800823e08001f00f007003001067011b3818d9c816c036ce40ba01d672310dc019e080038819409e03088012408e030010004401d2e033811c07c030017803a5c06e03580f805e02d0074a00d003801800a404c008be02000fa07a03601700793a03d00f807803b01900aaf808003e81e80e806c01e5e010007903b01d00d0058bc02000f207403401600711c02e00f004001d00d00523805c01e008003a01a0065f810007f03d01d809e03e,0x1190114710fd10b31069101f0fd50f8b0f420ef60eac0e620e180dce0d840d3a0cf00ca70c5d0c130bc90b8a0b4f0b130ad80a990a5a0a1b09df09a009640928090608e408cc08b4085d080607af0758070106aa065305fc05a5054e04f704e204cd04a80483046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 12 then (0x3771b1423c05e01d80dc04001f0075702000f6071035814007c02f0074b822007f028013c05e020008801ebf04780bc03b01b808003e00e0025841fc08003f81b80b602000f803ae20fe04001fc0dc05b010007c01dfc07f038816c09e02000f80440190007f03b01b80bc02000f806802dc40d806102f01700a004f0178083e00f207603881b80b004901c00c36017009e04d02500b40400110075b0178070037013008003e013a701c40d605e028011801c00bfe07802d015c06502780f00270007f03c81b80c2057028007f881b80c205e024811c060020e206102f017009e0110070033881b80c205e024808002200e9e03f81c40d004f00f8068023fc0e20610278124040011007554088014009a029010004401d6003881840bc04f02680bc0239e071030817009e04d0168046e208003f81b80b604f00f8046aa04400e204f0100044018004aa8110028013c0600200088033f81c40a004f00f806802200caa811002800c003a019008803bb81bc0be05802bc14009f0477103701840bc049008803a7407f03e80f807603200d5f9077033c16009e03f80fe700a002d00e804c02200e9701c40dc03e01780a801dc20de06d83401900a004c5f80fe07603881b80bc03eb802000e206e036013c0234e03d81ac0bc050023003ac0080030815c0a00490105c010007d03881b80a002db001c40c205c027808003fc40c204f02680bc03e011b802000e204901800bc0137e03f81e80e205e02780fafc08003f81e80bc04f017c400e2050010004401c00cbe01f40f40710360170079c0056026808804001d0065c00f2071037019c0a0030bf02000fe079033817807d7003f81c40ce05002480c2e206c02e014009a04a0065840d805c028013409400cb081e80bc05c02d81280357103401600a00490230022c206802c01400920460044440d0058028012408c00888811804c016007002000f7003f81c40d004f0180046c008003081780b804f008cb80fe04f01800bc05400eb001f40c205e02780740234e03701780a004a023003a3407d02d00f403600a,0x17aa173716c7165615e3157215011491142113b2134212d31270120c11a9114610e4108210200fbd0f5b0ef50e910e2e0dca0d640cfe0c9c0c360bd30b7e0b270ace0a780a2109cb0974091d08c6086f081807c1076c071506be0667061005b90563050c04b5045e040703b00359030202ab025401fd01a6014f00f800a1004a0000) else (0x5d82b4156086eb05782ac10db60cb043012f2815409a047023010d0c00bed06e8323f01e00ed0750326ec13a09b04364027411a086da05d0270136087da05d0278136087db04f826c10db60bb04d821b4419008dfc07803b41920acfc07683a81920ac9701fc09e02f015004401d6003f81840bc05802800465c07f03700bc04c0110076b03398320091b14b4c11107002e014009e04402000bc05001b808003e00e0025a608803601700a004b0140060029010004401df007f03c81d80d006102f016009e03e01c0082000fa07a03601700a004d025008002200e0067e02000fa074030814009a03c01800b402200ee8470309701fc0f6077037019006002f0075c410007f03701ac0bc050027811807c00eb081b80bc0500278128060020008803800f4e08f01b80b6050027811807c02000f803bf810007f03d017809e03e01d80bc05a00eaa814e037015c0a004f00f806c02e00e0025702000e206e036014007c03001780a801dbb8d8a17e07f02000fe06e02780ec06fbb8d8a14e03f81ec0ee067028013c01d5f82fe06e02f00c005e02000f8038009bb8d8a55408f017806e02000f80380090007903881b80d803e01e00c00520208002f00f8078038018008003e01600757e2aa044012004f02480c004001d0075fc0dc05e0278128092030010004401d0007f03e81c40dc06b02e014006001dfe04001fc0f406e02f013c03e01a008eec0bf02000fe06e02f013c07c03b01bff01fc0f206e03080f8078037018007e000c205e02c014007c03c01c00c0041d08e0614e038817809e04d025011801dc0c2e00fe04001c40d8064028013c0610007103701b00b8050026812806000caa806e02f014005e01f00880380180048003f81e40dc05e01f00f006e03001055408802400a002d014808002200e0027002000c205e028012408e030008803a000fa07a03881b80d605c02800c003bfc08003f81b80c205702800f8040017d3416004001840bc04f0088034013fc0fa07103601ac0b804f01e007eb012006c01e00b40400110070016d3026010006102f0140092013008da82bf83781ae09f04702180380188003e81c40dc06b02d814006001d9804001840bc04901b806402c0088003881b80a004f02480a403e011b082000fe06e033817806002f0077103701840bc05002480c0040009,0x1a8f1a601a311a0219b919a419821946191718e818ac18701841181217f017b41778172116ca16731641157314d9144213ab1314128711fc117110e6105c0fcf0f450ec50e450dc50d450cc80c4b0bcb0b4d0ad00a5309d3095608d9085907d9075c06dc065f05df056204e5046803f50386031602a3023001c0015000e0006f0000))) else (if page < 15 then (if page < 14 then (0xe0611f07f03c019e0b0030817807c030008eb03398130091bb8ce614e037014009e048023007c01c00df007002b80de06002780bb6283c01c006f032018009ffe0d6067827c10dc20d6067827c10d2803280dc052026008df806782bc14009f02780880099c04f024dd02d4026003110028013c09a02f00e8047f81e006f02780bf76017c03f5f812006e02800f805e02000d8038016004ce60e606703200cc064027ee833813bac419c0c9033015ae802780fa06102f014009a020009803b700c005e026010007c02600efe06701f80cbe20ee07603a01a1fe0f6077036c17609fc703501980c804f026011c04400a0027f83e819e0be05d82dc134086cf05f00b805802200f0072e0071037019409e030008f6a3a09a6eaa04b80dc03e01800bc01c00d0048012e804b823c06e02f00f806002f010007c02400e0027083201780a004e8268119bb0027ac0ce60c90266e02ec14009d046021aaa021c05a011006fe03801ba0da064fd02f81760aa04e821ad305f01f80bb050023010c07d03d01b00c203cf006d8338192070fa06d82f01760af0434041bc09f04b021a020e106b83241390106f02bc13e09a0435540438028009d60c805e02c015a0868083fc1ba0da064f5833c17c0b0057821b2c19008dab046821a3c11a086ab047821b24158090046821f3c1960c80436401372c136086ab04d821a6c11a0869b047821bac1760ab04357827c11e086c8056823410dd60db065821bf41da0c8056d6827411a086,0x1120109310610fd40f7e0f250ee90ead0e630dfd0ddb0da90d520d160cf10c640c0b0be90baa0b2a0ac80a990a5d0a140997093408de0887086207e2073b06e506cd069b0652061305d7058e04f404b8046f043203f503ab0379033002f302aa028802660244022201e601b701a20180015e013c011a00eb00bc008d005e002f0000) else (0x2fc0fe07e02000f807a030813c05fc0c1e0070cf05f027c13a01ecf05f02b813a08e017007b6285841fc0f004001c40c805e02d01580a004f01f00c310040419e031008dd006782f814009a047008803db60cf05f028013e09d00f6782f815e0a9cf05f02bc15be20de065031811dd000fe06f027df807f033c17c0af050027c09e0220027e03c00f8070fe07e01f00de04f017ff03f00fc07cbf20cf05f02b405d74419e0be05800c4023da82e00f004001c80dc06802800c39c1bc0d006782f81600af80833c13e09ae8217008081f80dc06702800c376834419e07203801900c1d000de04f017f4003881bc09fe20cf057828013e02ee8006a03369b07f01f8027d001d406ae800e603376a3a081cbf81f007e03c7f03f00fc07cd8a0fe03f01900b4056ed40f003901c3a083c00e4070e86072fc07c01f00f19e0bb050027c03dbe0cf04ff0837c19ffe0df067f883bc19fde0cf057ff83bc19fd40e6da06b47c1fc0f004001c00cc05e02780c005e01f00770333985c01fc0f0030813c07c030010007c01d10030813c06002000880380111007803800c004f018008002200e0045f81fc0fc07801c00dc06602f013c03fd00ddc6c50a704b80fe07b03b81b80bc05002780bc01c0078f81b80a003e017808002200e003dd003701780a002f010007c022007aa811f037014007c02f010004401c00d0026e02800f805e029010004401c0078f83f81e00ae03f81c00c204f01f00b804001f0077f03c015c07f03801840ac04f01f00b804001f0076782f81600af04300e806d9cc2e00fe03f81c40c204f01f00c004001f00744410007103701840bc05002680c00419e0be05b82c015e086cf05f02bc058028,0x1376130512e012a4124e119a115b10f5109f1070104110050fd30f530f240edb0eac0e6d0e210dae0d580d280cc20c690c370c050bbc0b970b650b400b1b0af60ac70a980a4c0a1a09e809d009a109650943092108ff08dd08bb08990884086f07d7073d06d9065b05dd051c04ab043803ab033c029701f3019d01030085003c0000)) else (if page < 16 then (0x8003701980c205e02a813009003e01780b4044020007002800c004ed40ce064013c044006d360e6070033810c060027808800d70038819409e02f008e20067017c09e02f011008003e012008801b380fe07302f013c09a02f010004401dfc0ce03f01980900138800c004001100700173815c02e011001a200ce0278088040011007001781847c19c07f03501900bc04f011007c02200a002703339833809e005e0611103f81c40c805e02780f8060011e0617e0b801fc0e206402f013c07c030008c780bc02000f804c01dac0ce6071030817809e02f00f8046200b605602a009e03600f804c023d04d360f0038740097013c07c03b01b80c005e00e8f03c01740b605602a00c205e02780f804001f008803800b550220087028013c06002d0100047b51d002e00f004001c80e206e02800c00560278f83f81e007f030817809e030017808804001fe0611f07801fc0dc05e02780f806002f00744009e04901800800320110076782dc1600af8f83f81e00cf05801fc0c205e018008003e011f003f81c80de04fe106782f81600af043eed36285f81e00e003f81b80c005602780efc419e0ac01880b80231e07f03c00dc06102f015c09e030017808003fc08dda0fd068033c140060d60673088013c05a02900f8046d00e804401c00d80480140060026ee31082e80ac01f00dff03701840bc05b028013c03e01bfe03f81c40c205e02b813c07c01f0076c52aa03c00fe05602780f806002000f806c0220060027032aa03c00fe05e02780f806002000880300091e01f008003e0130074781fc0ae043013c05c02200f804400db142fc17007f03c01c006402f01680ac04f01f00c002355423c0fe06782f813805e01f00b804402000f804401dfc0e002f813c03fd002fc0fe04001fc0bc04f01f00ec06f9e0bb05802bfc015c07f03901c00de04f0175a706782f814009f04c808ae8033c17c02200f00733985f81f00f007302000fe07002f00fae8833c17c02e0146b107f038013c07f03881900c205e028013c07c030010007c01dc0c10007f03901c40dc05001f00f007003001680a8052020e060fe07e02000dc06c03301840bc05501074236285f825c0fe03701900c205a02b013c07c030017807c01dda8e077401b60cf05f028010c02200f6782dc14009fba00cf05d828004401eff063828013e08ef807801e00e17e06f836c13e07303700178419e0a004f82740c001e,0x1b841aac1a6019ed19a3191618991850180617ca176616bf168016001573152914b61445141313a012e1126e11d4113c10af104b101c0f840f480eff0e720e290d910d380cd20c630c170ba80b2b0a7709dd09930915086107ad077106f106c2065f060605ba053a04fb042d036c02df021101f901930164011800dc00ad00560000) else (if page < 17 then (0x33983981ac0ce039013c0159c819e0be05d02d813008002800bc04402000f00480237e0afc0fe078038019e0bc05d02d816008003f81c40c204801f00bc040011ce45f805e02e816c0b004602000fe071037018409e03e01780ac040011e0611107f03c019e07f01780478104bc1fc0e004001fc0c2050027812005e020008d7e0b003f81e00e004e02000e004f02400bc04402000e806402374019e0be04f826404401ee0667307f83801bc0cf05f02000e205002400c005a022010007402200ee0617007802000e4064028013c05a029ce655407f03c01c0070028013c0900300100047771b1422208003701840bc050026808002200ece04f021803dbb8d8a17107f03c010006e030814009e04d010003b5885c410007f03701840ba054028013c05e020e847030b803f810007103701980c205e028013c05e00ee8470308883c00fe06102f013c07c030dde0fe078038009e04d01780800239cc1e00c9028813c0239cc09002200e804f3983801920510278047601ae0b705002641119ccaa80fe07803240fe07102f014009e03001680a4040011d360fe03881bc09fc08d3612f07f03800fe04f0178080023f60ba04e026c10f740aa80cf05f026010005001f00ec06e030011008003c011007673078038019006f030013f3983f81e00e006401f809e020008803aaa044019e0be043814009e030017008804001e00880340099cc1fc0f007003200fc06e027808002200eafc06e02800f807602f010007402200e005ec52bf03f81e00e004382000fe06002780ec05e011ce657e07f03c01c00c805701f809e02e0100047a11c0c2c20f003f81840bc04f01f00c34d83c00fe06f027f8833c1900a004f821c03db14d3655409703f81e008003f81c00d405002780f806002f00769b07801bc09e02fce06402f014009f04e821b8183f81e00ae04001fc0bc05002780c005e02a0075d0067027012007d030817804001d009e702b414009d04d0232fc03a01700ad0530220051bc0c705f028013e08e04367027810c04f011007b6283f80fc064030817c09f9cc1fc0f0070032009e020009804401d9ccafc11006402400a003001680a40400110076212d3035c19e0be050027c0739cc2200fe078038019e0c802780bc040011005002400fe00e0028813c023bb8d8a17f07002000dc06102f014009e049010003b3985801c00c804001fc0c204f0100074032011ce611107f03c01c00ae030013c07c0300170047a11c0cbf212e05d01c40dc06401f00dc06002f00767307003200a204f008e7307803200a204f008d7e04802000ec05002780f807803701800b4052020008e732bf038019009e04301c40c005002780dc0600290100078023b141c007f02f813f381780a004e8268119c20c7057827c10da6c1c006a03301800b4056,0x1fd21f791ec51dd01ce81c821bdb1b0d1ab419cc194c18b2181817e9174216a815f41574150114b51476142a13e1132012e112611225115710fe107e0fbd0f300ea30dfc0d620ce20ca30c4d0b7f0b400aea0a4309c3097a092108cb0882082907a9070f06a905f505b90512047803de033702eb029f01eb011d00de009500590000) else (0xddc6c534d97e02020fe07e03c41920ae04301fc0c205e028013c09a02e011008003e011007703078833c13c086011008003e011ba00c904f02180fe07d03081780a002f011008003e0118083c419e0c9057821b39858019207d03c81840bc050027808339858019207d03081780ac0500278082fc84041e20cf064821805de20cf0640218044020008eee07f036810c07f03081780a002f011008003e011e040f1043018005e022010007c023c0c1e20c802b014405e022010007c0237e015808603f81f40f206102f014005e022010007c023c081c00510278046fc02b013807d03081780a004f008803afc847c2020f106782780fe04f01800bc03e00ee060f107503581900ac043018005e022010007c0237441fc0ba05602000fe07d02f013c05e00eba008603701780a002f011008003e012008e730b0036819007f03e81e40c205e028013c040011b083f815c08603f81780a0030017008804001f008f0307002d813c07f03c81800bc04f01f00f006002000f4041b60c804e821b7718841ac0c805d02d80c205e028008003e00ece40ba05b01fc0fa07902780f8060020ddc0fe03f818409e02f010007c0340118083701b609d046021a700880400118083fc1a00ce064031c15e08680835c18e09f0434041e20c7057827c10d5f82e206e02800bc04001f008802800901073831c15e0868000833819409f04302000fe07303881a80b405002780b804401e00274237683981c006603001680add60db05e02ec13e086,0x1138100f0f9c0ee80e9e0e1e0d9e0d450cef0c480bd50b550aa10a6209e2094808a10814078706e0063b0587054a04b0043003b00366033802d40297024d01cd0190017a00af00490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1124 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<1949 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x4000000000200000000008000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250020000000002000000400000000040800000024001a0000000400580024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<1950 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<1950 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<1950 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<1950 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<1950 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<1950 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<1950 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<1950 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<1950 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<1950 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<1950 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<1950 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<1950 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<1950 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<1950 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<1950 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<1950 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 36, refAt (1088+i.val)<1950 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1124) : refAt i<1950 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<1950, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1124) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<1950, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1124
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d0088c0444036f010f00dbc0434036f072500dbc1d14036f072300dbc0494036f01d300dbc0bc4036f08c300dbc229c036f068b00dbc199c058501258084804960a420125829180496021a012583918049602a2012584498049600820125817580496008601258087804960e8a01258022804960236012583f78049600320125837680496110e0125819a8049606b6012582a6804960ff60125844180496059a012583fa81cda022301090088c1484022308930088c148c022300450088c046c022307ef0088c0cf4022308870088c0cd40223035b0088c1e9c022300190088c10dc0223043f0088c0514022300430088c0104022303530088c1504022306ed0088c0d5c022306770088c05b4022306950088c1ff4022302f10088c0b5c022300a30088c0444024b08b10092c1ffc024b02df0092c146c024b06fd0092c1054024b05f701e740446112601118084804460dda0111817280446083601118290804460a4601118022804460236011183f780446087e011180a280446110e011181ad8044605aa011183fd80446053a01118088822a202370887008dc0d4c02370109008dc15040237043f008dc0ccc02370145008dc224c02370521008dc148c02370043008dc010402370045008dc1bb402370357008dc0cd40237035b008dc19dc02370363008dc0d840237035f008dc0d740237016d008dc223402370889008dc209402370725008dc1d1402370017008dc1e9c0237015d008dc046c024b067d0092c12c4024b069d0092c1a34024b08050092c0e5c024b02cd0092c1fec024b06c90092c0164024b08ad0092c0bc4024b02d70092c0b7c024b051b0092c0f4c024b044f0092c1bf4024b01fb0092c14f4024b06dd0092c1fa4024b087f0092c0c34024b028d0092c0e94024b08a30092c0194024b00d102bb40426110e010981b18042606ba01098084804960eae012583988049608c60125834980496104e076a8084c221c021308b90084c2304021304370084c0524021303530084c0d5c021303350084c0d6c021308930084c0424024b04190092c0c5c024b03250092c0064024b02db0092c0b7c024b051b0092c0b8c024b03c10092c215c024b012500dbc06c4036f01fb00dbc0fec036f03cd00dbc1afc036f041300dbc089c036f02cf00dbc06dc037f02f100dfc1d04037f073f00dfc208c037f06c900dfc22fc037f075100dfc01ec037f064900dfc08fc071101b780fd806de003201b78443806de066a01b781ad806de02da01b78403806de10ea01b78051806de10d205fa80d8c0b7c0363051b00d8c0f040363072b00d8c221c0363035300d8c0d5c0363033500d8c0d6c0363036100d8c0d740363016d00d8c1e3c0363048500d8c0bc4036302d700d8c17040363080700d8c028c036308bf00d8c03940363039100d8c169c0363073700d8c030409050125808480496062e0125816d8049605be0125828d8049605c60125820d8049611720125844980496110e012581ad8049610ae012581e08049611820125820c8049600320125821b8049608aa012583958049606a60125819a8049606c2012580b68049605a60125816a80496036e012580dd804960382012580df8049602fe012581fd804960e6e012582e080496100e012580518049608260125835f80496059e012583878049608120125808b804960daa01258092806c6023201b1822d806c6018201b182d3806c601b201b1806f817ea024b08870092c0d6c024b01bb0092c1cdc024b03350092c0704024b01b70092c1064024b00190092c0c94024b04370092c0d4c024b016d0092c06c4024b06610092c0054024b029d0092c0c74024b04590092c00dc08f1010984438042611720109846080426086e010980a48042606a6010981ab80426066a010981ad804260cee010984498042602da0109800b804260f4e010984628042603f6010984578042607f60109808480496064a0125819e80496116a012580928076e0e8201db839f8076e03b601df83a88077e03be0249816d8092605be0249828d8092605c6024981e0809260d7e0249845f80926079a024984348092600fe02498040809260106024981c48092609ca0249821080926047e0249837d809260406024981d680926008e0249828a80926060a023080efc224c03bf001700efc077c114901db84438076e066a01db81a98076e0e7e01db81788076e064a01db81ad8076e112601db83d38076e002e01db845c8076e029201db81b18076e06be01db80b68076e0e8601db83648076e03a601db81248076e059a01db80ed810a6072e04298234810a6078604298340810a6051a0429803f810a60d72042981e3810a6027204c280efc1d2403bf06db01664074e066601d383a18074e0d9201d3813c8074e0c9e02cc8092c2314024b01090092c22d4024b033d0092c0c94024b08930092c221c024b035b0092c22bc024b01fb0092c0cd4024b07a70092c005c024b016d0092c028c024b08b70092c225c024b028d0092c086c024b08a50092c0b6c024b02df0092c22ac024b051b0092c1084024b03c10092c185405d9010984628042603f6010981fd804261126010984438042606b60109845780426066a010983d380426002e0109845c8042611820109821b8042608aa010983958042606a6010981ab804260816010981b08042602da01098190804261176010981708042605b60109828d8042607b6010981718042607820109835f8042605b20109820d80426079a0109822e8042605aa01098463804260e820109839f80426117e0109803f8042600f60109831c804260bae010982be8042603be0109816e8042603a60109808b804260daa0109808c804260e4a01098084804960206012582648049607d201258092810a6025e04298076810a605da0429838e810a60dd6042981b7810a2118f08b90463c0fec118f08870463c2304118f02e10463c146c118f06bf0463c0f04118f02e30463c22ec118f03350463c0d6c118f08930463c1e9c118f00170463c0d4c118d) (ReplayFast.packedGroup 3 0x3530092c1504024b06ed0092c0cd4024b035b0092c19dc024b03630092c0d7c024b016d0092c1a54024b02e50092c1ff4024b08310092c1114024b02f10092c0b4c024b006f0092c028c024b033f0092c0164024b08ad0092c1ffc024b02df0092c0fd4024b0659028d404460212011182908044611260111829180446008a0111808d804460fde0111802080446110e0111819a8044606b6011183d38044602220125802c80496115e01258092822ca022308870088c0cd40223035b0088c224c022307a70088c04f4022301090088c1484022305230088c01140223011b0088c1fbc022300190088c10fc022303310088c0514022300430088c0d4c022305410088c1bb40223035f0088c0d740223))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe98441803a6100200e982a6803a60e6e00e98166803a6067e00e9813e803a604f200e98160803a6012e00e980748142a024b08870092c0424024b05210092c0444024b08670092c223c024b07230092c0544024b08930092c148c024b00450092c046c024b07ef0092c0064024b04370092c0b3c024b043f0092c0514024b00430092c0104024b) (ReplayFast.packedGroup 0 0xe98392803a602ba00e983a2803a60666))))
def a0 : List (Nat × Nat) := [(116,0xdda0fe073038010007d03301800b4056027812005e02d), (132,0x1e20cf0430088040011), (136,0x1e2086011008003e011), (141,0x1e20af0430088040011), (146,0x1e20c80430088040011), (216,0x1c0cbf20f1067832413c061028013c05e020), (233,0x3b51d041f808003e81840a004801800b402200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db81e08076e07fe01db821c8076e07fa01db81dd8076e069201db81938076e0a4a05fe80e9c221c03a701cd00e9c1e3c03a702f100e9c0cdc03a702d300e9c0fec03a7033b00e9c0b5c03a7033900e9c121403a700e900e9c1df403a7032300e9c224c03a7001700e9c05b403a702db00e9c0f6c03a702d900e9c074c03b702e300edc212403b7065900edc0f3403b7022500edc022403b7045d00edc13bc03b702cf00edc029403b70005038d4074e110e01d381b08074e06ba01d380b68074e0a3601d381708074e0e0601d383b68074e0ede01d3828f8074e05a201d3816e8074e068e01d381968074e012a01d381998074e0a6a057480e6c224c039b001700e6c221c039b036100e6c0d74039b016d00e6c0d94039b007900e6c074c039b02d300e6c073403b701db00efc0b5403bf02e700efc0f0403bf051b00efc0b7c03bf077500efc0b8403bf070300efc1db403bf076f00efc1e8c03bf051f00efc0b4403bf02dd00efc147403bf032d00efc122403bf032f02924076e07f601db84498076e00f201db81b28076e02d601db800b8076e01d201db84438076e06c201db81ae8076e0f1e01db83be8076e090a01db81918076e06f201db816b8076e036e01db816f8076e081e01db828d8076e0e0601db83d18076e05c601db81e08076e0cb201db81ff8076e07fa01db82378076e044601db82ff8076e0e6e047480dbc224c036f00e900dbc1df4036f009d00dbc0c8c036f007900dbc0d94036f088700dbc0d74036f016d00dbc076c036f065900dbc06dc03bf060500efc1dbc05b901db84438076e06c201db81ae8076e02da01db828d8076e05c201db83818076e0eda01db83d18076e0a3e01db81688076e0a3a01db819781872039b01d300e6c0b4c039b089300e6c01e4039b036500e6c03a4039b088700e6c0d84039b035d00e6c05b4039b01df00e6c0b54039b02e700e6c106c039b03c500e6c0f04039b02e500e6c1f24039b051b00e6c0b7c039b02e100e6c076c039b070300e6c1dbc039b07a300e6c073403d301f100f4c07cc03d303b100f4c03640c5501df81fd8077e112601df803c8077e06ca01df80b58077e002e01df80748077e110e01df81b08077e06ba01df83be8077e064601df80ed8077e05be01df82078077e0a3601df83818077e0f4601df81718077e078201df832c8077e07fe01df81fe8077e08de01df81118077e0bfe01df839b811d203b7089300edc027403b703fb00edc074c03b7016b00edc005c03b7069500edc03a403b702db00edc0f6c03b702d900edc076c03bf03c100efc208403bf065900efc117403bf022500efc0b3c03bf000500ef4076e064601db803c8076e06ca01db800b8076e110e01db81b08076e06ba01db80b68076e0a3601db81708076e0e0601db83b68076e0ede01db83d18076e0a3e01db81688076e022201db816e8076e0a3a01db81968076e066601db81f88076e0a4a05f880e9c224c03a7001700e9c03a403a7088700e9c0d6403a7035500e9c06fc03a7043700e9c103c03a702e100e9c0b6c03a7051b00e9c0f6c03a702d900e9c074c03b7019500edc07a403b7048500edc1cd403b7045d00edc0c8c03b701fb00edc0b3c03b703fb00edc196403b7008900edc001403b7058b00edc029409c901d384498074e01d201d384438074e037e01d381708074e0a3601d381718074e107201d382078074e05b601d381ed8074e05b201d381e08074e086e01d381aa8074e06b201d3803c8074e06ca01d380b58074e002e01d3809e8074e0d2a01d381b08074e06be01d380e98076e03f601db81fd8076e079a01db832c8076e08ba01db81678076e000a01db801f8076e03b602498353809260e4a024980ac8092603be0249838c8092601ba02498071809260c8e0249821680aea03bf007900efc0d9403bf001700efc04f403bf088700efc05b403bf032300efc046c03bf04e500efc0aec03bf002700efc014c085901db803c8076e06ca01db80b58076e002e01db809a8076e110e01db80b68076e05a201db80888076e087601db83c28076e01b201db82ce81c6203a7088700e9c06fc03a7040f00e9c0d6403a7078f00e9c042405ad01bf8397806fe08a601bf81b0806fe06ba01bf8394806fe08ae01bf8381806fe0ede01bf83ac806fe094e042e8084c221c0213016d0084c224c021300e90084c1df40213011b0084c0d94021303230084c0424037f03c100dfc0274037f007900dfc005c037f035d00dfc0b6c037f03db00dfc0b64037f011100dfc1db4037f043700dfc06dc037f06fd00dfc14ec037f012500dfc1174037f00b500dfc0b3c037f04ff00dfc007c037f00dd0212406de01d201b783be806de064601b78449806de00f201b781b2806de02d601b7800b806de044601b78044806de0fce01b782c5806de09ca01b78054806de000a07ac8092c0c8c024b00790092c0d94024b016b0092c005c024b053b0092c14f4024b04150092c1174024b07370092c08ac024b02cf0092c11d4024b07e70092c1094024b020302724046e013a011b803c8046e02d6011b80618046e07da011b812e818b20223009d0088c0c8c022300790088c0d94022300170088c04d4022302d10088c0254022303330088c0e140223060f0088c02a4022300a50088c02c40223044b0088c10940223056b0088c13940223045d0088c190c0223020303d940426110e010981b08042606ba0109828d8042605c201098381804260f4608988074c224c01d308870074c0d7c01d3016d0074c0d6c01d303350074c0d4c01d301090074c148401d305230074c1bb401d3043f0074c150401d300450074c010401d300430074c051401d303310074c046c01d304370074c1fbc01d302cf0074c006401d301110074c219c01d3088f0074c1c8c01d302eb0074c054401d301250074c043c01d307250074c1d1401d308810074c03a4036f005900dbc074c036f02f100dbc01bc036f033f00dbc229c036f03db00dbc0b64036f045d00dbc113c036f051d00dbc03140c89) (ReplayFast.packedGroup 3 0x1df82378077e044a01df816a8077e08ba01df819b8077e06b201df81678077e05e201df81d18077e0e8201df80028077e064601df84288077e011201df82728077e014a075a80edc005c03b7088700edc0d8403b7035d00edc05b403b7051b00edc1dd403b702e100edc1c0c03b7076d00edc1dbc03b707a300edc06fc03b7051f00edc0b4403b702dd00edc147403b702d500edc0d1c03b7032d00edc0ccc03b7031300edc1494091101d380e68074e112601d3800b8074e01d201d384438074e06c201d381ae8074e02da01d383c78074e0efa01d381788074e064601d3819b8074e067201d3819d8074e05a601d382428074e05ae01d380e98076e05be01db82078076e0a3601db83818076e0f46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e9816e807a60a3a01e9816a807a6068e01e98196807a6065e01e98189807a60a4a048880efc0b7c03bf040f00efc146c03bf01bf00efc0b8c03bf02d5020d4076e03a601db80fd8076e07f601db80e68076e112601db800b8076e01d201db84438076e02da01db816d8076e07b601db816c8076e03b601df81718077e0cb201df820d8077e079a) (ReplayFast.packedGroup 1 0x1e98443807a603be01e9800b807a606c201e981ae807a602da01e9828d807a60eea01e98170807a60e0601e983b6807a60ede01e983d1807a6037e01e9828f807a605a2))))
def a1 : List (Nat × Nat) := [(116,0xf10430088040011), (132,0xe065f806782180fe07d03c814009802e011008003e011), (136,0x6c52fc15f81e00ac03f81f40e2050027808003e011), (141,0x10007f03e81c40b6050027813003e011), (146,0xe066b12bf02180fe07102d01580a004f010007c022004), (219,0xe066b02fc033c19008603f81e40a002e011008003e011), (223,0x101070833c15e086), (230,0x33c19008603f81800a002e011008003e011), (233,0x1c0c19e0c804301800a002e011008003e011), (237,0x2fc033c19008603e81800a002e011008003e011), (239,0x1c08bf210106782180c002e), (244,0xe0467206782180c004f017008003e011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32700edc14940bf1001d816d8007607b6001d816c800761126001d803880076002e001d802c8007602ae001d84438007602da001d816880076115a001d8199800760276001d821a800760c6a001d81c1800760a4a001d810c80076003a01db82fc81eea00cb078f0032c221c00cb033b0032c0b5c00cb01690032c03a400cb077d0032c0b6c00cb08930032c01c400cb00170032c04f400cb03630032c0d8400cb035f0032c019403b706a700edc1a1c03b7072500edc136403b7016700edc076c03e3067f00f8c133c03e3015f00f8c19d403e306bd00f8c11ac03e3058500f8c034407c901db80b48076e07fa01db82a18076e113a01db82358076e0b0a01db803f80f2200cb00710032c005c00cb00590032c1a5400cb08870032c0d8c00cb035f0032c05b400cb02d10032c22b400cb03330032c025400cb066f0032c227400cb07230032c053400cb01230032c12b400cb01670032c074400cb01530032c094c00cb006500edc130c03b7041500edc04e403b706fd00edc137403b7005f00edc01fc09c101d184438074602da01d182d78074601a2050e8092c01c4024b00170092c0164024b06950092c221c024b016d0092c05ac024b03650092c1764024b011b0092c1ed4024b0125032c400f60782003d8449800f600e2003d800b800f600b2003d834a800f601d2003d809a800f6110e003d81b0800f606ba003d80b6800f60e52003d822b800f60e06003d83b6800f60ede003d83d1800f6085e003d8258800f607b2003d8253800f6054e003d80a1800f60d3e003d8348800f603a2003d80fd800f607f6003d837e800f603b6003d816f800f607fa003d81ff800f60872003d844d800f60bfe003d8146800f6029a003d8013800f6007a01f1803f807c605d201f183dc807c6076201f182c4807c604b601f18202807c6065e04fa80edc089403b703fb00edc221c03b7035d00edc1dbc03b7076d00edc0f0403b7089300edc01c403b7001700edc04f403b7005900edc055c03b7036300edc0d8403b7016d00edc0c8403b702db00edc0b4403b702dd00edc0f6c03b707bd00edc009c03b7007b00edc195c03b705b300edc1c2403b703a1015d40746094201d1829f8074605c601d184498074600e201d1800b8074602ae01d184438074602da01d183c7807460efa01d181918074603a201db816f8076e07fa01db81ff8076e087201db801d8076e090a01db819c8076e06f201db84238076e0e3e01db84288076e05ae01db80738076e016e04fe801dc1e3c00770887001dc0d7c0077016d001dc0c8400770169001dc0c9c007701db001dc0bc40077072d001dc0cec007704ad001dc127c007702d7001dc059c007704d5001dc0d240077040d001dc14c40077003b02864076e0efa01db83c78076e00e201db80b58076e013a01db824e8076e01ce071e80e8c1df403a3032300e8c1e3c03a3089300e8c016403a3069500e8c04d403a3088700e8c0d8c03a3035f00e8c05b403a302db00e8c0b4403a302dd00e8c0f6c03a302d900e8c207c03a3007b00e8c029403a3031b00e8c146403a3086d00e8c054c03a3053d00e8c130c03a306fd00e8c22b403a305d900e8c121403a30339017840736112601cd803880736002e01cd807480736110e01cd81b08073606ba01cd80b6807360a3601cd816f807360eea01cd81708073605b601cd8381807360eda01cd83b7807360f4601cd81ed807360a3e01cd81688073605ba01cd828e8073605b201cd81a380736065a01cd8197807360a4a01cd83ec817e2035b069500d6c03a4035b067700d6c224c035b013500d6c221c035b016d00d6c06b4039b052100e6c148c039b06ed00e6c0114039b004100e6c010c039b02e500e6c1fbc039b07fd00e6c2224039b072500e6c10f4039b074500e6c1514039b07fb00e6c0574039b044100e6c1f74039b088f00e6c0cdc039b035500e6c016c039b082500e6c0bc4039b054100e6c005c039b007900e6c0e14039b033300e6c0254039b011b00e6c02a4039b060f00e6c112c039b03a50368406b601d201ad8449806b6110e01ad80d680736103201cd840680736037e01cd828d80b82035b00e900d6c224c035b088700d6c0d8c035b036100d6c0d7c035b035d00d6c05b4035b01cd00d6c06b403a301fb00e8c077c03a303fb00e8c0b6c03a303db00e8c0c5c03a3078900e8c21c403a3078d00e8c0b6403a3075700e8c1cc403a3078b00e8c1c8c03a3068f00e8c1a4403a306af00e8c074c03a3029100e8c146c03a303fd00e8c0ffc03a3043900e8c0b8c03a3065900e8c106c03a303cd00e8c089403a302d500e8c117403a306ef00e8c114c03a304a500e8c134403a3084b00e8c19d403a3033100e8c0c8c03a304cf00e8406b6039a01ad8074806b6112601ad8443806b606c201ad81ae806b60efa01ad8191806b603b601ad816f806b6081e01ad828d806b60e5201ad822b806b60e0601ad83b7806b6037e01ad8258806b607fe01ad8348806b60eae01ad81fc806b6035a01f1816c8202203b7077d00edc1e3c03b7088700edc0d8c03b7035d00edc05b403b702db00edc0f6c03b7031700edc1e2403b7079d00edc1e3403b7075700edc1e2c03b7072300edc04e403b7069100edc053403b701d300edc146c03b703fd00edc0ffc03b7043900edc207403b702e300edc0f0403b7037d00edc14a403b7041b00edc14e403b7053500edc0e0403b7051900edc1bbc03b701db00f8c121403e3033900f8c0d5403e302f100f8c21440f8901db81718076e083601db81e08076e0e4601db80a68076e0efa01db83c78076e076a01db80b68076e03b601f18169807c6109201f183e2807c603ca01f18174807c60eaa01f1839b807c60c12045e80edc05b403b7033700edc0d6403b702f100edc0b5c03b700c500edc02dc0a0101d381b08074e06ba01d381708074e0e52046080e6c224c039b088700e6c073403a701d300edc077c03b701db00f8c07a403e302e300f8c106c03e302d500f8c0cdc03e3035500f8c06fc03dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d18343807460cfe01d1839280746099e01d1826c8074602be01d1833a8074602ce01d1835e8074603a201f18034811aa00cb00710032c005c00cb00590032c221c00cb03630032c0d7400cb02d10032c22b400cb00950032c19bc00cb06710032c1af400cb06cf0032c054c00cb016700e8400760f1e001d8443800761126001d816d8007607b6001d816c8007601d2001d83be80076024a001d8178800760676001d816b800760646001d803880076002e001d833b8007606c6001d81b08007606be001d80b68007600ca001d81ff800760692001d800e807c60d0e01f180ed807c607fa01f1833f807c6099e01f1833a807c60d7a01f18235807c60b0a01f181bd814ca03b7088700edc05b403b7) (ReplayFast.packedGroup 2 0x7601d2001d83be800760f1e001d816d8007607b6001d816c80076007a001d821b800761126001d84438007606c6001d81b08007606be001d80928007605e2001d8396800760e4e001d800e8019606d6006581a38019606e2006581ff8019607fa00658032807460d4e))))
def a2 : List (Nat × Nat) := [(14,0x7033399884bf00cf06402180fa061011008003e011), (29,0x38199ccbf20f607803b819e0b205201f40c204f01f00ec06e030015008003e00e), (30,0xce60cf06402bc10c061011008003e011), (214,0x32010c0600170088040011), (230,0x67206782180c202e011008003e011), (233,0x620080833c15402e), (237,0x2bf01f40bc03e01d80e006e030010007c01c004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b829f800ee0942003b8449800ee002e003b8074800ee110e003b83c7800ee0efa003b8191800ee012a003b816f800ee07fe003b81fe800ee0872003b801d803fe090a00ff819c803fe06f200ff8178803fe10a200ff838f803fe05ae00ff8073803fe016e0568804ac1e3c012b0893004ac03a4012b0819004ac005c012b0149004ac0b6c012b02d1004ac0b74012b03db004ac0b64012b00ff004ac0bc4012b0365004a403fe01d200ff83be803fe064600ff8449803fe103200ff8443803fe06ba00ff80b6803fe0e5a00ff819c803fe095a00ff8437803fe0aa600ff8235803fe052e0894804ac1df4012b0323004ac1e3c012b0071004ac005c012b0887004ac0d84012b02f1004ac1bfc012b0853004ac1ebc08b9008781718021e0836008781e08021e10320087800b8021e110e008780b68021e05a60087816a8021e07f6008782378021e0776008783be8021e0d7e0087839b8021e044e008782338021e08be0087820f8021e011e008780ea8021e03ae008782db8021e015205fe8032c221c00cb035d0032c1ca400cb03610032c115c00cb042f0032c050400cb08930032c03a400cb01bf0032c206400cb07a30032c1dbc00cb076d0032c1c0c00cb01350032c05b400cb051b0032c073400cb051f0032c147400cb02df0032c1dd400cb01e90032c0d1c00cb02db0032c0b4400cb02dd0032c0f6c00cb032f0032c0cb400cb02d90032c202c00cb052b0032c14d400cb027b0032c1bc410d9001d8074800760cee001d844980076026a001d84438007602da001d80d68007602ae001d800e801960a4200658291801960dda0065825780196008a0065802080196008600658172801960fde006583fe8019611120065844880196087a006583a2801960a8a00658178801960882006583ee80196111e0065804e8019606620065841280196002e006581b28019600ca008782278021e0dc2008783838021e0ba203a48032c224c00cb08870032c148400cb08890032c151400cb088f0032c209400cb06ed0032c0b9400cb00e90032c148c00cb00430032c1d1400cb07dd0032c1c9400cb015d0032c011400cb07fd0032c055c00cb01350032c12bc00cb08910032c0bc400cb00410032c146c00cb02df0032c0b6c00cb03db0032c0b6400cb00650043c07ec010f03cd0043c11bc010f045d0043c0b3c010f02010043c17cc05590065828d8019605be0065816d8019607b60065816c80196112600658290801960a4600658022801960ffa006584438019601d2006580ab80196026a0065825780196112200658178801961112006582a280196111e006584128019606ca0065800b80196087a00658220801960662006583768019605ca00658021801960e8a006583ee80196013a0065814780196052a00658149801960e4a0065833e8019606ba006580328021e010e0095828f80256012a00ff82a0803fe06f200ff816b803fe0c5200ff8197803fe06fe00ff828e803fe08d600ff809381ada012b009d004ac01bc012b0059004ac221c012b016d004ac05a4012b0095007fc044401ff079302014021e06ba008781908021e01fe02be8032c0b6c00cb03db0032c224c00cb006f0032c016400cb040b0032c04d400cb08870032c0d8c00cb016d0032c0c8400cb03d90032c0b7400cb04490032c195400cb06eb0032c11ec0fcd001d80d6800760d2a001d8074800761126001d820580076110e001d81b18007606ba001d80b680076003a0065801e801960a36006581e08019600ca008782078021e08320087816d8021e0e62008783c58021e0e66008783578021e07b6008784388021e0f3a008783c68021e07fe008781fe8021e08720087809b8021e05b2008783758021e06fa008781a58021e010e010380fd8040e07f6010381748040e0dfa010380368040e001206068043c0164010f01570043c221c010f016d0043c1e3c010f077d0043c0c8c010f05330043c2054010f083d0043c0ce4010f033b0043c0bbc010f02d70043c01a4010f0061027140196110e0065800e80196007a0065828d801961126006580d68019600b20065809a8019606c6006581b08019606ba006580b6801960e520065822b801960e06006583b6801960f460065825880196085e006581ff8019607fa0065821c801960d22006580a0801960eae006583b98019607f2006583ae801960f32006582038019605b20065819680196065e00658297801960a4e006582bc80196103e0065822e81292007b0363001ec0d74007b02df001ec0b84007b01d3001ec0b6c007b0457001ec1a440ee5001d844980076035a001d802c8007602ae001d834a8007601d2001d809a80076110e001d80b680076002e001d803880076039a001d817180076007a001d821b80076081e001d816d8007607b6001d816c80076003a006580fd8019607f6006581e6801960dfa0065822e80196059e0065800280196007e006580328021e0bb2008782ee8021e0856008784238021e0e9e0087803d8021e0676008783648021e09c20087802f80b5a00cb06950032c0fec00cb06fd0032c0b8c00cb046f0032c10dc00cb03c10032c01c400cb00170032c016400cb08870032c0d7400cb016d0032c0c8400cb07dd0032c1cec00cb00650043c0cec010f02d70043c017c010f04e10043c01fc010f007b0043c1644010f06390043c0ec4010f071d0043c021c020701dd0081c07240207036f0081c1d14020701030090c0c54024301210092c04dc057d006581718019600e20065800b8019600b2006580ab80196110e006580b680196108e006581b280196107200658385801960e1a0065830a80c52003b01ad000ec0734003b003d000ec0b84003b040f000ec0b8c003b0893000ec01c4003b0017000ec0164003b0157000ec03a4003b0887000ec0d84003b016d000ec1e3c003b077d000ec0c8c003b001d0032c121400cb03390032c0de400cb08470032c214400cb02d70032c228400cb07cb0032c15ac00cb05e30032c06dc00cb03a70032c1edc0829) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7e70032c02a400cb00b10032c139400cb07ad0032c081c0b05003b8449800ee002e003b800e800ee01d2003b8443800ee06c2003b81ae800ee02da003b8394800ee08ae003b8381800ee0eda003b83b7800ee0d46003b83d1800ee037e003b8258800ee085e003b8253800ee1032003b80a1800ee0d3e003b8348800ee054e003b80ac800ee00ca003b81e0800ee010e003b8038800ee0076009580fd8025607f60095835f80256012a00ff816f803fe07fe00ff81fe803fe0bfe00ff8013803fe00fe00ff82be803fe0b1200ff8380803fe0482031e804ac01c4012b0363004ac0d7c012b016d004ac0b6c012b02d1004ac15f4012b007b004ac0f54012b0589004ac11ac012b01530261400ee05c6) (ReplayFast.packedGroup 2 0xcb078f0032c0bc400cb03650032c224c00cb00790032c03a400cb077d0032c00ec00cb02e10032c146c00cb02e30032c214400cb03230032c007400cb085b0032c103c00cb00170032c221c00cb016d0032c0d6400cb03550032c0b5c00cb02ef0032c042400cb00930032c0e7400cb02270032c16dc00cb))))
def a3 : List (Nat × Nat) := [(14,0x1900860170088040011), (29,0x6782bc10c02e011008003e011), (30,0x18802020cf04300b804401e), (50,0xe060fe070833c10c02e011008003e011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41001dc010c0077010d001dc1c94007707ef001dc1b7400770723001dc19f4007706b3001dc016c0077003b0032c113c00cb06bf0032c08a400cb03970032c0b3c00cb06df0032c117400cb08950032c0b6400cb069d0032c1a0400cb03db0032c12c400cb04070032c0584083d003b8074800ee0a42003b8291800ee021a003b8391800ee0d66003b8087800ee0e4a003b833e800ee02ba003b8449800ee008a003b80a4800ee026a003b8443800ee06c6003b81b0800ee06be003b81ae800ee0a36003b816f800ee05b6003b81ed800ee05b2003b801d8019606720065808e80196025200658032804260a8201098258804260d6201098038804260d3a01098346804260a3a0109840280426064e0109823580426089a010982aa8042608ba02ce801dc224c0077005b001dc1c8c00770151001dc148400770523001dc010c00770041001dc011400770677001dc221c0077003b0084c07ec021302ed0084c0fc4021304170084c0b3c021306d10084c1174021303970084c086c021307f30084c1b7c021305cb0084c04c41129003b8449800ee0f1e003b8178800ee00f2003a8032c148400cb05230032c043400cb07230032c043c00cb07250032c1a1400cb067d0032c010400cb00450032c052400cb03630032c0d8400cb035d0032c0cdc00cb03390032c047400cb01290032c1fec00cb04b10032c12e400cb02cd0032c1a7400cb068d0032c198c00cb082b01cb400ee1126003b800b800ee027a003b833b800ee06ca003b801d801960436006580fe801960fc6006582ed8019604c207ea801dc0c8c00770521001dc224c00770523001dc010400770045001dc19dc0077045d001dc0e94007702cf001dc1f9c0fd9001b84498006e002e001b800e8006e01d2001b84438006e06c6001b81ae8006e0076001b821b8006e081e001b81708006e05b6001b828d8006e07b6001b81718006e0782001b842d8006e05b2001b80328006e02ae001b80388006e0212001b80fd8006e07f6001b81e68006e0d7e001b822e8006e059e001b800d8044601da0111819c804460222012580908049609be0125831c80496062a0125809c8049607fe012581b88049607fa0125836780496025601258391804960d720125817480496029a0125803180496072e012582ef80496026206bc8090c221c0243016d0090c009c0243007f0090c16940243024102c44044606460111800f8044604060111815d8044609ca0111803d8108a01db03230076c221c01db016d0076c214401db08690076c219401db04ed0076c090c0b49001b821b8006e05b2001b81708006e0a36001b81718006e079a001b822e8006e059e001b81fd8006e0d7e001b82378006e00e2001b842d8006e0782001b800b8006e110e001b81b18006e06ba001b839d8006e0222001b819c8006e05de001b81e18006e00fe001b803d8006e01a2001b831c8006e0bae001b80ee8006e0392001b800d803b6062a00ed826f803b606d600ed81b7803b606e200ed809c803b609d200ed80f0803b6026200ed8121803b60d9e00ed80b381ad2003702e1000dc146c003703c1000dc103c003702db000dc0d8c00370321000dc04dc0037001f000dc006c01db02ed0076c0f7c01db01150076c03b40891011180388044605c20111828d8044605c60111800b80446110e011180b68044605e20111841c8044606ca0111838680446084a0111830a81c2a021308930084c0194021300710084c00ec0213040f0084c0b6c021303db0084c0b64021300e90084c0074021302e10084c146c0213085b0084c10dc021300170084c04d4021308870084c0d8c0213035d0084c1e3c0213077d0084c0424022303390088c0cec022304850088c0b5c022308bf0088c01fc0223007b0088c1f8c0223042b0088c11740223012f0088c0b3c022303ab0088c0004022302030088c0ffc022303df0088c0c54022304df0088c0dc4022301390088c0ff4022306cf0088c04ac022307230088c045410a901098074804260efa01098191804260f1e010984498042600ca0109803880426007601098170804260a360109800b80426026a010984438042606c2010981788042606ca01098383804260f960109821280426014a010983d6804260406042a8032c00ec00cb02e10032c146c00cb02e30032c106c00cb040f0032c0b6c00cb03db0032c0b6400cb00e90032c224c00cb001d0032c216c00cb03c10032c10dc00cb00170032c052400cb08870032c05b400cb00650084c07ec021302d50084c0fec021303cd0084c0eec021303370084c0d64021303550084c1afc0213045d0084c0b3c021300ff0084c0c8c021308510084c040c021300870084c07bc021300930084c0e74021305b70084c0294021300b10084c13940213020702c14040e0646010384438040e02da010380138040e0152010382d28040e048604ec807fc0f0401ff03bb007fc0b8c01ff0017007fc0e8c01ff0785007fc20e401ff0095007fc037401ff00d9007fc038c01ff0425007fc080c01ff020b007fc1bec0965009581d18025606ca009582ce81c62010f03650043c0eec010f00170043c1094010f001f0043c080c010f020b0043c0aec010f04e50043c014c0c8d0065801d80196081e0065816d8019607b60065816c8019601d20065844980196003a00658170801960a360065842d8019607820065821b80196002e006584438019602da006583be801960646006580328021e066e0087819c8021e05a60087837c8021e0322008780f38021e07f6008781dd8021e08ba0087835f8021e059e008780498021e073a008782db8021e014a008780588021e0e36008781038160a00cb00e90032c1df400cb03230032c1e3c00cb003b0032c103c00cb02db0032c0f6c00cb02d90032c224c00cb001d0032c0b8400cb051b0032c216c00cb04370032c005c00cb02f10032c01e400cb03650032c0194010f01e30043c0644010f01e50043c204c010f045d0043c1cdc010f071b0043c0b3c010f04750043c080c0629) (ReplayFast.packedGroup 3 0x3b826b800ee0826003b82528186a0007003d0001c146c0007085b0001c0f04000703630001c0d740007077d0001c07ec000703fb0001c1afc00070003001dc103c00770419001dc0b6c0077077b001dc1e3400770397001dc091c05d1000381148000e0a36000381718000e0efa000380fd8000e079a000383ee8000e06c6000381b08000e06ba000383948000e08ae000383b68000e0ede000383518000e0f46000382588000e0e8e000381fe8000e0d22000383ab8000e0ee6000382098000e0366000380d78000e0eba000382528000e059e00038001812520037001d000dc03a400370893000dc221c00370361000dc0d740037016d000dc006c00770521001dc148c0077010f001dc01140077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b8001800ee0646003b801e800ee0a36003b842d800ee026a003b81b1800ee06c2003b81ae800ee02da003b8394800ee08ae003b8381800ee0eda003b83b7800ee0f46003b8217800ee0962003b81ff800ee07fa003b821c800ee0282003b8348800ee0eae003b83b9800ee0f32003b8203800ee065a003b8197800ee0a5e003b8293800ee0af2) (ReplayFast.packedGroup 0 0xee110e003b8449800ee01d2003b800e800ee0036))))
def a4 : List (Nat × Nat) := [(1,0x4041e00cf06482180e004f017008803c011), (13,0x10c02e011008003e011), (29,0x33c15e0860170088040011), (67,0x3771b1423c07f037014009e030010007c022007), (74,0x5f81fc0fc07802000f2070037017809e01f), (118,0xddc6c534d83f81e007103081780a004f026808002200e), (127,0xddc67307f03f01f00f004001c00a004f024007c022007), (129,0x8f81c40dc050026808002200e), (144,0x23e07103081780a004f026808002200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8434800f60712003d8120800f6047e003d82c4800f60102003d8041800f60c92003d81d6800f60df6003d8182800f6008e003d828a808c2007700e9001dc1df4007701fb001dc007400770149001dc006c007702db001dc0b7c0077051b001dc0b8c007703cd001dc224c00770003001dc20cc0077033d001dc051c00770437001dc006400770325001dc19dc00770887001dc05b400770337001dc0d6400770355001dc1e14007700ff001dc025400770305001dc0374007700d9001dc037c007700e3001dc108400770389001dc1bec00770047001dc095c0077051501184006e01d2001b83be8006e03f6001b809e8006e1126001b80018006e0032001b84438006e0036003b819c800ee0eca003b801d800f6007a006581e6801960db602cc801ec0f6c007b02d9001ec000c007b0147001ec10dc007b0893001ec0064007b0325001ec03a4007b08a5001ec1174007b0833001ec0b3c007b02cd001ec0f0c007b007f001ec01ec007b0421001ec080c0e39003b8443800ee0036003b819b800ee0006003b8074800ee1126003b80fa800ee033e003b839c800ee0ea208a4800ec03a4003b077d000ec07ec003b0003000ec0cf4003b0147000ec10dc003b0893000ec0064003b0325000ec221c003b016d000ec007400770819001dc0c4400770319001dc0b240077080d001dc0cdc00770359001dc0d54007703cd001dc146c00770785001dc0b7c00770095001dc0b6c007700dd001dc037c0d89001d834b800760d2a001d8074800760efa001d80fd8007607f6001d800180076067a001d80a380076086e001d8449800760032001d8192800760cee001d84438007602da001d800e800ee05b6003b816f800ee0a36003b8171800ee0782003b832c800ee1066003b81e6800ee08de003b81dd800ee0e76003b801d800f602ae003d81f0800f6102e003d830c800f60b06003d801e801960676006583c28019600be006582708019600fe0065803d80196010200658323801960e3a0065827580196000a0065813b80196060e023a801ec1df4007b01fb001ec0eec007b033d001ec04f4007b0887001ec05b4007b03a3001ec0f8c007b038d001ec1f4c08ed003b8074800ee0efa003b80fd800ee07f6003b800e800ee05b6003b816f800ee0a36003b832c800ee0446003b8449800ee0782003b81dd800ee05c6003b8237800ee079a003b8001800ee1066003b820d800ee0d2e003b834a800ee067a003b80a3800ee086e003b800c800ee064a003b833b800ee110e003b81b1800ee02da003b83a9800ee05aa003b83df800ee066e003b81ac800ee0746003b83c2800ee012a003b806e800ee01b2003b806f800ee01c6003b8318800ee010e003b828b800ee0b0e003b8323800ee060e003b813b808ea003b00e9000ec1df4003b0893000ec221c003b001b000ec0cdc003b001d001dc1b9400770071016a4007601d2001d8443800760036001d819d800760f0a001d819b800760efa001d80fd800761126001d8001800760032001d80b680076003a003b83f1800ee079a003b80cf800ee00fe003b8172800ee00be04e0800ec03a4003b0887000ec006c003b033b000ec1e14003b0337000ec0f6c003b02d9000ec000c003b0147000ec10dc003b0893000ec0064003b0325000ec05b4003b08a5000ec1174003b0751000ec20cc003b02cf000ec1ce4003b02e5000ec0014003b01f5000ec017c003b04e5000ec01ec09c1001b81ed8006e05b2001b80018006e067a001b80a38006e086e001b84498006e0032001b81928006e01d2001b84438006e02da001b81d18006e0dce001b803c8006e114a001b831d8006e0db2001b83f18006e09fe001b813681c82000700e90001c19dc000708930001c221c000703630001c0d840007035d0001c05b40007001d0001c006c00070003001dc148400770523001dc219c0077010f001dc223c00770045001dc010400770725001dc1c8c007707ef001dc05740077067d001dc1a1400770151001dc19a4007706b3001dc1a24007706ab001dc19e40077005b001dc12c400770787001dc04c400770161001dc00ec007b02b3001ec00f400cb03c10032c113c00cb087f0032c0e9400cb088502a3400f61126003d833b800f60006003d800d800f610ce003d8443800f60a42003d8447800f60e46003d800e800f60a46003d8087800f60e4a003d80ae800f601d2003d8359800f6008a003d83f7800f60cd2003d8355800f60cfa003d8344800f60d0a003d833c800f60262003d81ae800f606c2003d8258800f602c2003d801d800f6094a003d80aa800f606c6003d83c3800f600b6003d8191800f6096e003d8401800f602a2003d81af800f61102003d8021800f60e8a003d8020800f605d6003d80a4800f602da003d828d800f60a3a003d816f800f605b6003d81ed800f605b2003d822e800f6049e003d83f9800f60e6e003d83a1800f606d2003d8441800f6007a006580fd80196079a0065816680196072e0065824b8019605a20065819780196072a0065829a8019601ce00658059801960b720065824e8019609c20065805d8019606f202d6801ec0da4007b051b001ec0b7c007b02db001ec224c007b005b001ec0c8c007b040b001ec221c007b016d001ec1164007b083b001ec1b2c007b04e1001ec039c007b05b9001ec1274007b0379001ec0b5c007b00b7001ec0184007b051f001ec03c40dd5003b80aa800ee1126003b802d800ee0646003b80a8800ee0a42003b8291800ee0086003b8020800ee110e003b80b6800ee0b4a003b8029800ee014a003b806c800ee00a2003b815b800ee0b6e003b811e800ee0da2003b83c180ab20007001b0001c0074000701490001c03a4000708930001c221c000703630001c0d740007016d0001c00f40007051b0001c216c00070003001dc0c8c0077003b0032c103c00cb04190032c0b6c00cb078b0032c1ccc00cb03db0032c21c400cb079d0032c0ffc00cb03fd0032c10e400cb02d90032c216400cb045d0032c12941095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d819e80076028e001d821b800761126001d800c80076064a001d807480076110e001d80b6800760efa001d80fd80076003a003b801e800ee00760065840c801960622006581648019610b60065819b8019606b2006581aa80196079a0065828d801960f0a0065816f80196012a0065816d8019601ba0065806f81b12007b077d001ec1b94007b0079001ec01c4007b03a3001ec0cdc05a9003b800e800ee0292003b8074800ee0efa003b80fd800ee07f6003b8001800ee067a003b80a3800ee086e003b8449800ee0032003b8192800ee0cee003b8443800ee02da003b800d800ee05b6003b816f800ee0a36003b8171800ee0782003b835f800ee0836003b8419800ee079a003b801d800f605aa) (ReplayFast.packedGroup 2 0x770893001dc000c0077009f001dc016c0077033d001dc051c00770437001dc006400770325001dc19dc00770887001dc05b4007703db001dc1c4c007708a5001dc0b64007707e3001dc1b640077088b001dc009c00770039001dc1fe4007705b7001dc13bc007704e5001dc16f400770269001dc16ac007702730221400760006))))
def a5 : List (Nat × Nat) := [(1,0x860170088040011), (13,0xba008603801780a0048011008003e011), (14,0x33c10c070011008003e011), (29,0x5d004301c40bc04c011008003e011), (30,0x2020f0038017c09e01f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4782cf8011e0126004780468011e01120047840080b32005f08930017c0094005f00750017c01e4005f03af0017c000c005f001d0017c027c005f005b0017c051c005f04370017c0c94005f06770017c221c005f016d0017c1e9c005f02f10017c0d64005f03550017c1e3c005f07410017c1d84005f01fb0017c0aec005f03c10017c146c005f02df0017c0b6c005f03db0017c0b64005f088b0017c16dc005f04ef0017c167c005f00930017c0234005f00890017c1d2c005f06c901664009611260025800180096003a0025804f8009600b60025819e80096003200258012800be0fc6002f8081800be006a003a8012c0094005f01490017c224c005f00030017c0074005f009f0017c016c005f033d0017c0064005f06770017c221c005f08a50017c0b6c005f02df0017c146c005f00350017c1084005f002f0023c0194008f00470084c05ac021303370084c0ce40213033b0084c07ec021302d30084c1214021303b50084c1e3c021305ad0084c0254021302d70084c02cc117d0035804f800d600b60035800c800d6110e003581b0800d606be003580b6800d6004e0035801c800d60152003581c4800d60b7a003582db800d60262003580a1800d602be0035801a80426099e04068017c000c005f08930017c0074005f005b0017c027c005f08a50017c0b6c005f02df0017c146c005f00250017c0524005f033d0017c04f4005f00190017c0c94005f00e90017c19dc005f08870017c05b4005f04210017c0194005f00470017c07ec005f002f0084c1e3c021301570084c1c7c021307e10084c1f04021302f10084c17d4021303a503cb4011e0006004780a38011e086e0047833b8011e11260047800c8011e067a0047800e8011e00b60047804f8011e00ca004781828011e05c6004781928011e110e004780b68011e07f6004782378011e0dfa004780438011e0712004781218011e09da004780558011e01620047837d8011e008e0109812b804260a2a02308032c0c9400cb02030032c082400cb04e50032c00dc0589002f8001800be1126002f800c800be0842002f81e3800be003a002f802d800be013e002f8452800be05b6002f816f800be0a36002f8012800be067a002f80a3800be086e002f8192800be01d2002f833b800be110e002f80b6800be03f6002f8169800be0f1e002f81ac800be06aa002f8178800be05ae002f8242800be10ee002f8272800be0406002f817f800be0602002f8032800be0d7e002f808d800be0a7a002f82c0800be0e6e002f830e800be01fe002f8055800be01ce002f829a800be058a002f82ce800be005e055a807fc1e3c01ff02f1007fc027c01ff005b007fc006401ff0325007fc051c01ff07f9007fc16dc01ff059f023f40196090a006583c78019605e20065804f8019600b60065800c80196064a006584438019602da0065811380196012600658374801960c4600658073801960bea0065824e81592004b08930012c0074004b005b0012c000c004b00190012c0c94004b08870012c05b4004b06950012c00ec004b02db0012c0b7c004b051b0012c009400cb053b0032c1f8c00cb06590032c009c00cb00a90032c16ac09c90025800e800960d2e002580328009603f6002583c780096076a0025834a8009600760025816d8009605be0025828d8009611260025800180096013e0025802d80096067a0025800c80096110e00258012803fe02d600ff819b803fe067200ff819d803fe05a600ff8242803fe05ae00ff83f0803fe0a7a00ff8078803fe0e2a00ff800f8108201e308930078c000c01e300190078c027c01e305dd0078c016c01e301470078c10dc01e306770078c221c01e300950078c02cc01e303cf0078c15ec01e303a7018440256013e0095802d80256028e0095821b80256064a009580b6802560ff2009582db802560eaa009580468110a010f00a50043c1fe4010d001f81d48007e003e009581e780256074e04148012c0074004b06970012c0194004b01fb0012c1e3c004b06950012c00ec004b02db0012c0b7c004b051b0012c224c004b00030012c027c004b005b0012c0cf4004b013d0012c0064004b03250012c03a4004b06770012c04d4004b08870012c05b4004b00950012c0bc4004b00250078c1c7c01e307e10078c21dc01e307b50078c174401e307970078c10ac01e3081b01d2401960d2a0065801d8019605b60065816f801960a360065817180196079a0064804ac0074012b0695004ac00ec012b02db004ac0b7c012b051b004ac0b8c012b0893004ac000c012b009f004ac0cf4012b0019004ac0c94012b00e9004ac025401e307e30078c0f3401e307490078c1f4403f50095834b80256003a009580328025603f60095801280b4a00cb06950032c00ec00cb02db0032c0b7c00cb051b0032c0b8c00cb08930032c016c00cb00030032c006400cb03250032c221c00cb016d0032c0fec00cb046f0032c196400cb0065004ac009c012b00a9004ac16ac09c9006581118019611260065800180196013e0065802d80196067a006580a380196086e0065800c80196064a0065833b80196110e006580b68019608420065803280256060e009580438025609ca0095828b802560b5600958055802560162009582de80256077e009583238025607de023a8043c027c010f005b0043c051c010f04370043c0064010f03250043c00dc010f00a50043c16f4010f02c50043c16dc010f04ef0043c09cc010f0269018640196064a006580028019604120065827280196006e02c48012c221c004b03550012c224c004b00030012c0074004b009f0012c016c004b033d0012c04f4004b01470012c10dc004b00190012c0c94004b00e90012c19dc004b040b0012c0d8c004b035f0012c05b4004b078f0012c1214004b02f10012c21dc004b07d10012c20bc004b03890012c1394004b03c70012c1084004b01310012c04e4004b02030012c1b0c004b02cf0012c0c0c004b045d0012c0be4004b04730012c0e1c004b00250032c18bc0ab1) (ReplayFast.packedGroup 4 0x2584498009600060025800d80096013e0025802d80096003a00258290800960a460025802180096008200258022800960dda0025819e80096027a002580a380096086e0025800c80096064a00258074800960cee002584438009602da002580fd800960f1e00258178800960fa2002581e3800960f5e002584528009605b60025816f800960a3600258017800960cb2002580128011e0a82004781aa8011e05a6004783cb8011e0f6e03a48017c1484005f05230017c010c005f00410017c1bb4005f00190017c043c005f010d0017c1b74005f087f0017c1fd40df90025817f8009600b60025834a800960cb20025808d800960a7a0025820a80096074a002582c080096061a0025812980096011a0610800dc224c0037001d000dc148400370523000dc010c003706ed000dc000c00370147000dc10dc00370019000dc0c94003700e9000dc221c0037077d000dc00f4003701fb000dc0f4c0037051b000dc0b7c003702db000dc0f6c0037001b0012c0b64004b08190012c0c44004b063b0012c0cdc004b0355038c400760006001d80a380076086e001d8192800760cee001d844980076110e001d80b680076003a0025802d80096013e00258012800be0dca002f81d7800be00ea002f8038800be005e0047819b8011e06720047819d8011e05aa004781698011e090a004783c78011e05760047816b8011e07820047828d8011e05be0047816d8011e07b60047816c8011e1116004782db8011e09de))
def a6 : List (Nat × Nat) := [(13,0x10c070011008003e011), (14,0x19e086011008003e011), (15,0x35881f40e206102f014009e02f010007c02e007), (18,0x37783f810c05e011008003e011), (23,0xce60ce06481fc0bc04f017808002200a), (26,0x2e8847c0e204f01f00bc040011), (50,0x6e02800f805e02000b804401c007), (67,0x8882000e407102780f805e0220090044014006), (74,0xe8217008081f80fa071027813009002f0110044014006), (120,0x1d0410c07e03e81e40e407103081780980220100048022006), (127,0x3a11c0c2e00fe04001e40e205e02780f805e011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db0084c0b7c021301090086c1d84021b00930086c0e4c021b04ed0086c0294021b00ab0086c1b1c09c90109804f8042600b60109800c80426064a010980a380426110e010980b680426006a010982d3804260bfa01098084804360a9e010d80e2804360b3a074a8084c059c021301470084c0d7c0213035d0084c05b4021300930084c0314021300c30084c1904021303fd0084c0ba4021301430084c199c097500f381ae803ce0ef600f3835681bca008f08930023c000c008f00250023c027c008f005b0023c006c008f01470023c10dc008f00190023c0c94008f00e90023c102c008f08870023c0d8c008f03610023c0d7c008f035d0023c05b4008f078f0023c0bc4008f08770023c0cfc008f082f0023c0e24008f01430023c04c4008f00470079c0b3c01e704130079c117401e7078b0079c1ccc01e7077b0079c0b6401e702f90079c0f6c01e7079f0079c0e1c01e702db0079c0bd401e704070079c0b7c01e704cf0079c0ffc01e703fd0079c057c01e7034b0079c0df401e7053502764011e067e0047802d8011e064a0047801a8011e0bf6004780558011e0ff207e48012c006c004b00030012c051c004b04370012c03a4004b08930012c221c004b077d0012c07ec004b00250023c1484008f05230023c1bb4008f08670023c223c008f00450023c1c8c008f02cf0023c0544008f06b30023c111405c900258074800960efa002580fd8009607f60025800d80096000600258192800961126002584438009606c6002580128011e00ae0047840c8011e00aa0047819b8011e06b2004781aa8011e0dfa004781d18011e0f0a004783b28011e0a360047819f8011e05be0047816d8011e062e004783c48011e0f1608988012c03a4004b077d0012c07ec004b001b0012c221c004b035d0012c05b4004b00250023c1cb4008f03370023c0ce4008f033b0023c1d94008f07850023c011c01e7024b0079c060401e703cd0079c121c01e7019f0079c1dec01e706af0079c1bd401e703970079c03cc0213060d01664011e110e0047819b8011e0e5a004780fd8011e07f60047800d8011e0006004780a38011e086e004784498011e0032004781928011e01d2004782058011e06ba0047800e8011e05c60047820d8011e10660047816a8011e008e010981678042608260109822e804260ef601098357804260dea0109817c80426029a01098079804260b0a010981cb8042605ea0109803d804260f9e06fc8078c224c01e300030078c006401e303250078c221c01e3016d0078c00ec01e302db0078c0b7c01e303ff0078c0ff401e303490078c1f6c01e3037d02964011e0032004781928011e110e004780b68011e008e00f18002803c600be00f18272803c600f604e08023c0f04008f03fb0023c0064008f03250023c221c008f016d0023c1964008f06fd0023c22fc008f08690023c1924008f023f01c4400ee0036003b8449800ee0006003b800c800ee064a003b8205800ee110e003b81ae800ee02da003b81ed800ee062e003b8438800ee0f3a003b816c800ee0dd6003b81bd800ee08ba003b82e4800ee068a05268012c03a4004b077d0012c07ec004b001b0012c224c004b00030012c0064004b03250012c221c004b03630012c05b4004b03a30012c0cfc004b0025001dc093c00770181001dc0f3400770739001dc1e2c00770733001dc0b8c0077051f001dc1474007707db001dc037c0f49002580018009601d2002581d180096067e002583be8009603f60025800d80096028e0025821b8009611260025800c80096064a002584438009606c6002580b680096003a00258171800960782002583ee80096004a003b816d800ee05be003b801d8011e059e004782098011e0f16004783998011e07fe004781fe8011e091a0047806f81f6a00770887001dc224c007700e9001dc000c0077001b001dc0074007702e3001dc0f0400770025001dc0b6c007702df001dc1df4007701fb001dc11bc0077073b001dc1f74007703a3001dc0cfc007706e7001dc006400770325001dc0d8c0077016d001dc00d4007703e3001dc13fc0077048d001dc0ffc0077078b001dc104c0077003b0023c0014008f04e50023c00dc008f0053038b400ee110e003b80b6800ee0006003b8074800ee0746003b819f800ee1126003b8373800ee09fe003b83be800ee03f6003b8171800ee08de003b839d800ee07c6003b81e0800ee08e2003b81fd800ee064a003b837e800ee044e003b8435800ee06b2003b81aa800ee0f0a003b83b2800ee0b3a003b805a80b1a006b00d9001ac037c0bf5002583be8009603f600258237800960e76002581d180096067e0025837380096028e0025821b80096003200258192800960816002581ae8009602da002581ed80096062e00258438800960f3a0025816c800960dd60025822e800960b920025816780096006e002580298009601b20025816280096106a002581f180096041a05b4800ec006c003b0003000ec221c003b0363000ec0d74003b016d000ec146c003b02df000ec0b6c003b0317000ec1e24003b0871000ec1e2c10f9001b84498006e0006001b800c8006e110e001b819e8006e003a001b82908006e0a46001b83768006e008a001b800d8009600b60025804f80096004a00358038800d6006a003b819b800ee05a6003b81e9800ee0a36003b83fb800ee0f5e003b81e6800ee020602cc801ac224c006b0079001ac1484006b0523001ac010c006b0045001ac1bb4006b07f3001ac1b5c006b07f7001ac15bc006b03c1028d4009600360025800e800960a4200258449800960a46002580228009600060025819e800960032002584438009600760025816d80096006a0025816f800960f5e0025828d8009607a6002580fd80096004a004781da8011e0f1e004780b58011e066e0047819c8011e0676004781698011e0a820047816b8011e0b5a004783f08011e0a7a00f0801dc224c00770003001dc006c0077009f001dc016c00770019001dc22940077003b0023c040c0fc5) (ReplayFast.packedGroup 3 0xb1001fc1394007f020702c1400b6008e002d8449800b6004a002d802d800b6003a002d8171800b60836002d8001800b6013e002d800c800b6064a002d8443800b602da002d8032800b60212002d82ee800b6000a002d801f800b605aa002d8272800b60b1a002d81ac800b6006e002d8052800b6005a010d82de8043609de010d81f7804360112010d83a58043605ae06c88084c011c021301fb0084c0fec021308930084c00940213005b0084c0074021302e30084c106c021303c10084c000c0213009f0084c006c021301470084c10dc021300190084c0c94021300e90084c221c0213016d0084c1964021306fd0084c03b4021302d50084c0d64021303550084c03cc021303170084c104c0213))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d804f800b60032002d8192800b601d2002d8443800b602da002d8016800fe067e003f801f801960dfa0065835f80196000a006584218019609ca006581ac80196014a006583a080196011204ee801fc07ec007f041b001fc016c007f0887001fc05b4007f00ed001fc0b54007f0355001fc1d84007f0093001fc0e74007f04ed001fc0294007f) (ReplayFast.packedGroup 1 0x2d8023800b603f6002d81fd800b61126002d8012800b600b6002d800e800b60782002d8171800b60006))))
def a7 : List (Nat × Nat) := [(13,0x86011008003e011), (14,0x339033c10c0500110080024011), (18,0x10c07002f0088040011), (22,0xfe06782180bc0220100048022007), (26,0xbf81fc0a004f0178080022007), (29,0x174019e08603e81e40a003e0110080024011), (35,0x70307f033c10c05e0110080024011), (120,0xe800cf05d02d810c07d03c814007c0220100074024011), (121,0x4041c20cf064827c10c01e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45d0017c0b64005f03db0017c0b6c005f02df0017c146c005f03d30017c0f04005f08870017c006c005f08670017c223c005f07230017c0544005f00410017c19dc005f03a50017c010c005f06ed0017c0094005f009f0017c016c005f03250017c03a4005f040b0017c0d8c005f035f0017c05b4005f073d0017c1ddc005f002f0032c1a5400cb08310032c0b2c00cb04430032c0be400cb02530032c0e9c00cb062f0032c0b4c00cb035502a0400b61126002d8001800b6004a002d804f800b600b6002d800c800b6110e002d80b6800b6005a0065819b80196067200658032804260a760109801f8042605c6010981e68042603f60109816980426090a010982ee804260dfa010981cc80426012605ee8032c221c00cb002d0032c0cec00cb03390032c0cdc00cb016b0032c224c00cb00030032c009400cb009f0032c016c00cb001b0032c051c00cb04370032c006400cb03250032c03a400cb03630032c05b400cb001d0032c0194021303410084c0d0c0213010d0084c104c021302cf0084c0424022300050088c17740223071b0088c06f4022300a50088c022409dd010980a380426086e010981678042605c60109820d80426013e0109802d8042600320109819280426110e010980b6804260212011180fd8044605aa011181fd804460dfa011181cc804460baa011182f780446047a06488084c051c021304370084c0b3c0213009f0084c016c021300190084c0c94021308870084c05b40213078f0084c1214021302d70084c0424022302d30088c06ec022303fb0088c1cdc022306fd0088c024c0223039d0088c13b4022300a50088c02c4022304e50088c124c0c49010d83c5804360e6604008084c027c0213005b0084c0064021303250084c0424021b06590086c1bf4021b08bf0086c0e740c91010981da80426013e0109802d8042600320109819280426110e010980b6804260a7a01098023804260e6e01098059804260c92010983fc804260b6e010983aa8042604e2045e8032c224c00cb00250032c016c00cb001d0032c0b8c00cb041b0032c221c00cb002d0032c0cec00cb03390032c0cdc00cb00030032c027c00cb001b0032c051c00cb04370032c006400cb03250032c19dc00cb03630032c05b400cb00650084c088c021305dd0084c0b54021302d30084c1e3c021304850084c11bc021302d70084c02240213003b0084c13bc021302db0084c0294021300ab0084c0b7c021303890084c1394021305170084c16f4021302c50084c0014021306c70084c0fbc021304130084c0c340213078b0084c00ac07fd0065844980196004a0065802d80196003a006581718019608360065844380196005a0065819b8019600060065800c8019602da006580328042607f60109837e804260732010980848043605aa010d82f780436048605de8084c224c021300250084c221c0213016d0084c000c0213005b0084c0074021300650084c0fec021306fd0084c0e64021302270084c0b8c0213046f0084c1cdc021306590084c00b40213033b0084c0ce40213009f0084c0064021303250084c051c021300e90084c0d840213035f0084c1e3c021304850084c0b5c021300930084c0e740213003b0084c0e4c021304ed0084c1904021305eb0084c04c4021300ab0084c02c4021301430084c101c021306250084c133c021305150084c19cc0213015d022f401961126006580128019600b60065800e80196110e006580168019606760065819c80196066e0065800d801960006006580a380196086e006581928019601d2006582058019606c6006581ae8019602da006580fd8019605a6006583c780196090a0065816b8019600760065816d8019605be0065803280426059e010982098042608ba010983c5804260e66010983bd8042607fe010981fe8042605f2010981a48042606fa010982998161200cb009f0032c016c00cb00190032c0c9400cb00650084c1964021306fd0084c22fc0213039d032440196013e0065802d8019600320065819280196110e006580b6801960a7a0065839b80196008e0065805980196086600658324801960ff2006582db8019604e2045e8023c0f3c008f057b0023c0e9c0829002d8449800b60006002d8012800b6013e002d802d800b60036002d800c800b6064a002d80a3800b601d2002d8443800b602da002d80168011e049a004781278011e0e6e0047801f8011e05c6004781e68011e0e92004780fd8011e10ee0047819f8011e105e004783c78011e09ca004780238019602920065828b801960b56006584108019607de006580738019606b20065824080b5a008f005b0023c0b8c008f03cd0023c07ec008f07490023c21dc008f03890023c04c4008f08870023c05b4008f01470023c0c94008f00190023c20bc008f01430023c0cfc008f024f0023c1cdc008f053b0023c0934008f009f0023c0d84008f035f0023c1964008f06fd0023c2174008f02430023c0054008f03590023c0d54008f00f30023c13b4008f01790023c060c008f00e70023c133c008f04810023c05740ce5003f8449800fe0006003f804f800fe00b6003f800d800fe0032003f8192800fe110e003f81b1800fe06c2003f81af800fe06ba003f80b6800fe0a36003f816f800fe05b6003f81ed800fe062e003f83c4800fe10e2003f83ce800fe0eae003f83c5800fe0ef6003f828e800fe05e6003f82df800fe0d1e003f8348800fe0a3e003f81a0800fe06fa003f8168800fe0696003f8267800fe0a6a003f80af816da005b08930016c0094005b005b0016c006c005b00030016c051c005b04370016c0064005b03250016c19dc005b040b0016c221c005b03630016c0d74005b016d0016c0074005b02e30016c011c005b01fb0016c0fec005b046f0016c00b4007f02cf001fc104c007f045d001fc1d5c007f078b001fc1ccc007f077b001fc0b64007f0669001fc0f6c007f079f001fc1c8c007f02db001fc0bd4007f014d001fc0b7c007f0397001fc10e4007f06fd001fc021c0f9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7230028c19a400a305230028c010c00a3009f0028c016c00a300190028c0c9400a301470028c0d8400a3035f0028c0d7400a3016d0028c0c8400a301fb0028c20bc00a301430028c019400a302d30028c218400a3085f0028c20ec00a300ab0028c039c00a300b10028c0e2400a305890028c0b1400a305b90028c169c00a30051007dc04c401f70153007dc050401f70165007dc059c01f7067b007dc19e401f704bb007dc131c01f70879007dc03ec057d006583c780196013e006581af8019606ba006580b68019606b2006581aa8019605ae0065807f8019601ce006582d380196093a006580b3801960976051c8017c221c005f001b0017c00b4005f08670017c1484005f088f0017c1c8c005f01510017c000c005f01470017c10dc005f08930017c148c005f00450017c0b3c005f00410017c0094005f06770017c1174005f03a50017c0b64005f03db0017c0b6c005f02df0017c146c005f03c10017c0194005f073d0017c0cfc005d0065816c8019607b60065816d8019605be0065828d8019607a6006580fd80196076a0065829080196111e00658391801960cd20065829180196008200658022801960dda0065833b801960816006581b18019606be006580b580196066e0065819c801960f0e00658169801960a820065834e80196100a0065817c80196072e006582c280196016600948017c224c005f002d0017c000c005f01470017c10dc005f05210017c148c005f00450017c0b3c005f) (ReplayFast.packedGroup 0 0x28c146c00a302df0028c221c00a305210028c223c00a3))))
def a8 : List (Nat × Nat) := [(22,0x19e08602f0088040011), (23,0x10c05e0110080024011), (31,0x339033c10c0710110080026011), (35,0x6b10b001f40f206102f014009e020), (40,0x3a11bbcce40fe078033813e08603f81c40bc04f01f00bc040011), (134,0x19e0a004f80e806c01e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2df0028c029400a300ab0028c0e2400a304e50028c1b1c00a304130028c1e2c00a307330028c204407fd0009844380026005e0009819d8002606720009819b8002611260009807480026004a0009818c80026003a0009801680026009a0009815c8002602aa0009800d800260006000980a380026086e00098192800260816000980b68002603f600098169800260f1e000982428002605ae000980448002600be00098277800260b260009805980026000a000980048014609c6005181678014600d2005182098014608ba00518231801460c1606f48015c221c0057002f0015c0cdc005708930015c0094005703190015c0074005702e30015c106c005703c10015c00ac00a300510032c0b5400cb03b90032c01b405750051844980146110e0051807480146004a0051818c80146003a005180168014602da00518001801460056005181fd801460dfa005181cc80146005e0051819c8014602d6005180258014605720051800d80146028e0051821b80146003200518192801460816005181ae80146090a0051801a80146012600518052801460156005182cc8014609ca00518374801460d8e005182098014608ba005183bd80be2005708870015c00bc0057033b0015c0ce4005703370015c05ac005708930015c03a4005700250015c0c640057001d0015c00b4005702b90015c006c005700030015c051c005704370015c0064005703250015c19dc005703630015c0d74005701fb0015c0b4c0057078f0015c1214005703b90015c01b4005702d70015c00ec005702db0015c0b7c005700350015c0294005700ab0015c0e24005704e50015c0b14005706c70015c0814005704130015c0e940057078b0015c1ccc0057077b0015c0ffc005703e70015c0e5c0057002b0221400d6076a00358192800d602da003583fc800d60b6e003583aa800d6012600358046800d60dfa0035822f800d60a7a07368017c221c005f08930017c03a4005f00250017c0c64005f001d0017c00b4005f03c10017c0b8c005f02b90017c006c005f00030017c051c005f04370017c0064005f03250017c0d8c005f016d0017c00bc006b0149001ac00d400a301fb0028c11bc00a3048b0028c0bc400a308430028c0d6400a307410028c022400a3075b0028c029400a304e50028c001400a300510032c0b3c00cb03410032c0d0c00cb010d02094014611260051800180146064a0051800c80146005e005184438014602da005180128014606320051815c80146003a0051817180146006a005180fd8014608de00518074801460782005182458014605e200518016801460292005184218014606b2005183a0801460112005183ad80146014a005183e78014609ca005181c4801460156005181aa801460ec2005183648014602aa0051800d80146028e0051821b801460816005181b1801460d8e005182098014608ba00518231801460f1600518399801460de6005180788182a006b002f001ac0884006b0887001ac224c006b00e9001ac0094006b0319001ac0074006b002d001ac000c006b0147001ac10dc006b0019001ac0c94006b0677001ac05b4006b078f001ac0bc4006b0877001ac01cc006b0077001ac1394006b0005001ac16ac006b0309001ac039c0861002f8443800be1126002f8074800be004a002f818c800be003a002f8016800be0782002f8025800be0572002f800d800be0006002f800c800be064a002f81b1800be06ba002f80b6800be005e003581b5800d6067e003581a0800d6068600358178800d6021a003583c7800d607f2003580e1800d607e6003580fd800d61046003581fd800d607660035837e800d606aa003581cc800d60ec200358049800d6072600358276800d60bd600358009800d601a6003580da800d605ee003582d1800d60cfe003580b381ada005f08870017c224c005f00e90017c0094005f03190017c0074005f002d0017c0f04005f02b90017c006c005f00030017c051c005f04370017c0064005f03250017c05b4005f002f001ac07ec006b03fb001ac122c006b0659001ac1bf4006b0227001ac208c006b03b3001ac0d54006b00f3001ac1d84006b0413001ac024c006b0393001ac13b4006b00a5001ac02ac006b06c70272400be110e002f8449800be01d2002f8012800be0632002f800e800be005a002f81e0800be0572002f800d800be0006002f800c800be064a002f8205800be06c6002f81ae800be02da002f83c7800be05e2002f843b800be100e002f8039800be0712002f8272800be06b2002f81aa800be05ae002f8242800be0076002f816d800be05be002f8017800d608260035822e800d60eae003583c5800d60e66003583bd800d601e600358334800d607fe003581fe800d605f20035832c800d606920035805b800d606fa003581fb800d60a6e04cc8017c1e3c005f02f10017c051c005f04370017c0064005f03250017c221c005f016d0017c0b3c005f06c70017c00d4005f00ab0017c10c4005f07f90017c16dc005f059f0017c1cdc005f008d022f400b605c6002d820d800b60782002d83be800b603f6002d8245800b60746002d819b800b605aa002d81dc800b600da02ba8012c006c004b00030012c224c004b01350012c00b4004b05210012c148c004b06ed0012c219c004b00410012c010c004b002f0012c113c004b051b0012c0b7c004b02db0012c0144004b07f30012c0cfc0049005181ed80146110e0051829080146111e00518391801460cd2005181b18014606be0051819b801460672005183c3801460a820051834e80146100a0051817b80146072e0051841680146059a0051816980f32004b002f0012c093c004b07370012c224c004b002d0012c113c004b08870012c006c004b08670012c1484004b088f0012c1c8c004b01510012c148c004b00410012c0bac004b00430012c1bb4004b00250028c000c00a300e90028c1fcc00a300510032c0f3400cb02e50032c0b3400cb02870032c0a2400cb010f0032c0e6c00cb03970032c0edc1105) (ReplayFast.packedGroup 4 0x300030000c0024000303430000c006c000308870000c0d8c000303410000c0434000303170000c0b6c000302df0000c0ffc000301470000c10dc000304130000c0b3c000303f30000c0fe40003036b0000c00bc000303390000c0cdc0003016b0000c224c000300e90000c0094000303190000c00740003002d0000c0ae4000300190000c0c940003035d0000c05b4000304850000c00d4000300a50000c02ac000300b30000c034c000304e50000c04bc000300010028c081400a302f30028c12d400a301430028c00ec00a302d30028c0fec00a306fd0028c0e6400a300930028c1ba400a305a30028c06ac00a30167035b400ee0632003b8443800ee06c6003b81dc800ee00da003b8015800ee082a003b832c800ee0dfa003b8234800ee022a08548015c221c0057016d0015c094c00570251027140026110e0009801780026066e0009844980026004a0009818c80026003a00098171800260836000981e080026005600098004800ee00760051816a8014607720051803680aea00770893001dc009400770319001dc0074007702e3001dc00ac00770009001dc11bc00770737001dc088c00770887001dc00bc0077033b001dc0ce4007700e9001dc00b4007702b9001dc006c00770003001dc051c00770437001dc006400770325001dc0d8c0077016d001dc1e3c00770485001dc0b5c0077003b0028c022400a302db0028c13bc00a3))
def a9 : List (Nat × Nat) := [(0,0x381833c10c0480110080024011), (4,0x33c10c03e0110080024011), (18,0x8602f0088040011), (21,0x16003081540a0020), (22,0xce610107801c00be04f), (23,0x3f819e0860110080024011), (26,0x70333985c020207e03e81c40dc050027812005e011), (29,0x339858019e0b704c82200c205f0278120044020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe50004c0344001304dd0004c1264001304e90004c0e44001301390004c04c40013020f0004c1aa4001302fd0004c0c34001307a90004c089c0013013b0004c130c001305610004c054c0013033302bb40016117e0005802381962000708870001c0d840007051b0001c1dd4000702e10001c1e8c000707cd044c400061126000184438000606c6000181b08000606be000181ae8000602da0001833b8000601d20001800180006028e000181928000600320001821b800060036000180128000602aa0001815c80006063200018000800160a4200058291800160dda0005843380016111e0005841380016008a0005802080016008600058391800160d3a0005834d800160d1a0005816780016100a000581cb80016059a0005800280026048a0009822780026079a00098201800260a36000980fd8002605be000983c7800260efa0009816d8002608d6000982df8002605a2000982678002602be0009827680026014a0009805580026014e0009827280026025e0009800e80026066e000983f980026067e0009832d8002602820008800ec086c003b0217000ec1484003b0523000ec010c003b06ed000ec221c003b0807000ec0b4c003b07f3000ec0ce4003b0541000ec0dec003b00690282400260a42000984438002606c2000980b6800260642000981ac8002606aa0009816b800260a82000981bd800260c6e0009816e800261052000982b880026054204a88002c1484000b05230002c0104000b03970002c0544000b00430002c0114000b06ed0002c0c64000b02b90002c051c000b04370002c102c000b03a50002c1174000b06d10002c0b2c000b02d90002c0be4000b015d0002c094c000b03db0002c1c94000b02db0002c043c000b02a30002c0a94000b02df0002c1ff4000b051b0002c00b4000b00050004c0cfc001303410004c0bc4001306d301fe400160a42000582918001602ba0005839280016021e0005812f80016008a0005800c80016064a000580a38001606c2000581af8001602da000582fe80016010e0005830b80016070e000582a080016080e000583418133a0003001b0000c224c000300030000c0064000303250000c03a4000308870000c0d8c0003035d0000c0004000b024f0002c001400130009000ec07ec003b03cd000ec121c003b02e3000ec146c003b003f000ec0b7c003b0181000ec1ce4003b02db000ec1e2c003b0733000ec21c4003b051f000ec1474003b02f3000ec0d0c003b07db000ec00dc0f9d000980028002602920009811180026000200098012800261126000980268002606320009815c80026003600098001800260032000981928002601d2000984438002606c6000981ae8002602da000983c7800260efa0009801f8002605c6000981e6800260012001d84108007605a6001d819c800760676001d82428007605ae001d80448007600be001d8277800760b26001d8052800760156001d80598007601a6001d8097800760016001d81c48007609c6001d80988007602a6001d8034800760f3a001d816d800760812001d816f80076003a002f81a0800be0686002f81fe800be021a002f835e805ca003b02db000ec1e3c003b02d7000ec1df4003b024f000ec1cdc003b0147000ec0d8c003b0361000ec05b4003b0321000ec16f4003b02c5000ec0504003b04c1000ec12fc003b04a9000ec0a74003b045b000ec17f4003b0273000ec00c4003b03e7000ec1574003b0407000ec1af4003b00fd00ba40026000200098074800260efa0009801f8002605c6000983c780026000a000980a480026044600098127800260e6e0009844980026004a0009818c8002605720009800d8002600060009800c80026064a000980a380026110e000981b18002606c2000981ae8002602da0009819080026066e000981ac8002606aa000983a48002605ae000982428002610ee0009819f80026011200098272800260b160009809780026046e000980058002601560009805780026017e00098069800260ada000982c3800260cb60009824d80026021a000980a08002607e60009818b8002602ee000980be8002609820009816d8002609520009814e80026053e0009822d8002609a6000982fe8002604e600098083800260aba040c8002c0004000b024b0002c006c000b00e90002c221c000b035d0002c0014001301fb0004c0f34001302e30004c0b340013003f0004c0e5c0013077b00c040016000200058127800160e6e0005829d80016049600058012800161126000580258001606320005815c80016003600058001800160032000581928001601d2000584438001606c6000581ae8001602da000583c7800160efa0005801f8001605c6000581e08001610b20005832c800160dfa000581e6800160f3a00058113800160732000581cb8001608d20005816d800160ef60005814680016000a0009842e80026100e000981698002606720009819d800260d4a000982e980026090a0009816b80026080e0009801a800260d020009805280026015600098059800260d7a000982728002609c6000981f980026025e00098030800260682000980b78002610220009801d805f2000b08870002c0d74000b077b0002c1df4000b016d0002c0e64000b00190002c0c94000b01470002c0d84000b035f0002c0cdc000b03550002c1d24000b04850002c21dc000b033f0002c024c000b03890002c13b4000b06410002c17ac000b01310002c02bc000b01430002c101c000b049b0002c133c000b03f30002c19cc000b02a9035b400061126000180128000606320001815c8000600360001800180006028e0001821b800060032000181928000601d2000184438000606c6000180b680006003a000181718000607820001820d80006005a0001801780006066e0001819d800060012000181a080006068600018086800060826000181678000600a2000183c78000600020005816b80016000a006580448019609ca00658052813ba00a301fb0028c0b5400a303b90028c01b40575) (ReplayFast.packedGroup 4 0xec224c003b078f000ec221c003b0335000ec0bc4003b035b000ec0d5c003b02d7000ec0d4c003b0485000ec000c003b03c1000ec201c003b0455000ec1cac003b0363000ec0d74003b016d000ec0074005f00250017c0374005f00d90017c038c005f00e50017c0014005f02d30017c0fec005f06fd0017c00bc006300130018c1734006304130018c11740063074d0018c152c05b10013800a8004e002606cc8017c0fec005f06590017c1264005f08930017c0f04005f08070017c0004005f08870017c0d8c005f035f0017c0d74005f00170017c1374005f04250017c13a4005f01390017c083c005f01310017c1bec005f06a90017c095c005f07a90017c0aec005f04c30017c05440d710025816b8009605e2002581c88009609e60025839b8009601820025806181202003b0893000ec1e3c003b02f1000ec0b5c003b0003000ec0f04003b0807000ec0004003b0887000ec0d8c003b035d000ec0ac4003b001b000ec0b4c003b0005000ec01ec003b0009000ec1264003b04e9000ec2114003b0413000ec1d5c003b0731000ec118c003b0733000ec1dec003b066d000ec15fc003b029b02af4006e05c6001b81fd8006e08de001b837e8006e0e6e001b8113811b2001302f10004c0ad4001308930004c0284001302b10004c00040013012d0004c221c001303630004c0d7c0013035d0004c05b40013007f0004c01ec0013))
def a10 : List (Nat × Nat) := [(0,0x430088040011), (1,0xce40cf03f81f40f204f01f00b8040011), (2,0xce616003e81e40c205e028013c090020), (4,0x76b0b083f81f00cf03e81bc0bc05001f00c005c022010007c024011), (9,0x6782f809a02e011007802200d), (13,0x1c0cddc67303f81bc09e048), (14,0x38183c419e05002400f806002e0110080024011), (18,0x1dacce617e07f03e010007d037017809e03e), (40,0xe046ed36283800be04f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d9004bc1174012f06a9004bc01dc012f02c1004bc1ce4012f0091004bc01e4012f079d004bc1e24012f0841028e402460b4e009182ce802460182074a803bc051c00ef0437003bc006400ef0325003bc036400ef00df003bc0e2400ef06c70272400760002001d844980076110e001d800e801de00920077802e801de115e00778443801de003a00778024801de06c200778010801de05c60077820d801de00020077802e801de05aa00778449801de078200778028801de03f6007781fd801de0dfa007781b7801de00d60077803b80246066a0091819c81d9200ef001d003bc0dbc00ef0887003bc0d8400ef0021003bc012400ef01fb003bc0fec00ef06fd003bc224c00ef03c1003bc0b8c00ef041b003bc000400ef005d003bc014400ef02d5003bc01ac00ef0363003bc01cc00ef03a3003bc21ac00ef0365003bc0da400ef0367003bc04340825007381b1801ce06c2007381ae801ce06a600738395801ce0e7e007381b2801ce06d2007381b3801ce021a00738208801ce05b603168035c0f0c00d7006700354017606c6005d81b08017606ba005d819b8017606b6005d83e3801760746005d81b28017606d2005d81b380176021a04188024c0d8c009303610024c0d740093078f0024c1df4009303350024c1cac009302f10024c0d94009303690024c0d9c0093010d0024c1044009302db018b400860a3600218170800860f46002183e6800860a3a002181b98147a003b0001000ec224c003b0887000ec0d84003b035d000ec0074004301fb0010c0fec004300210024c0154009308af0024c1bf4009307c70024c146c05c10021800e8008603f6002181fd8008600020021844980086110e002181b08008606ba002180b6800860062002181718008607820021837e800860cb20021820d8008604520021801f8008600420049819a80126066e0049819c80126067600498016801260fba0049816a801260eca004983c2801260786004980338012600fe0049804180126017a004980358012606ea00498198801260656004983ae801260e02004980e48012607b6004980758012605b20049822e80126094a00498354801260092005d82cb801760122005d83a58017600ba00738039801de0076007782c1801de0d9a007781558168200e702670039c09ac09ed005d81b1801760642005d80a78017600ba00738030801ce05da007381ef801ce01ee04488010c221c0043035d0010c00040043003f0010c07ec004300310010c0b8c0043046f0010c106c004303c10010c224c0043016d0010c008400e700510039c0b5400e700450039c01cc00ef07dd003bc1cec00ef03a3003bc01dc012f02ef004bc0de4012f0785004bc018c012f00e5004bc0f8c012f04ff004bc1674012f00b5004bc1d2c012f00c7015d401de110e007780b6801de0786007780728019200e700310039c0f0400e702e30039c224c00e708870039c05b400e703570039c0d4c00e70073003bc0bbc00ef073f003bc1cd400ef06c9003bc018c00ef00e5003bc13cc00ef04ff003bc167400ef00b5003bc1d2c00ef00c7015d4018e110e006380b68018e0b12006382bd8018e00c602ba8039c115400e7072b0039c221c00e703570039c00c400e703c10039c0b8c00e700010039c224c00e703610039c0d7400e7016d0039c0c8400e703c30039c019c00e700e50039c009400e706c90039c019400e7006b0039c0cc400e7032b0039c1f0c00e707010039c072c00e7075f0039c03ac00e701170039c0fa400e706d50039c041400e701190392401ae00fa006b803d801ae110e006b81ae801ae0002006b801f801ae1126006b8274801ae0b9a006b81cf801ae002e006b8209801ae012e006b8366801ae0eae006b81bd801ae027205028032c13cc00cb04ff0032c030400cb00c30032c1d2c00cb00b9015d401160086004583e480e8a008702b10021c0f2c008701610021c221c0087035d0021c0d4c008704550021c0104008703c30021c019c0087007b0021c165c008704e90021c0c7c0087015f0021c1f0c008706d50021c1d7c00870117016e4010605de0041839f801060d920768801fc08a4007f0011001fc0054007f06a9001fc1174007f02d9001fc0f6c007f02db001fc1d7c080d00218114800860062002181718008608de002181e08008600020021844980086110e002181b18008606c2002181ae8008602da002181ad8008606b2002181aa800860f8e00218016800860e76002181d1800860eca002182078008605c2002183d08008605b6002180128008607b60021806e8008601b20021806d8008601c60021816c8008608ba00218252800860d52002180088008609d2002181bb8008606620021801d800860d9a002183c48008600d6002181fe8008600420502801dc04f4007704dd001dc10b400770023015d400c6000200318449800c6110e003181b0800c606ba003180b6800c60a360031816f800c60eea00318170800c605b6003183b6800c60ede003183d1800c60f9a003181ed800c605a20031816e800c60a3a0031828f800c605b200318196800c6065e0031822e800c60a4e07d6800ec224c003b0887000ec1e3c003b077d000ec0d6c003b0335000ec0d5c003b0353000ec0bc4003b02d7000ec1214003b0003000ec0074005f08570407400761126001d83c780076110e001d819a8007605e2001d81ad8007606ae001d816b8007606a6001d8242800760006001d81e080076100e001d822a800760e56001d80008007606c2001d81ae8007602da001d819080076003a002f81ba800be06ee002f8195800be0f86002f83af800be05ba002f8017800c6004a00318072800c6000a00318169800c607f60031832c800c601d60031808b800c607d20031836a800c6020a0031808c81c92005f078f0017c0bc4005f03c10017c201c005f02d70017c221c005f016d0017c006c005f02d30017c0014005f00e50017c02f4005f00d10017c0e44005f07370017c11b4005f02630017c0994005f04cb0017c03540a15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa7800c8029e064a00a784438029e06c200a781af8029e02da00a7819b8029e06b600a781aa8029e0dce00a783be8029e074600a783b28029e03f600a781fd8029e012e00a781718029e078200a780168029e0dfa00a7832c8029e0fba00a780328029e01b200a7806f8029e01c600a7803b8029e071200a782c38029e08ba00a780988029e047e00a7800a8029e028600a7816c8029e0b0600a781ed8029e0a2a00a782038029e0e8a00a782678029e053a0672804bc221c012f035b004bc0d54012f0765004bc0d64012f0785004bc0cdc012f03a3004bc224c012f06e7004bc051c012f0437004bc0064012f0001004bc0d8c012f035d004bc05b4012f051b004bc0b7c012f02db004bc0f6c012f) (ReplayFast.packedGroup 2 0x173051b005cc0b7c017302db005cc0f6c017302d9005cc04d401730147005cc10dc01730893005cc006401730001005cc1aa4017300a3005cc1b8c01730077005cc221c01730363005cc12740173051d005cc1e24017304dd005cc1c440c3d00a784498029e003a))))
def a11 : List (Nat × Nat) := [(14,0x6781c009002e0110080024011), (16,0x67206782c007e02e), (23,0x673070014409e011), (24,0x672067814007c02e0110080024011), (29,0x1bb8d8a5540a704780dc05e028013c07c02000f8038016004), (31,0xcf05f021c09a02e011004802200d), (32,0xd360fe07e01f00de04f), (33,0x1a6c1fc0f106783240de06102f014009e04d017008002200c), (34,0x34d83f819e0c903901c00de06102f014009e04d017008002200c), (36,0x1c0c2020cf03800fc05c022), (46,0x4041c20cf04381c007e02e), (49,0x1bb8d8a16003c81840bc0500278134040011), (50,0xe806ee36285f810007f03e81b80bc03e), (53,0x6781f40c205e028013406002e0110080024011), (57,0x8083f81e20cf03e00fc05c022), (59,0x5540bf81b80a004f01f00bc040011), (72,0xe8017e04001fc0fa07902f013c07c02f), (75,0x19c81c20cf038014007c02f0110080024011), (83,0x1c20cf038014009003e0110080024011), (92,0x76b33915501f80cf03f81780a003e0178088040011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d0023c011c00ab014b002ac0c4400ab0319002ac016400ab00550053c0b24014f041b0053c029c0183077d0060c2064018307dd0060c07ec018307bf0060c0cdc018303590060c0fec018307650060c0e8c018307850060c1bf4018300910060c146c018300dd0060c037c018302df0060c0b6c018306c50060c0c5c018307890060c1e2c113100a784498029e059200a7802c8029e063200a781888029e003200a781928029e110e00a781b18029e06b600a7819a8029e06ae00a781a98029e005e00a784578029e0a3600a781da8029e0f1e00a782428029e05be00a782a68029e05ae00a7816d8029e07b600a7816c8029e014e00c1818b803060f1200c183c582262014f01470053c10dc014f08870053c05b4014f063b0053c111c014f04ff0053c1674014f00c10053c030c014f00b504004011e003a004780a38011e086e004784498011e0032004781928011e0002004780968011e110e004780b68011e014e00478023803460efa00d180fd8034607f600d180688036e067200db819d8036e0eca00db83c28036e01b600e98171803a6078200e98016803a60dfa00e9832c803a6083600e98419803a605aa00e98434803a6117e00e981c4803a609ca00e9803f803a6010200e98041803a6002200e98363803a6060a00c8806dc007401b700a7006dc011c01b70887006dc034401b70339006dc1d9401b70147006dc10dc01b70893006dc006401b70001006dc0d8c01b7035d006dc146c01b702df006dc0b6c01b703db006dc0b6401b7045d006dc1aa401b700db0074c0ae401d3003d0074c1e7401d307890074c21040a3900db80a38036e086e00db80008036e0d5200db828d8036e05be00db816d8036e07b600db816c8036e112600db800c8036e026a00db84438036e06c600db81ae8036e01b600e98371803a601aa00e983ce803a60f1200e984208147201b70019006dc1d4401b70833006dc1ce401b702cd006dc07d401b703c3006dc004401b7007b018e40346003a00d1805380346008e00d183be8034603f600d181fd80346028e00d1821b80346112600d1800c80346064a00d1800080346025a00d184438034602da00d1837380346074600d1805b8034605c600d181e080346005a00d18435803460dfa00d1820d80346109e00d1816a803460b0e00d1843480346071200d1810880346048200d18182803460b1200d1803f80346010600c8805bc051c016f0437005bc224c016f0019005bc0004016f0135005bc221c016f0363005bc0d74016f051b005bc0b7c016f02db005bc0f6c016f02d9005bc1174016f06a9005bc0344016f06e3005bc0354016f079d005bc1e24016f0841028e4011e1126004784438011e066a0047805b8011e05c6004781e08011e0836004780238036e100e00db80288036e05e2078e8023c224c008f08870023c0cd4008f00b70023c0b8c008f00b90023c0f04008f03530023c0d5c008f01470023c10dc008f00190023c0c94008f00010023c04b4008f0047006dc0bc401b70741006dc1d8401b703b3006dc1e3c01b70005006dc07ec01b7007f006dc01ec01b70081006dc020c01b703fb006dc0e2401b704e5006dc13ac01b70211006dc1b1c01b7030500644011e1126004784438011e066a0047805b8011e05c60047805c8011e0836004781e08011e06a6004781ab8011e0032004781928011e02da004780238036e090a00db81778036e0e6a00db80fd8036e05aa00db84278036e0d9200db81fd8036e0b0e00db837e8036e00c600db80728036e0c0600db83bf8036e04ea074a8023c224c008f08870023c0cd4008f00b70023c0b8c008f00b90023c0d5c008f01470023c10dc008f00190023c0c94008f00010023c04b4008f016d0023c0314008f00dd0023c0364008f00df0023c038c008f00e50023c01dc008f03890023c161c008f02110023c0c14008f00c90023c0fec008f01fb0023c0b4c008f078f0023c011c05ad00c9822e80326112600c981c480326003200c9819280326000200c9809680326081600c984438032606c600c981ae803260dfa00c9832c803260dd200c9811f80326021600c9817c803260b0600c9828a80326046200c980a68032604ae00c9839180326084200c983b88104a018b03c10062c0b8c018b00250062c1e3c018b06c90062c07ec00c900b98051802e60ea200b9817881b22016f0887005bc0d4c016f0357005bc0cd4016f0147005bc10dc016f0893005bc0064016f0001005bc04d4016f0363005bc05b4016f051b005bc0b7c016f02db005bc0f6c016f02d9005bc1174016f06a9005bc02e4016f00d1005bc0314016f0763005bc1cfc016f0735005bc01dc016f06e3005bc0b04016f05a7005bc13fc016f059d005bc0354016f0743005bc02dc0193074b0064c0c5c019300c90086403460a3600d1816f8034605b600d181ed8034605b200d1844980346003200d184438034606c600d181ae80346057200d183d3803460f3a00d183c4803461082051c8062c051c018b04370062c0004018b06a90062c146c018b02df0062c0b6c018b03db0062c0b64018b08930062c0064018b01350062c221c018b03630062c0d74018b00c50068c034401b70751006dc1b8c01b700d5006dc1e7401b70789006dc21040a3900d580a380356086e00d5826e803560e22061e8068c1b2401a3054d0068c0b3401a303c30068c004401a3007b018e40316028e00c5821b80316000200c58354803160a3600c5816f8031605b600c581ed8031605b200c5844980316003200c5819280316026a00c584438031606c600c580b680316014600c5803b803160dc600c58160803160b4e00c583a180316018200c58062803460e9600d1828e8034608f200d183c480346007204dc805cc051c01730437005cc0004017306a9005cc146c017302df005cc0b6c017303db005cc0b6401730887005cc0d4c01730335005cc224c01730019005cc0d8c0173035d005cc0bc4017300a3005cc02e401a300790068c1e7401a307890068c21040a39) (ReplayFast.packedGroup 3 0x4780a38011e086e0047802380156067a0055819f801560682005581a180156021a0055818b8015608260055816d801560d520055816f801560a360055802a8029e005e00a7819b8029e06b603a2802ac0f0400ab02e3002ac006400ab0887002ac05b400ab00550053c1df4014f03a30053c00b4014f08330053c07ec014f03370053c0fec014f01b90053c1bf4014f00110053c21a40639005581e080156110e005581ad80156066a005581ab8015606a600558178801560e82005583b0801560766005580e1801560f1e005584118015603f6005580028015607f60055803d801560dfa0055800880e22008f001d0023c051c008f04370023c224c008f00190023c0c94008f08870023c0d8c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5582dc801560b520055806280156090a005580f58015605de005580fd801560b3a0055805a801560d92005583a580156018e02ba8023c0004008f06a90023c224c008f04a50023c016c008f03230023c04d4008f08870023c0d74008f00dd0023c0364008f03d10023c2114008f020f026e400760002001d844980076110e001d81b180076003a) (ReplayFast.packedGroup 0 0x15605c600558428801560782))))
def a12 : List (Nat × Nat) := [(14,0x33c0e00480110080024011), (35,0x2bf15502fe0cf038817807c02e0110080022004), (42,0x6730bf03f81f80f805702000fe07102f013c07c02e), (91,0x33903f81c00cf037014007c02f0110080024011), (92,0x69b07f01bc09e02f), (98,0x19cc2fc0fe07c02000fe07d037017809e03e), (100,0x1ac0ce65550a7051825c11e088033c0dc05e028012007c02f0110080024011), (106,0x15500dc05e02800f805e02000f806802200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22b0035c00ac00d700b30035c16dc00d7059f0035c023408bd003f8443800fe06c6003f8449800fe000e003f8068800fe014e003f8023800fe06c2003f8010800fe05c6003f820d800fe0782003f800e800fe00b6003f8191800fe0002003f81ae800fe01d6003f819c800fe0676003f8060800fe03f6003f816a800fe07f6003f837e800fe007e006b80358036e0b4a00db839a8036e00f600628060c221c018308930060c0074018303610060c001c018300210060c011c018300a70060c0d8c018300d10060c03ac0183033b0060c0ce4018303c10060c058c0183078f0060c1214018302d70060c030401b702d3006dc0fec01b706fd006dc089c01b706f7007640306018200da8075c0bc401d7078f006140346002e00d182528034608ba00d182098034605b200d183c5803460e6600d181ed80346087200d1816f80b6a014f03630053c0d84014f03650053c0da4014f03670053c0434014f04190053c1e8c07e5004784438011e06c2004780038011e0042004780008011e06c6004781ae8011e0f8e004780538011e06ca004781b48011e06ce0047808681062000f08930003c0074000f005b0003c102c000f08870003c0d74000f00310003c0b8c000f03c10003c106c000f00470003c001c01a3072d0068c1c9c01a303390068c03a401a300d10075c0ae401d700510075c121401d700ed0075c1bf401d703fb0075c0b4c01d700710075c0ee401d7006d0075c03ac01e304150078c117401e304130078c095401e302530078c00ac01e302d90078c1d5c01e304630078c1dec01e3007d0078c0f6c01e301390078c123c01e30505017c403b6112600ed802d803b6064600ed8000803b6110e00ed81ae803b602da00ed801f803b6012600ed82d2803b6014a04ec8075c221c01d700070075c0ce401d708930075c011c01d7001d0075c016c01d700310075c0b8c01d7041b0075c0f0401d7072d0075c1c9c01d700e90075c034401d700510075c121401d7004b0075c0ae401d703230075c000401d7035d0075c05b401d700710075c0ee401d7006d0075c03ac01db04150076c1bf401db003f0076c019c01db00930310403ae112600eb802d803ae064600eb8000803ae110e00eb81ae803ae045a00eb8015803ae00f600eb84228173201d303630074c0d8401d3035d0074c04cc01d300170074c129401d3045d0074c104c01d302d90074c171c01d303db0074c103c05b500d1844380346000e00d1819d80346067200d1802380346112600d1800e8034600b600d180188034605c600d1820d80346078200d1819180346000200d181ae8034601a200e980fd803a605aa00e981fd803a60dfa00e9801f803a600d600e982d2803a60e6a00e9803d8018a01a308870068c001c01a3033b0068c0ce401a300470068c224c01a3001d0068c016c01a300310068c0c8c01a300010068c0d7401a3016d0068c1e3c01a304850068c0b5c01a300d10074c036c01d302d30074c0fec01d306fd0074c00fc01d300930074c169401d300a502764036e112600db800e8036e00b600db81918036e110e00db80b68036e00d600db80028036e0dfa00db80598036e0a7a00db828c8036e0b6e00db82cf8036e0e6e00db80468117a01a308870068c001c01a3033b0068c1e3c01a302d70068c0ce401a304850068c011c01a308930068c007401a3005b0068c00c401a303c10068c058c01a300c10068c0b4c01a306f70068c212401a303fb0068c089c0d7d00c1844980306003a00c1804c80306013600c1802d80306064600c184438030602da00c1803580306000a00c1837e80306016600c1829e803060a3200c1839b8117a000f00470003c224c000f001d0003c016c000f00310003c0b8c000f041b0003c0f04000f00070060c201c018300510060c0bc40f1d000784498001e003a0007802d8001e0062000781718001e10a2000780238001e0782000781918001e0002000782058001e110e000781b18001e06ba000780b68001e0182000781788001e0766000783c78001e03f6000780618001e07f60007800b8001e094a0007837e8001e08260007822e8001e007e000783828001e05b2000782738001e07b6000783cf8001e0f320007800380bd2018308930060c00740183005b0060c00c4018302e30060c2144018303c10060c0c8c018308870060c0d840183035d0060c05b4018300c10068c117401a302d90068c0f6c01a302db0068c1e6401a302df0068c103c01a3075f0068c1ca401a304570068c1e8c01a307cd0068c12c401a304070068c0ff401a303ff0068c050c01a3032f0068c11f401a3032d0068c14e401a307950068c07ec0c7d00c1802380306112600c1800e8030600b600c1801880306064600c1825280306018600c1806080346045e00d183f381fc2018702e30061c106c018703c10061c016c018701630061c07ec018702d50061c0fec018700ed037e40306000200c1835480306112600c1825280306008e00c1800e8030600b600c1801880306064600c180b180306110e00c181b08030606ba00c183d880306007e00c1810780306001a00c1835d803060dfa00c183668030607f600c1826e803060dfe02d28023c224c008f001d0023c016c008f00310023c0c8c008f00010023c221c008f03630023c0d84008f035d0023c05b4008f03370023c0d64008f03550023c1f1c008f040f0023c0b84008f02db0023c0f6c008f02d90023c1174008f04a50023c029c008f00470060c01e4018304190060c1e240183078b0060c21c4018303fd0060c212c07fd004782078011e05b6004781ed8011e05b20047821b8011e1126004784438011e02da0047802380152014f08930053c0004014f08870053c0d84014f035d0053c1f1c014f040f0053c0b6c014f03db0053c0b64014f045d0053c1294014f001d0053c0b8c014f03370053c2144014f03550053c016c014f03230053c05b4014f01ef0053c0bc4014f078f0053c07ec014f03fb0053c1bf4014f00930053c00fc014f04ed0053c02940b49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x59f0023c0844008f00930023c02340885003f8003800fe028e003f821b800fe1126003f800e800fe013e003f800c800fe00b6003f8000800fe026a003f8443800fe06c6003f81ae800fe0a36003f816f800fe05b6003f81ed800fe05b2003f822e800fe0d52003f8371800fe01aa003f83ce800fe0f12003f842081472000f08930003c0074000f005b0003c0c8c000f08870003c0d8c000f03610003c05b4000f0007001fc0084007f02e3001fc0f04007f041b001fc011c007f00a7001fc0344007f003f0035c0ae400d700510035c1e3c00d702f10035c0ce400d7033b0035c121400d702d70035c03b400d706fd0035c0fec00d7053d0035c0b4c00d707370035c0ee400d7006d0035c105400d7) (ReplayFast.packedGroup 2 0x8f08870023c0d54008f03590023c0cdc008f01470023c10dc008f08930023c027c008f00190023c016c008f03230023c058c008f00010023c04b4008f016d0023c1e3c008f04850023c0bc4008f00250023c0b5c008f082f0023c21dc008f00e70023c0e24008f07f90023c16dc008f))))
def a13 : List (Nat × Nat) := [(3,0x33c09002e0110080024011), (31,0x672067817809003e0110080024011), (35,0x38199cc1c20cf038817809003e0178088040011), (83,0x10106781fc07e02e), (97,0x1c08ce60fe07001c40bc04f024008002200e), (104,0x67828009e03f011004802200f), (116,0x101077037809e02e011004802200f), (117,0x19cc1fc0e003f01c40bc04f024008002200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11818b8004608260011816d800460d520011816f800460a36001181718004607820011820d8004600660011801f8004600a2001183c78004605e20011819c80046090a0011801a80046014a00118059800460712001180088012e0dfa004b81fd8012e05a6004b81dc8012e00da004b801581052007f0033001fc0b8c007f041b001fc0064007f0887001fc05b4007f003f0025c07ec009702d50025c0fec009706fd0025c0e640097001102ef400fe110e003f8019800fe0032003f8075800fe0676003f819c800fe013e003f802d800fe0f1e003f8242800fe05ae003f801a800fe014a003f8059800fe0712003f8002800fe0022003f8169800fe07f606fc8019c221c0067016d0019c0cdc006703550019c0bc4006707610019c1e3c006701fb0019c0fec006706fd0019c00440067009301c9400a6000e002980a3800a6086e00298449800a6003a0029804f800a600320029802d800a60646002980b1800a6000200298096800a6110e002981b0800a606be002980b6800a6007e00298019800a605c6002981e0800a6083600298025800a6100e00298028800a60f1e00298178800a606720029819d800a6090a0029816b800a6006a00298052800a6015600298059800a601a6002981c4800a609ca002982de800a6058a00298363800a60262002980a1800a604220029822e800a605f600298181800a605b2002981ed800a601920029837e800a60cb200298113800a6073200298049800a6002a002982b9800a6080e0029839b800a6099e00298339800a6053a002980ae800a608b2002982ac800a6005200f18193803c60ac600f181a281192019303fb0064c14f4019302d30064c0ee40193006d0064c00ac0611004b80198012e0782004b81718012e1126004b801f8012e009600c9800380326028e00c9821b80326003a00c9802d80326000200c9809680326081600c984438032606ba00c980b68032601e200c980fd8032607f600c981dd8032608de00c98245803260dfa00c98064803ce0d5200f38043803ce08ba00f38209803ce0dd200f383bd80be201e304530078c221c01e303550078c0d6401e303370078c00fc01e301550078c224c01e300070078c006401e3001d0078c016c01e303230078c058c01e300010078c102c01e303630078c0d8401e3035d0078c0c8401e3078f0078c121401e302d70078c0bc401e308770078c01e401e303890078c139401e3012f0078c03b401e3045d0078c104c01e302d90078c1d5c01e304630078c1ccc01e3077b0078c0af401e3079f0078c0f6c01e3066d0078c0a6401e302850078c16ec01e302f50078c134401e304db0078c0a2c01e304c10204403b60f1e00ed80a3803b6086e00ed8449803b6013e00ed800c803b600b600ed8191803b6000200ed8443803b602da00ed8354803b600ee00ed8363803b6042200ed8218803b6015600ed839b803b60ff200da8019c224c0067003f0019c012c006700070019c051c006704370019c00740067009f0019c016c006700010019c221c0067016d0019c146c006702df0019c0b6c006703db0019c0b640067045d0019c1aa40067006b0019c01e4006706e50019c0ebc006700750019c0324006707a70019c01c4006705490019c0ce40067033b0019c0b4c006702d50019c1e3c006704850019c0b5c006700330076c1cdc01db046f0076c0b3401db00110076c024c07250033804f800ce00320033802d800ce0646003380b1800ce110e003380b6800ce01b600338108800ce006600ed818e803b608be00ed80528124201b70147006dc190401b704eb006dc023401b700ab006dc167c08bd00c9800c8032600b600c984438032602da00c9819b8032606b200c981aa8032605e200c983a0803260ec200c98060803260d9200c983a180326059a00c9813e80326073200c9800880326012606508060c027c018300190060c016c018303230060c058c018308870060c05b40183008f0060c0844018300330060c0c740183074b0060c02940921008f80a38023e0c82008f82758023e011a008f80558023e0b3e074a8035c146c00d702df0035c0b6c00d703db0035c0b6400d708930035c006400d708870035c0d8c00d7035d0035c1e7400d707890035c21040a39003f8449800fe000e003f800c800fe003a003f8443800fe02da003f801f801ae05c6006b820d801ae011e006b8060801ae03f6006b816a801ae07f6006b837e801ae00d600c981cc80326048605de8060c023c0183003f0060c001c018301470060c10dc018308930060c00740183009f0060c00640183005b0060c0c8c018300010060c04b4018308870060c1e3c018300c10064c05ac019303390064c0cec019304850064c0b5c019300350064c02a4019300a50064c02ac019300b10064c02cc019303890064c1394019305bd0064c1b1c019300050064c0844019302d30064c0c14019303fb006440306011e00c1801f80306112600c1800380306003200c180a380306003a00c1802d80306064600c180b180306110e00c180b68030601d600c184178030610ee00c181c480306042200c180608036e10ba00db81218036e07f6006a8060c051c018304370060c224c0183009f0060c016c018303230060c058c018300010060c04b4018308870060c05b4018306fd0060c0fec0183053d0060c0b4c018307370060c20ec018303a70060c0c6c018302cb0060c218c0d95008f801f8023e05c6008f84498023e003a008f80038023e013e008f800c8023e00b6008f81918023e110e008f81ac8023e06aa008f80238023e03f6008f81fd8023e0dfa008f80358023e0126008f81218023e011e00c18177803060e6a00c1818e803060d9200c18052803060b3e074a8035c224c00d700070035c006400d7001d0035c016c00d7009f0035c00fc00d706fd0035c040c00d701470035c10dc00d703230035c000400d7012d0035c221c00d7016d0035c0e4c00d704ed0035c190400d702110035c029400d700ab0035c02c400d706a90035c0c140191) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d81c880076004a001d839b811b2002308930008c001c002300570008c00c4002303c10008c0b8c002301490008c0894002300010008c221c002303630008c0d840023035d0008c05b4002303370008c0d6c002303550008c114c0023072f0008c1f1c002303a30008c1df40023002d0008c1f74002307650008c103c002308390008c07ec002300650008c0b6c002300dd0008c038c002303db0008c0b640023045d0008c1294002306a90008c00ec002304190008c1e24002307570008c1dec002308710008c16ec0cd9000780008001e1126000784438001e06c60007800e8001e00b60007800380046028e0011804f80046086e0011801480046067a0011819f800460682001181a180046021a) (ReplayFast.packedGroup 2 0xce110e003381a9800ce090a003383c7800ce06ae0033816b800ce066a00338178800ce0e5600338000800ce1126003381b1800ce06c2003381ae800ce106e0033820c800ce062e0033822b800ce0f9a003383ae800ce091e089e8014c017c0cb9001d83c78007605e2))))
def a14 : List (Nat × Nat) := [(3,0x19e0480110080024011), (8,0xe106781c007c02e0110080024011), (14,0x1c0cce617e07f03e010007d032017809e03e), (20,0xb001fc0f206102f0140092011), (25,0x703078838019e0c8030017807c02e011008003c011), (53,0x19c819e06e02800f805e022010007802200b), (71,0x3a002000fa07903881b80a003e01800bc05400e), (96,0xe8007d03c81c409e03e017808002200b), (109,0xe8470304001f40f207103701900a003e01800bc05400e), (118,0x7032aa03f80fa07903880f805e022010004401a009)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8870011c05b4004704a50011c008c016b05dd005ac0b54016b0337005ac0d64016b02f1005ac1d04016b0089005ac1d6c016b00a9005ac0294016b00b1005a4008e044a002380008008e0d52002384498008e094a002380fd8008e06460023820d8008e00ae002384438008e02da002384288008e0e9e0023819b8008e0676002383648008e05aa0023816b8008e00be002382708008e00fe0023803d8008e017a00238011801b2018f007d0063c0024018f03230063c224c018f00070063c015c018f00310063c0f04018f00010063c221c018f016d0063c1e3c018f02f10063c1cb4018f07270063c0cdc018f033b0063c03a4018f02d70063c0224018f009d0063c1774018f04ef0063c0b4c018f00a90063c0294018f00b10063c00cc016b0893005ac015c016b0225005ac0004016b06a9005ac00ec00d9009d80448027602c6009d811180276110e009d80b68027608ce009d837b802760e6e009d802f8027604f2009d813d8027609c2009d805e8142200fb0009003ec0c8c00fb0893003ec001c00fb0057003ec00c400fb02e3003ec106c00fb0223003ec000400fb0887003ec05b400fb009d003ec00cc00fb04a5003ec004400fb05dd003ec029400fb00d9003ec1f9c00fb05b7003ec13bc00fb059b003ec16a400fb02d5003ec09bc00fb0089003ec1d2c00fb0359003ec0b5c0d910033802b800ce06c6003381b0800ce06ba003380b6800ce08ba0033816c800ce07b60033816d800ce0f3200338207800ce0c0a00338394800ce08ae00338217800ce082600338142800ce0e6202bc8008c0c8c002308930008c015c002302250008c0004002304a50008c1aa4002305cf0008c01b4002304e50008c083c0023013d0008c08e40bb50009844980026000e0009802b80026006200098171800260836000981e080026110e0009800880026001200338016800ce00a200338403800ce066a0033817881e3a001308870004c002400670033003ec010400fb03a3003ec0d4c0ec10041819a80106067207648019c0024006708930019c001c006700570019c00c4006702e30019c106c006700110019c00cc008302d50020c07ec008303c10020c221c008303610020c0d740083016d0020c010400fb045d003ec0b6400fb03db003ec0b6c00fb075d003ec1e6400fb02df003ec103c00fb000b003ec1ca400fb0457003ec1f3400fb042f003ec123c00fb03ff003ec050400fb032d003ec14ac00fb0627003ec08d40a210041844980106094a004184498010600ae00418112801060002004184438010606c2004181ae8010602da00418354801060082007d819a801f60676007d83c2801f600be007d8270801f600fe007d803d801f600fa00b5805e802d6004600b58036802d606ee00b58198802d60eba00b58366802d6062e00b58006802d600d200b583ab802d6027205028036c224c00db00570036c089400db00010036c221c00db035d0036c21140b9900418112801060002004183548010611260041802b801060292004184438010606c6004181b08010606ba004180b6801060746004181ab801060e820041802f8010609c20041803f8010600f60041805e8010600460041841b8010608320041818b801060eda004183ae801060fae01b48011c221c0047016d0011c1374004703150011c083c004700230020c13a4008304b30020c0aec008303750020c08e400830259027b400261126000980038002600ae000980188002605c6000980198002603f600098237800260836000980088002605aa000981e0800260002000984438002606c6000981ae8002602da00098004801060082006d8025801b601ca006d840b801b60b66006d8099801b6002e006d8252801b605da006d8209801b601f2006d839880af2009703c10025c0b8c0097016d0025c13cc009704ff0025c012c00db07650036c0bbc00db03570036c1b2400db07350036c167400db00b50036c1d2c00db00c7015d4012e0782004b81718012e02da004b81a98012e06f2004b83ee8012e0f36004b83c28012e053a004b805a8012e0e8e004b806380aea0083016b0020c1f24008303530020400261126000980038002600ae000980188002605c60009820d800260022000980198002605aa000980fd800260782000984438002602da000980048012e007e004b80728012e079e004b82d980aea007f016b001fc0f04007f02e3001fc05b4007f00c5001fc0194007f035703ee400261126000980038002600ae000980188002605c60009823780026110e000981b08002606ba00098158800260f92000983b48002606ae000983648002605ae000980148002600f600098004800fe08ba003f816c800fe07b6003f83ae800fe0f32003f800581392001300070004c224c001300570004c00c4001302e30004c1da4001306c90004c221c0013046f0004c1f24001303570004c0b5c001300290004c01ec001301490004c0004001303630004c0d840013035d0004c0024007f0837001fc1064007f0317001fc1db4007f075d001fc1f5c080d000980038002611260009802b80026006200098171800260ed20009836480026110e00098237800260f92000981ab8002605ae000980148002600f60009803f8002600be000981118002601420009815a8002606160009800080026025a0009811280026061a000981588002602d6000981e080026026a000980b680026027a0009826e80026062a000981f5800260012003f831c800fe041e003f82b3800fe06ea003f8259800fe016a003f811c8194a006700110019c224c006700070019c015c006700310019c0f04006702e30019c0524006702230019c0894006700010019c221c0067035d0019c05b40067078f0019c1df4006703350019c0d5c006703530019c0bc4006702d70019c12140067001d0019c0374006700d90019c038c006700e50019c00a4006702d30019c11bc006707370019c11b400670033001fc005c007f03b1001fc1e64007f03db001fc0b64007f045d001fc00ec0d51) (ReplayFast.packedGroup 3 0x4f81788013e066e004f819d8013e05ae004f80448013e09de004f80528013e00da004f80388013e05a603ba8008c224c002302b90008c0c8c002300570008c221c0023016d0008c201c002300110027c0d64009f00a50027c0b5c009f008902774008e0012002381918008e1126002380038008e00ae002380188008e05c60023820d8008e0782002380008008e110e002381ae8008e00fa002380638008e0046004f822e8013e0066004f816c8013e0562004f8027802d610a200b583a7802d607b600b5819b802d6067600b58364802d60f3200b5816a802d605ae00b58005802d6011600b5802f802d60b1e04e48011c07ec0047046f0011c0c8c004701630011c106c004708930011c015c0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x570004c0004001308870004c05b4001300310004c0b8c001303c10004c106c001300090011c0c8c004700230027c0ae4009f00330027c0044009f078f0027c07ec009f00510027c0eec009f048b0027c0cdc009f03590027c01b4009f07410027c0294009f008902774004611260011815c8004606460011802b80046110e001180b6800460022) (ReplayFast.packedGroup 0 0x1308930004c001c0013))))
def a15 : List (Nat × Nat) := [(4,0x33c07c02e0110080024011), (8,0x1dacd8a55406781c40be0490170088040011), (25,0x2aa840419e08703881b809e0490170088024011), (31,0x1bb8ce617e08081fc0fa070037017809e03e), (32,0x8083fc0f8070), (37,0xddc6730bf04040fe07c03801b80bc03e), (54,0xaa8110067812406002e011008003c011), (78,0x1c0cd8a0e003c81c40de05e028013c092020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd81ae80036001a000f8007800ce0066004b80258013e009e006d8020801b600da007381c4801ce0f9e00738272801ce0a2e00738039801de0062007781e0801de0a360077816f801de05b6007781ed801de05b20077822e801de0c6600778354801de0f3a007783718035200e7021f0039c089400e7040b0039c221c00e703630039c0d7400e7007f0039c020400e700830039c13ac00e706c70039c0efc00e702110039c117400e703510039c09dc00e703070039c0b6400e702f50039c08ec00e7079f0039c191c07f1006d8449801b60012006d800c801b6064a006d8003801b600ae006d8112801b60002006d8013801b6006e006d803d801b60062006d81e0801b60a36006d816f801b605b6006d81ed801b60d8a006d816c801b600d6006d822e81aa2006301fb0018c0b9c00630031016a4013e1126004f80038013e0012004f80068013e001e004f80198013e0096004f80fd8013e0032004f81928013e00ae004f810f8013e044a004f80008013e025a004f82058013e110e004f81b18013e06ba004f80b68013e0746004f805b8013e06a6004f81e08013e0e7e004f81d98013e0c32004f81f08013e0062004f82c18013e00fe004f803d8013e0102004f81a88013e0716004f810a8013e0f9e004f813b8013e0d52004f81838013e08ba004f811d8013e05b2004f817a8013e0c8e004f83cf8104a009700190025c0c94009700570025c221c0097016d0025c1d440097003f0025c09e40097027b0025c0f14009702d50025c012c009f005f0027c1384009f007b0027c02f4009f04e50027c08e40a11004b83a88012e007e004b80258013e066a004f819d807da009706e70025c0d5c03f1003f839c800fe0e86003f819a80bc20067000f0019c07ec0067000d0019c224c006700090019c0064006700070019c015c006708870019c05b40067016b0019c028c006700b70019c0b8c006703c10019c106c006702d50019c205c0023003f00254003e001a000f84498003e0012000f800c8003e064a000f80038003e00ae000f810f8003e044a000f80008003e025a000f82058003e110e000f81b18003e06ba000f80b68003e0f1e000f83be8003e066a000f81ab8003e06a6000f81788003e090a000f80518003e016e000f80128003e01ba000f806c8003e01be000f80718003e00ee000f83188003e0712000f83e78003e0a2e000f832f8003e08ba000f81a88003e04ee000f81098003e05b2000f817a8003e060e000f83cf8003e0476000f832380fe2001b08930006c0024001b00190006c0c94001b00070006c015c001b021f0006c0894001b00010006c04b4001b040b0006c221c001b03630006c0d74001b016d0006c0cdc001b035b0006c0d64001b03550006c025c001b06e70006c0e8c001b07650006c0314001b00dd0006c0364001b00df0006c038c001b00770006c18c4001b03890006c1f3c001b05170006c197c001b045d0006c0d44001b02770006c084c001b02d90006c0bd4001b03070006c1e7c001b023b0006c191c07f10009844980026000e0009802b800260002000984438002606c2000981ae8002602da000980048003606de000d801080036014e000d8171800360782000d820d80036001a000f815c8003e001e00118019800460022004f83c78013e03f6004f80288013e0776004f819b8013e06b2004f83e38013e00da004f80f68013e014a004f8044813ba001f03610007c0084001f02e30007c106c001f03c10007c0124001f005d002840036110e000d81b0800360012000d80108003605c6000d820d800360782000d81b1800361126000d806880036014e000d81b78003606da000d80038003600ae000d80a4800360446000d8112800360002000d80968003606ba000d80b680036009e000d80b18003600e6000d80fd8003608de000d803e8003605aa000d8423800360bba000d819c800360676000d81e5800360136000d804c800360e9e000d8186800360d92000d81778003605ae000d8018800360112000d802f8003600fe000d803d80036017a000d80598003609ee000d8283800360b4a000d827880036041e000d800780036001a00b58065802d6019e00b58366802d60b2a00b5826f802d604b202ba803ec221c00fb0361003ec002400fb0021003ec0b8c00fb0073003ec07ec00fb046f003ec013c00fb0163003ec0d8c00fb0893003ec034400fb00a7003ec0dbc00fb0007003ec015c00fb0225003ec000400fb035d003ec05b400fb0337003ec0d6400fb07c7003ec214400fb02f1003ec07b400fb0033003ec022400fb06a9003ec1d6c00fb00a5003ec02c400fb05cf003ec145c00fb021302c1401ce009e00738443801ce06c200738004801ce0042007381e0801ce06c600738449801ce01a200738053801ce06de00738003801ce00ae00738112801ce0002007380b6801ce0f1e00738178801ce066e0073819d801ce05ae00738044801ce013a00738019801ce09de00738354801ce014a00738058801ce0b9e0073828b801ce042605828027c221c009f03610027c0024009f00210027c0b8c009f041b0027c0f04009f03630027c224c009f00d10027c0dbc009f00070027c015c009f00010027c0d74009f00490027c0174009f01fb0027c0b54009f00230027c00c4009f007b0027c1394009f000b0027c1e64009f03db0027c0b64009f045d0027c102c009f08930027c0dbc009f00570027c221c009f03610027c0084009f03c10027c0124009f01fb0027c0b8c009f041b0027c0004009f005d0027c0b54009f00230027c00c4009f007b0027c1f3c009f035d0027c1394009f000b0027c1e64009f06eb0027c04bc009f007f0027c0894009f03630027c0c84009f06a90027c1734009f07d70027c01b4009f020f0027c0d1c009f04df0027c1c04009f01370027c103c009f02e10027c1124009f02d10027c0b74009f03ff0027c0404009f02bf0027c1074105100318443800c602da003182d9800c6079e02ba8011c029c004700410011c01cc0745) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd81b18003602da000d80068012e067a004b819f8012e0682004b81a18012e021a004b818b8012e0826004b816d8012e0d52004b816f8012e0a36004b81718012e0782004b80078012e0066004b80258013e066a004f80208013e0efa004f80dc8013e0062004f830c8013e07c2004f803d8013e0b06004f810980e22009708870025c003c009700190025c0c94009700570025c05b4009702f10025c0e8c009701c10025c1e3c009703530025c1864009703e10025c1cfc009705830025c00c4009702130025c01ec063900338419800ce066a00b88007c0cdc001f035b01d1400361126000d8004800360032000d819280036000e000d802b80036044a000d800080036025a000d809a80036110e) (ReplayFast.packedGroup 2 0x4f84498013e0572004f80048013e000e004f802b8013e02d6004f84038013e078200b68025c0034009700090025c224c009700070025c015c009708870025c0d6c0097002d004b400361126000d8004800360032000d819280036000e000d802b80036044a000d800080036110e))))
def a16 : List (Nat × Nat) := [(4,0x19e02e0110080024011), (6,0x33c0e005e0110080024011), (7,0x8083840fc070), (8,0xddc6730bf04040fe070037017809e03e), (17,0x40419e07c03800fc05c022), (24,0x70236285801c007d028013c092020), (25,0x69b08081bc09e02f), (31,0x74108081f80e4070), (37,0x70833c0e003e0110080024011), (39,0xe006781fc0be03e0110080024011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2be8029c224c00a7009f0029c006400a703250029c015c00a700010029c221c00a7035d0029c05b400a703210029c0cdc00a703590029c071c00a700890029c13bc00a700a50029c02ac00a703890029c1f3c00a704e50029c084400a701a90029c08dc00a704b50029c03d400a705ed0029c050400a70165015f4013e0096004f80aa8013e1126004f80048013e001a004f804f8013e0032004f81928013e000e004f802b8013e0442004f81128013e0002004f80968013e0816004f84438013e06c6004f81ae8013e02da004f80298013e009e006b8393801ae0672006b819d801ae006e006b81c4801ae0f9e006b8272801ae0b56006b8055801ae0b7a006b8363801ae0422006b822e801ae05b2006b817a801ae07b6006b83cf801ae05b6006b81fc801ae05be006b81d7801ae00ea006b8038801ae0a36006b8184801ae05a6006b823780b8a006f009f001bc0064006f0325001bc015c006f0149001bc0d84006f035f001bc05b4006f0321001bc00dc00d700a50035c16f400d702c50035c16dc00d704ef0035c050c00d701410035c057c00d702730035c056c00d700890035c021400d7008b0035c0b5c00d707350035c1d2c00d705b10035c1d0c00d701d90035c073c00d704cf0035c130400d706650035c1a8400d7027f0035c0a0c0abd005380258014e001a005384498014e00120053800c8014e064a005380038014e0446005381128014e0002005380968014e0816005384438014e06c6005381ae8014e02da0053819b8014e06b2005381aa8014e00a6006b8171801ae0782006b82b7801ae00d600738178801ce0e820073839f801ce0a8e00738364801ce018200738354801ce010e0073822e801ce0826007383e7801ce05b2007383cf80bd200d7004b0035c221c00d703370035c001c00d702230035c224c00d700530035c0f0400d7056f0035c0d5400d703590035c003400d701630035c002400d700190035c0c9400d700570035c102c00d703630035c0d7400d7048b0035c07ec00d7078f0035c121400d708770035c0b5c00d703890035c1f3c00d704e50035c03b400d7045d0035c104c00d702d90035c1e7c05e9005384438014e06b20053819b8014e0096005384498014e0012005380068014e013e0053800c8014e064a005380038014e00ae005381128014e0002005380b68014e0a360053816f8014e05b6005381ed8014e05b20053822e8014e0d52005380358014e00f2005383a08014e0112005382778014e014a005380558014e07120053836381392009708930025c00240097000d0025c027c009700190025c0c94009700070025c015c009702250025c0004009708870025c0d8c009703610025c0d740097016d0025c0c840097004b0029c0cf400a7033f0029c0d0400a703430029c043400a703170029c104c00a702db0029c1aa400a702df0029c146c00a703ff0029c0b8c00a700730029c13bc00a705ab0029c056c00a700890029c021400a702330029c022c00a704e50029c102400a70053003bc040400ef05e7003bc130400ef074b003bc0a0400ef06c9003bc0afc00ef02f1003bc047c05ad0073800c801ce064a0073802b801ce014a00738058801ce071200738272801ce042603be8025c224c009700090025c00340097009f0025c001c009700190025c1774009703250025c015c0097021f0025c0894009700010025c04b40097040b0025c221c009703630025c0d740097016d0025c012c00e702e30039c01dc00e702d30039c11bc00e70073003ec0e2400fb07cf003ec139400fb0517003ec16ac00fb00a9003ec02ac00fb00b1003ec16f400fb06c7003ec0efc00fb0211003ec0fbc00fb045d003ec0d4400fb0307003ec0b6400fb02f5003ec08ec00fb079f003ec191c07f100778025801de078200778171801de112600778004801de001a0077804f801de003200778192801de000e0077802b801de043e00778111801de044a00778000801de025a00778205801de110e007781b1801de06ba007780b6801de066e007781ac801de06aa0077803b801f605e2007d83a0801f60e7e007d82a3801f60d92007d8044801f6011e007d8039801f60182007d8277801f60f9e007d8272801f60a2e007d8354801f6060e007d8054801f60162007d81f7801f608ba007d81df801f605b2007d817a801f606a2007d811d801f60f3e007d832380fe200ef004b003bc0f0400ef02e3003bc224c00ef0009003bc003400ef009f003bc006400ef0325003bc001c00ef0057003bc088c00ef0225003bc000400ef012d003bc221c00ef016d003bc01b400ef01fb003bc11bc00ef0073003bc0e2400ef04e5003bc145c00ef05ab003bc02ac00ef00e7003bc02c400ef064b003bc16f400ef05b9003bc16a400ef0211003bc18f406190073804f801ce003200738192801ce00ae0073801b801ce00a600738052801ce010e007382de801ce09de0073810a80ef200db08870036c0d5400db03590036c0cdc00db009f0036c058c00db00190036c0c9400db00570036c05b400db078f0036c21dc00db04850036c009400db04e50036c039c0b55004b84498012e0012004b80068012e013e004b800c8012e000e004b802b8012e044a004b80008012e026a004b828d8012e05be004b816d8012e07b6004b816c8012e08ba004b83548012e00d6004b837180352001b00090006c001c001b02230006c224c001b08870006c0d8c001b000d0025c012c00db033d0036c0cfc00db03410036c0d0c00db000f0036c043400db03170036c0b6c00db02df0036c146c00db03c10036c00b400db03350036c208c0381004b84498012e001a004b815c8012e0012004b80038012e00ae004b81128012e0002004b84438012e0096006d8027801b6066a006d8016801b6007a006d828d801b600d6006d816f801b60d52006d816d801b608ba006d81ed80b62009f004f0036c224c00db02b90036c002400db00070036c015c00db02f10036c02dc00db078f0036c0b8c00db03c10036c01440835) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd817180036000a08008004c0d840013035d0004c0d6c001307c700c94001e0002000784498001e110e000781b18001e06ba000780b68001e06420007800380026044a000980a48002600ae0009800480036064a000d800c80036001a004b80b18012e013e004b80258013e009e005381b68014e067a0053819f8014e0682005381a18014e021a0053818b8014e07f2005382098014e05b6005383548014e05be0053828d8014e07fe005381718014e07820053820d8014e00a6006b8421801ae00a2006b819d801ae0f1e006b816b801ae0112006b8277801ae014a006b8055801ae0712006b83e7801ae09ca006b8108801ae05e6006b811b801ae096a006b807a801ae0bda006b80a0801ae02ca) (ReplayFast.packedGroup 2 0x9702b10025c092c0097024f0025c0934009708870025c0d8c009700270025c01ec009707af0025c0034009701970025c0e8c0097074d00c340036110e000d83e4800360142000d815a800360ed2000d81ab8003606a6000d83a18003605ae000d8177800360006))))
def a17 : List (Nat × Nat) := [(3,0xcf0110080024011), (4,0x4041c20cf04381c005c013), (6,0xb0038019e07f03901bc0bc05a02b014009e04801f00b8040011), (27,0x11108083f01f00ee06f021c0e204f02480f805e011), (37,0x4441fc0e006781c00de05e028013c09003e0170080026011), (54,0x703339838419e07f038817809e04901f00bc040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d30033c1e3c00cf04850033c0b5c00cf00550033c017c00cf00890033c13bc00cf00b30033c164c00cf04e30033c002c00cf00690033c1e640f39004f81578013e0572004f84438013e06ba004f80b68013e00e2004f83d78013e0322004f80d08013e0152004f83b68013e0b62018a8022c0554008b03630022c0d84008b035d0022c0cdc008b04530022c1f1c008b040f0022c0b84008b01970022c0b6c008b051b0022c01e4008b03170022c1e74008b07890022c1d5c008b077b0022c21c4008b08590022c19b4008b014902dd400361126000d80048003600b6000d819180036000e000d80fe800360002000d84438003606c6000d81ae8003602da000d800680116008a004f819c8013e0676004f80278019e00a60067828d8019e05c6006781e08019e079a006780fd8019e05a6006783c78019e090a0067816b8019e00aa0067802f8019e013a006783008019e0bc2006780448019e0b2204e0802ac14ec00ab0859002ac1bf400ab06cd002ac019c0ba50053816f8014e05c20053816d8014e0dde03168027c016c009f03230027c093c009f07370027c086c009f08870027c05b4009f00170027c1374009f00270027c01fc009f00a90027c014c009f05190027c146c009f02e30027c0f34009f01fb0027c0b4c009f078f0027c119c009f04850027c1774009f0005016b4011611260045800080116000e0045800480116001a0045802d801160646004580b180116049e0045839b8011603fa0045809a80116110e004581b18011606c2004580b680116009e00458022801560a360055817180156079a005583a4801561072005580fd8015605a6005583c780156107600558213801560b12005580a98015600aa006b802f801ae046a006b816b801ae0b16006b81bc801ae01ce006b824e801ae07fa006b83d1801ae0e660418802ac14ec00ab024b002ac0d8c00ab0361002ac0d7c00ab035d002ac216400ab0659002ac1bf400ab079d002ac1b3400ab0397002ac11a400ab02db002ac051400ab077b002ac0a3400ab040f002ac1a6400ab07a3002ac19ac0985004f81918013e02c6004f81258013e0436004f81268013e110e004f80b68013e002e004f826e8013e004e004f80548013e01ba004f80298013e0a32004f83d58013e0782051a8006c0874001b021b0006c221c001b03630006c0d84001b035d0006c05b4001b03370006c0d64001b03550006c1f1c001b040f0006c0b84001b01970006c0654001b02db0006c146c001b00550006c0374001b00e10006c0f5c001b05c30006c1e2407f9000980038002600020009844980026110e000981b0800260012000d802b8003600d6000d802780036001a00738010801ce014e007383a480b8a00d703630035c0d8400d7035d0035c055400d700590035c1c9c00d703350035c064c00d7003d0035c115c00d705c700c04016603fa005983d380166008a0059828d8016605c6005981e080166100e0748802bc016400af02c9002bc0b4c0799000d800380036009e000d8443800360002000d800480036049e000d839b8003603fa000d84498003606c6000d80b680036001a005781118015e02920057802b801ae008a006b828d801ae05c6006b81e6801ae0e92006b80fd801ae05a6006b83be801ae08da006b81ab801ae06a6006b841b801ae0306006b8242801ae0052006b80728031200af0149002bc088c00af021b002bc221c00af016d002bc005c00af04dd002bc009c00af00dd002bc014c00af051b002bc0b8c00af0821002bc0f3400af0357002bc0d4c00af01fb002bc00740909004f83608013e110e004f81b18013e06c2004f81ae8013e0e5a004f83938013e066a004f819d8013e0326004f82ab8013e08ae004f83b78013e0f9a004f82178013e0b8e004f80c48013e0332004f80a08013e0302004f8194817a2001b000d0027c221c009f00010027c001c009f00090027c14ec009f024b0027c07f4009f08930027c0d84009f035d0027c013c00af0133002bc005c00af0045002bc146c00af02e3002bc196400af06fd002bc0f3400af0749002bc0e5c00af01fb002bc012c00af0779002bc1e3c00af077d002bc039400af07a3002bc0d4c00af049d01fe4013e110e004f80008013e000e004f80048013e0a76004f80fe8013e1126004f81b08013e06ba004f80278015e00ae006b8022801ae0a36006b842c801ae0dfa006b83ce801ae0026006b83ae813a200af053b002bc092c00af021b002bc137400af007f002bc014c00af051b002bc0b8c00af0659002bc012c0799005384438014e06c2005381ae8014e05be005381708014e0e520053822b8014e0eda005383b78014e0f9a005382178014e05ba005383ef8014e028200538196817a2009f053b0027c092c009f01fd0027c221c009f00270027c01ec009f07af0027c0114009f051b0027c0b8c009f06590027c0f34009708870025c07ec009702d30025c1df4009708bd0025c0d4c0909004581b18011606ba0045816f8011605c20045816d801160ece03168006c001c001b06c10006c07f4001b08930006c221c001b03630006c0d84001b035d0006c0584001b02b10006c0034008b072d0022c0cd4008b033b0022c0104008b077d0022c064c008b05570022c07ec008b04570022c1db4008b076f0022c1e8c008b07cd0022c171c008b04870022c0634008b01890022c066c008b01990022c0604008b02d90022c0cc4008b032900ed40036110e000d800080036000e000d8004800361126000d81b18003606ba000d802580036001a004580cb801160e92004581d1801160eda004583a680116059a004580c7801160afa01868006c224c001b02b10006c221c001b00010006c001c001b00090006c14ec001b024b0006c093c001b024d0006c0d74001b07c90006c0284001b02b50006c1da4001b000d0022c0d5c008b03530022c1d0c008b007f0022c0b5c008b02ef0022c1ebc008b00030022c0b8c008b08590022c1964008b06fd0022c2004008b06cd0022c00540089) (ReplayFast.packedGroup 3 0x21000bc0b8c002f0749000bc0cec002f03cd000bc07ec002f078f000bc0b5c002f0337000bc0b4c002f0339000bc1214002f03c1000bc224c002f0009000bc016c002f0323000bc0d74002f016d000bc005c008b00550022c017c008b009d0022c0224008b04e10022c02cc09dd0017802d8005e06460017810c8005e04360017800b8011609be004580138011600fe0045827280116084e0045811b80012001b08930006c0024001b005b0006c0c8c001b00070006c1b04001b01fd0006c0004001b08870006c0d8c001b035d0006c05b4001b000d0022c0ae4008b004d0022c0114009f00590027c0ce4009f033b0027c013c00a700530033c146c00cf02e30033c0f0400cf03cd0033c014400cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780538005e05c6001781e68005e0e92001780fd8005e066e0017819c8005e0676001783c78005e090a001781698005e05ae0017800b801160572004580268011600e20045802a8011600be004580448011609de00458059801160b260045827180116001600458034801160f32079c800bc221c002f000d000bc029c002f0007000bc0d84002f) (ReplayFast.packedGroup 1 0x26000e0009844980026110e000981b08002606ba000980b6800260012000d81918003600b6000d80068005e0042))))
def a18 : List (Nat × Nat) := [(4,0xcf0170088040011), (37,0x1bbcce616007003240e005e02b014009e020), (43,0xe0028813c026011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37d001cc0d2c0073076b001cc14cc10e5002784438009e06c6002781ad8009e06b2002781aa8009e001e002780168009e0302002783c28009e0eca002783c58009e0e660898800bc224c002f000d000bc0c64002f02b9000bc0024002f0019000bc0c94002f0007000bc1b04002f024f000bc07fc002f0001000bc04b4002f0887000bc05b4002f0079000bc01c4002f07af000bc1b64002f0027000bc00e4002f00a9000bc1394002f04eb000bc005c008b03350022c0cdc008b03390022c00f4008b02d50022c0684008b01030022c16ac008b009501da4005e00f20017818c8005e0572001780b68005e0f4e001781788005e06b6001780078005e0e8607d48006c224c001b00090006c0064001b00070006c14ec001b08870006c0d8c001b000d000bc027c002f00170022c0cf4008b033f0022c0d04008b03430022c0434008b01870022c0c5c008b03370022c0b6c008b017f0022c0b7c008b05dd0022c0154008b06fd028d4005e1126001780048005e001a0017804f8005e0032001781928005e000e0017829d8005e043a0017810c8005e0002001784438005e002e0045802280166066e005980298016605c6005981e68016605a60059802a801660bba06fc802ac016c00ab0019002ac221c00ab016d002ac0e6400ab05df002ac090c0bdd005383938014e0e5a005384438014e06c6005381ae8014e02da0053828d8014e05be0053816d8014e07b60053818b8014e0f3a005383c48014e10e2005383ab8014e0f16005383bd8014e0a3a005381798014e0a3e005384268014e06fa005381a58014e095a005382978014e02ca04f48022c005c008b08930022c0024008b000d0022c027c008b01630022c0064008b03250022c001c008b06c10022c0004008b08870022c0d8c008b035d0022c011400a7004f0029c171400a701a30029c0b5400a7017f0029c21dc00a707310029c118c00a702bd0029c1f3c00a700ef00b84013e02c6004f80048013e000e004f829d8013e1126004f80278014e05c60053837e8014e10ba03cc8027c058c009f00090027c001c009f024b0027c0914009f024d0027c0004009f08930027c221c009f03630027c0d84009f035f0027c0d74009f016d0027c146c009f02df0027c0b6c009f03db0027c0c5c009f079d0027c1e24009f02d90027c1e2c009f05510027c1474009f02cd0027c100c009f07490027c21ec107d0045800b80116001a0045800480116000e004580008011611260045844380116008a004f80a48013e008e004f816d8013e05be004f828d8013e05c6004f81e68013e0e92004f8036807ea008f072f0023c114c008f03630023c0d74008f03170023c1e24008f08710023c1d5c008f077b0023c16ec0cd9004584438011606aa004581ac80116093e004580068011600120045800380116008a004781718011e008e004f80fd80f32008b00170022c0034008b01630022c0024008b03250022c051c008b00070022c092c008b024d0022c224c008b08870022c0d8c008b035f0022c0d74008b016d0022c0c84008b051b0022c0b7c008b02db0022c0f6c008b03170022c1e74008b07890022c21c4008b078b0022c1dec008b05510022c14fc008b051d0022c0bcc008b04a30022c147c008b02cd0022c0df4008b034b0022c1314008b03cd0022c1d24008b05390022c14d4008b05e50022c1f9403f5001784498005e0012001780068005e013e0017802d8005e0032001781928005e000e001781228005e049e001780fe8005e0436001784438005e02da001781e38005e0db2001780138005e0072001780548005e0206001782728005e0b7a001783fc8005e0b6e001782778005e0b56001781398005e04d2030e8006c0024001b00070006c221c001b03630006c0034002f033d000bc0cfc002f0341000bc0d0c002f010d000bc0604002f033500c3400360012000d8003800360496000d8000800361126000d84438003606c6000d81ae8003602da000d80068005e00ae0017800b80116008a004f83968013e066a004f83be8013e033e004f80c08013e03f6004f82318013e0ef6004f815e8013e079a004f82438013e072e004f80778013e0c1a02cc8022c224c008b00070022c0024008b00170022c0034008b00570022c0c94008b024f0022c0004008b08870022c05b4008b00450027c0b8c009f00330027c0f34009f07490027c07ec009f02d30027c1e3c009f077d0027c0d5c009f03530027c0b5c009f04850027c0094009f00e50027c00a40009004584438011606c6004581ae8011602da0045828d8011605be0045816d8011607b60045818b801160f3a004583c4801160eae004583988011608c6004583c5801160ef6004582bf8011610e20045828e801160cda0045814d801160a3e004581798011606fa004583b58011606960045839c8011607460045829c81e92002f000d000bc015c002f0019000bc0c94002f021b000bc221c002f016d000bc0f1c002f0027000bc01fc002f0389000bc1394002f00170022c0cd4008b077d0022c067c008b01fb0022c0f340c250017800c8005e064a001780068005e00ae0017810d8005e078e001780138005e09ca001781c48005e01ba0017803f8005e0072001781278005e0e6e001781258005e048a0017810c8005e049a001784438005e02da0017800b8011606ae004581a980116008a004f83098013e09c2004f82c48013e0806004f80198013e0e92004f83c88013e0ad2004f81ee8013e034a004f80d38013e019a004f805d818d2008b021b0022c0f1c008b00390022c093c008b07370022c1b04008b02190022c221c008b016d0022c068c008b019d0022c0b54008b01a10022c028c008b04510022c19340be1001784438005e06c2001780cf8005e0f9603a28006c1b04001b021d0006c093c001b021b0006c221c001b03630006c05b4001b035b0006c0d64001b03550006c003c001b07390006c155c001b07650006c0244001b00dd0006c0384001b03d70006c170c001b01810006c1ccc0335) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x39000ac0b8c002b06fd000ac2164002b0659000ac0f34002b0749000ac089c002b0397000ac11a4002b079d000ac042c002b01fb000ac1e04002b0113000ac0b6c002b0877000ac1214002b0183000ac0e24002b04e5000ac024c002b00db000ac04c4002b0015002ac04bc00ab04ed002ac050c00ab0407002ac12f400ab00ad002ac133c00ab038f002ac19cc00ab013f002ac0a7400ab04ab002ac03f400ab040d002ac0d3400ab034f027c400e604960039810e800e604320039810d800e6049a00398443800e606c6003981ae800e602da0039828d800e605be0039816d800e607b60039818b800e60f3a003983c4800e610e2003983c5800e60aa20039828e800e605e60039828f800e6059a003981be800e60696003983a4800e60a5e00398298800e609ea0039806b813f2004f00170013c0034004f00090013c0c94004f00070013c0004004f08930013c221c004f03630013c009c00730045001cc146c00730039002ac0b7c00ab0149002ac0b6c00ab0317002ac20dc00ab03a3002ac01bc033d004581718011607820045840381d2200730893001cc001c00730009001cc0c940073000d001cc005c00730027001cc055400730001001cc221c00730363001cc0d740073016d001cc146c007302df001cc0b6c007303db001cc0c5c0073079d001cc1e2400730871001cc0b6400730757001cc118c0073078b001cc1dec0073057f001cc1474007302f3001cc19b40073029b001cc147c0073) (ReplayFast.packedGroup 2 0x2b0453000ac221c002b0355000ac0d64002b0157000ac009c002b0163000ac005c002b0893000ac0034002b0319000ac0ae4002b0009000ac0064002b0325000ac001c002b024f000ac1cdc002b053b000ac092c002b021d000ac085c002b0001000ac0d8c002b0361000ac0d7c002b035d000ac05b4002b))))
def a19 : List (Nat × Nat) := [(6,0xcf02f0088040011), (10,0x7f038419e04801f0088040011), (11,0x19e03e011008003e011), (19,0x3f819e07001f0088040011), (34,0xce60fe070017c09e013), (35,0x2e804041c20cf064021c04401e), (39,0x1fc0e006781c409003e011008003c011), (41,0x19c81fe0cf04380f8064030011008003c016)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x27808080afa002f0893000bc0034002f0007000bc1b04002f0887000bc0024002f0015000bc0cfc002f033d000bc0d8c002f0341000bc0d0c002f010d000bc061c002f0337000bc0c5c002f02db000bc0b7c002f051b000bc0f04002f0051000bc0ce4002f0185000bc0cd4002f0181000bc1c9c002f017d000bc0dac002f0319000bc0ae4002f0155000bc14ec002f024b000bc05b4002f06fd000bc00d4002f0399000bc11a4002f0093000bc034c002f05a3000bc048c002f01670256400561126001580068005606320015815c8005602aa001580048005600320015819280056028e0015800380056049e0015839b800560d820015810e8005604320015800080056110e001581b18005606c2001581ae8005602da0015819080056002e0015800a8009e0e4e0027819a8009e066e0027819c8009e0676002780298009e05c6002781e08009e005a002781e68009e00a2002781698009e0f1e002782428009e05ae00278013800de0446003780a4800de006e0039802f800e6011200398272800e609de00398097800e6001600398055800e6016600398069800e6058a00398271800e6028200398034800e60f3a0039816d800e608120039825f800e6098200398254800e6053a0039822d800e60bfa003981f3800e6011a00398289800e60aba00398399800e6080e0039807e805ea004f08870013c0054004f033b0013c224c004f000d0013c001c004f06c10013c0cdc004f00010013c0864004f021d0013c0024004f03250013c005c004f00530013c0f04004f00510013c1e3c004f02d70013c0ce4004f04850013c0b8c004f03cd0013c0b4c004f03350013c00b4004f016b0013c0c64004f02b90013c0064004f053b0013c092c004f03630013c0d74004f016d0013c0c84004f06fd0013c00d4004f03990013c0e5c004f04690013c0294004f00b30013c138c004f077b0013c1394004f014f0013c0184004f016f0013c04bc004f00f7022440056002e00158006800561126001580048005600320015819280056000e001584438005606c6001581ae8005602da0015801380056002a00398027800e6008a0039828d800e605be0039816d800e607b60039818b800e60f3a003983c4800e610e2003983c5800e60a3a00398179800e60a3e003981be800e606960039829381f3a002b0027000ac058c002b0017000ac224c002b000d000ac0c64002b02b9000ac0024002b0019000ac0c94002b0007000ac0004002b0887000ac0d8c002b0361000ac0d74002b016d000ac0c84002b0359000ac0d54002b0015001cc052400730047001cc0b6c007302df001cc146c007302e3001cc0f3400730749001cc07ec0073078f001cc21dc00730485001cc0b5c007304e5001cc1f3c00730089001cc04bc00730237001cc002c007305ab001cc1024007300ab001cc02bc007300bf001cc0b140073049b001cc15b400730141001cc04340073017d001cc13040073016f001cc12a4007300f5001cc0a7c057d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb80068002e0572000b818c8002e009a000b800a8002e06da000b819e8002e067e000b81a08002e0686000b80868002e02fa000b80c38002e066a000b819b8002e0676000b80c08002e02fe000b80c18002e002e000b802f8002e0112000b82f68002e09de000b80b28002e014a000b82c98002e0f9e000b80058009e02de002780bb8009e01ea) (ReplayFast.packedGroup 1 0x1303330004c0afc00130629028f4001e0002000784498001e110e000781b18001e06ba000780b68001e064200078003800260012000b81928002e0032))))
def a20 : List (Nat × Nat) := [(3,0x678088040011), (4,0x33903f81ec0be05c029812c07f03e81e40dc06101f00c005a01f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1124 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1124 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1124 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1124 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1124 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1124 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1124 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1124 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1124 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1124 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1124 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1124 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1124 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1124 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1124 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1124 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1124 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1124 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1124 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1124 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1124 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1124 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1124 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 63, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1124 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1535) : outRef i%2≠0 → outRef i/2<1124 ∧ newAt (outRef i/2)=i := by
  by_cases he0_12 : i<768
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1535 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1535 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1535 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1535 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1535 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1535 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1535 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1535 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1535 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1535 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1535 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1535 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1535 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1535 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1535 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1535 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1535 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 36, newAt (1088+i.val)<1535 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1124) : newAt i<1535 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
