import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x6a81a9069c8171fed0c142c509e0bfc52d0c503060c04545179428f0a405100a542910b4820e1798254094c5e21784250143c1d407ec51e058854706641981508541065405e06fc1c009d41ca070c2c90da4248091c3610d8002900a82d40b2c2ca08c823008b822d00101f505e8178 else 0x2c6d0ac06d41b206bcad02b2910c43e50ef43890d3431d0b743e10ee43490c642905c717405ce43dd0e0434453014d054c43407f2149c9b8149447026dd0eb433d0c442843320cfc3390cd10ce42807f10ac02d942542100990263224c2622244260224025f076c1de08141ac06ac81d) else (if page < 3 then 0x444d10e43f10f243590ca42a099b265c994264c90b25d4bac25cc97f2eb8ba92eacce542608ab22b08ed23ac8f42d388f32d308f22d2cce321c487021d0b112c3ccce1c60721446cb3119b0b4630d8b0c1194b8d2ced0d442983542b4c3732b590ad425826d09b026b2c88268099cb1c else 0x104435c39b0e483910df337c4df044bd12c448511644450ff43d50d943310ab2ac8ab12ab8aad2ab112d44ad128445511043f90f443610cb42a8c442a54a932a48a902a44a472a00a8330f0a7f2a08c3b2a10c3e33a112a44510fd435cc2528aca2a287ca212890c1c2894c1e4499120)) else (if page < 6 then (if page < 5 then 0x35d10543588fba41ecf983e6903633b8f823e0101f337ccca3268c94325cc96325505141490303c4d01b30a0ef33bbcfff3a3ce914054e662df8bbe2f08b34401caee29b8a7129bcf713ecca1128489d0250894a25148db3dbcf6e3db0f503d30f513d2cf41166859b1684df91054413 else 0xfe03f20f903d40f383c70f043b90ec439a054814d050812e048411604200d33fa4ac936c4dad3678d85359cd473410cf533a4cde335cca3318cc4f30c0b502c4cabe2a88a8528f4a26278898123d489920907651ca067116f850a11b03770b7820b36a8da73694da43608fd33f49084) else (if page < 7 then 0x2fe0b762da4b572984a5d296ca522910a0828109fd27e49e4271c9c624cc93024b09282488914240c8fc23408cc23288c5230c8b622a08a32278855214884c212884220e483320b48261f907db1f1c7bd1ed87aa1e6c79118dc63318c462e18ac621185060f1824605180440510043fe else (if page < 8 then 0x154454e2b845282fd4bea30f4c1d3054bf42fa4be70b74b410b68b202c6821408282072b44acc05ac13d2fc01262d28b0e2c007ae1e4c78a1e242660960255092423408c41ad067019a060417f05f00b6026c25c069418203a9161458115e4574d6a3548d4e3448d103434cc032f4cb7 else 0x3fe0ff73d5507641dcec33b04ec03940e4f4070e4e393500a2c58e0037fd00037f8dfd3fb8fed3fb0ac43fe8eb73ab4eac3aace1f37389ba3540d4c352c89522608962ca8ce420808232b908222b8c8212b88cd02004cba32d0cb21f787d81f5ccd433447d632c45f017b8c3930dcc35)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2a901343318c002e7cfe40f284420614a0f0cbc4220bcc1bc0d24eb13ad4b6c3ac8d8a3ac0d572608b07287099934089e9008015b255cb02334cd9f1068ec540d4e740270fdf0dd4ed31078f3525308071d44ae009d803c2ea8b982a2ca28415503f4118ef63dd501242090803d50f57 else 0x458cc073020afe2bfcb36456ca172860a75455c95d2579155218c86423811534545150453c02135ecc9d2cdca7627688e132c0be545650222e24c912bd8a8f119c4742cc8a8c11c833a3d010233cc4c9207ac2c60b0cff911d81fa0d082a60cf44312634ab00ad033e060c1d7190c71a) else (if page < 12 then 0x3efcfc0192429d09c42e30cd863f2e30372332402d0c1d0453294bb125dcb912bd4473002c7851e0877f1ddc776018800a002008a020808101f40190050011004000f00348852218883203480c20285da17645d50b082bb079c22005c464619200053420d093524d4a32a0ce0329cccb else (if page < 13 then 0x2aec7622690a993c3cfad3df4f7e3dfcfc73ce8d4234fcf3b3f607083f64fe8419106541989e027709db277c5b0286470416c45aa1c049603c34f103ec8f8f3ba4f0c3a18fb43e40fc9419d0891ce88e8238845423bc8e516b886c114c867219486a35f0d9d29dcd40111045a3cb8fc3 else 0x3c1cf090ae10273fec99020d89962ce4310262c98c32a4987238cc520d002e610f84371ce47350bb0e973a58db011a0eb609ec732196c2383684da90d14e7c395ce883cc89490c440c63bb065719786602a7ca3328f0eea3d7cf613ec4eed268c9a226b064b1d7c7601d847643e38001))) else (if page < 16 then (if page < 15 then 0x2554ebc2370af11c0c6fd3acca0e3e2c4191be4312380c15f3b1cb0b06dc0952bc8772167c2830c4cd433abc31e2ec876f1cf4caf1138d8b1dc0a7d23a4ba41d1032411285f81cd864c00bc98a3144f1c09e45d225b0d06013cd1f10f0a8e2aac33c36cc66d2ea0db54010ef909f494e else 0x29b0a1024307261da09040078be31698e7d08e4a7829a0aa126acb8116ac70b0c7c76d1fa85a0158407639f8ba13198b8b1db0a130d4c5bf1c7c5c41bec72e108cc260dacbfd06801b1062c9a706e4bcf0e54c0e33a81b03ae0f483470de73ae858f273cd22343830405ec1c90190988) else (if page < 17 then 0x187881e1d0333e4503436f0db941a0fc611d43382c84dea1f34e3a1e845c520107243de4d3a0d6cb940d3c032257087d2cc08762c9064e170ca8d331515c0d1041f07c43580c2c3200c7444640c409a256ceb410d85c11fb0aa345883170dd842029a4d053560cc305a89ce2beca6b else (if page < 18 then 0x3f8444938f0a6705803283af42df116416108bcbb30bec24239d80ff095886e1d2ca7934805b70c305bd0c3502d3f14aa81c146f21bd4ec432ac8680d4915445591584568c3f0d5cd8f2abc7430c64bff1c745d13f683160ac44332ed90442a503412614b881bf89073f78fe03e78d2b else 0x11662af0ec20bf82fd1ba895634749120d442413b183090d40d1e2dbcb702cb8d562e00b2f1964d2129a8a4110b030e2c48b642b3ceae191023d093c01f29b4620)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x44b4c2c44b512d44b512d44b48e444b4b5444b512d23b512d44b512d06149e228e512d1d4023a44b4333000031c259c03006a07150100d7718d8a3d0cc4b3f39483441d30d1b2938c9e1c7033d0008b6a29042ee2dc83692d14455157c97e1ed4d1a2564c2d00dca5510c475b190459b else 0x44b42fd44b512d44b4aa644b512d44b512d44b512d44b512d44b512d44b512d44b4a6744b512d44b512d44b512d44b512d44b512d44b512d44b512d44b431344b512d44b458b44b512d44b4a7d26146283840bb318cd12d44b512d1d4d12d0c68e5044b512d0ce112d2dc440544b512d) else (if page < 3 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d0d04a8e44b4a8f44b512d44b512d1d2d12d44b4be5185512d44b512d44b512d44b512d else 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b4a9044b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d)) else (if page < 6 then (if page < 5 then 0x44b512d44b512d44b512d238d12d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d) else (if page < 7 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d375d12d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else (if page < 8 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d) else (if page < 12 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else (if page < 13 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d))) else (if page < 16 then (if page < 15 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d) else (if page < 17 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else (if page < 18 then 0x44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d else 0x112d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d44b512d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1b80bc04e007ce029013801ef014809c00fb80bc052027d405a029012c7c23b1f08cc7c2231e04f00f804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1e04f017807c01f00d005801d7c03e01b00bdf010807c0371c04e00f004001d00d00500191c04e017004001d00d00500191c04e017007802000e80680291c04e017007802000e80680191c04e017007801d00d0050019e807403600d8d02680b403a00e006c02400ab603b00f806ed807c03600bec03e01b005db00f8074037d807c03a01bf807403600b8c02600b0038010006402c0148c02600b0038010006402c008e4032017004f201900b80562c09602b00d8030017009001ab80dc03e017ae01f00b801f700f805c00f5c03e01900bee01f00c805fe01900b801e2809402a00d0030015009001220090018008002200e006002220090028008002200e00600222009002800c004001100700322009002800c004001100700222009002800c004001100600231008803c01b3c05e01f007cf00f803c0177807c01e00b9e01f008803ef00f804401f0c046013005801000680280090c046013005801c00680280093405a01d006cd00e804401b6807402200db403a00d005cd00880340176804401a00be804401a00b84022009002800c002400c00492019008802648044012007c8044012007,0xff90fcc0f9e0f710f440f170f010eeb0ed50e710e0d0da90d450ce10cb30c850c210bbd0b590af50a910a640a0009d209a409770949091c08f0088c082807fb07ce076a073c070e06e106b30686065a05f60592052e04ca0466040203d503a70379034c031e02f1028d022901fb01cd01a001730145011800ec0088005a002c0000) else (0x16c09e04d025d1c22b8e067023801f3813c08e007c7024811c00f8e067024811eb813c092047a084ee8212fa084b682129a0847e8211da084667612f9d84b67611f9d8476761119d02e807c03c01d80c805401a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401a9b84be6e1299b847e6c0b601f00e006e032013005a6c0b603b00f8070037013005b901b80cc02f3508fcd016807401e00e006a0320127501c80d402bd4072035019f20350198056640b203900d8068033011004bb01b80d40672f096cbc23f2f08ecbc2232e05700f806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801d2d08fcb42232c05601b007803001680a80492c05601b007803001680a8019b407a02d006cac21b2a05501a805c02c0158088015ac07602b005eb01780ac017ac07602f015f602f015802f580ec05a02bec05a02b005eb01780b4057780b405600b9402a007003001480980480089402a00d003801800a404c008d20390148027380dc04e007ce02f013801f380dc05e027,0xc9d0c6f0c590c2a0bfc0bcd0b9e0b700b5a0b440b2e0b180b020aec0ad60ac00aaa0a940a7e0a680a0409a0093c0926091008fa08960832080507ef078b075d072f0702069e0671065b0645062f061905b5055104ed04890473045d03f903950367035102ed02bf029102630236020801db01ad0180011c00b8008a005c002e0000)) else (if page < 3 then (0x2e2141b884eee212fb884b6e211fb88476e2111b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030b703b80fc06f035019809c02efe06f02780bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce04fe206f035813ff81c40de06bb68436d80ec03801b40d406402600b2d80ec03e01b40d406402600b3e81b409a02de206d02680b7e81c40da02dfa0710368137e81b40d602dfa06d0358137881b40d602de206d0358137e81c40da06bf206902480a7881a4092029f207103480a7c81c40d2049e20690338127c81c40d2067fe05f027807ff817c0b601fae852eb80dc03e01800ba05a02a0133e81740b601dfa05d02d8137e81840ba05bf206102c81278814409e011e2061028813f8814409e04da7847e9e111a701b80bc050027812808c00ecf027812c08f9e051027803f3c0a204f023d2c22b4b086e5813c09600bd604f025802ed813c09600bd605b027812ed813409600b9e04d025802f5813c09a04b,0xc320c1c0c060bf00bda0bc40bae0b980b340ad00a6c0a0809a409760948091a08ec08be089008620834081e07ba0756072806fa06cc069e06700642061405e605b8058a055c052e050004d204a404760448043203ce03a003720344031602e802ba028c0276026001fc01cd019e016f01590143011400e600b8008a005c002e0000) else (0xd0058028012208c0440042b813c090047822810c00ecf057824411f9a0ad04e82373415a091046e482a4122089c904c8244113520990488226fe17dbf85c6fe14fbf8506fe13bbf84befe12dbf847efe11dbf8446fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fafa179be85c6fa161be8506fa13bbe84befa12dbe847efa11dbe8446f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f2f40fa03e01ec0e406a02d00ebf81ec0b603bfe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2141bc84bef211fbc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e010007903b01a00b0038ee06702b80dff81dc0ae037fe07703380dff81dc0ce057fe07903b80dff81e40ee057b88586e214f,0xc900c3a0be40bb50b860b570b280af90aca0ab40a9e0a880a720a5c0a460a300a1a0a0409ee098a092608c2085e07fa07e407ce07b807a2078c07760760074a0734071e06ba065605f2058e052a04c604620434040603d803aa037c034e032002f202c402ae02980282026c020801a40140011200e400b60088005a002c00160000))) else (if page < 6 then (if page < 5 then (0x2000f907b03a01b00b803c7c83dc1ea0d9f807b83c81cc0d605b01dbfc1ee0e705bff83e41ee0e7ff077839c15ffe0ef07582bffc1de0eb067fe03b41d40e406602b00d9fa0ed06682b7b41d60cd056fe83b41d60cdfa07703b01d60ca05501abd81dc0e8073831814c0668003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020e106e8366020e106f8367fc1c20df067f0837419a09dfd070837419bf00d906b035019009802c7c83841b2099e106c8324133f20e106c8327841a20c9048f0834419a091e1068833c19bdc0de068033c1940c60477703781a00cf065023809dbe0cf063813f7c19e0cb027f603701a00cd0650230099d60cf066832f9c19e0c7023df02f01760b20550268075f40be05e02ec16409a01d7d02f01760b20550268075f60bd05d82affc1ee0bf05bdf02e016e0b2053025806dec0b805b82c814c09601b5e02e016a0b20520250069dc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177602f01600ad0550230059d60bb05782afac1760ad055f582bc15a0abbf05b82bc14f720b7054829f9c16e0af053f382bc1520a7b505682a414b700a004c825812808800c6c028013209604a0220031b00b8050026412c09400c6c82e4132089d0058028012208e0460043401600a00488238110010,0x10320fdb0fac0f560f270ef80ec90e9a0e6b0e150de60db70d880d320cdc0c850c2f0bd80b810b2a0afa0aca0a9b0a6c0a3d09e709b80989095a092b08fc08cd0877082107f207c3076d073e070f06b90663060d05de05af0559050304ad0457040103ab0355032602f702c80299026a023b020c01dd0187013100db00ac00560000) else (0x1e009304801c00212609003280424c1200550085d024c12003a0085b024c12003600857024c12002e00856024c12002c00854024c1200280084982400460109c0498240038010fc04981f000bf009303c0017c0126070002e7024c09c005ba04980e800b6c09301b0016b812602e002ce024c038005e3831b8e046808207fc0fffa07dfb03dfb81dfc40e3de06fed036f581afa40d3ce067e1030ef817f740bbb2059cd026e48126fc07f7a03dbb01ddc80e6dc06f6a035af017d680b6ac0574e027a1010cf807e7403b3201993009c880463c01f1a00d89004c001fe0fa07b03b81bc07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f03f01f60f206d02e80f5fe0fb07582eff41f60eb05dff83f41f60eb,0x90908cd089e086f083307f707bb077f0743071406d806a9067a064b061c05ed05be058f0560054a0534051e050904f404df04ca04b504a0048b04760461044c04370422040d03f803e303ce03b903a4038f037a03650350033b0326031102fc02e702d202bd02a80293027e02690254023f01e80191013a00e3008d005e002f0000)) else (if page < 7 then (0x7e024c0f8055ce04981cc09d9c093032813b381260550277e02e812607c01d7c02e812607801d5d024c0e603aba04981940757409302a80ebf016c09303e00dbe016c09303c00dbc016c09303800dad812606501b5d02d812603a01b7c02d012607801a7802d012607001a7e02b812607c0177c02b812607801757024c0e602ef0057024c0e002eae049819405d5c09302a80bae815c09301d00bad815c09301b00bbf015809303e00b3e015809303c00b2b01260730167802b012607001656024c0ca02cac0498154059740ac04980e80596c0ac04980d80595c0ac04980b8059f80a804981f0051f00a804981e0051e00a804981c00515009303280a2a01260550145d02a012603a0145b02a01260360145702a012602e0145602a012602c0147e024c0f8023f004981c00479c093027008ee812603a011db024c06c023ae04980b804758093016008ea0126028011fe027012607c00e7c027012607800e4e024c0e601cf004e024c0e001c9c04981940393809302a8072d813809301b0072b81380930170072b01380930160072a013809301400727012602300e7e024c12007c0087c024c1200780084982400e6010,0xd870d580d290cfa0ccb0c8f0c530c240bf50bc60b8a0b4e0b120ae30aa70a6b0a2f09f309b70988094c091d08ee08b20876083a07fe07cf07930764073506f906bd06810645060905cd059e056f053304f704bb047f0450042103f203c3039403650336030702cb028f0260022401f501c6018a014e011200d600a7006b002f0000) else (if page < 8 then (0x3b815c02f5c08e017ee057023d500af502add02af302df302bdb02bf302adb02ad702aed02680376814409b3409600dda04d025d2819406a02d013809804ba503280d404e026012c015a409200992047004e9024811e8812408f46033015809c048023801b2801728156680172813728126681273011d60239c0472808e580ac0172c03600bac03600bac01e00bac01a00bd80340171c04e0078e017003ce017003c7004801e7004801ee009003d400ba0058c0171801ec00f180178b1c0f811bbf621ac7581a77f01f009303e01e3f012607c039fc024c0f0073fc078024c0f8070f8078024c0f0070f004981cc0e1f809303e0197e0126078032f8024c0e0065,0x80607e507c407a3078f077b07670753073f072b0717070306ef06ce06ad068c066b061405bd059c057b055a053904e204ce04ba04a60492047e046a045704440431041e03fd03dc03bc039c037c035d033c031b02fb02da02ba029b02890278026502520241022e021601fe01e601ce01920163013400f800bc008d005e002f0000) else (0x7b839c18fde0e7063f4839c14fee0e9073f5839fcc127b6093d7049f6833411bba0cd046f6837419ba20cd046e6832c11bba0cd065f503681980cb045012ba4192089d90648227a41b20c9d106482272418e089e9064831f641920c7d1064831f981ac0c8063821808d9a0c9b3049cd824e5c1272a09393045c9821f980cfd81cfb81cfa81cf5812c057ec0d602bda06b015ed035812fd81b40d79c08e027ee067013f7033811f7819c04fbc0ce047d2067013e9033811fb81a40cf9404bd40cbb40cba40cbcc047ac0479c047cc0cfac0cf940479c0cbec0b601bbe05b00dfb02f816fd81740b77c0ba05b,0x75b0739071706f506d306be06a90694067f065d063b061905f705d505b3056a05480526050404e204c0049e047c045a041103fc03e703d203bd03a80393037e036a03560342032e030d02ec02cb02aa0289026802470226020501e401c301a20181016d015901450131011d010900f500e100cd00b900a500840063004200210000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x1b142fc09304001fc0f406e02780fb681ac05a02b00174d01974d01577817c09f0007f83e81dc0de05f5a024006801088014009e04d01800b404001f008c4012005001800a4040011007001ffc1ce0be05c02dc1260369702b807c030017808c01d9c093048004220090024811c060020008803b381260079702b80ce04701f00c005e00eb605702a014e093ea05702b0156093ce04981a80cc04ebe05c02dc15c0a8049fe033812607cbe05c02dc14c093d8a093039fc02000f207603881b80b004901c00c3881440937e07f02000fe06e02b813c07c037b802000e206e03280c2b812607f03881bf9c17c09302700da4c0d406602a802800c004d880d4002ec4057024c05dc70278127f81bc0cffc09303f4001c20d006783241600a00488230021bb8d8a093e3839c19fbe0cf047f8016000ff07e83ac1bc0cf05f6f027803fd817c0b805b82c812d9e0cd058028013a0910470042000e106f03601a00a0e706382f81600af04700ba6c07601f00e006e03201358010006102f01600a0020ce057023c400a0030010004401c00c9702b80e406e03200f807603701800bc04401200700138e067027f1c0ae04fbe03f010007d03d01c40b604d01e5e01f008003c81d80aa038fe07e03ec1e40ea06d7e03e01ea0f20720353f81f00f707903981adf40be05d82c815409afb07582afec1d60cbfb07783afec1da0ebe7063829fdc1ce0a7,0x10250fb20f760f5e0f460f250edb0eac0e3b0dca0d740d1d0cee0c8a0c680c040bc80b8c0b500b070ad80a9c0a7709fa09d90968091e08e208a60850082b07f907d607b50793071506f006cd06ab069a0643062205d90576052c04d6047f0428040703b002fe02db02b8024701f001a7015e011500cc00aa00880066004400220000) else (0x39f1c5f6283681ac05a02b6ee06d03580b4056d3867306401234d0320091a70ce60cc02669a339e4a31082d806d92016c036c9462105d00eb2418871117e415c02ec400ae0176202fcdfa2e882a00517e0150028bf45d105600b2fc1746e816a6d41606d315febf022810c00a0030013b583e00f1bbc1c0060d340cc02664805d00eb1002d00697e015802ce2c6ed0720193621a6c1a8054ce4649e3033b8c04e8003f41c20de0680334140060d3404c0245f01f807d03981b00b803cd340510278047f81f40f606603201580a80220095700f806002e81680a804cbe03f010007d03d0154079c80d406402d015009e04902380880252e03700f806002f013003ab01500a5e407083501a20cf8003901c20de06e035019e0a08003901c20de06e035019e0a00306402a013008904300233015809c04682280195809c048023411400ce406a0330191f00e406002e81680ac04c0094500a803901a0054013fc08003f81e80bc04f01f00ec06002f016803a5803c01800b404600c9701fc09e03e01800bc05400e8e02700b803c016808003a01a008dc01e00cf04001c40ca04f0185f810007f039817807d2c03280f006002d0067802b810007103701b00a003e01800bc05400e88011c060020008803000f1802b80e006a02000e8064011b1013809300e6ee049817c09e01f,0xf5e0f460f070ec80e960e710e3f0e270df50dd00d9e0d860d540d2f0d170ce50cc00c8e0c760c5e0c460c2e0be20bbd0b980b730b4e0b290b040ad20aa00a880a720a5c09f809d3097c094a08db0884082d07b1075a073806fc0698062705de0595054c051d04bb047103da0390032c02bb0257020d01c3012c00d50071003f0000)) else (if page < 12 then (0x2f41737e0b98f02780bc05b02780bc04001f00ec700b805b01d808003a00c8801400520200088038019700a003001680740340110074b807602f016809801db809d04d025011801cbe051027cf025803fa01c5c0d4066e406402d0150098048011007c02e01200500123c05e01f008003e0160076ee36283681add08e060e403501980c9d00e2e071037813fa01c5c0de04f017ef028813f4e19cc098048e406a03301900b405602a0088025c80d4066032008802400a0030012f607203501980c8022b781c80d4066032008aba07203501980c80228a81c80d4066032008a1a07203501980c8022e406402d01580a804c0240048009c80b405602a008802400a00300132015009804801100480140060025b40c805402601200093303201500980480024ac0c8054026012000909032015009804800257404401200500180092b011004801400600246c044012005001800917011004801400600245404401200500180090d01100480140060025c41d407a03701b00d604a0155f41d407a03701b00d604a0155041d407a03701b00d604a0155c41cc07603701a00ce04601353c1cc07603701a00ce04601347c1cc07603701a00ce0460135f41b407a02f01700b604a00d5c41b407a02f01700b604a00d47c1b407a02f01700b604a00d5f419806c02e014009a04a00647c19806c02e014009a04a0065c419006802c014009204600447c11404a015006801c00c005c7c10c046013005801c008003da82bf827003969813801cb00090045021802000a0030013b51cfc1e40f003901c3a083c81e007203876a3a083c80e5d0c1e4072e8470307503900d4064e8071707501aba11c0c1cc0e40330193a01c5c1cc066,0x1382136d135812e71290123911d7118d11441123110210d0103a0fe30fb10f650f260ee70ec60e940e250db60d6c0d220cd80c8e0c440bd50b660af70aad0a630a1909cf0985093b08f108a7085d081307af074b06e70683061f05bb055704f3048f042b03c7036302ff029b0269024401de01920153012100fc00b0007e00320000) else (if page < 13 then (0x4080fff010fe031fc07b7a0b504ede82ec16b7a0b5056de82ec15bfa0bd056fe82f41777a0a18103f81c6040f2071bf050df82f7f80fc03f0105ec0417f010788386020f9070c041fa0e1be03f010007d03d01e40d8035f203901af203701ade01f008003e81e40ec05801af203700cf901c80dff01b807fc80e40330807c033f80bc03fc406202fbd0568276f417609dbf05d82defc1760afe105082678414209de10508247fc17e0b7ff05f82bffc17e0bb8083fc1c30107f83c68008001f00f00700300107d01e80b7101780b710168046e00f004001f40e206e02800b7880c405bc80a4033c80dc053880a4023880bc053880b4053c40620298103e81e6040fe07dfa03d01dc081f40e30807c023c40620118002f81780b80580282020b9,0x8ff08ea08d708c408b1088f086d084b0829080707e507d007ae078c077707620741072b071506f206cf06ac06480627060705a30583056205420521050104e104c0049e047c045a0438041603f403d203b0038e036c0349032602cf02ae028e026e020a01e901c901a90189016901490128010600e400c300a10081006000160000) else (0x4041c20de06d03601a80d00660273f01ba0da06a03301390007103701ac0b804f02680c00190007f83f41d60e106e035019fc70678326e00f003c81c40dc06702800c32402e406c028e8217007903c010007203701a00a0030d880d402701363c09e02f00bc04001f00d003ba11c0c2e00f007202000e206c032014009e030b801fc0e206502780c37684001f80f206a034019e0b004081fc0e40700325c01e007f038819c0a00490185c00fe071028013c09a030016df81fc07f03981b80bd2e03f81b806002f015003a3c07f027807c0340110074700aa02d00e8046220fc03f01f40e206402e014009e0300168074023fc08003f81e80dc05e01f00f00700300107f02000fe079037017807c03c01b80c00411002800b403a0110074001c20de06e033c1230007083781b00cf048f6b07f03e01037007802000fe071036013c023620939e04e02040bc05c010007c03a01a00700328007f03880f80780380148083c010007d03d01c40dc06b02e014006001dbc05001f00c005a01f00d004401c00bff07d03b81ce0de05b81fbfc1f40f607703780fd2e05701b80d603e01780b401d5a09d0498247b817c0af053024411ddc0cf05f02bc154091ff07203841b80d40678283b81ce0be05782a411c02e8002f00f8078038018008003e01a00747007602000e806800b720b704cfa02d00efa03b00efd01e80760407be80e604073720a904cdc82d4153f20b9054fc82e416ff20b904cfa031e4063020318403e01dc4043c8087d010c08086fc16e0affc07601f,0x11a7113610ed107d10190ff60f920f600ee00eae0e4a0db00d660cbf0c5b0bf70bad0b560aff0ac20a1d0993090908bf0875082b07f90795078006f606920608058c053604ed0489045a041103c80372031c029f02550233021301f301d201bd01aa019501730151012f010d00eb00d800c500b00090007d006a0057004200200000)))) else (if page < 16 then (if page < 15 then (0x1c7073033415c093017730338190093ec07582ec1600ad04600b339824c0a804c0246c5339824c0fe07103701a00ac05402600ec06001fae04001fc0ec06e02780f806002f013007edc15e0a9049ec405b024c06d0007f83d81dc0eb06782c015fc80cf057828012609104600439019e0af050027012608c010807f62847812604f01d808003e01a0076602b012008d0456502d015802400a0036e02f014009d04d02538e057024f1c0ae007aa808a04300133983680ae04c02472035819e056026808b841920a004c825812809100c7f01fc0e205b028013c04001f0088033d01780b805b02500f804001f00d003bf01f009304081c7f41c209d049c780bc05b01d808003e00ee8071703f81bc09fc80d606781680ac04d01170307e03c81e00e404001840bc0500278134060020ed470307903900c99e07d038813c09a04b0100047a083f01e409303e4e015809a022bf03f810007f03701780b603bb801fc0e204f02680b7a11c0c1c8071037819009f6003881840b604f0268082e20fe04001fc0dc05e02d808003e00eb883f810007f037016c09e01f008da8068032416009c048823804201f00e742381839010007103601900a004f01f00f00700300107102d813c05e02a00f8076bf033812608600500138185c01fc0f007202000e206c032014009e030e0617e07f03e01e40e403f81e80e406a032017bf81be0da06b033813d1004801c40a00200088038019fc08003f81e80dc05e02e016c09403e00d5f81fc08003f81e80bc04f017f4108003ac1d00d004981c80e15f8114086027807c01e0048003c41d80e406a033c1260708003f81e40d403f81c80c804f01680740237c07e01f40f407103601700797e07f02000fe079033817807dfc07f03d01c40dc05e017809801db20c805c829c112086be03f010007d039817003bd08e061c707203240c804fce04f024011e08a04371c1ce0c9ff07582ec1640af04d4f01780b803b010007c03a00e0064001fe0f207583781ac0d406782bc11c02e,0x170116b71688163215f3154c14c21493146113fd139a132a12b7127b123311ea11c711a41172113310ea1087100a0f8e0f520f230ecc0e8d0e370d900d510cee0caf0c800c1c0bd20b790b220aa40a3309b308ff08aa085e07c4072a06e1067d05f3058f052904d0046c03e1037d031902a90260020901b00167014400fb008b0000) else (0x7f83ac17c0bc05d824c075c7073839017c09301b6c507202b812606602700ba60126071030807fa11c0c1fe0e6072024c0ac05402700e805c022c900ff075824c07402ee404981580a804e02400880140060026b104981527010005c01f00f006a0300100074034019dc0668274126091d8811e07f82fc12603e010007c03200e005ec4075833415409301e80ef2402f81780aa04980eb2403ac15e0ab01edf82bf15541dc0eb06782f815e071018ec4067024c09d3601f00dc06402600f806762024c07e01fa704780dc05e02d814009e04601f008003e00ece60e7072024c0ac054024008b62824c0473009300c4c024c042018e846732bf03c01c80ae04982000e206b032015009e04d01f00bc009c80de067832818c0af049824762824c0be04fdde0f107303901bc0cf04981c80c8060ce609303881500a204fce60e4049819c0a804f023808bd816e0b2053025806dd08e0614e07201c40c805e027813409404600747812604d01f008803e01d00d5f02b807e7403e01e00ec04601a9c04c024c04201fd8a09303c81840ae04f0110082bf024c120010e826222fc85e01f80e405e02e012608003c81d80b15f812604f00f803f62824c0ab1e02f00dc04001f003e73072024c0a804f023801fe00f003d7024c120071018f42381871c1c80cf032001ee008003881b80ca050ae04980b805801c0086b1049815ba085f01d60be05d82bc12608003a01b3621a681a804e023801ff81f00be05c02dc127dc0be05802bc1540a68003c419e0a904981c3401600a00488230111fe0f905b824fc01b00b804e824c0e0018c400fd07c824c0690007c83c41dc0cf04981c2000f8067824c0f80780386c508f024c09e03e010007c02c00eb80578280126011004801f39844012605402780c004001100700236295f812601f00e806c02e004d8a0eb06682bc126091038819809c030,0x1577152114d7147e144213a8135c12df12ba123011f41167110e10c2108310030fd10f7a0f480eb00e4a0e250e030dd40cf90c960c640be40b980b320ae90a4f09eb09ca0980094408de08ac080507c607a1075706fe06df06a3064a060005b70592051204c6047d043403ea03a10372031c02dd0286022f01bc016600e600800000)) else (if page < 17 then (0x3c81c80d406381c80cc06402a012008e022009002800c004ba45a90115d02d3808bc81e20ef072033fc81de0e406782bffc1e40ef072033fac19e0cb064021b9815c0a8053821bc81d40e60727f03ec1e40ea06d02eae804b80fe06e01800bc04c01297019c07c030017809801d4409e04bd805002641260889302d0158047c20cf058024411c08c9601f40e2030016808f6817407a02f01700b604a01f00ec04601af805c02a014009904982000f207603400c0052026d8a09303f817c03f0007903c41c80d406782c015bc0c1e40f007201c34e19cc29c07103701b40d606902f013c01da70ce6071028813f4e19cc23e0f004001c40dc06c02f013c09403000757e08802400e204f018008001c00c00262005d82b405d3a03980f807803b0156b0072035019804e0264b00ca03c01800b4055bc09e04bba011e04f01780b604f017808804001d8f017809e02f010007c0357c07e02000fa06502e00f34e19cc0cbb10ce72e05701b807602f016803b901a80d005802b41520a004882380214e037017809e04a02480380134e03701a40bc04f025012401d1e02b80f804001f00c803a5e06e02f016c0a004f02300f804001f0077f02000fe06e02f016c07602000f803a000e206e028013c092030014807c023de0df067ce024007803000e806802200e0060016ec15e0ad0175f02f01760aa049df809602b007802300e80467403e01d808c03a01ae060f2011df81fc07f03d01c40bc04f01f740381c7813c05e01d807c03a00eafc08a043018001fc20c906382c012208e00864807e83ac15e09301d74107703b01c20cf04981c80e1bb8126073d880d4032dd0097024c0dc03e01800bc04c006c400f405e02e0126034ce609c0498158091cc0e406702e812603a,0x141e1360133b131612da129e1262122611ea11bb1172110c10b51094105810290fe00f960f0c0e680e290dc50d860cf90cba0c130b930b610b170acb0a810a6009e009890932090d08f5089e082107bd07590702067705fa057d055b04de04af0473041a03d003ab0347032f02d80299024301f70191016c014700d4008800490000) else (if page < 18 then (0xff07e83ac1c20cf05f7f03d01c40dc05b028013c09804a00f8046f014009d04982332403e814209301d57e049807402200d0035d02d315f8142093038815409e01f0076ee067032012710067024c0a004f010007c03001100740019e0ae04981c0062011ba009c049812002200d0034e024c090011006802f3983fc19e093038013fa11c0c29c0e403881900bc04f025011802200ec9012e05d02b80fe04f01f00c001c00bbc056028013a0930484b015806c01e00c005a0059602b00d803c01800b403600bf807a0290126039014ec507f83c419e09303e81c00c204f0107e02b012603d01dff83c41bc0cf04981c3fc19e0930380134033b1023c09302b808003e0190077f83f01e40e406f033c15c09303801ac033bb81f009304001e40ec04f02480f806e01f00c803a000ff07e03d81e40ea07203781b40cffc07d83c81d40da05d4001fe0fd07903901c20cf05d024c100071035814007d0007f83ec1e40e4070833c17408003881ac0a003e00fe4807f833c17409c049824010007102f013c07c038011008003ff00ba04e024c10007903b015407002000feee34d824f4d83e01e40e404981e00c9f008003c81d80e206e02c0140070030014df909702e815c07103701ac07c00eba77ef11e4bed6100076037017807f03d816e9c07b03581780a004f023003a000fd07d037019a0ad03e76b0bf03f810007a037017807d6004001840bc05702801240416a023c0ae04e02600ae03e017008003e00ed3867302adf810007f03d01b809e01ffc06d01f40f407403601780b805b02500f00350007f83e81ce0c705f5d02780f405e01f00f007603200f807401d2c05601b007803b01800bc05a00c9e04001fc0e2068027807c034011e606b033c1900c7043013f56f808003e81cc0d803ca704e817406e02d814009e04b02300f807803b015003bc010007d03881940b805001e00c3581a6c1ce04e9d02e80fa07a02d80f807602a00fe4803e80f405d0007f83d81e40e406f033c17d0007f83e81e40e4070833c17d0007903c41d00e406a033c1610007e83c81e20e406a033c160070,0x180017b7172e16f216b3166715e715b5153714e01487143e13f2135812d8128f123811d4118b110b10cf1086103d0fd70f4d0ea60e280ddf0d2d0c7b0bad0b230afe0aa50a1b09a8099d09920987097c091608b2085b07f50791070406df068805f105a7051d04ac043c03e603de039402e20272024001cf019d013900d500710000) else (0x1b142f816107f839019e0ba05c02a013209304801840ac04f02600fc03e018b6056824c07fca093d8a11e04980f80320160075f808f83a01700b004c01b80b003e01b80c005e02000c805801d2601eb4e0ae04980ba000f10720338126070e3839015c09302780ba5e0e4067024c10007103701780a004f018003a5c0ae03700f80760300178038017bb01275f822009304801c40a002000e806401dd08e0669c33985c029c0e404981fc0e205e02a014009e04c018003b8184001c80ce04981c3841260700274001c8093038013b9012606402b8138099a6c126073e060e4067027012604ee4067024c09c04ce0669b07e039012607d03d01c40d8056028013c07803000ef0308003f41c80cf04981c33817409301d5d024c09c03aafc0cf06682bc15a0aa049804381174019e0af04982000fa05e02d814009403b011007403400ee3839c19a093024f423581a6c1c8093033019009d9c092047e106f033c19a09d049f6833413a09300e62009702b80dc03e01d809801c00bba03e81780b805b01e00ec04001f00d002f3812605b011002800c004ff07e82ec12603aafe09303e01800a801c,0xd350c400c110bfc0ba30ad50ac00a8e0a4409fa096208f108d90859077e0732070306c6067d0658060c05d0050f04b60487045803f2032402e702810260021701db016800de0088004c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1189 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4454 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000020000000000000000000000008000001000008000050001000209000000000002004090008000000081000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4455 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4455 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4455 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4455 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4455 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4455 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4455 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4455 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4455 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4455 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4455 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4455 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4455 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4455 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4455 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4455 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4455 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4455 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 37, refAt (1152+i.val)<4455 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1189) : refAt i<4455 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4455, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1189) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4455, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1189
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12784598049e112a012783f88049e07260127840b8049e128a0127823a8049e089a012782258049e06a2012782b78049e06ca012781a08049e06ce012782b88049e0a86012784818049e0e0a012782b28049e0ae6012783a08049e10de012782c38049e0aba012783ec8049e0ffa012780d28049e02920127843d8049e056e012782a08049e0a3a0127812a8049e11d2012784868049e10a20127848f8164a024b08b30092c24fc024b06610092c12f4024b04710092c11cc024b07dd0092c1794024b05510092c18ac024b07b10092c1fc4024b03930092c0e5c024b08170092c11d4024b04d50092c1624024b07d70092c190c024b06810092c1924024b067f0092c19f4024b067b0092c19e4024b02b50092c2514024b06c90092c111c024b044b0092c049c024b04990092c1504024b08750092c0954024b08850092c221c024b02d10092c0494030701830251c0d440947056f0251c0d94094703410251c0b84094703670251c15c4094705430251c240c094702850251c1594094708e90251c2144094707410251c21bc0947055d0251c0b34094707390251c0534094704810251c21ec0947061f0251c087c094705570251c05cc094701cf0251c0a54094701fb0251c1edc0947084d0251c1b4c094701b70251c0a4c0947030f0251c0af40be10183824c8060e0a82018384a28060e0aa2018383158060e08ea0183812a8060e110e018381678060e110a0183843a8060e072e0183840b8060e0b16018382c48060e0d92018383c98060e04f2018382a98060e10de018383fa8060e11fe018381428060e0916018382428060e0a86018383a08060e06e2018381a18060e06a6018383cc8060e101a018384288060e029a0183839c8060e0f96018382c18060e0546018383758060e09420183809a816aa024b08950092c0b3c024b04750092c2514024b093f0092c1984024b04bd0092c049c024b04990092c1504024b08750092c1f74024b04d50092c11c4024b04730092c1794024b03970092c205c024b058b0092c1ec4024b07f10092c0e4c024b05890092c190c024b06810092c19ec024b02b50092c1b24024b09470092c2524024b08570092c1e4c024b02790092c154c024b086f0092c1fd4024b02850092c122c024b05430092c0dc4024b03530092c1e64024b08510092c1ce4024b05830092c0a8c024b04a10092c04d4024b05ab037a40486127e012183ee8048609aa0121823a8048608e201218239804860bca012181cb80486102e012182c5804860fae0121833080486097a0121833e80486024a01218093804860f72012180908060e0aa6018383c98251a024f093f0093c1984024f04bd0093c1f74024f06430093c1a04024f06490093c0ad4024f09450093c11d4024f044d0093c112c024f053f0093c2464024f04c90093c0b64024f086f0093c1284024f070503fd40486024a012180e680486059a0121849f804860fba0121826a8048608ea012182388048608e6012182f280486072e0121840b804860b16012182c4804860fae012183d8804860cc20121825e804860d0201218324804860cfe0121833e804860cf6012184a2804860242012783dc8049e0aa6012783c98049e0ade012781b28049e0682012781b38049e0a86012784818049e0e72012783a08049e0e8e0127830f8049e0ef2012780c1822a2024b093f0092c0734024b07f90092c0494024d01cd844a8073608e201cd823980736127e01cd83ee807360bca01cd81cb80736102e01cd833080736097a01cd833e80736128a01cd83648073608ea01cd842a807360c5201cd849480736125a01cd84408073611b607408093c24fc024f07dd0093c11cc024f04710093c15f4024f05e50093c0e5c024f08170093c11d4024f04d50093c1624024f06610093c12f4024f06430093c1a04024f06490093c19fc024f067b0093c19e4024f02b50093c2514024f044d0093c112c024f02cd0093c0734024f03510093c0d94024f03410093c0d9c024f07050093c240c024f086f0093c161c024f07410093c1324024f01a50093c0514024f01270251c0484094707150251c073c0dd501cd816680736127e01cd83ee8073609aa01cd823a8073608e201cd8239807360bca01cd81cb80736102e01cd82c5807360f6201cd83f880736072601cd82c4807360fae01cd833080736097a01cd8321807360d0201cd8324807360cf601cd815a80736128a01cd822680736089201cd83c9807360d5601cd82a98073609da01cd82568073609ae01cd8437807360fee01cd816780736054601cd83fa80736024201cd82a180736107601cd82c1807360e7201cd83e380736026a01cd82d581bd2024b093f0092c1f74024b04730092c11c4024b057d0092c1354024b04750092c1794024b03970092c205c024b058b0092c1624024b07d70092c1ec4024b06610092c12f4024b06430092c1a04024b06490092c19fc024b067d0092c0ad4024b09450092c251c024b07930092c154c024b09490092c1fe4024b01cd0092c1aac024b04ed0092c21bc024b07f70092c1fd4024b01210092c1cdc024b05430092c128c024b012503bc42526112a094982388252608e60949849f825260fba094982f282526072e0949833082526097a094984a2825260d920949823a8252610aa094983148252610ae092c80e6c251c039b093f00e6c1984039b04bd00e6c190c039b068100e6c1924039b02b500e6c2514039b047500e6c1aac039b04ed00e6c21bc039b01cd04a4c1dcc1293035304a4c19c40ffd01cd849f807360fba01cd83d88073608e201cd8239807360bca01cd81cb807360c8601cd833080736097a01cd834080736128a01cd83eb8073608ea01cd826a807360b1201cd84a3807360c9201cd815a807360d5601cd8276807360fee01cd8437807360d9201cd826d80736104601cd840080736042e01cd813980736039a094980fd80882039b047100e6c24fc039b07dd00e6c1f5c039b094500e6c1d64039b029b00e6c07341293066104a4c25240979) (ReplayFast.packedGroup 3 0x5430199c0dc40667091b0199c0d4c066708510199c1ce4066708750199c1d64066707730199c085c066707790199c0ccc099306b50264c20a405f104a384a28128e099207f68093c2254024f062b0093c1fc4024f03930093c2514024f093f0093c11d4024f04710093c049c094701830251c21bc094702c70251c1fd4094705430251c06940947083b0251c246c094703530251c178c094707590251c0954094708e90251c1dcc094707010251c0574094707790251c2144094703330251c07ec09470829017c406960c5601a584a28069608ea01a5822680696089601a58142806960e0a01a58442806961272054080c1c18ac0307094500c1c11d4030707fd00c1c09e40307054100c1c0954110d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4730090c11c4024302b50090c19e40243067b0090c19fc024306610090c1924024306810090c190c024307dd0090c12f4024305e50090c1ec4024304d50090c1f5c024303970090c1fc4024305890090c0e4c024301210093c1544024f01250093c15f4024f04a30093c049c066709470199c2524066701830199c21bc066707f50199c06940667) (ReplayFast.packedGroup 0 0x90c25140243093f0090c11d40243))))
def a0 : List (Nat × Nat) := [(144,0x24c0bc03f), (146,0x4981800ae03f), (193,0x3fc1ce0e105f02dc126036), (210,0x7f83ac1c20be05d824c09e02e), (230,0x4981c00c203f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26380908098e127e026382398098e0a3a0263837e8098e04c60451829381146049604518124811460542045183ea811460aa60451832381aba082308950208c11d4082309450208c21d4082304730208c11c4082308090208c0d5c0823057d0208c1ad4082307010208c0a5409450273823a809ce1036027384a2809ce10de027380d2809ce0c5602738163809ce127e0273814f809ce0d9202738222809ce0886027382a0809ce09ca02738400809ce125a027383be809ce05b60273824d809ce09820273849c809ce089e0273822c809ce08aa02738229809ce04e6041180938104609d204118384810460ece041183028104602460411800e810460442041181528104608220451839f811461006045182a7811460a8604518492811460ad6045183f2811460b12045182b2811460e16045182ae811460a92045181898114611da0451828581146014e06d28208c0b34082308170208c2514082304750208c111c0823044b0208c0a740823074f0208c17c4082307410208c2364082302bd0208c18240823088f0208c178c082305890208c10fc0823043b0208c2124082301c900dc4049e102e012781608049e128a012783648049e08ea012782228049e052e012783198049e03fe0127812d8049e0526012782908049e057a012783a78049e0e820127846c8049e0822012782f18049e0b120127821f8049e124a01278093814ea082306090208c0d1c0823083d0208c1874082301c502854049e102e0127823a8049e0e82012783048049e059a012784a28049e07960127808f8049e0296012782f18049e0e2a012782c48049e039e012782cf8049e0696012784218187a013f0475004fc206c013f0945004fc21bc013f01a5004fc24fc013f029f004fc1b24013f0445004fc110c013f0127004fc027c082305890208c10fc082304410208c1354082309250208c0d6c082302170208c09cc082302210208c0a54082304110228c150408a307090228c130408a306b90228c1cfc0a750411809081046128a0411849f81046053e04118238810460eb20411812a810460a9e04118486810460fd20411844e8140a013f0895004fc049c013f02a7004fc205c013f062b004fc11d4013f0945004fc21bc013f093f004fc0a7c013f06c9004fc1144013f0875004fc2214013f08ff004fc215c013f02d1004fc122c013f0485004fc1d04013f0855004fc1824013f060b004fc027c082303550208c14c4082302210208c1ad4082301c30208c06fc082302950208c0bec082308150208c181c082306050208c048c082303110208c00ac0823063f0208c0a4c0439009f844a8027e024e009f82288027e128a009f83158027e08ea009f812a8027e110e009f81678027e0d92009f842b8027e10aa009f84378027e110a009f82458027e08e2009f840d8027e0eb2009f843a8027e058e009f849f8027e053e009f814c8027e08e6009f804f810460afa04118404810460a8a04118261810460bc60411839c810460a9e0411829d810460442041183cc81046082204c98486813260a5e04c9809b81326052a04c98151813260a0604c982d38205208a3062b0228c0b0408a304750228c251408a3086f0228c24fc08a3029f0228c1b2408a304450228c110c08a305410228c1df408a302db0228c24e408a304590228c115408a3070b0228c114c08a302170228c09cc08a302210228c0a5408a307090228c0a5c08a306330228c1ae408a301ff0228c096c08a308650228c0c4c08a302930228c0af408a307bb03814027e112a009f849f8027e024e009f80298027e054e009f83d08027e0726009f823a8027e1036009f840b8027e128a009f84378027e034a009f83158027e058e009f80908027e053e009f83648027e088a009f82218027e08e2009f843a8027e0eb2009f82948027e04aa009f84428027e11fe009f842b8027e05a2009f82448027e0916009f83a08027e10aa009f83058027e0666009f81ab8027e0ace009f849e8027e05be009f82f18027e0e72009f82b58027e0aae009f82a18027e0e36009f84288027e0aea009f83e38027e089e009f84868027e08a2009f81868027e0482009f83468027e0256009f83818027e102a009f80fe8027e120e009f83a98027e0526009f806f8027e023a009f814b8027e1122009f800c8027e013e009c8199c2254066709450199c11d4066708550199c205c0667086f0199c23fc066707410199c18240667062b0199c0954066708870199c0b3c066708850199c122c066702d10199c21d40667081b0199c0694066706c90199c11c4066707010199c1e64066706b50199c0a54066702a30199c128c066703330264c048c099307c90264c1edc099305430264c155c0993056b0264c21ec0993056502ae4128e0c1604a3849f8128e083604a3820e8128e05fa04a380dd8128e0c0e04a380e181d32066709450199c11d4066708550199c1824066703f30199c206c066708170199c21bc066702c70199c04840667093f0199c178c066707390199c0ad4066705430199c15ac066705650199c15740667087b0199c155c066707b70199c181c066706050199c1d34066700710199c037c066701770199c00ac0667088b0199c1bc4066703a30199c0ed4066701370199c1704013902b584a280ad608ea02b5842a80ad607e602b5840d80ad6102e02b5809080ad6127e02b583bc80ad60f8e02b5809b80ad60b5202b582d380ad60b5602b583ed80ad60d1606f08093c2254024f07a10093c0e4c024f04750093c206c024f09450093c21bc024f01a50093c18ac024f02c70093c0484024f093f0093c1b24024f04730093c11c4024f07f50093c0dcc024f036f0093c0dc4024f091b0093c0d4c024f05430093c1624024f05e30093c21d4024f07590093c0954024f08e90093c085c024f07010093c20e4024f08510093c1f1c024f015d0093c1dbc024f07790093c1e64024f06b50093c0a54024f057d0093c0b3c024f01370093c0a8c024f02f90093c16a4024f05a70093c181c0fb5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x333822180cce052a033380fe80cce06660451841c811460a06045182a181146102a045182b58114602ee045180e1811460aca04518298811460a92045182a2811460c3e04518268814ea066708950199c2514066704750199c21bc0667062b0199c04840667009f0199c09cc066702550199c23fc066708850199c0b440667048b0199c205c066707410199c1824066704110199c1ce4066707450199c0b34066708d90199c1214066704890199c14a4066704710199c206c066707590199c24fc066704730199c1ec40667057d0199c014c066703330228c187408a3014d0228c098c08a302390228c0af408a307150228c073c08a305a50228c219c0c3d0263844a8098e128a026382948098e0582) (ReplayFast.packedGroup 2 0x333844a80cce128a0333823a80cce10de0333831580cce02420333804f80cce04e60333812a80cce11fe0333844280cce05a20333824580cce102e033383a080cce0c120333820880cce0e720333816680cce11b20333823880cce1036033383ac80cce127e0333814f80cce088a))))
def a1 : List (Nat × Nat) := [(79,0x1c0c1fe0e607082f815a09302f015809e02e), (147,0x38184001c20d8068033015809304882200e206a033013c09003b), (305,0x1dac2000fc070837819e0cc04e024c10005e01e00c003400e), (313,0x38183fc1cc0e106702f815809302b013c07c02e), (346,0x70333983c01cc09304001d80dc06702f016c0a8050027813004c00e), (409,0x74238183fc1cc0e105f027012609004782300e205e02b013c07602e), (520,0x10007f83f01d60de06782f815409304001f40f406502f015807602e), (593,0x3f012609004001f40f406502f016c07600e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86f007fc03fc024f029d0093c012c024f08150093c080c024f01e10093c14ec024f08c10093c2494024f03970093c1624024f08170093c1c2c024f08090093c15f4024f01270094c12f4025307250094c06bc025306ff0094c20640e3900ff844a803fe08ea00ff84a2803fe0a8200ff8383803fe10de00ff816d803fe08aa00ff8229803fe093200ff8272803fe058200ff849f803fe053e00ff8239803fe08e200ff807f804a6118201298492804a6072e012982c4804a6103601298385804a607a20129820d804a6083a01298404804a60626012982be804a6024e012983a7804a60c6a01298029804a6120a0129825e804a60e4a0129826c804a60212012980d7804a604c201298305804a6057a08a0807fc150401ff0499007fc251401ff0475007fc11cc01ff0471007fc13ec01ff0129007fc0fcc01ff00ff015ac1624056b05e5015ac1c2c072d012982b9804a60a86012982b5804a60aca012982ae804a60a8201298260804a60a76012981e6804a609f60129827c804a608ea012984a2804a60e0e01298437804a6058e012980cd804a605b60129822a804a608b20129824c804a6093601298158804a602420129849f804a6053e0129814c804a608e601298221804a608e2012982be804a610c6012982ec804a60a060129843d804a6087e01298220804a60e9e0129831a804a60aae0129826c804a610ca01298395804a60c16012983ea804a6009e01298322804a601ae0129806f801aa01ff0895007fc150401ff07e1007fc130401ff02db007fc048401ff093f007fc0fac01ff0053007fc151401ff053b007fc15dc01ff00ff0094c1164025304550094c066c025302030094c140c0253074f0094c18d4025304d90094c2194025301a90094c04a4056b07d5015ac19140ea50203814f8080e053a020383538080e102a0203839f8080e01be07bc80cdc1504033702db00cdc24fc033706c900cdc0a540337001d00cdc204409d1012782a08049e05b60127823b8049e0efa012782298049e08b20127815b8049e09ca012784a28049e127e0127814f8049e0d920127823a8049e08e6012782388049e0bca0127826a8049e0fae012782be8049e072e012782c48049e102e012780938066e0806019b80d48066e0e82019b83a78066e1246019b84018066e0e16019b82a18066e07a2019b81898066e0ad6019b84828066e0d1a019b82b28066e0042019b82ae8066e0e06019b843d8066e0526019b84758066e0aae019b83db8066e0c6601fe8093c2514024f062b0093c11c4024f04730093c1794024f03970093c24b4024f08170093c24fc024f057d0093c014c024f04750093c1354024f05890093c1f5c024f07b10093c1504024f02db0093c11dc024f077d0093c1154024f04530093c1164024f02b70093c113c024f02c70093c1394024f02b10093c0b04024f07a10093c0e4c024f01210093c0a7c024f01050093c126c024f070b0093c0f44024f083b0093c2414024f05430093c0424024f00210093c15ac024f05650093c1574024f087b0093c049c0337074100cdc1d3c0337059300cdc1a34033706a700cdc20540337075300cdc037c033702bd00cdc03540337025b00cdc025403370665004f4049e08360127849f8049e05a6012783058049e0c12012780cd8049e0946012781898049e0d7201268082c24fc020b00530082c1394020b09450082c11cc020b02e50082c2484020b09230082c1fcc020b01050101c1d3c040704d90101c182c040706090101c04a4040705a5024b4066e053e019b80958066e102a019b80e181c52013f0895004fc1e84013f0393004fc11d4013f0945004fc21bc013f01a5004fc18ac013f02c7004fc0484013f06c9004fc11cc013f0471004fc205c013f081b004fc027c0337027300cdc21d40337075900cdc09540337088500cdc23fc0337088700cdc122c0337048500cdc1d04033702cf00cdc1144033702cd00cdc18240337019b0101c1fd4040703730101c0dbc040703710101c0d4c040705430101c1624040707010101c1e64040708390101c2144040705e30101c1ce4040702950101c0a8c040702b502be4066e112a019b840b8066e08ea019b84a28066e10de019b80908066e013e019b81398066e11fe019b83a08066e0c56019b84428066e090a019b82288066e0c12019b812a8066e110e019b81678066e0916019b81688066e0a52019b82388066e1036019b83ac8066e0f42019b81c98066e0582019b81638066e127e019b846c8066e0822019b83a28066e0406019b831a8066e121a019b812e8066e0a3a019b82a78066e0aea019b815d8066e0496019b81248066e124a019b82a18066e0faa019b82a98066e0b12019b82b58066e0c8a019b83238066e0bc6019b82b28066e026a019b82a48066e0322019b830e8066e033606268101c22540407009f0101c11d4040709450101c21bc040701210101c09cc040708ff0101c23640407062b0101c2214040704850101c1144040702d10101c0954040701a50101c24fc0407029f0101c1114040704710101c0ccc040702030264c1624099304410264c0d6c099303170264c227409930295038041146112a045184a28114608ea0451838c82152066702930199c147c066705210199c11b40da10203844a8080e013e0203823a8080e128a020384378080e0242020381398080e11fe0203846c8080e102e020383a08080e0c56020384428080e0916020381688080e04aa020382948080e10ea0203849f8080e053e020383648080e06660203814b8080e0c660203835a8080e0da20203810181146067e0451818681146057a0451814a81146029a0451838a81146038608148199c205c066704750199c25140667086f0199c04840667009f0199c09cc066708ff0199c1d040667062b0199c22140667048b0199c21d40667093f0199c1b24066704730199c11c4066703330228c088408a304c30228c0cfc08a3030d0228c1ea408a302f50228c15f408a3004b0228c048c08a3001d0228c04ac0be9) (ReplayFast.packedGroup 3 0x12781fc8049e07ea005c8084c24fc0213029f0084c20540213068d0084c11d4021301090093c0b44024f01af0093c100c024f01a90093c12f4024f07030093c1d04024f062b0093c003c024f02510093c22b40a91010980848049e01be012783538049e127e012780258049e0562012780908049e128a012783648049e08ea012782398049e0b420127806a8049e057a012780958049e054a0127804a8049e0122012783a08049e1272012782a48049e0cae012784568049e0f3201278317821b201ff0895007fc150401ff0499007fc130401ff02db007fc048401ff0945007fc24fc01ff029f007fc11d401ff0473007fc11c401ff044f007fc1c1c01ff0457007fc114c01ff0455007fc066c01ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10982bc804260a86010982b5804260aca010982ae8042610f6010982ab804260f660109840b8042605b6010983be8042608fa010982418042608ee010982bb80426128a0109828e80426053e010982398042608860109823880426053a010983468042600960109835380426102a0109803a804260d5a01098395804260212012782be8049e0a8a) (ReplayFast.packedGroup 1 0x109844a80426127e0109823a8042601fe0109847980426072e0109840d804260a8201098260804260932010983d0804260726))))
def a2 : List (Nat × Nat) := [(79,0xe060ff073038417c09302f015809e02e), (127,0x38419c0c9049817809e03b), (130,0xe060e1067024c0f407102f016c0ac0540270120076022), (132,0x38419c09302f013c07601d), (409,0x8003841bc0cf056027011a08a), (552,0xe06100076033c126070)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd803a803f60d5a00fd80f0803f601be00fd8038803f60f6200fd8353803f6102e00fd828e803f6057200fd8221803f610e600fd8495803f60a5200fd8158803f6024200fd814f803f600b600fd8030803f6057a00fd8201803f6025600fd844e803f601aa00fd83a0803f6054a00fd832b803f604d200fd837c803f6047200fd825e803f60cd200fd839e803f6099600fd807e8049e0fe601278093804a60f6e0129848b804a60f020129830e81522024f06050283403f6112a00fd8149803f6054a00fd84a2803f60a7e00fd837b803f60a3a00fd816c803f6024200fd849f803f6073a00fd8048803f607a600fd82a4803f601fa0127848b8049e03ee012783028049e005e012783578049e017e05188087c2254021f04750087c206c021f055d0087c21ec021f05570087c24fc021f068d0087c012c021f074d0087c01d4021f06ad0087c0784021f00b70087c0b04021f02d90087c03fc021f06f70087c2514021f04b70087c21bc021f02c70087c0424021f07b10087c1a9c021f00e10087c1624021f08170087c1474021f02b90087c0484021f02990087c1e9c021f05e30087c171c021f042b0087c109c021f042f0087c2424021f010f0093c016c024f02bd0093c100c024f012b0093c1d04024f06570093c1be4024f01d3025e4043e112a010f84a28043e0dee010f828e8043e08ea010f825b8043e10de010f80078043e11d6010f82a48043e042e09168084c2254021306a70084c24fc0213004b0084c1a34021304750084c206c021300e10084c1624021309450084c0a7c021304450084c110c021308390084c2024021305430084c178c0213056b0084c243c021305650084c15dc0213055d0084c15140213087b0084c0fe4021303f50084c155c0213005d0084c204c02130075040a40386056200e1809080386127e00e1814f80386088a00e1822180386087e00e182208038609aa00e1818b80386107200e18353803860a8600e1844e803860ad600e18409803860aca00e182ab803860aba087a8012c2254004b01050012c2514004b00ff0012c14fc004b06f70012c1474004b02b90012c110c004b04750012c12dc004b086f0012c21cc004b02c70012c0b64004b02db0012c24ac004b05290012c0ac4004b02c10012c0484004b093f0012c24cc004b02990012c11cc004b04710012c12e4004b08c10012c202c004b057b0012c20e4004b04c50012c2024004b05030012c13e4004b079d0012c14ec004b00530012c150c004b05470012c1a34004b06a70012c1344004b00f50012c0f64004b056b0012c1604004b05650012c1574004b00250070c094401c306570070c09a401c306f90070c08e401c304bd0070c0a4c01c301af0070c03840213081d0084c0354021305d70084c21ec021302a50084c0254021300910084c0edc021305570084c130c021305490084c1d34021309170084c07dc02130071039140386052600e182ae803860ab600e182ac803860d4e00e1849f803860d1a00e1814f80386088a00e182218038601be00e1806d8038601c20109840a804261026010982ab8042610f6010981d080426004e010980fb804260a920109830e81452004f04450013c110c004f05910013c1814004d0025835380096127e002583468009600a6002581588009602420025814f8009605320025823a80096088e00258239800960e8200258095800960c12002580d480096120e002582eb80096078a002583de8009610ba0025844e8009601be002580788009601ba002580e48009607ba002580368009600b60025802e80096036e002580dc80096021e00258088800960526002580a680096003200258012804260c4e0109802080426018600308082c2254020b09450082c03fc020b053f0082c1bdc020b051d0082c0ae4020b04430082c11d4020b04b70082c21bc020b08730082c0b1c020b02d90082c0b6c020b092b0082c0ac4020b02c10082c0484020b093f0082c24cc020b04470082c11cc020b044b0082c11c4020b029d0082c1d3c020b06350082c2434020b02530082c242c020b08270082c0954020b07ed0082c1d8c020b05f10082c12f4020b02b30082c18fc020b02930082c0414021303970084c12e4021308c10084c15ec021308390084c20240213053b0084c06bc021305430084c151c021300f50084c0a1c0213056b0084c1604021302670084c1594021307410084c0a94021305490084c222c0213061d0084c0534021300e1005140416097a0105833480416058e01058158804160242010584a28041608ea0105823980416102e0105840d804160e82010580d180416050e0105813380416054a010580828042607920109807a804260bc6010982c4804261092010980f381432020b07a10082c0e4c020b01210082c24fc020b029f0082c0a64020b04450082c11cc020b04430082c11c4020b05770082c15e4020b09250082c150c020b056b0082c1594020b055d0082c1524020b087b0082c1874020b014d0082c155c020b00a30082c204c020b07b70082c02a4020b00a70082c0714020b06070082c141c020b074d0082c01ac020b05310082c13f4020b004f02e4403fe112a00ff84a2803fe08ea00ff8239803fe08e200ff82a0803fe05b200ff807f804161256010583f08041606f2010581be8041606f601058193804161242010582f2804160b120105815c80416078e010581cb804160a3a01058491804160e0e010583a7804160b060105826c804160942010582be8041603520104807fc225401ff0541007fc0b6c01ff02b1007fc0b0401ff0945007fc24fc01ff029f007fc11d401ff0447007fc11cc01ff044b007fc11c401ff04c1007fc126401ff07a1007fc0e4c01ff00ff0084c1474021308f30084c1df4021305790084c0e5c021304770084c150c0213081b0084c15ac021305650084c15740213087b0084c0424024f05930093c1d3c024f06350093c094c024f08cb0093c1d8c024f05f10093c197c024f06630093c11a4024f025f0093c227c0e49) (ReplayFast.packedGroup 4 0xfd8084803f60afa00fd83a6803f600ea00fd8356803f6038600fd806f803f6016e00fd8353803f6102e00fd83d0803f6072600fd8221803f610e600fd828e803f6125600fd8294803f6056200fd8090803f6088a00fd82bc803f60a8600fd82b5803f6021e00fd8205803f6083600fd820e803f601fa012781498049e024e012983fd804a60c82012980948066e0762019b82aa8066e11da019b804a8066e126a019b83db8066e01aa019b82658066e0c66019b80d48066e097a019b83598066e04a207408094c0ae4025302c70094c1b24025304750094c02b4025305f30094c02c4025302cb0094c1524025302a50094c09ac0253021d0094c099c025302390094c19bc025302d10094c0af4025301b503a04049e112a012781498049e128a0127829f8049e0dee0127828e8049e0572012782218049e08ea0127825b8049e10de012784398049e058e012784958049e0a520127843b8049e024e012982a4804a604d60129810b804a6047201298133804a6057a01298128804a605a20129838a81d02024f061d0093c0044024f078103db403f6112a00fd829f803f6020a00fd8012803f6072e00fd8239803f608e200fd8160803f605b200fd807f803f60dee00fd823a803f6128a00fd825b803f610de00fd8163803f6021200fd82be803f60f4200fd81c9803f60af200fd82a1803f60ad600fd8087803f6081600fd840d803f60aba00fd843d803f60aae00fd849f803f60d1a00fd8025803f60e9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfd82ab803f6127e00fd8346803f6009600fd8239803f608e200fd8160803f60a7e00fd816c803f601fe00fd837b803f6128a00fd825b803f610de00fd8163803f6020a) (ReplayFast.packedGroup 0 0x3f6112a00fd823a803f6004a00fd81cb803f6103600fd82ae803f610f6))))
def a3 : List (Nat × Nat) := [(18,0x1bb81c209302f015809c03b), (19,0x2c00440126090038814004000c005002000c004), (112,0x2701260730300178076022), (126,0xbf00e104981780ac04e02400ec03a00e), (127,0xe1067024c0bc03b), (130,0x38413a09302f015809c03b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c2807ec225401fb0025007ec24fc01fb07b3007ec1fc401fb0393007ec251401fb00ff007ec14a401fb0445007ec110c01fb0575007ec1de401fb0251007ec09b401fb0003007ec20cc01fb0239007ec04340aa9000b849f8002e0c0e000b83d98002e0f0a000b82228002e0886000b82788002e001600fd83bc803f600060554805fc03fc017f00a5005fc0094017f0311005fc1fc4017f0393005fc0c1c017f0593005fc21ec017f055d005fc1594017f056b005fc150c017f0851005fc24fc017f02c1005fc00dc017f0901005fc1ecc017f0471005fc11cc017f0503005fc1794017f0397005fc0c6c017f0657005fc11d4017f0317005fc1624017f0177005fc0474017f00e9005fc0484017f0945005fc1114017f02ed005fc18cc017f01fb005fc1db4017f0293005fc02fc01fb0333007ec148401fb0255007ec0ae401fb092f025e402fe117200bf845b802fe112a00bf8364802fe05da00bf8319802fe128a00bf8294802fe040200bf8183802fe10fa00bf82c9802fe10f600bf849f802fe106a00bf80fb802fe0ac600bf828e802fe03e600bf8398802fe08be00bf83ea802fe095200bf830d802fe04aa00bf8362812f2014b08950052c2514014b05290052c1b24014b06410052c1874014b06050052c1844014b030d0052c0c2c014b02ed0052c0c24014b06330052c07ec10690037845c800de03c2003780bb800de059a00378012800de01fe00378090800de128a0037823a800de08e600378238800de0c1200378017800de006e00a5820d80296029a00a580a580296028200a58052802fe0b2600bf8281802fe060e00bf818b802fe062200bf8185802fe10f600bf82f2802fe10fa00bf82c4802fe0fe200bf82ae802fe072e00bf82ca802fe072600bf82b2802fe102e00bf839c802fe0b0e00bf82f1802fe0ad600bf82a1802fe10a200bf82ba802fe0ef200bf809b802fe0de200bf8320802fe0c0a00bf8186802fe042e09168052c2254014b02550052c11d4014b09450052c21d4014b062b0052c065c014b00e90052c14a4014b02c10052c24fc014b06c90052c18d4014b090d0052c0974014b051d0052c153c014b02bb0052c092c014b02490052c2304014b09250052c22fc014b07d50052c0e5c014b05890052c191c014b06450052c161c014b05e30052c189c014b01350052c1904014b06050052c0644014b07a30052c0b3c0edd0037844a800de116a0037812a800de08ea003784a2800de10ea00378315800de05aa00378304800de05a6003780e1800de032e003780bb800de0a5200378160800de127e00378499800de0d9200378239800de08e200378449800de0b1200378052800de0c6a00378486800de0d660037812e800de0a3a0037815e800de057600378125800de04920037822e800de0e2a0037841e800de0faa00378168800de034e003780d4800de0a8e00378322800de0d7a0037827a800de059e003782fe800de0cc600378317800de04560037813d800de08ee003782c3800de0b0a003781cb800de0b160037825c800de0af6003782a9800de0986003783b8800de006e00bf83da802fe004600bf8320802fe02c609408052c22e4014b08b70052c1824014b02cd0052c2514014b04730052c11c4014b03130052c164c014b05030052c0c44014b05e50052c1fc4014b03970052c0e4c014b07390052c0c1c014b087b0052c21f4014b055d0052c1594014b056b0052c150c014b08510052c187c014b016f0052c157c014b06410052c1814014b06110052c24f4014b03090052c019c014b059503db4019e112a006784a28019e0a52006783648019e0c66006780fd820d2005f01210017c12f4005f01a3040c40096112a0025807f8009605820025809080096128a0025849f80096053e0025823a80096088e002582228009608e6002582218009608960025829f8009612560025816c800960dee0025828e80096057200258012800be0ec2002f81fe800be0ebe002f8493800be0aee002f83ad800be081a002f81e8800be0836002f820f800be1182002f82a1800be072e002f82b5800be102e002f82b2800be0aba002f843d800be0aae002f8409800be0aaa002f8027800be00ce002f8054800be005e00a582c9802960e9e00a5831a8029604a600a583a0802960ec600a58305802960c7e00a48017c2254005f01210017c24fc005f053f0017c0b64005f00250017c0ff4005f04450017c0b04005f04430017c2514005f00ff0017c1bdc005f051d0017c0ae4005f09270017c1034005f04730017c1d84005f075b0017c150c005f056b0017c1594005f055d0017c21ec005f05570017c204c005f029f0017c0f44005f075f0017c1554005f004f0017c019c005f01e10017c070c005f00a90017c01d4005f00710017c15dc005f08c10017c0e5c005f08170017c107c005f041d0017c106c005f03fb0017c0fa4005f03ef0017c11d4005f04b70017c21bc005f08730017c0b1c005f092b0017c14a4005f029d0017c1a34005f06a70017c03f4005f00a50017c09ac005f02390017c0a4c005f01f70017c016c005f00610017c1edc005f06050017c00bc017f00bf0082c0a94020b00950082c159c020b08770082c099c020b02d10082c0364020b07410082c195c020b06f90082c12f4020b066900ec4036605a600d98304806ea017f00df005fc24fc017f004f005fc0ac4017f0121005fc1114017f00d9005fc1664017f03df005fc0444017f012f005fc14cc017f0609005fc1abc017f00bf028c402960a9200a5830e80296012200a4807ec11d401fb02bd007ec094401fb0741007ec182403650025823a80096128a0025807f800960a7e0025825b8009610de00258163800960dee0025816c8009605b60025816080096088a00258221800960f42002581c980096020a00258012803f6072e00fd840d803f601c200fd82c4803f601ea00fd82bc803f60a8600fd82b5803f60aca00fd82ae803f610f600fd82ab803f60b2600fd8409803f201eb03c9007ac03d40bc5) (ReplayFast.packedGroup 3 0x3110006c0b74001b031b0006c21ec001b05e50006c1624001b09010006c1574001b03970006c1ecc001b07390006c0294001b000d005fc02fc01fb030d007ec22ec01fb00ad007ec24d401fb05e3007ec020c0aa9000d807f80036014a000d8012800360622000d83f8800360726000d8183800360b26000d843d800360aba000d82b2800360ad6000d82a18003610a2000d823a80036062e000d82c4800360626000d84a28003608e2000d8239800360a06000d82f280036072e000d839c80036127e000d83d98003605ba000d808e8003600e2000d8222800360886000d814b800360c0e000d83c2800360e46000d8149800360016000d81858003601fa000d80068041607c6010582aa804160f5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbf81cb802fe097200bf8222802fe088600bf8261802fe0c8200bf8056802fe126a00bf8057802fe0aaa00bf804b802fe010605ea8006c00dc001b00b70006c0094001b00ff0006c0ac4001b02c10006c0484001b09450006c24fc001b04750006c1114001b04730006c110c001b04710006c0c4c001b05930006c140c001b03070006c0c5c001b) (ReplayFast.packedGroup 0 0x2fe102e))))
def a4 : List (Nat × Nat) := [(5,0x33995f822009302a014009e030016804401a004), (6,0x11f070827012607102f00f007601c), (18,0xe1049817809c03b), (23,0xbf03f812607d038817809e03b), (27,0x11f070824c0fa07102f00f007601c), (51,0x70833c15e0ad054824c122010), (82,0x38419e09c04981c406201c), (95,0x3a01c5cafc12e057024c0e206e01f00ec01c004), (108,0x5f00fa07a03a01c40d803c), (122,0x1d08e060e406381a8092047)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f808b804be0496012f8035804be00d2012f8103804be009e012f801d804be007a012f8355804be05c205548094c00940253093f0094c1ecc025300ff0094c111c0253044b0094c2434025302530094c00dc025302550094c17c4025307b70094c00bc025302930094c181c025306050094c048c025301dd00154014e112a005380848014e004a0053849f8014e0f660053807f8014e128a005382238014e089600538029804a60c6a01298093804a60a3a01298486804a604a60129801b804a604aa012982f8804a60f6e01298017804a6052601298303804a60c0a01298091804a603ba002a8093c0094024f093f0093c1ecc024f01210093c0a7c024f04490093c111c024f04450093c11cc024f04430093c11c4024f01170093c01ac024f00690093c1d34024f004f0093c15f4024f04fd0093c1554024f07af0093c00cc024f07710093c1f54024f06ab0093c092c040d0117849f8045e0892011782238045e0c0e011783228045e0fa6011783ab81eda022307a10088c0e4c022309450088c11c4022308390088c15d4022307d703ac4014e112a005383d08014e0726005380848014e0c12005380128014e127e005383d98014e059a005384a28014e01fe005382948014e0d920053823a8014e0892005382238014e08e6005382388014e0626005382c98014e0a06005381838014e062e005381888014e014a0053839f8014e10f6005382f28014e0afa005382c48014e0aba005381cb8014e00a6011180d4804460e9a011182b280446102e0111839c80446054201118303804460c8a011183dd804460ad601118176804460a86011183ab8044610a201118401804460aea01118087804460c560111812a804460d660111836780446057a0111823680446057601118126804460f2a0111818c8044605220111809c804460de2011182d180446022e059a8087c2144021f09450087c12f4021f002f0087c07ac021f01ed049740426112a0109801280426127e010983d980426128a0109807f804260a52010981608042608ea010982398042608e2010980848043e0626010f82c98043e0a06010f81838043e062e010f81888043e0636010f80528043e10f6010f82f28043e0b12010f83f88043e0cae010f82ae8043e072e010f81c98043e0aca010f839c8043e0ad6010f82a18043e021e0111839f804460afa01118401804460aea011183a68044604a201118150804460f76011183598044604b60111825e80446049a011183bb80446027203188087c2254021f01090087c0c1c021f05930087c21ec021f055d0087c1594021f056b0087c150c021f04750087c0c5c021f05890087c0c4c021f09450087c0094021f04710087c11cc021f05030087c1794021f03970087c1ce4021f03110087c1fc4021f03930087c0c6c021f06570087c03fc021f00a50087c0b74021f093f0087c1ecc021f05290087c0b04021f01210087c1124021f04470087c03f4021f07d50087c18dc021f010d0087c1a14021f06890087c181c021f02ed0087c1d5c021f051d0087c15e4021f02510087c1acc021f025b0087c12f4021f02bb0087c0934021f03190087c061409a5010d849f804360f66010d809080436053e010d8222804360886010d83b48043600d2010d802780436007605548084c00940213093f0084c1ecc021300ff0084c04840213029f0084c11d4021304450084c11cc021304430084c11c40213074f0084c1d040213032b0084c0bac021308170084c0e5c021308c10084c0414021307b70084c181c0213006b0084c01a40213074d0084c013c0213057b0084c00ec0aa90105844a804160c6a010584a280416127e0105822480416088e0105823880416006e0105828e804160a9e010583ac8041601fa010583ab81f5201fb06450417401f6112a007d84a2801f6006e007d828e801f60c6a007d8294801f60582007d8364801f6088e007d8225801f60ec6007d832f801f60da2007d812d801f6096a007d822f80802006f025303f640036112a000d801280036128a000d807f800360a52000d816080036006e000d8006801f60e9e007d831a801f606fe007d8480801f600fa00fd830e803f60c0a00fd81a7803f60d7207b6803ec048400fb00b7003ec11d400fb0741003ec0bac00fb0933003ec251400fb0385003ec151c00fb093f003ec1ecc00fb05e1003ec02fc00fb0817003ec0e5c00fb04b9003ec20e400fb0543003ec15ac00fb0565003ec230400fb00a9003ec01c400fb06c9003ec111400fb0443003ec01f401fb0555007ec013c01fb00fd0082c1edc020b06b90082c07ec020b076d0082c1524020b04ab0082c0a4c020b00910082c153c020b014f0051403f608ea00fd83a0803f6102e00fd81cb803f6118200fd8090803f6127e00fd814b803f60c0e00fd829b803f60d8200fd8391803f6069e00fd8149803f60c7e08fa803ec11d400fb0741003ec205c00fb0397003ec12e400fb0839003ec150c00fb056b003ec159400fb08c1003ec24fc00fb07b3003ec24cc00fb0945003ec0e1400fb0547003ec02a400fb0071003ec01f401fb05eb007ec042401fb0297007ec181c01fb0537007ec041401fb0029007ec0cf401fb03a9007ec0eac01f9010984a2804260f6e0109835c804260eda010982a4804260526010980a280426012600a2803ec11d400fb0741003ec205c00fb0397003ec12e400fb0839003ec150c00fb056b003ec159400fb08c1003ec24fc00fb07b3003ec0cac00fb0071003ec251400fb06c9003ec110c00fb0471003ec03e400fb007d0084c03f4021305610084c0414021307b70084c0214021301fb0084c0a44021304ab0084c165c0213054f0084c00ec0eb10105814b804160c0e0105829b813ba01fb093f007ec110c01fb0773007ec0db401fb0039007ec165c01fb0291007ec021401fb0787007ec000401fb069d03ea402160d92008583db8021603f60200803ec11d400fb0741003ec205c00fb0397003ec12e400fb0085003ec01f401fb0771007ec1dcc0679) (ReplayFast.packedGroup 3 0x4730029c11c400a707b30029c042400a706090029c014c014b03f10052c0fa4014b00fd0052c1624014b07f10052c1f54014b03930052c18dc014b012f0052c1474014b02b90052c04a4014b03130052c164c014b05030052c0c1c014b02dd0052c0294021b05e50086c21ec021b010d0087c0e5c021f055d0087c181c021f08170087c1ce4021f05650087c0bb4021f056b0087c150c021f08510087c1de4021f010f009ac03cc026b062b009ac0954026b06b3009ac1b3c026b046d009ac0aec026b024d009ac1e54026b0319009ac0a44026b0139009ac166c0de1012f849f804be0242012f8012804be0f66012f807e804be0faa012f831b804be053e012f8224804be088e012f8222804be0886))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10d82ff804360c7e010d833b8043605e6010d827980436040e010d818280436049a010d8017804360346010d80a6804360606010d80f781952021302bb0084c0934021303030084c06140c9d00a5845c80296060e00a5843e8165200a708950029c0b3400a700250029c251400a700ff0029c14a400a701210029c24fc00a706c90029c11d400a7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10d812a80436097a010d801b8043604a6010d83a780436004a010d849f804360892010d8223804360896010d8150804360d0a010d8303804360c8a010d83e9804360ec6) (ReplayFast.packedGroup 0 0x10d807f80436121a))))))
def a5 : List (Nat × Nat) := [(6,0x8f838412607102f00f007601c), (27,0xe10668274126091), (41,0x2bf04781c2093038817807601c), (62,0x3841b80cf04e824c122010), (66,0x2bf034019e0af050024c110010), (82,0x2bf827012601c), (126,0x23c05701f007c03200e), (130,0xd3411e070833c13a09304880f804400e), (132,0xbc03841b2099049824010007f03e815c06a010), (134,0x70833413a0930388178076021), (136,0x6730678330126056), (139,0xafc0e10648280126021), (147,0x57e08f03841920a004981780ac03b), (151,0x2bf04781c20c904981780ae03b)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7630016c12f4005b02530016c0964005b074b0016c068c005b051d0016c153c005b07910016c075c005b01170016c1d64005b01e10469400ae112a002b8012800ae127e002b8006800ae0652002b84a2800ae08ea002b842a800ae072e002b825c800ae1072002b82a1800ae0ad6002b82b2800ae0aba002b843d800ae0aae002b83d9800ae1182002b8499800ae0702002b82a3800ae070e002b82c6800ae01fe002b8087800ae0716002b8173800ae062a002b8029800ae0a52002b8090800ae0d92002b8223800ae0896002b8015800b60a92002d8016802460122009383db8024e0c0e0093829b8024e012600a384868028e04a600a3812a8028e0be200a3825e8028e052600a383738028e0e9600a380d18028e093e00a380ee8075a012708950049c0094012705370049c24fc012706070049c03fc012709450049c11c40127051d0049c153c012707590049c13c401270071009740246112a0091841c802460a86009182b5802460aca009182a480246127e009182ae8024610f6009182ab802460f660091831a80246128a00918294802460d920091823a80246088a009182218024608e20091814b80246006e00918082802460a3a009182a78024601520091825d802460eb2009180a88024605260091805180246113600918152802460126009180488040e0986010382f58040e0aaa0103843b8040e010a010380fd8040e01f20103801d8040e0522010381118040e054605968016c2254005b03290016c2514005b04750016c2154005b03970016c12e4005b08390016c150c005b056b0016c1594005b055d0016c21ec005b05570016c18d4005b05290016c188c005b06210016c184c005b04c30016c0bfc005b03390016c0214005b00370016c07d40a39002b844a800ae004a002b849f800ae0652002b84a2800ae08ea002b842a800ae072e002b825c800ae1072002b82a1800ae0ad6002b82b2800ae0aba002b843d800ae0aae002b83d9800ae1182002b831a800ae1266002b81c0800ae0a8e002b81c3800ae0b1a002b8173800ae01fe002b8090800ae088e002b8222800ae0886002b8225800ae08e2002b835c800ae0c7e002b83db800ae11f6002b83b1800ae0c0e002b829b800ae0526002b80fc800ae057a002b828e800ae0a9e002b83ac800ae025e002b8038800ae019e002b808e800ae0056002d82fb800b6005a010383488040e11de0103819c8040e0ee6010381b48040e007a0103809a8040e0aaa010380818051e0b3a014780a38063e0bd6018f82508063e031e0191808c80646085200ca809ac1e1c026b0001009ac1a740fa9010f844a8043e128a010f83648043e08ea010f83a78043e0cae010f844080c5200a708950029c182c00a709450029c1b2400a704750029c0e2c00a708d90029c196c10ad000d80128003601fe000d849f80036059a000d80068014e0566005383438014e0d26005383518014e0c160053803e8014e0f66005380298043e00e2010f808e8043e02ee010f82878043e021a010f83a78043e0c6a010f847d8043e11b2010f81758043e0526010f835c82132021b02cd0086c2514021b04750086c11cc021b04710086c164c021b05030086c0c1c021b03170086c0c44021b05e50086c21ec021b05890086c1fc4021b03970086c1574021b07390086c0e4c021b05650086c15ac021b05430086c2144021b06eb0086c05b4021b08530086c178c021b07c70086c04dc021b01190086c0f840ef1007d8160801f6014a007d83a7804a2001b08950006c0094001b09450006c03fc001b05290006c0b04001b093f0006c11d4001b04450006c11cc001b04710006c003400fb0053003ec155c00fb00a5003ec1d3c00fb0635003ec04a400fb010d003ec147400fb007d0087c18ac021f08750087c0954021f025d0087c092c021f04550087c1f54021f00870087c0a54021f00230087c17b4021f02410087c24f4021f070102314021e127e008783228021e0242008783a68021e01fa008784318021e02220087843d8021e0a86008782ae8021e0ad60564803ec225400fb0945003ec147400fb02b7003ec182400fb074f003ec009400fb00ff003ec048400fb093f003ec12f400fb002f003ec057c00fb01a3003ec077400fb01ed003ec07bc00fb0531003ec01f4010f06070003401f6116e007d831a801f60e9e007d8043801f60d72007d803e8043e057a010f838a8043e029a010f82af8043e063e087a8043c1824010f05310043c1fc4010f03930043c0b34010f04470043c112c010f02ef0043c21ec010f055d0043c1594010f056b0043c150c010f08510043c15d4010f061f0043c052c010f02f30043c1c54010f063f0043c0af40ec5000780af8001e0c12000781668001e053e0007814b8001e003a000783028001e0246000783658001e00d20007836b8001e02da000782878001e093e000780148001e0296000780438001e0746000781488001e074e000780218001e0b7e00068086c2254021b02c10086c0034021b00530086c0294021b074f0086c04a4021b06350086c0b34021b00250086c2514021b00ff0086c14a4021b093f0086c111c021b044b0086c0ae4021b090d0086c094c021b00370086c0954021b05f10086c12f4021b02930086c057c021b010d0087c1d8c021f01f90087c19a4021f05ff0087c197c021f06630087c096c021f002f0087c068c021f01dd0087c07b4021f01ef0087c14c4021f010f009ac0074026b0115009ac187c05e5010f825e8043e0cd2010f80128043e02be010f80908043e127e010f814f8043e0532010f82398043e08e2010f84158043e00d6010f80348043e009e010f8087804d60faa01358417804d600660135827e804d610c6013583b2804d60b8e013582e4804d609a20135839180c02021f04bd0087c057c021f04490087c111c021f029b0087c082c021f024d0087c0a44021f079b0087c043c026b01230016404a606fe09008087c12f4021f06690087c0484021f02f30087c0c0c021f02f70087c18740da9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d8432800b60faa002d8322800b60f2e002d842b800b6021e002d8029800b60242002d8499800b608e2002d827d800b60ae6002d82a7800b60a86002d83ac800b60ad6002d81f8800b6025e002d82b2800b60dce002d8074800b60a92002d82b0800b60c36002d83098189a005708950015c03fc0057000d0015c043c005700250015c0484005709450015c24fc005709330015c11d4005704470015c112c005704710015c0ca4005708550015c0e1c005703810015c0c540057038b0015c0e5c0057058d0015c151c005706350015c12e4005708c10015c20e4005705430015c15ac005705650015c15740057087b0015c155c005707b30015c00ac005b06010016c0b5c005b065f0016c18ac005b) (ReplayFast.packedGroup 2 0x93825e8024e08ea009382c58024e0e82009383668024e034601b68048c04bc024d002d844a800b601fe002d8015800b60cb6002d831a800b6128a002d8294800b608ea002d8364800b61106002d8006800b60e32002d8485800b60a3a002d822e800b60952002d812a800b6097a002d849f800b608c2))))
def a6 : List (Nat × Nat) := [(3,0x2e011e08803f819e07f03e81e80e205e02a013c09003e01e008003e011), (6,0x1c2093038817807601c), (21,0x1e00e1049817807601c), (22,0x69a2bf038413a09302f00ec04401c), (41,0x3f01c20cf04981c007a03b), (62,0x57f070824c0f801c), (67,0x5a708f033c19809302f00ec03200e), (72,0x2bf04781c20c9050024c0bc03b), (73,0x1d042f80fe07e03e0126072036017007803b), (134,0xb8053813809304001c40c805e02780c003800e), (135,0x1fa0e1067824c0e001c), (148,0xafe0fc04981f00c001c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x908082c2254020b00ff0082c0094020b04bd0082c00ac020b09330082c2514020b05470082c014c020b000d0082c1a9c020b093f0082c012c020b068d0082c14a4020b01210082c1b24020b02990082c11d4020b01050093c0e2c024f032b0093c0bac024f06e70093c215c024f08790093c1e5c024f078d0093c0d3c024f033d0093c14ac024f04910093c1e2c024f08dd0093c184c024f06270093c1abc024f06d70093c07a4024f00210093c1eac024f01ad0093c1c4c0bad0105844a8041601fe0105801280416097a010580158041600a6010582bf80416001a0105835380416127e010583468041605620105809080416128a0105814f804160d920105823a80416089a010582248041611020105848e804160652010582c6804160b1e010581cb80416097201058460804161072010582a1804160ad6010582b2804160aba0105843d804160aae010583d980416102a010580388041600e60105803a80416016e010580f080416012201058347804160d3e01058366804160f1e0105800180416020a0127844e8049e03a60127805d8049e059e012783b88049e0f8a0127834b8049e0546012782568049e0a5a0127834180d62020b093f0082c0ca4020b04b90082c20e4020b05430082c15ac020b05650082c1574020b087b0082c155c020b07b30082c0b9c020b06a70082c012c020b02b10082c0a64020b04450082c11cc020b04430082c11c4020b01ad0082c06bc020b05eb0082c15ec020b01030082c0d64020b08e50082c21ac020b008302aa4040e112a010383198040e052e0103849f8040e0d1a0103814e8040e128a010382948040e0582010383648040e0146010380428040e0526010381488040e00b6010382828040e057a010383ea8040e049a025a8001c24fc000707b30001c1a34000707b70001c14dc0007049f0001c00a4000700130001c23dc00070003029d4028e03f608608049c18cc09750091825e8024602420091849f8024608e600918238802461056009180eb8024603aa009182bd80246035a009180c4817aa00a708950029c251400a706c90029c11d400a7015f0029c1d2c00a707410029c163400a706570440400ae097a002b8006800ae0d4e002b8012800ae01fe002b8090800ae128a002b849f800ae053e002b8499800ae08ea002b8169800ae0346002b8306800ae0056005380178014e03ae005380ec8014e0e3e005382868014e095e005380b28014e097e005382c48014e102a005380e18014e0a62005383f88014e0726005380168014e0a86005382b58014e0ace00538029802460cb6009181c0802460b1a009182f58151a00a7093f0029c0a7c00a704af0029c205400a701c30029c11d400a705890029c12fc00a701650029c183400a701a30029c0b4c00a706a70029c251400a700530048c1144012305e30048c0b240123041d00dd4014e112a005380b28014e097e0053823a8014e0b12005383538014e05a6005383068014e03460053849f8014e053e005382578014e102a005380e18014e0a62005383f88014e0726005380168014e0a86005382b58014e0aca005382ae8014e0242005381588014e113a005381e28014e1086005382ee8014e0596005380258014e128a005384998014e08e6005382388014e072e0053848a8014e0972005382bd8014e1012005380c28014e0a8e005383a58014e0b1a005382c58014e0f1a05528016c2514005b05730016c20ec005b08c10016c178c072d002b845c800ae1166002b8169800ae001a002b8353800ae127e002b8025800ae0d1a002b814e800ae004a002b807f800ae0562002b8090800ae128a002b814f800ae0d92002b814c800ae08ea002b8223800ae088a002b8221800ae03c2002b80ef800ae03ce002b80f7800ae102a002b8036800ae107e002b8356800ae103a002b806a800ae01ae002b8298800ae052a002b83d9800ae003a002b8010800ae0f56002b843e800ae054a002b82ab800ae0b6a002b82ac800ae127a002b843d800ae0b22002b843b800ae0446002b82ae800ae0d6a002b8430800ae042a002b82b2800ae0526002b82b8800ae00c2002b801a800ae017600308006c2254001b00250006c03fc001b01210006c2514001b093f0006c1b24001b04750006c11cc001b04710006c00340057010f0015c014c0057002b0016c196c005b08570016c1c64005b08790016c1e5c005b078d0016c14ac005b04910016c00b4012303130048c164c012305030048c0c1c012303170048c0c6c012300a50048c0c2c012303090048c0c64012305e50048c21ec012307b30048c2374012306130048c183c012303970048c1574012305650048c15ac012305430048c23a4012304bd0048c068c012305170048c0c34012300870048c07a4012306270048c0a84012301170048c1dac0123046f028e4021e097a008780908021e128a0087823a8021e03ae008780b281c9a005b08950016c03fc005b000d0016c00ac005b065b0016c2514005b07190016c0b24005b04750016c1b24005b08830016c043c005b00530016c0094005b05290016c0b04005b01210016c18d4005b090b0016c1474005b04610016c1174005b08650016c12a4005b025b0016c1f54005b02550016c0af4005b04bd0016c00b4010f05570043c04a4010f01a30043c1834010f01b70043c070c010f01ef0043c021c012304af00eb400b6112a002d831a800b60582002d84a2800b601fe002d8294800b60056002d832d800b608ea002d8364800b61106002d8006800b60e32002d8485800b60a3a002d822e800b604b6002d815e800b60952002d812a800b610f2002d83c6800b60592002d8087800b600a6002d8048800b60386002d80168024e0e820093829c8024a005b08950016c03fc005b000d0016c00ac005b065b0016c2514005b07190016c0b24005b06c90016c11d4005b08570016c043c005b090b0016c09bc005b02c70016c24cc005b08170016c0e5c005b04b90016c2304005b08090016c00b4014705470051c104c0bd5) (ReplayFast.packedGroup 3 0x1298025804a60d1a01298090804a6128a0129814f804a6089a01298224804a608e601298238804a6102a01298415804a60d5e0129805b804a603c201298157804a61032012980ea804a6035a01298167804a6024e012981cb804a60bc6012980c4804a6031601298216804a60afa012983b8804a60a5a01298256804a60d0604c28093c0b3c024f044d0093c1124024f04730093c11c4024f04b90093c15ec024f018d0093c1dc4024f04ad0093c089c024f06830093c0a8c024f052d026140246127e0091834680246053e0091823a802460e820091819580246102e009181cb8024609720091841c802460a86009182b5802460aca009182ae8024610f6009182ab802460f660091840a8024603c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12f8025804be0d1a012f8090804be053e012f814c804be08e6012f8238804be1032012f839e804be03aa012f80d6804be025e01358036804d607fe013582be804d610c60135841c804d610f6013582a1804d60aba013582b581592025f02cd0097c037c025f01770097c2074025f016d0097c10840bad0129825e804a60cd201298353804a6127e) (ReplayFast.packedGroup 1 0x4be127e012f823a804be0b12012f8094804be0f66012f82ab804be0f56012f8010804be0966012f825e804be0cd2))))
def a7 : List (Nat × Nat) := [(1,0x34d15f8220093048013c06001d), (6,0xe1049817807601c), (21,0x1fc0e104981f40bc03b), (22,0xe8469c339824c0d4066), (41,0x717070833c12607f03e01c80de04f), (67,0x1c0c2fc0fe07c024c10007a03901900bc04f), (72,0x1c5c1fc0fc04982000f806e02f013c07601d), (73,0x100070834019e0c90580244118010), (81,0x1c20cf05802bc12208c), (129,0x2bf047023010007c838419e0af04982440ae03c01c00d403a01a), (130,0x10007f038412607203801900bc03b), (147,0x1bb825c0b804981fc0ee06e02d00f806000e), (148,0x3a103f812607103701900bc04f01d80c003a00e), (151,0x17e07f024c0e407103701900bc05002780ec06001d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d0081c21ec020705570081c1ecc020708150081c01c4020700b70081c0384020700bf0081c0aa40207062f0081c2214020708cb0081c1f8c020707010081c07ec000500e1846b80e2a00db08950036c03fc00db02c10036c003400db029d0036c00fc00db002b0036c095400db062b0036c009400db02b10036c048400db09450036c24fc00db02990036c11d400db04710036c024400db00930036c038400db006d0081c0a54020704b30081c1ecc020700230081c0084020707ab0081c0454020705570081c24f4020707010081c23240207086f0081c0b0c0bad006d8048801b60126006d8166801b60582006d8006801b6053a006d801f801b60056006d8315801b608ea006d82c4801b6004a006d807f801b60562006d8090801b6128a006d849f801b6053e006d840a801b600da0103808e8040e02ee010383db8040e05f6010382ab8040e0fe20103843d8040e0726010382ae8040e0aca010382b58040e0a86010384288040e1192010380b68040e02de010380168040e08460103809b8040e0232010381f081de201c302cd0070c0b0401c3000d0070c0a7401c3003f0070c00ac01c3062b0070c1a9c01c3093f0070c012c01c3068d0070c009401c300ff0070c0ac401c301210070c251401c3029f0070c11d401c302970070c007401c301230070c205401c308c90070c01c401c300750070c05dc01c3049f0070c1b4c01c300290070c1ab401c3016d0070c05bc01c300130070c0f6c01c302c90070c054c01c305c50070c0fe401c303f5002e4024e0582009380068024e053a0093801f8024e0056009383158024e004a0093807f8024e128a0093849f8024e053e0093848e8024e11d2009381cb8024e0a86009384608024e0ad6009382b28024e0aba0093843d8024e0aae009383d98024e102a009380498038600e200e1814b8000a012308950048c11d4012309450048c03fc012302c10048c00340123029d0048c00fc0123002b0048c21d40123062b0048c1a9c0123093f0048c012c012300250048c0ac4012301210048c0a7c012306c90048c024401c308810070c23a401c305430070c15ac01c305650070c157401c3087b0070c155c01c307b30070c205401c300df0070c024c01c306170070c23bc01c303390070c18bc01c308ff0070c221401c3086f0070c0b4401c3020f0070c035401c302a503cc4024e112a009383648024e08ea0093807f8024e128a009381608024e001a0093814e8024e007e009380158024e0c56009384408024e00da02fe8048c1a44012302c10048c00340123029d0048c00fc0123002b0048c18ac012304750048c16240123093f0048c1a34012300250048c03fc012302b10048c0484012309450048c19040123061d0048c1814012306110048c01840123006d0048c1ea4012302fb0048c23140123062f0048c1fc4012305430048c23fc012308850048c0e4c012308510048c21bc012308c70048c0b0c0059006d844a801b601fe006d8160801b6001a006d814e801b6007e006d8015801b604aa006d8315801b6127e006d8346801b6128a006d8294801b6053e006d8364801b60c66006d8368801b60a7a006d815e801b60a3a006d8381801b605260092801fc105c01c1002b844a800ae0056003f825e800fe001a003f8353800fe127e003f8025800fe0d1a003f8012800fe01fe003f8090800fe128a003f814f800fe08e6003f8238800fe007e006d8206801b60792006d81e5801b6079e006d820c801b609f6006d8404801b6070a006d83bc801b61182006d832b801b60a86006d81cb801b60ad6006d81cc801b6123a006d82b2801b600a6006d8334801b61132006d82ae801b605fa006d843d801b60aae006d83d9801b6102a006d8415801b600e6006d803a801b602ee006d80f0801b60afa006d8374801b603aa006d80c2801b60d22006d8320801b60706006d81ab801b60206078e801fc00ac007f04bd001fc0034007f0025001fc03fc007f0945001fc24cc007f0547001fc014c007f003f0036c0b5c00db06570048400fe01fe003f8012800fe097a003f8015800fe1266003f84a2800fe0a8e003f8029800fe08ea003f82c4800fe001a003f8353800fe127e003f8025800fe0d1a003f8090800fe053e003f8239800fe08e2003f8082800fe0cd2003f801f801b60c82006d830e801b60c0a006d8308801b600c2006d840a801b61056006d803a801b601be006d80f0801b6103a006d840c801b603aa006d80d6801b600da012982ab804a60252012d8261804b60bca012d82be804b6072e012d80c48178a025308950094c1edc025306330094c24fc0253068d0094c0a74025309450094c14a4025302c10094c1b24025302990094c028c025300850094c0a4c0253005b0094c0af4025303f50094c096c0253045f0094c1474025302b90094c04b40253051b0094c06240ba1006d845b801b61166006d814c801b6127a006d843d801b60aba006d82af801b60ac6006d82b2801b60ee6006d8033801b60ae2006d817d801b6031a006d80c58176200c3093f0030c12cc00c307b30030c008400c307ab0030c155c00c3093d0030c018400db031f0036c0c7400db006701774018611720061845b80186088a006182218018610fa0061843d801860ab2006182af801860ac60061803381642007f08b9001fc12f4007f0669001fc03fc007f0025001fc00ac007f0933001fc2514007f0547001fc014c007f0475001fc1624007f000d001fc1a9c007f093f001fc012c007f068d001fc0a74007f02c1001fc0484007f029f001fc1b24007f0299001fc1124007f0447001fc1114007f0443001fc04a4007f0295001fc12cc007f001d001fc0084007f07ab001fc0454007f012f001fc0784007f01e9001fc077c007f01e7001fc01b4007f0627001fc2074007f087d001fc16f4007f05b5001fc16dc007f07c1001fc1564007f0591001fc2184007f0293001fc016c007f0061001fc0af4007f03f5001fc04b4007f0041001fc00c4007f03ef001fc1944007d) (ReplayFast.packedGroup 4 0x10580128041600da010580388041601be010580bb8041603860105800980416017e010582c58041605a601058131804160572010582278041610ea010582c4804160a5201058222804160886010582388041608ee0105816380416046e0105844b804160482010580fe80416052e0105836880416057a01058236804160e060105802e8041607f2010583f88041607260105808180416106e0105805680416126a0105800c804160aaa0105804181732020702cd0081c2514020704730081c11c4020704c30081c159c020705e50081c15ac020703970081c150c020705e30081c2144020705db0081c04dc02d90013844a8004e059a001381698004e04aa001383158004e0d4e0013849f8004e0096001383468004e0562001384a28004e08ea001382398004e08e2001381548004e0c5e001384428004e05a2001384658004e01aa001382988004e058e001383808004e0916001380fd8004e0f6e001383028004e02460013824f8004e0c3e001380148004e02da001380098040e00120103804e8040e07b605c08036c225400db09330036c251400db05470036c03fc00db02c10036c003400db029d0036c00fc00db002b0036c095400db04750036c21d400db062b0036c009400db02b10036c048400db093f0036c0a7c00db04450036c11cc00db04430036c11c400db006d0081c1d04020702eb0081c205c0207075d0081c0e5c020704b90081c2304020708390081c150c0207056b0081c15940207))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x105807f804160d4e0105812a80416127e010580258041608ea01058090804160d1a0105814f80416102a0105803a804160d5a0105805b804161266010584a2804160a8e) (ReplayFast.packedGroup 0 0x416112a0105816080416001a0105814e80416007e01058015804160c56))))
def a8 : List (Nat × Nat) := [(9,0xafc17c0b804e82200ff070833c15e09304001f40e206e032013c07c03b011007401c004), (21,0x1fc0e104981c80bc03b), (31,0x13809303981800bc03b), (48,0xe1067824c09e02e01600a002000f), (54,0xe104982000f806e0320178076022), (72,0x7e838412608002f00ec062022), (73,0x7e838412607002f00ec060022), (112,0x3fc1f80de067824c0f8070), (129,0xe8469c0b802b812608003881b80d4064027813006002e), (130,0x57e075838412608003881b80c805e01d80c004400e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b0036c0ac400db01210036c058c00db006d004fc1ce4013f0397004fc12e4013f08c1004fc20e4013f04c3004fc150c013f062f004fc15ac013f0885004fc1594013f02d1004fc1574013f00d5004fc21ec013f02a5004fc155c013f06b5004fc1edc013f06050001401b60026006d8012801b602c6006d8166801b6001a006d849f801b6053e006d8257801b6102a006d80bb801b60582006d814e801b6007e006d8015801b60d1a006d807f801b60562006d8090801b60792006d81e5801b6079e006d8287801b606ae006d83bc801b60d22006d830e801b60c0a006d8308801b60a86006d8462801b6068e006d803380cda002700ff0009c0b040027000d0009c0a740027003f0009c00ac002702550009c24fc0027068d0009c0094002702b10009c04840027029f0009c004c00db03c90036c0f2c00db03cf0036c1de400db05430036c15ac00db05650036c157400db087b0036c155c00db07b30036c205400db01770036c006400db04cd0036c1a4400db06410036c187400db06050036c184400db08c50036c0d5c00db03470036c019c066d0019846b80e02002700ff0009c0b040027000d0009c0a740027003f0009c00ac002702550009c1a9c0027093f0009c012c002700250009c0ac4002701210009c25140027029f0009c24cc002704750009c151c0027006d0009c0b4c002700450009c205400270013000cc037c003308e9000cc235c00330543000cc16340033056b000cc15940033055d000cc21ec00330557000cc01cc00330359000cc0064013f0585004fc069c013f0097006a40066112a0019807f8006605820019800680066053a0019801f8006600560019812a8006611ae001981698006600e6001981ac8006608ea001982c680066127e0019814f8006605620019801280066008a0019840a80066016e0019849980066128a001982a38006610ea001983158006605aa001980908006608e60019823b80066058e001982c0800660032009f81458027e0d7a009f83328027e0456009f83598027e06d2009f837e8027e08ca009f82358027e0102009f81338027e054a00aa800cc225400330475000cc0b040033000d000cc0a740033003f000cc03fc0033002b000cc0954003308d7000cc163400330933000cc251400330547000cc11dc00330581000cc0b1c003302b1000cc0094003302d3000cc011400330073000cc24fc0033029f000cc2054003300b7000cc0d6400330837000cc1a340033004b000cc01d4003306ad000cc070c003300df000cc18ac003306a7000cc048400330445000cc11cc00330443000cc0b4400330485000cc035400330095000cc155400330083000cc14b4003308ef000cc0bfc003306d1000cc0af4003306fd000cc11b400330703000cc06dc003302b9000cc0064013f015700aa401ce128a0073823a801ce01fe00738160801ce001a0073814e801ce007e00738015801ce04aa0073846b801ce10aa007381cb801ce11820073849f801ce053e00738158801ce004a00738022801ce102a00738038801ce10ea00738315801ce05aa00738353801ce024200738226801ce088e00738239801ce08e200738317801ce110a00738144801ce05a200738465801ce091600738167801ce113a0073823b801ce0d6a007383db801ce000600738310801ce0c2e007381a4801ce0672007383b9801ce06d20073813d801ce01760073834c801ce06c200738339801ce041a02248022c2254008b02550022c18ac008b09450022c24fc008b04750022c11cc008b04710022c0a54008b07b30022c008c008b05570022c24f4008b062f0022c1c04008b08cb04424004e059a001380368004e05a60013807f8004e0582001380068004e053a0013801f8004e00560013812a8004e0c560013823a8004e0b12001383538004e127e001380258004e004a001384a28004e053e0013840a8004e019e0013808e8004e02ee00138009801160aae0045843d801160aba004582b2801160ad6004582a1801160ae60045841c801161182004583d880116072e004583f8801160f92004583a280116072600458022801ce04c6007380b6801ce02de00738227801ce10a6007382bc801ce026e05e28022c22dc008b08b30022c1574008b05650022c15ac008b05430022c15cc008b08c10022c0e5c008b00ff0022c0b04008b000d0022c0a74008b003f0022c00ac008b02550022c11d4008b09450022c21d4008b062b0022c0b54008b00250022c0ac4008b01210022c24fc008b06c90022c11cc008b06910022c1904008b06110022c24f4008b05630022c18bc008b07730022c2214008b02890022c15c4008b08cb0022c122c008b02cf0022c11dc008b07990022c027c008b02a30022c00f401950013845a8004e112a0013849f8004e001a001383468004e00960013814f8004e102a0013803a8004e0d5a001380e18004e02ee0013806f8004e00e6001380388004e00da001381698004e01fe001381608004e053a0013801f8004e00560013812a8004e0c56001380128004e128a001382948004e0242001383648004e08e6001382388004e00260045805f801160d2200458320801160c22004583d4801160ad2004582b0801160c6600458368801160d9e0045837e8011608da0045815d80116089e004583ca801160522004580f8801160faa0045812780116008a010583c980416006a0350805fc2254017f08b3005fc0b04017f000d005fc0a74017f003f005fc11d4017f0121005fc24fc017f068d005fc012c017f029f005fc2054017f0075005fc1ab4017f00b7005fc24cc017f0945005fc151c017f00ff005fc0094017f002b005fc01b4017f0071005fc037c017f0177005fc070c017f0013005fc02fc020b058b0082c0b4c020b02550082c21d4020b062b0082c0b54020b06a70082c0ac4020b04730082c1abc020b02af0082c0414022b086f008ac232c022b08cd008ac1afc022b0277008ac0a2c022b0491008ac154c022b0663008ac192c022b0653008ac15c41009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x450036c15ac00db060f0036c205400db05650036c0e2400db00b70036c157400db07930036c21ec00db03690036c155c00db00730036c0d6400db05df024e4004e01fe001381608004e001a0013814e8004e007e001380158004e04aa001380128004e128a001384998004e08ea00138009801b600da009184748024611ae0091800c802460a86009182c6802460a8e009182b5802460bbe009182b2802460ace009182ae8024610f6009182ab8024600e6009180488024a00db000d0036c24fc00db029f0036c009400db00130036c12bc00db08150036c037c00db00710036c11d400db09450036c03fc00db02c10036c0a7400db003f0036c00ac00db08750036c18ac00db05890036c1a9c00db) (ReplayFast.packedGroup 2 0x22c004c008b068f0022c03fc008b02c10022c0034008b029d0022c00fc008b002b0022c0954008b00250022c0ac4008b01210022c2514008b093f0022c0a7c008b09330022c0a64008b04750022c23a4008b08d70022c0064008b00930022c150c008b02e70022c1634008b05470022c0384008b))))
def a9 : List (Nat × Nat) := [(9,0x1c20930400178076022), (12,0x1fe0de067824c0e0065), (34,0x1c20930380178076022)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1582a1800560ad6001582b2800560a92001581cf800560736001581d080056082a0015820980056098e001582a280056127e0015835480056002a005b81778016e003a005b829b8016e103e005b805381b4a002b0895000ac0a74002b07d7000ac20e4002b0543000ac15ac002b0565000ac1524002b039f000ac0e6c002b03a1000ac1054002b0413000ac131c002b0545000ac1b24002b0445000ac016c002b044f000ac1c1c002b054f000ac1504002b00150036c14840145005b844a8016e0c66005b814b8016e055a005b81548016e0fae005b841c8016e0a86005b82b58016e0aca005b820a8016e0826005b84998016e128a005b82068016e0a8e005b82f58016e08ea005b840d8016e072e005b820b8016e078a005b81e08016e077e005b83648016e0a3a005b84798016e0486005b843b8016e0146005b80fd8016e0402005b82378016e0d62005b81488016e101a005b82b08016e0c3a005b830c8016e0116005b806880332008b00090022c0c94008b02a90022c208c008b06390022c004c008b07d70022c20e4008b05430022c15ac008b05650022c11d4008b081b0022c0e5c008b03c50022c0f04008b01210022c2514008b093f0022c1b24008b04490022c111c008b09030022c0694008b032b0022c21bc008b08890022c0034008b02950022c0094008b05030022c00ac008b003f0022c179c008b00a90022c033c008b081f0022c1f7c008b02ef0022c1f54008b06330022c07ec008b07570479400fe0fae003f8281800fe0552003f841c800fe0a86003f8444800fe0ad6003f82b2800fe0012003f8192800fe1046003f82a4800fe0026003f823a800fe1036003f81cb800fe0242003f849f800fe053e003f8364800fe0892003f8223800fe08e6003f8238800fe006a003f801e800fe0faa003f82bd800fe0c6e003f8095800fe009a003f8035800fe00ea003f802d800fe0a22003f8149800fe05de003f8051800fe0eae08f28015c060c06450025844a8009605520025841180096128a0025831e800960c6a0025847180096006e002580fd800960a3a0025838381502002708950009c25140027093f0009c1124002704470009c0a84002706070009c19140027068d0009c1f4c002702ef0009c0c1c002707570009c00dc0a39000d813a800360c56000d816a800360552000d810f80036094e000d82408003605b6000d81448003604aa05408004c2254001302c10004c0484001309450004c24fc0013029f0004c11d4001304710004c03fc001300250004c00340013029d0004c1a340013004b0004c1a9c0013003f0004c00ac001302d50004c18ac001308750004c0954001300090009c1f5c002707bd0009c037c002708150009c20fc002702950009c0074002704c30009c1c04002702ef0009c18bc0027086f0009c1adc0027048101444002605820009800680026053a0009801f8002600560009835380026127e00098025800260d1a000980128002600260009834f80026008a00098304800260cce00098004801b600da007381e4801ce0796007381e7801ce083a0073820f801ce06ae007381c2801ce0706007383bc801ce107e007383c9801ce0a8600738063801ce06ce007382b5801ce0f1e00738155801ce017600c48004c2254001300450004c004c001300ff0004c0b040013000d0004c0a740013003f0004c00ac001302550004c11d4001309450004c21d40013062b0004c0b54001300250004c1b24001304710004c0aa40013062f0004c2214001302890004c002400e702950039c1c0400e7021f0039c120410dd000981678002605a20009831780026055200098304800260d3e000983478002608ea000984a28002610ea0009835380026127e00098025800260d1a000981588002602420009814f800260d920009814c80026102a000980388002600ea000980678002601be000983568002601aa00098152800260d6a000983cc800260546000982408002610de00098163800260502000983a880026060a000983c98002602460009824f800260da6000981b680026019600098004801ce013a0073801c816ea00db00130036c011400db06670036c03fc00db02c10036c003400db029d0036c00fc00db002b0036c095400db04750036c251400db08750036c0b5400db05890036c1a9c00db093f0036c012c00db00250036c0ac400db01210036c0a7c00db04730036c11c400db006d0039c159c00e704c30039c0b7c00e7093d0039c0d5400e7035d0039c15ac00e705e50039c155c00e705430039c0e5c00e707b30039c1f2400e707390039c205400e700df0039c047400e700730048c0b1c0123086f0048c09dc012300910049c1af4012702d1006a40246127e009183d980246128a009182228024608860091821c8024601360091808c802460f5a05548039c225400e7000d0039c24fc00e7029f0039c009400e7006d0039c24f400e705570039c1ecc00e708150039c047400e704750039c0b0400e7029d0039c00fc00e705890039c011400e709450039c11c400e704730039c130c00e705e50039c0e5c00e707390039c0d5400e705670039c15ac00e705430039c1f2400e707f10039c0e4c00e700130039c182400e7035f0039c00ac00e7062b0039c012c00e7068d0039c03fc00e705e30039c161c00e707c70039c1be400e701190039c0af400e702510039c1b1c00e703e302ba401b61166006d8022801b60026006d8347801b60582006d8006801b6053a006d801f801b60056006d823a801b60b12006d849f801b60096006d8346801b6004a006d807f801b60242006d84a2801b60532006d8222801b608e6006d8221801b608e2006d8011801b602c6006d841f801b600ea006d805b801b60d5a006d8056801b6015e006d849a801b6093a006d804b801b600da007382b8801ce0ee2007382b2801ce0bca007382ae801ce072e0073843d801ce0bc6007382ab801ce010605548036c251400db04750036c1e4c00db06310036c060c00db07510036c23fc10dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5eb000ac162c002b081b000ac0e5c002b0121000ac24fc002b06c9000ac1134002b0449000ac111c002b044b000ac0054007f0035001fc1f54007f0637001fc00fc00a7032b0029c19b400a706570029c08c400a707170029c180c00a702d10029c0bbc00a702af0029c1a7400a706950029c1d5c00a705610029c1b3400a708f30029c184c00a70053036b400fe127e003f83eb800fe0a06003f823a800fe1036003f81cb800fe08e2003f8239800fe007a003f82bd800fe009a003f8022800fe097a003f8090800fe0c1a003f801f801b60256006d80d0801b60bda006d825781c8200b70475002dc113400b70473002dc112c00b7063d002dc1d3c00b70493011840056112a001583eb800561072) (ReplayFast.packedGroup 2 0xac2254002b07d7000ac20e4002b0543000ac15ac002b0565000ac0024002b0325000ac0aa4002b0823000ac1524002b0639000ac0114002b0477000ac016c002b0503000ac1aa4002b04bd000ac004c002b0417000ac11d4002b0415000ac104c002b0933000ac2514002b040d000ac151c002b))))
def a10 : List (Nat × Nat) := [(4,0x70824c0bc03b), (6,0x3fc1ce0e105f02c015e08e), (9,0x70824c046021), (10,0x73838415e09302f013c06e023), (18,0x39c1c20bb057827412608f), (21,0x3fc1ce0e105f024c06c023), (34,0x3fc1c20af049817809e023), (45,0x7f03a81c20be05d827412603a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1582b5800560b12001582b2800560aba0015843d80056007e0015800a8014e0552005384118014e001a005383cc8014e1112005382a48014e004a005383848014e054a005381168014e0c3a005380a68014e0b26005383198014e0c060053848f8014e055e005384338014e0bba005383138014e01da005382d68014e108a05e2801fc155c007f093f001fc181c007f068d001fc1edc007f003702c9400ae112a002b848d800ae0c5a002b8481800ae0a82002b816d800ae0c56002b8160800ae128a002b823a800ae08e6002b8437800ae0efa002b83ff800ae089e002b822a800ae08a6002b8335800ae0c7a002b837e8096a002b0895000ac24fc002b0541000ac2514002b0939000ac008c002b0499000ac1e84002b0393000ac1304002b0009000ac246c002b0903000ac1364002b062d000ac0b6c002b062b000ac004c002b0121000ac11cc002b0471000ac11dc002b0707000ac1ff4002b089f000ac1474002b08f3000ac15e4002b0577000ac0b44002b0397000ac150c002b092d000ac15ac002b0641000ac1824002b0565000ac1574002b087b000ac155c002b00150015c15f40057002b001fc0a94007f0821001fc0acc007f063d001fc19d4007f0593001fc152c007f004d001fc19440d5d002b82ab800ae0a82002b84a2800ae1272002b80b1800ae0c82002b849f800ae0046002b8090800ae015e002b8396800ae126e002b82c9800ae0246002b801b81eda002b0895000ac1364002b0609000ac058c002b0475000ac2494002b0589000ac1504002b049b000ac2514002b0443000ac1314002b0809000ac1514002b072b000ac178c002b03f5000ac0fdc002b010b000ac0504002b0099000ac16bc0379001380048004e0242001384a28004e08ea001383eb8004e1036001381928004e072e0013800980056002a002b801f800ae10de002b8036800ae008a002b8316800ae0056005382a08014e0e0e08f28015c22540057002b0029c18ac00a703210029c24fc00a707d70029c01b400a700230029c105c00a704750029c105400a704130029c24cc00a709450029c103400a705470029c17ac00a7058b0029c0f1400a703c10029c0f0c00a706c90029c095400a708870029c0b3c00a702770029c11e400a705530029c220c00a7064b0029c0ca400a704a50029c190400a700d300584011606420045823a801161036004581cb801160782004581e180116097a004580228014a00db053f0036c12dc0fc10053825e8014e02420053849f8014e053e005382398014e08e2005380118014e02ce005380558014e016e005380f28014e0dda005380348014e03ae005380ea8014e0812005381ff815ea008b08950022c2514008b06c90022c11d4008b02d70022c19a4008b060d0022c0ca4008b032b0022c22041275003f844a800fe002a003f8190800fe0026003f820a800fe0826003f8499800fe128a003f8206800fe0a8e003f82f5800fe08ea003f840d800fe072e003f81cf800fe0736003f81d0800fe098e003f83eb800fe0a8a003f8004800fe064a003f820b800fe0782003f81e1800fe0242003f849f800fe053e003f8364800fe08e6003f8238800fe007e0045801180116008a0053825e8014e02ce005380558014e016e005380f28014e00d200538029801b60af6006d824c801b607fe006d82a0801b603aa006d8294801b605ae006d8334801b60dce006d844080ca200a708950029c004c00a700150029c0c8400a7093f0029c0a7c00a701210029c0e7c00a703c10029c105c00a707d70029c002400a703250029c0e6c00a703a10029c105400a704130029c131c00a705450029c24cc00a709450029c103400a705470029c17ac00a7003f0029c008c00a703c30029c011400a704bd0029c059c00a700ab0029c02dc00a706ed0029c079400a704450029c110c00a705550029c17ec00a704090029c01f400a7060d038f40116112a004583eb801161072004582a18011608ea0045840d80116072e00458192801160582004584a28011608e6004583158011612060045831680116050a004583ff80116110a0045847c801160c7a004582a08011611e60045816d80116089e0045822a8011608a60045837e8096a007f0895001fc20e4007f0543001fc15ac007f0565001fc1574007f0945001fc11d4007f053f001fc24ac007f07e1001fc1bbc007f02d9001fc14ec007f03d7001fc0f54007f003f0022c12f4008b062b0022c18b4008b02850442400fe0c82003f8166800fe08ea003f8334800fe0996003f8403800fe02f606f0800ac2254002b07d7000ac20e4002b0543000ac15ac002b0565000ac0e7c002b039b000ac0e84002b0415000ac104c002b04c7000ac1514002b0009000ac0c94002b0945000ac11d4002b02a9000ac208c002b0549000ac0054007f053f001fc24ac007f07e1001fc1bbc007f02d9001fc0b34007f061d001fc12dc007f053b001fc0f5c007f03d5001fc21bc007f07f5001fc203c007f04bd001fc0cac007f0669001fc0534007f085f001fc05e402d50015844a800560fae0015841c800560a86001582b5800560aca0015800480056064a00158154800561046001582a4800560c720015823a800561036001581cb80056082e00158206800560582001584a280056127e0015814f800560d92001582268005608e6001582258005608e20015802280056097a0015800a800fe10de003f810d800fe1042003f8246800fe0cbe003f8335800fe0c7a003f8243800fe0a06003f8110800fe0e2e003f8177800fe03f6003f82a0800fe11e6003f8392800fe05b6003f8123800fe08aa025c800ac2254002b0045000ac12f4002b07d7000ac20e4002b0543000ac15ac002b0565000ac0024002b0325000ac0aa4002b0823000ac1524002b0639000ac105c002b040d000ac2514002b06c9000ac11d4002b0477000ac016c002b0503000ac0054007f07fd001fc0c8c007f0541001fc0844007f04d7001fc21dc007f021f001fc1804007f01fb001fc1c5c05dd) (ReplayFast.packedGroup 3 0x29103ca401ce0c56007384a2801ce08ea00738316801ce050a08848029c18ac00a709450029c11d400a7053f0029c246400a704b70029c18b400a7086f0029c0a1411090015844a800560012001584a2800560a8200158015800560e0e0015828e8005605720015849080056112a00158004800561236001584818005609b2001584a2800560c56001582a0800560056001583838005611e6001581cb80056125a001583048005605b60015831680056113e00158168800560a3a0015823e8005609060015823b8005600260015809080056127e0015814f800560d920015823a80056088a0015822180056093600158260800560932001583d0800560726001582bc800560aee001582a180056124a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x895003ec153400fb0543003ec0dbc00fb07f1003ec0e4c00fb0579003ec251400fb051d003ec15cc00fb08c1003ec0e5c00fb0817003ec0b3400fb0373003ec14a400fb093f003ec0a7c00fb06c9003ec11d400fb0445003ec110c00fb0353003ec07f400fb0641003ec18cc00fb06cf003ec1b4400fb06f1003ec0aec00fb046d003ec166c00fb) (ReplayFast.packedGroup 0 0xfb))))
def a11 : List (Nat × Nat) := [(9,0x70824c0bc023), (10,0xff070833812605e), (21,0x1fe0e6070833812603a), (31,0x5a60708334126021), (34,0x3f815c09302f013c046020), (41,0x1fe0e1067824c09c03a), (54,0x362039c12604e), (57,0x1fe0eb070833c176093), (62,0x100070837819e0c805d02b812608f04001c40dc068028011807400e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b80488026e0242009b80498026e1206009b83168026e0c56009b823a8026e128a009b82398026e04aa009b84668026e059e009b84428026e05a2009b83648026e08f2009b84418026e0d66009b815e8026e0a52009b82548026e0576009b804b8026e0a86009b82b58026e0aca009b82ae8026e10f6009b813c8026e0ade009b83258026e0ea2009b82388026e0136009f804f8029e072e00a7840b8029e013a00a783a08029e0b1200a781f98029e07e200a7821d8029e124a00a783a48029e032600a782a78029e03a200a784868029e0e1a0592804fc2254013f062b004fc0024013f0015004fc014c013f007d004fc0244013f0121004fc004c013f0093004fc240c013f062d004fc11d4013f0945004fc11cc013f0477004fc0954013f08cd004fc0b3c013f0885004fc0b44013f06c9004fc11e4013f0883004fc1acc013f0529004fc12a4013f02bb004fc0b0c013f02bd004fc025c013f0543004fc15ac013f0279004fc15bc013f064b004fc1594013f055d004fc21ec013f009b004fc24fc013f0557004fc1ecc013f0481004fc21d4013f02d5004fc24cc013f04b9004fc2024013f0547004fc1614013f0741004fc027c014f01630053c130c014f084b0053c087c014f01fb0053c1524014f00250053c1edc014f05930053c1b640da5009f844a8027e0012009f80908027e0026009f800a8027e00fa009f80498027e1206009f823a8027e08ee009f83158027e00a6009f80488027e0c5a009f84a28027e08e6009f812a8027e119a009f81678027e110a009f81688027e0d92009f823c8027e1106009f83598027e0a52009f82548027e0576009f81618027e057a009f804b8027e0a86009f82b58027e04f2009f82b78027e0c96009f82b28027e0aba009f843d8027e0136009f84998027e0972009f84048027e0a8e009f82c28027e0e82009f84608027e127e009f82ab8027e0f66009f83a88027e08e2009f82698027e0a76009f82bb8027e0eb2009f808b8027e007a009f82f38027e0296009f80bb805ba013b0945004ec11d4013b0817004ec161c013b0741004ec106c013b041d004ec143c013b01cf00de4026e0aca009b83a88026e057a009b83648026e08ea009b80ad8026e09a6009b845e8026e0ac2009b804d802760a76009d846080276072e009d840b802760e82009d80a0802760d86009d80b7802760b26009d80ce802760c7a009d8327802760c06009d834d8152a01370895004dc056c013702bd004dc11cc013702b9004dc1bec013706fd004dc0a4c0137063d047d4025e0ea2009784a28025e08ea009782b98025e1072009784608025e124a009783d88025e072e009782c48025e0fe2009783e48025e102e009781c98025e0e82009780168025e1076009780a08025e02b6009783758025e039e0097838a8025e0566009783508025e1042009782698025e054a009783bc8025e020205b08049c2254012708b30049c0244012702c30049c014c012704750049c2514012708750049c0954012705290049c18ac012702d50049c24fc012703730049c0dbc012702e30049c0dc40127054d0049c15b4012705890049c1fc4012705430049c1594012703930049c23a4012707c90049c15740127002d0049c0b340127087b0049c056c012705570049c0dd4012706670049c231c012708850049c1af4012706bf0049c19940127062f0049c0b3c012703650049c12a4012703530049c192c012702bb0049c1904012707d10049c134c0ef10091823a80246128a0091843a8024604aa009183158024605aa0091813b8024601220093833280a22012308950048c09540123062b0048c2514012305290048c12a4012304770048c0b04012304750048c11cc012302770048c0924012308cd0048c14f40a39007d844a801f61166007d8004801f6002a007d8029801f604aa007d84a2801f60a52007d8315801f60026007d8090801f6127e007d823a801f610de007d8163801f600e6007d81b9801f606de007d82a6801f60ada007d82c4801f60fe2007d82a1801f60aca007d81c9801f61072007d8474801f60f92007d8016801f60aba007d8166801f602ba007d843d801f60aae007d83d9801f600fa00918332802460c5e00918318802460952009181a98024606ca009183208024601020091843480246016e009180bd802460dea009181ba80246049a009183ea80246006a0942803ec22cc00fb0009003ec005400fb0053003ec24fc00fb0013003ec11d400fb0945003ec21bc00fb0073003ec15b400fb0565003ec157400fb087b003ec155c00fb07b3003ec153400fb0543003ec15cc00fb08c1003ec0e5c00fb036f003ec1fc400fb0393003ec0dcc00fb0589003ec0b1c00fb002d003ec1f1c00fb08e9003ec057400fb02cd003ec1f2400fb0371003ec0b8c00fb0875003ec095400fb062b003ec048400fb0445003ec110c00fb0885003ec221c00fb04b1003ec122400fb048b003ec0b3c00fb0377003ec182400fb007d0048c113c012305750048c052c012300910049c0d4c012706410049c1bac012705090049c05ec012701810049c02b4012701190049c020c012703bd02aa402461166009180a5802460c120091849f802460f66009182a6802460a86009182b9802461182009181cb80246059a009181b7802460f92009182b6802460aca0091822280246088600918171802460eba0091823a8024606e6009182c48024606e2009184a2802460fc60091835a802460dd60091817c80246030200918303802460e8608e6803ec225400fb08b3003ec24fc00fb07b3003ec153400fb0543003ec15cc00fb08c1003ec0e5c00fb0817003ec0dbc00fb07f1003ec0e4c00fb0475003ec0dcc00fb0589003ec251400fb086f003ec0b1c00fb002d003ec057400fb02cd003ec1f2400fb056d003ec159400fb0445003ec110c00fb02e3003ec1d7400fb0529003ec1b2400fb0471003ec225c00fb0579003ec090400fb0137003ec01f4012307990048c1f8c012302a30048c16ac0de1) (ReplayFast.packedGroup 4 0x4bc2254012f0015004bc0954012f062b004bc2514012f0529004bc12a4012f02bb004bc1acc012f0121004bc0024012f0013004bc01f4012f0093004bc18b4012f0903004bc0244012f06c9004bc11cc012f0471004bc025c014f06410053c1874014f06050053c1844014f009d0053c155c014f07b70053c026c014f033f0053c0cbc014f06b90053c19c4014f06fd0053c180c014f044f0053c1a74049d009d845b8027610f6009d849e802761046055e804dc07ec00190097844a8025e0012009780908025e00260097800a8025e00fa009780498025e1206009780488025e0ea20097812a8025e0c56009784a28025e0a52009782548025e0576009783598025e057a0097823a8025e0d92009782398025e08ee009784668025e08f2009784418025e0c5a009784428025e05a20097823f8025e04f2009781678025e0586009780298025e127e009782228025e012e009b82a18026e0ad6009b82b78026e0aca009b83258026e0aba009b843d8026e0aae009b804d802760246009d84338027609a2009d808f802760f6e009d829d802761182009d849280276072e009d82c480276102e009d804e8029e0e8200a780a08029e013e00a782c98029e0c7a00a784868029e0d7200a784108029e08c600a783e78137a013f068d004fc1a94013f0627004fc072c0e29009b844a8026e0026009b80048026e002a009b80298026e00fa009b823b8026e0586))
def a12 : List (Nat × Nat) := [(62,0xff073038412605e), (72,0x1fe0f9073838419e093), (73,0xff073838419e0ba04980f8074022), (75,0x3fc1c20a004981e40e205e), (77,0x7f839c1c20cf05f02c015e091), (78,0xb4e0bb04980b8058022), (79,0x7e02000fa07a03881b00b803e01c00c003e01d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6782908019e089e006782918019e043e006781088019e08f6006782408019e097a006780908019e127e006780488019e0662006781848019e0d52006783468019e0daa0067819d8019e0cb2006781268019e0d2a027e800ac22cc002b000d000ac12f4002b015f000ac19a4002b0013000ac0024002b0945000ac11d4002b068b000ac1904002b061d000ac1814002b0611000ac005400cf056b0033c15b400cf05430033c027400cf05730033c20e400cf05570033c230400cf07b10033c1edc00cf03970033c1fc400cf03930033c019c012709250049c20ec012705890049c161c01270093004bc0cfc012f0877004bc086c012f0639035a4024e11660093844a8024e0c660093800a8024e0ada009384a28024e0a52009381608024e0d92009382268024e08e6009382258024e0ce2009384118024e04320093835c8024e065e009384108024e045e0093841a8024e0cba009381418024e090a0093825a8024e0a4a0093837e8024e03ee021c8033c22e400cf08950033c22cc00cf00090033c005400cf056d0033c004c00cf009d0033c155c00cf00670049c1f54012707b70049c18cc0127056b0049c150c012708390049c0184012709450049c14a40127000d0049c12f40127087d0049c04840127093f0049c1b24012704750049c1134012704730049c112c012704710049c0b1c0127086f0049c0244012706710049c208c012706b90049c0cbc012708350049c12d401270093004bc08c4012f063b004bc15c4012f0035004bc179c012f01e1004bc075c012f04cf004bc06ac0af90093844a8024e1072009384a28024e0a520093825e8024e05820093849f8024e08ea009382398024e05a2009382498024e09fe0093832b8024e0a7a009380f08024e114e01108048c2514012306c90048c11d40123033f0048c0cb4012308770048c18e4012301fb0048c083c043d0067844a8019e0f6e006784a28019e0a52006782248019e088e0067814d8019e0c6e006783ab8019e0a3a0067803380246067e009181968024603e200848033c1b2400cf08230033c07dc00cf032f0033c07c40f29001582b2800560ace001582a4800560ac2001584258005600ce02f88006c2254001b00130006c0024001b01210006c2514001b09330006c1b24001b04750006c11cc001b062b0006c0054001b05290006c0954001b00530006c01f4001b04770006c0b0c001b00910006c024c001b09030006c18b4001b08cd0006c2214001b04790006c0b44001b08830006c0034012f038d004bc0e24012f0553004bc0e44012f0383004bc1d44012f058b004bc151c012f08bf004bc1784012f05eb004bc15cc012f0543004bc15ac012f0097004cc1f5401330637004cc1acc013304a9004cc0af40133024b004cc147401330577004cc2434013304d1004cc0c64013306c3004cc19040133061d004cc212c06990097844a8025e00120097800a8025e00a60097849f8025e00260097823a8025e128a009780068025e00fa009780488025e07060097845f8025e0ae6009782a18025e0ad6009782b28025e0aba0097843d8025e0aae009783d98025e0242009780498025e1206009781c88025e0c56009783648025e08e60097823b8025e04aa009784668025e08f2009784418025e0712009784998025e0a8e009781618025e071a009782a98025e0b16009782f58025e0282009782f08025e0ea20097813c8025e06d6009781748025e059e009783168025e088a009782218025e0c8a009783268025e006a009782f38025e016e009780678025e02ee009780658025e0032009783db8025e0136009782b38025e0c82009780578025e00fe0097804c8155200330605000cc048c02dd000d844a800360c56000d84a28003608ea000d836480036002a000d803e8003608e6000d823b8003604aa000d8004800360242000d8009800360126000d848180036119a000d823c800361106000d813c80036059e000d8048800360586000d802980036001a00198150800660c6a00198319800660c6e001983ea800660c8e0019800c8025e0aae009780528025e10f6009782ae8025e0aca009782b58025e0a86009782b98025e1072009784748025e1182009784928025e0f62009783a88025e072e009782c48025e0fe2009783e48025e102e009781c98025e0e82009780168025e1076009783528025e0282009783978025e0c820097830e8027200330121000cc24fc0033029f000cc111400330443000cc1ecc00330019004bc1d44012f00970053c01a4014f006b0053c00d4014f00330053c0c3c014f02e10053c01240aa9009783db8025e0246009783028025e127e009783d98025e00e20097808e8025e02ee009784988025e0a1e010c800cc25140033093f000cc11d40033038b000cc215400330369000cc23540033060f000cc0e5c003308c1000cc233c0a75000d844a800360c56000d84a28003608ea000d836480036002a000d803e8003608e6000d823b8003604aa000d8004800360242000d8009800360126000d848180036119a000d823c800361106000d831680036110a000d81688003608fe000d813c80036059e000d8048800360586000d802980036127e000d8499800360d66000d815e80036012e000d8474800360032000d81c58003610aa000d81c38003606d2000d82a1800360a8e000d830780036072e000d82c6800360ad6000d8460800360bd6000d82b2800360aba000d843d800360aae000d83d980036014e000d8154800361046000d8006802a6013600a98444802a60a9200a98012802a605fe00a980a4802a60b2600a9829b802a60da600a980df806da014f08950053c1594014f02550053c18ac014f09450053c14a4014f04a90053c1acc014f04750053c21d4014f093f0053c0a7c014f06c90053c1114014f04430053c159c014f08d10053c1f54014f024b0053c1474014f05770053c1194014f046d0053c0904014f01fd0053c1e54014f01f10053c0814014f05610053c1854014f00790053c04fc10b5) (ReplayFast.packedGroup 3 0x778159801de0d1a0077803b8024e06820093836a80d32012306690048c0c640123030f0048c061c0123013b042d4022e0536008b82248022e088e008b83008022e04ae0206803bc225400ef0443003bc0a4400ef0523003bc0a8c00ef02c1003bc251400ef06c9003bc11d400ef025b003bc1c3c00ef024d003bc180c00ef02b3003bc19d400ef066d003bc124400ef08dd003bc189c00ef00eb003bc022400ef008b003bc04ec00ef007701b14019e112a0067831c8019e08ea006784a28019e10ee006780fd8019e0d6a0067810d8019e10de006783588019e0886006783648019e052e006782948019e0c66006781008019e0522006783b68019e0526006782228019e0012006780068019e00b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6782228019e08860067843b8019e0c72006780fd8019e0eda0067835a8019e043e006781008019e05260067810d8019e0546006781488019e10de0067802d8019e094e006783588019e0422006782908019e0a56006782278019e08da006782338019e0a46006781208019e00ce00778045801de04b600778387801de049a00778301801de0122) (ReplayFast.packedGroup 1 0x67844a8019e0c660067814b8019e002a006780068019e097a006780af8019e0cd2006784a28019e0a52006780048019e0582006780908019e127e006783648019e08ea))))
def a13 : List (Nat × Nat) := [(6,0x7f838412605e), (10,0x38419e093038817809e031), (12,0xb803c010007103701b009e011), (51,0x38419e0bb05782b0126091038817809e02e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57802a8015e056e005783728015e012e005782f58015e0a06005783a781d0200ab053b002ac1de400ab08c1002ac150c00ab009901cb4010e059a0043814c8010e08e6004382388010e09fa004382e58010e0dca05d88010c1e84004303930010c0b34004304750010c11cc004304710010c0fac004303ed0010c0d54004303450010c22940043057b0010c16240043061f0010c0514004305430010c0264072d0017845c8005e00260017843e8005e0ab20017800e8005e001a0017825e8005e0012001780908005e127e0017814f8005e0532001782258005e02ee001780b98005e03da001780ba8005e033a001782868005e03ae001780ea8005e002e00218303800860e660021836e80086093e002180148008600d2002181d9800860746002181d38008607fe002182dc800860b920021802a800860db60344800bc0b44002f07d5000bc18dc002f0945000bc0a64002f0475000bc1134002f0449000bc111c002f044b000bc0bd4002f02fd000bc0bec002f0639000bc08c4002f048d000bc17fc002f0675000bc19b4002f021b000bc081c002f04f3000bc0c14002f086f000bc0424002f02c3029a40016023e00768000c22e4000308950000c24fc000306450000c004c0003087d0000c1564000300670000c0074000300150000c0034000304bd0000c057c000306690000c0024000301210000c25140003029f0000c0a64000304750000c1114000304730000c112c000304710000c00140003051d0000c1d9c000302b70000c0084000300a70000c153c000308c10000c2494000303970000c162400030001000bc05dc002f0173000bc05d4002f0735000bc024c002f00fd000bc01a4002f006b000bc127c002f04fd000bc1514002f0033000bc0ecc002f0345000bc1b6c002f05b9002a4000611720001849f800060c8a000180098000610fa000182ac80006003a0001800680006097a000180af800060cd200018166800060242000184a280006053e0001814c800060dd2000180b78000602da000180548000603c2000180f48000600d2000180358000603ba0001824f800060052000181d1800060002001780218005e0766001783138005e0b660017802b8005e014200168054c075c015301d50054c10c40153042102f14029e127e00a783228029e059a00a784a28029e08e200a783ac8029e01fa00a780388029e02ee00a7824f8029e07ce016e8010c22e40043093f0010c1914004300130010c21f4004305590010c00740043000d0010c12f40043015f0010c19a4004307b70010c0bcc004302fb0010c155c0043087b0010c1574004305650010c15ac004305430010c20e4004307790010c024c0dc5001d849f80076088a001d8221800760966001d800e80086004200a783d58164200ef0123003bc134400ef07b7003bc0bec00ef0779003bc155c00ef0543003bc21ec00ef056b003bc15940ab90005815c80016089e0005849f800160c8a0005803380016002a0005800680016097a000580af800160cd2000584a28001608ea0005803b8001605e6000582a480016068a000581a5800160aca000583f8800160b12000582b5800160726000582a1800160ae60005841c800160af200058460800160126000580028029e072e00a784978029e02360784803bc0ae400ef093f003bc191400ef0015003bc003400ef04bd003bc057c00ef0669003bc002400ef0121003bc0a7c00ef044d003bc112400ef044b003bc01dc014f06390053c029c015301770054c07b4015300930054c01a4015301d70054c0754015300350054c0b44015302cf0054c1dc4015302310054c17fc095900a7815c8029e089e00a7800a8029e001a00a7825e8029e02be00a783348029e059a00a780098029e001200a7823a8029e0dd200a780b78029e0c3e00a781648029e028a00a7804b8029e107200a782a18029e0ad600a782b28029e0aba00a7843d8029e0aae00a783db8029e014e00a9829d802a6118200a98492802a6072e00a982c480262014f08390053c150c014f056b0053c1594014f093f0053c1914014f01210053c0a7c014f08290053c0014014f05610053c00a4014f07730053c01c4014f07710053c00d400d1009984a28026608ea0099840b802660b0e0099840781d02012f0475004bc2514012f0877004bc11cc012f0443004bc11c4012f05e5004bc1354012f0397004bc1624012f0817004bc161c012f0741004bc086c012f0873004bc0a0c04cd0077849f801de0c8a0077825e801de02be00778334801de059a007784a2801de08ea00778239801de08e2007781ab801de0986007781ad801de06aa007782f2801de0126007782c4801de0fe2007781cb801de0e52007781c9801de028a01028033c22d400cf08950033c005400cf000d0033c12f400cf015f0033c19a400cf02cd0033c048400cf09450033c24fc00cf04750033c11cc00cf04710033c18cc00cf0067003bc159c00ef0357003bc130c00ef035b003bc24f400ef0569003bc0d5400ef033f003bc15ac00ef05e5003bc162400ef0557003bc1fc400ef0543003bc0e5c00ef07b3003bc0e4c00ef07c9003bc022c00ef051d003bc0ae400ef003f003bc01dc012f0561004bc0244012f07d5004bc024c012f0729004bc051402050093825e8024e02420093849f8024e08e6009382388024e02ee0093839a8024e01fa057c8048c1124012304470048c0a6c012301f10048c1a740415008b83198022e127e008b82248022e088e008b82278022e0222008b82ba8022e0dc6008b80bb8022e01fa008b83ab81f5200ef0895003bc11c400ef0473003bc130c00ef05e5003bc0e5c00ef0817003bc0d5400ef0567003bc15ac00ef0543003bc1f2400ef07f1003bc0e4c00ef093f003bc24f400ef0557003bc1ecc00ef02df003bc0d6c00ef000d003bc12f400ef015f003bc19a400ef02cd003bc048400ef0945003bc0a7c00ef0475003bc147400ef0579003bc00dc00ef013d003bc0c3400ef06f1003bc05dc00ef0789003bc1e0c00d5) (ReplayFast.packedGroup 3 0x21829d8008603ba002181ed800a2002308b90008c00240023000d0008c12f4002306690008c057c002300130008c019c002300050008c0054002300010008c005c002306e90008c0b340023016f0008c00840023093f0008c181c0023016d0008c21f4002305590008c0074002301210008c2514002304750008c1624002300110021c1524008705650021c15ac008705430021c15cc008707790021c2304008703db0021c0e5c008707850021c077401510011823a800460b12001183d08004607260011849f800460c0e0011825e8004602be00118166800460cd2001180b78004605920011849980046128a00118374800460a8e0011830f80046028a00118081800460086001183aa800460022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5780af8015e0cd2005780098015e10fa005782ac8015e02420057849f8015e0892005782238015e00ce005780008015e003a005783ea8015e0c6e005780218015e05e2005781818015e0d3a005781268081a0087029f0021c181c008700290021c01c4008701dd0021c01a4008703ff00ea40086127e0021830380086024200218492800860a1a) (ReplayFast.packedGroup 0 0x57845c8015e0932005782a08015e002a005780068015e097a))))
def a14 : List (Nat × Nat) := [(0,0x38419e0bb056024c0e205e028013c05c019), (2,0x126090038814409e022), (8,0xe106782ec15809303901c40bc056027813005c011), (11,0x2e20e105d82b012609004001b80bc05002780c005c018), (14,0x580049824009e00f), (16,0x49824010007f03981a40bc05002600c002200e), (33,0x1fc09004001fc0dc05e02b814007c03000f804401c008), (42,0xe840af04981f00d406402a013009003a), (43,0xe105d82b012607803881780ae05002780b8050008), (51,0x1c20cf05d82b0126091038817809e02e), (69,0x1a70ce60e1067832412609103f81c40a004f01f00c005a00e), (72,0xa90500264126091), (76,0x742381992015e09303e01a80c803a), (84,0x74238185f81fc0e404001fc0dc06d03481900bc03e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99802a80266097a00998425802660aae009983348026602be0099801180266012e009980f08026603d60099807e802660232009983ea8026607fa0099831b80266022e05e6804bc0fbc012f01d7004bc0754012f02d1004bc0624012f05d500d8400ee112a003b849f800ee0a02003b825c800ee0fba003b8262800ee1016003b814f800ee0532003b80f0800ee03d6003b8035800ee00d2003b808c800ee0076009781dd8175a009b093f0026c1404009b044f0026c23cc009b00150026c2304009b05770026c1344009b04b90026c20e4009b05430026c15ac009b05650026c1574009b00130026c21ec009b003f0026c1114009b02c10026c110c009b05570026c204c009b000d0026c12f4009b015f0026c19a4009b00090026c1534009b080b0026c11d4009b058b0026c13e4009b07dd0026c106c009b02c90026c0b34009b02990026c11cc009b04710026c15ec009b07350026c1bc4009b01390026c0f5c009b05530026c1964009b004d004bc1d04012f0535004bc22ac012f01e1004bc07ac0fb5004d801f80136088a004d8160801360886004d82ab801361026004d800680136097a004d849f80136053e004d8336801360e9e004d8128801360b26004d845880136009a009784558025e03c2006a8049c1344012702b70049c0034012704bd0049c19a4012702cd0049c25140127093f0049c161c012705e30049c11dc012704bf0049c243c012701370049c1df4012707350049c0b640127016d0049c00540a7d00718004801c6002600718006801c600ee007183d0801c607260071823a801c60a76007182ed801c6118200718492801c60a86007181cb801c60b12007182b5801c60a9a007182b2801c60ace00718425801c60a92007180388024e028a009380a68024e083600988038c225400e304450038c0b0400e304430038c004c00e307a10038c0e4c00e300090038c003400e300770038c176c00e305430038c15ac00e305650038c157400e3087b0038c155c00e308130038c153400e305670038c18e400e3053b0038c230400e303970038c205c00e304750038c249400e305890038c12f400e306690038c048400e309450038c24fc00e3029f0038c11cc00e304710038c01c4012704bf0049c057c0127088d0049c211c012709110049c21bc0127003f0049c1074012708090049c086c0127079f0049c15f4012708210049c070c0127063d0049c01ac0127004d02c9401de112a00778160801de128a0077849f801de053e0077823a801de089a00778239801de089600778238801de0572007783ac801de0e7e0077828e801de0a820077848d801de0e4a0077831e801de0c6a0077816d801de0e0e0077822a801de08a600778437801de04ba0077832e801de0462007782458208200e308950038c1e8400e303930038c003400e304bd0038c19a400e300130038c002400e302c10038c24fc00e304450038c11cc00e304430038c11c400e3053b0038c176c00e308c10038c150c00e303970038c15ac00e3054d0038c205c00e305650038c159c00e3084b0038c157400e305490038c18e400e3087b0038c187400e305570038c204c00e30071003bc107400ef0809003bc133400ef057d003bc073c00ef0735003bc1e7c00ef068d003bc016c062500718004801c60f42007181c9801c60bb6007182a1801c60a9a007182b5801c61096007182b2801c60a920071830e801c60026007182ae801c610f6007182b3801c60c720071829d801c6124a00718006801c6097a00718334801c60242007184a2801c6127e0071814c801c6089a00718239801c6089600718238801c600e200778163801de081e0077802d801de1222007782c9801de0d1a00778354801de00ee009380eb8024e05a2009380d58024e033e009381188024e09fa009382e58024e0cda037e803bc111400ef02c1003bc110c00ef0013003bc15ac00ef0565003bc157400ef087b003bc155c00ef0813003bc002400ef054d003bc212c00ef0549003bc187400ef000d003bc12f400ef0669003bc0b3400ef0121003bc24fc00ef029f003bc078400ef01e3003bc07b400ef006b003bc238400ef016f003bc237c00ef0005003bc019c0e5500718222801c6058200718221801c60026007182b5801c60aca007182ae801c610f6007182ab801c6102600718004801c60a9a0071831c801c60a920071829d801c6124a0071823a801c61182007181cb801c6102e007182c5801c6001a00718090801c6128a0071849f801c6053e0071814c801c6089a00718225801c60b0e0071804c801c6043600718407801c60c4a00718410801c6091a0071831e801c605a2007182c9801c6115600718346801c603c2007180f1801c603de00718035801c600d200718470801c60a6200718026801c611be05e8802bc0b4400af07a1002bc0e4c00af0945002bc113400af044b002bc106c00af0055002bc10c400af053b002bc176c00af08c1002bc150c00af0397002bc15ac00af054d002bc161c00af0567002bc086c00af0639024640156128a00558238801560eb20055839f801560296005583a781362008708b90021c22540087000d0021c12f40087015f0021c19a4008702cd0021c004c0087087d0021c1564008700090021c0484008709450021c24fc008704750021c1124008704470021c0fc4008703e90021c1264008705890021c1504008700150021c05bc008700570021c0154008702b90021c1cec0087051d0021c0d0c008700670021c00040087001d0021c0bcc008707d50021c010c00e306370038c092c00e302910104401560f4a00558166801560ef2005582a1801560ad6005582b2801560ace005582a4801560c3e005580a28015200af000d002bc12f400af015f002bc0b3400af0669002bc126400af0541002bc005400af016d002bc05bc00af03e9002bc1fc400af0393002bc11d400af03f1002bc162400af0009002bc1b9400af03db002bc04f400af0139002bc015c00e3054d0038c0d0c00e305430038c05140059) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x839001dc150c0077056b001dc15940077055d001dc004c0077087b001dc155c00770813001dc0034007704bd001dc19a400770099001dc00fc00770471001dc11cc0077003b0026c15ec009b093f0026c1cd4009b00090026c1534009b08c10026c113c009b05770026c1344009b08f30026c1f74009b09330026c2514009b041b0026c151c009b02cd0026c0054009b06e50026c05b4009b004d0050c0f5c014305eb0050c20b4014301450050c10d4014305490050c144c1095003b8222800ee0582003b8221800ee0972003b841c800ee0a86003b82b5800ee0aca003b82ae800ee0026003b843d800ee0aae003b8409800ee001a003b825e800ee0cd2003b804c800ee007e003b8004800ee0a9a003b8227800ee11e6003b8460800ee0aee003b815c800ee127e003b83ee800ee0836003b84a2800ee089a003b8224800ee0896003b8493800ee002a003b80af800ee007600a180eb8028603aa00a182678028605a200a18167802860ade00a1831d80286095a00a182ff808c20077015f001dc03cc007704d1001dc106c007702cd001dc07ac007701ed001dc0464007706e5001dc10cc00750099844a8026609720099841c802660a86009982b5802660aca009982ae80266127e009983ee80266101600998460802660836009984a2802660a3a009982a78026607ca009980a5802660286009981f080266029e00998377802660a92009982808026600120099800980266001a009982a68026610f6) (ReplayFast.packedGroup 0 0x770445001dc0b0400770443001dc12e40077))))
def a15 : List (Nat × Nat) := [(29,0x377038412607103701b40bc04f), (33,0x2e00e1056024c0e205e02b814009e02e), (42,0x384126071036815809a022), (43,0x1d081c209303d81c40da05602400e805c022), (56,0x38412607102f015809002e), (59,0x3f81c209302b0134074022), (73,0x3a11c0c1c209303881a80c805e02d812404000e), (75,0x2fc0fe04001fc0f807203701a80c805e02b80f8074022), (76,0xddc0e1066024c0e206d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a90007c1b24001f090d0007c140c001f003b0007c2494001f05450007c1624001f03f90007c0fd4001f07a70007c160c001f05550007c138c001f00490007c02d4001f005f0007c0174001f02930007c003c008306a70020c0d140083054d0020c09ac0ef5003b844a800ee072a003b84a2800ee0dde003b8423800ee0fc2003b8486800ee0a06003b829f800ee0dee003b8221800ee08ea003b8036800ee10de003b8439800ee058e003b8294800ee05b2003b816d800ee088a003b8160800ee0062003b81cb800ee1036003b841c800ee0a86003b82b5800ee0aca003b82ae800ee10f6003b82ab800ee1026003b8262800ee127e003b8321800ee0552003b814f800ee0142003b829d800ee0f3a003b81eb800ee01ea003b82aa800ee0b12003b8024800ee087e003b821e800ee0082003b843a800ee00760051811f801460c6601fc8020c19040083093f0020c190c008302cd0020c12f4008306690020c0584008301db0020c07b402d9003b844a800ee0882003b821f800ee128a003b8294800ee0582003b8315800ee00a6003b8039800ee0d66003b829e800ee0d4e003b815e800ee071e003b806b800ee0c12003b80e481c32006308950018c24fc006304b90018c23040063003b0018c14040063053f0018c1bbc0063006d0018c153c006300410018c1dfc00630641001840106112a004180208014609720051849f80146007600518280801460fc20051815f8014608e200518239801460f7e005182bd8014602620051825e8014608ea005184a28014600da005184378014604e200518294801460a7e0051837b8014608860051843980146047e0051814a8014600a600518460801460dde005182a780146121a00518281801460d4e0051834680146126600518404801460a8e0051829d8014605b200518487801460b02005180398014607ae0051816d8014601ee0051820280146080e005182008014601420051841c801460a86005182b5801460aca005182ae801460ab6005182ac80146088a00518262801460eba005183ee80146059a005183178014603f60051847f801460e82005183048014600a2009980b68026602e6009980be8026602ea009982738026601aa009982fc80266076a05908028c157400a306050028c1f8c00a302ef0028c21ec0aad0041844a8010609720041849f80106007600418280801060fc20041815f8010608e200418239801060f7e004182bd8010602620041825e8010608ea004184a28010600da004184378010604e200418294801060a7e0041837b8010608860041843980106047e00418460801060dde0041829d8010605b20041848780106101600418020801460c820051830280142008308950020c12e40083093f0020c00ec008305010020c1f84008302bf0020c11c4008304730020c1efc0083057b0020c04c4008304bd0020c11d4008309450020c01b40083086f0020c09c4008305290020c14fc008306f70020c110c008308730020c08fc008302950020c2304008306ef0020c153c0083090d0020c140c0083068d0020c014c008302c70020c14ec008302d90020c243c008303d90020c101c008300a10020c1f74008308090020c202c008300310020c130c008301690020c0144008301fb0020c174c008300290020c036c10390031844a800c609720031849f800c6007600318280800c60fc20031815f800c608e200318239800c60f7e003182bd800c602620031825e800c608ea003184a2800c600da00318437800c604e200318294800c60a7e0031837b800c6088600318439800c6047e0031814a800c6118200318377800c60a9e00318486800c60a0600318499800c61012003182a3800c60a760031816c800c6121e003182c0800c600a600318315800c600e600318163800c605b60031807b800c6080a00318203800c608020031827c800c60fba00318262800c6101600318160800c6053e00318222800c60552003180fe800c60c660031829e800c60e8200318304800c600620041840e8010601c604ea8018c1a9c0063093f0018c1a340063029f0018c0a64006304470018c175c006305cf0018c0254006300d50018c037c006300f10018c0374006301c90018c01bc006306270018c0174006301b90018c0104006300c3001840146112a0051825e801460fc20051823a80146128a005180368014610de0051813880146058e00518404801460986005180b48014603f6005181778174a00770895001dc12e4007708c1001dc028400770839001dc150c0077056b001dc15940077055d001dc24fc007707dd001dc2024007704c5001dc0b0400770945001dc11d400770445001dc11cc00770443001dc11c400770009001dc004c0077000d001dc15340077087b001dc12f400770557001dc204c007700a7001dc00ec00a302cb0028c12fc00a3015f0028c058400a301590028c132c00a3053f0028c137400a306ef0028c249c00a3006d0028c212c00a306390028c0b6c00a302d90028c14ec00a3057b0028c21bc00a305490028c03dc00a3021b0028c155400a306b50028c0144013306c103db400ee0972003b841c800ee0a86003b82b5800ee0012003b82a6800ee014e003b8006800ee097a003b8334800ee1182003b8050800ee0132003a8053c1594014f06410053c1874014f084b02a440286112a00a18268802860a7600a1808f81bba01330895004cc1114013302c1004cc110c013304b9004cc20e401330543004cc15ac01330565004cc157401330013004cc21ec01330557004cc204c0133000d004cc12f401330009004cc24fc013307dd004cc2514013301ed004cc075c013302d1004cc23e40133004d004cc045c0133003f028e40136097a004d849f801360972004d83ee8013603da004d80ea8013602ee004d814f8013608e6004d8238801360e6a004d80348013607fe057a801dc0034007704bd001dc19a4007708c1001dc0b340077016f001dc05b400770099001dc00ec009b044f0026c14fc009b05770026c0f5c05b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d0007c1f84001f02d90007c211c001f003f0007c003c007702bf001dc095400770009001dc12f40077054d001dc19a40077003b0020c01ac008300690020c0ebc008305550020c0124008305930020c18f4008306350020c094c0ec5003b849f800ee0c86003b8154800ee128a003b823a800ee016e003b80f0800ee09c6003b8286800ee0b1205828007c2254001f04750007c00c4001f03970007c206c001f08390007c150c001f056b0007c1594001f055d0007c21ec001f03950007c2514001f06ef0007c211c001f003f0007c01b4001f086f0007c14fc001f02d90007c1f84001f04450007c0b04001f04430007c155c001f08130007c2024001f04c50007c1904001f093f0007c190c001f) (ReplayFast.packedGroup 2 0x1f08950007c1114001f02c10007c110c001f04750007c00c4001f03970007c206c001f08390007c150c001f056b0007c1594001f055d0007c21ec001f05570007c204c001f08090007c1314001f03950007c1904001f093f0007c190c001f09450007c0a7c001f04470007c112c001f053f0007c1bbc001f))))
def a16 : List (Nat × Nat) := [(7,0xd880e104981c409c02f), (24,0x3770384126071), (38,0x6ee0b883f8126080037017804000e), (80,0x3621a680e2051), (83,0x31002ec0e2031)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93f0024c190c009302a90024c0124009f03b30027c0ee4009f004f0055c164c015700af0055c15340157063d0055c02cc0157062d0055c20840157084d0055c1ffc015706b9026f4011e112a004783158011e088a004781608011e08860047841c8011e0a86004782b58011e0aca004782ae8011e10f6004782ab8011e1026004784048011e127e004783218011e128a0047823a8011e08e2004782728011e0a52004783ac8011e00e6004782a68011e0096004782c98011e0e9e0047831a8011e121a004783a08011e09520047828e8011e0a9e004783058011e0576004781258011e0492004782a28011e117e004783ea8011e07f2004783238011e008e00ab80728189a00e704e50039c18ac00e7093f0039c190c00e702a90039c251400e704750039c11cc00e702b10039c240c00e700730055c23340157086f0055c0b3c015702770055c09e4015705530055c1dc40157064b0055c01fc015700cb0055c034c01590099844a802660082009980078026602c600998222802660582009982218026608ea0099801880266072e0099840d802661072009982a1802660ad6009982b2802660aba0099843d802660aae0099840980266101200998262802660c820099849f80266001200998006802660a9a0099825e802660cd200998055802660aaa0099805d802660e56009983468026601320592805dc12f40177093f005dc190c01770945005dc11d40177005f005dc15bc0177008f005dc18ec01770477005dc02ec017f05e7005fc0784017f00b9005fc1434017f058902c3402ee127e00bb8321802ee055200bb8226802ee089200bb81d6802ee006600bb83ba802ee0faa00bb8167802ee0d5604ac805cc02dc017301e1005cc1b7c017304370451402c60c6600b18224802c6088e00b183ab81f5201330895004cc00240133054d004cc003401330445004cc0b0401330443004cc204c01330945004cc24fc0133090d004cc1474013300990058c017c0163056f0058c023c0163063b0058c11dc00b500ab844a802ae001a00ab825e802ae001e00ab8222802ae058200ab8221802ae08ea00ab8018802ae072e00ab840d802ae107200ab82a1802ae0ad600ab82b2802ae0aba00ab843d802ae0aae00ab8409802ae101200ab8320802ae127e00ab8321802ae102e00ab8024802ae077200ab82c9802ae0a2600ab801d802ae0e9e00ab805c802ae000a00ab83a0802ae0d7200ab82a4802ae029a00ab83128237a013302a1008b4023e097a008f849f8023e0c86008f81548023e08ea008f82268023e0892008f82388023e0ade008f831d8023e0106008f81678023e091e008f83ba8023e0d2e008f8151808a20107056f0041c1134010704490041c110c0107005d0041c12b40107021304384017e0c86005f81548017e0f5e005f803f8017e016e00ac802ec113400bb0449002ec1f140add0041844a80106001e00418222801060582004182218010608ea0041801880106072e0041840d801061072004182a1801060ad6004182b2801060aba0041843d801060aae0041840980106101200418262801060c820041849f801060c860041840b80106053e004182398010608e20041815f80106001a0041825e801060e4a0041811d80106096a0041811e80106104e004180208017600ba005f82aa8017e0092005f81dc8017e0b26005f82898017e0076005f83a78017e0172005f80028017e0e82005f835c8017e0a92005f80a68017e0c4a08de802ec225400bb0945002ec14a400bb000d002ec12f400bb0669002ec003c00bb0163002ec111400bb02c1002ec110c00bb0475002ec00c400bb0397002ec206c00bb0839002ec150c00bb056b002ec159400bb055d002ec21ec00bb0557002ec204c00bb093f002ec190c00bb0471002ec017400bf0589002fc0fcc00bf043f002fc0fc400bf0925002fc143400bf0749002fc1c4400bf054f002fc078400bf03ad002fc00fc0bcd005d844a80176001a005d825e801760cd2005d841c801760a86005d8004801760a9a005d80078017602c6005d8222801760582005d82218017608ea005d801880176072e005d840d801760ad6005d82b2801760aba005d843d801760aae005d8409801761012005d832080176127e005d832180176128a005d8226801760892005d802e8017e0142005f80918017e000a005f82a28017e0c66005f802f8020e0a26008380bd8020e03ca008384518020e03aa008381678020e0106008f83898023e0316008f845f8023e0ade008f834b8023e0c7604ac8041c2254010702d10041c19a4010706410041c0aa4010702cd0041c2514010706c90041c11340107044b0041c178c010705830041c0b1c010704310041c067c010701710041c0dfc010702c50041c19b4010702650041c08bc010702310041c137c0107063b0041c20d409c1005f844a8017e097a005f80b18017e128a005f83648017e054a005f802f8020e0bc60083821b8020e011e008383888020e0a920083803d8020e106a0334802fc12f400bf0669002fc058c00bf0641002fc24fc00bf0643002fc0aa400bf02cd002fc251400bf0475002fc0b0c00bf040f002fc020c00bf086f002fc02b400bf0775002fc1c4400bf017b002fc108400bf02d1002fc05c400bf02c9013340176097a005d83348017602c6005d832080176127e005d8321801760552005d816680176128a005d801d8017600a2005d82f1801760106005d8056801760eea005d80bd801760842016c8028c0b3400a304350028c10e400a3016f0028c060402310041825e801060cd2004180b1801060c820041849f801060c860041815480106128a0041823a80106088a004182218010602260041801d801060772004182aa8010601f2004181d8801060eea0041838880106087a0041821b801060b1205e2801dc12f400770669001dc058c00770641001dc24fc00770643001dc0aa4007702cd001dc251400770475001dc144c00770509001dc05ec007701e5001dc05b40077050d001dc16240151) (ReplayFast.packedGroup 3 0x298037800a60066002981d3800a60072002983ea800a60ade0029831b800a60c6200298355800a609b600298048800a6005207b68023c0a8c008f007f0023c01ec008f056f0023c1bcc008f0631026b40106112a004180078010602c600418222801060582004182218010608ea0041801880106072e0041840d801061072004182a1801060ad6004182b2801060aba0041843d801060aae0041840980106128a00418404801060e8a00418262801060c820041840b80106127e004180208011e0132004783df8011e0266004780318011e00ca0047825e8011e0092004782aa8011e00e6004780238013e0a9a004f83048013e0096004f83a08013e0e9e05928024c058c009305570024c19040093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x298056800a6016e00298059800a2006708950019c155c006709450019c0a84006701170019c00fc0a3900298222800a6058200298221800a610260029849f800a6053e) (ReplayFast.packedGroup 0 0x298222800a6058200298221800a610260029849f800a60c8600298154800a6008e))))
def a17 : List (Nat × Nat) := [(20,0x32415f81fe0e104981b80a00300178080034007), (25,0x2d30384126021), (29,0x1c0c1fc09303881900bc05002780bc05400e), (32,0xd880e104981c405e01b), (35,0xc900ff04980bc04e007), (36,0x32416981fe093038813c05e02000d8038016004), (40,0x2000e206e03581780a004f02300c005600e), (46,0x64807b0298126036), (47,0x6e02f00dc06002f010007c01c007), (65,0x19201ec0e605f02b8126036), (71,0x19201fc0e605d824c10006e02780d806002f), (88,0xe1064824c122018), (92,0x23e08003f81b80d604f01800bc03e00e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9450011c160c004705e30011c10d4004704370011c075c004701ed0011c05bc004704d10011c008c0073053f001cc24440073070702bb4008e0c82002380068008e097a002380b08008e0062002381cb8008e001e002383d88008e08ea0023826a8008e0b120023800d8008e0dbe0023821a8008e059a002383348008e127e002383218008e086e002380eb8008e03da002380b78008e05520023835d8008e054a0023801c8008e0012002383f88008e07260023840d8008e053e002382398008e08e2002384288008e000a002382a18008e0ad6002382a68008e0aca002382ae8008e0a920023843d8008e0d72002383388008e0066002382c98008e0fce002380348008e10820023831d8008e0afa0023801e815ba003f04bd000fc0584003f0669000fc1904003f093f000fc190c003f02cd000fc0b0c003f042f000fc10b4003f0081000fc1094003f02d9000fc0754003f053f000fc07b4003f016d000fc2144003f0543000fc023c0a99001b845c8006e112a001b83f88006e0726001b823a8006e1036001b843e8006e0ab2001b81608006e128a001b849f8006e0d92001b82228006e0886001b814a8006e0966001b80118006e0f56001b84098006e0036001f800f801060a7e004182ab801060b220041816d8010605b20041843d801061022004182ae801060a3a004182b2801060572004182b5801061242004182a180106096e004183bc801061076004184878160a007308b9001cc22540073000d001cc12f400730161001cc19a400730475001cc003c007304d5001cc1624007307b1001cc19040073093f001cc190c00730031001cc0e5c0073081b001cc21f400730559001cc2514007306c9001cc0a6400730445001cc110c00730177001cc0784007304cd001cc075c007301d5001cc00a400730295001cc12cc00730023001cc1eac0073001b001cc007c0073053f001cc1644007302db001cc0b6400730811001cc10ac0073051d001cc160c00730913043f400a60a5a0029836f800a6085a0029821b8178a001f08950007c1904001f093f0007c190c001f04750007c00c4001f03970007c206c001f02c10007c2514001f04450007c110c001f08390007c2024001f05430007c15ac001f05650007c1574001f087b0007c155c001f08130007c003c005301630014c0104005300330014c00a40073083f001cc0034007300b7001cc0784007304bd001cc14b4007306df001cc2064007306e1001cc19a400730437001cc1624007301d5001cc10b40bc50029844a800a608ea00298018800a6072e0029840d800a61072002982a1800a60ad6002982b2800a60aba0029843d800a6006600298020800a6001e002980b1800a6088a00298160800a60886002982ab800a6102600298262800a60c820029849f800a60bde00298099800a6097a00298014800e60aaa0039802a800e6016600398027800e6016e0038802ac15ac00ab0565002ac24fc00ab0643002ac0aa400ab044d002ac112c00ab0935002ac02bc00ab054d002ac0a9400ab008d002ac18b400ab0233002ac19c40a91004f844a8013e088a004f81608013e0886004f823a8013e0062004f81cb8013e1036004f841c8013e0a86004f82b58013e0aca004f82ae8013e10f6004f82ab8013e1026004f849f8013e0c6a004f83198013e11ea004f82818013e0a8a0002801cc225400730199001cc05ec00730445001cc0b0400730443001cc11d400730031001cc0e5c0073081b001cc20e400730543001cc15ac00730565001cc15740073087b001cc155c00730813001cc00cc0073093f001cc0a7c00730643001cc01040073006f001cc131400730641001cc003c00730163001cc17bc00730133001cc12f400730029001cc15540073062b001cc1efc007302bf001cc251400730809001cc1d14007302a9001cc0b34007300390027c113c009f004f002ac1f5400ab0035002ac1fac00ab056f002ac1e4c00ab0183002ac154c00ab0083002ac199c00ab0647002ac0b3c00ab016f002ac125400ab00550031c15140a9d004f81608013e0496004f812e8013e08b60864801cc2254007300ef001cc1114007302c1001cc110c00730475001cc00c400730397001cc206c00730839001cc150c0073056b001cc15940073055d001cc21ec00730557001cc204c00730033001cc24fc0073029f001cc190c00730041001cc01bc007304c5001cc19040073000f001cc058c007305ef001cc04cc007304bd001cc00a400730555001cc251400730809001cc1d1400730817001cc112400730447001cc1474007300390027c17f4009f062d0027c18c4009f07eb0027c1534009f07710027c1f54009f004f0031c081c00c707410031c093400c706090031c182c00c705530031c192c0c4d0039844a800e6128a0039828e800e602f60039849f800e6001e00398099800e6097a00398315800e60bde0039815f800e608ea00398018800e6072e0039840d800e61072003982a1800e60ad6003982b2800e60aba0039843d800e60066003980b1800e6088a00398160800e60886003982ab800e6102600398320800e60c860039840b800e6059a00398364800e6088e00398225800e600720063801a8018e009e006383a08018e0c120063830f8018e007e006382a48018e0b260063831f8018e04a607628027c2254009f093f0027c04cc009f04bd0027c18ac009f05ef0027c0afc009f02c10027c2514009f02510027c14f4009f06b30027c0914009f08f10274400fe02f6003f8077800fe0aca003f8166800fe0c12003f8352800fe0c3e003f8313800fe0a92003f8157800fe0ca2003f8301800fe0ce6054a801cc225400730945001cc1474007301c7001cc05ec0073062b001cc00c400730397001cc11d400730809001cc1d1400730839001cc150c00730817001cc0b340073056f001cc1e4c00730183001cc154c0073086f001cc1df400730667001cc1bd4007304b1001cc1acc0073090d001cc160c00730741001cc0af400730503001cc1c340b11) (ReplayFast.packedGroup 3 0x93f001cc11d400730473001cc11c4007301ab001cc067c0073057d001cc1d04007303ff001cc06340073074f001cc179c0073068d01874007e001a001f825e8007e02c2001f83348007e0012001f80188007e072e001f80078007e0f62001f823a8007e09aa001f82c48007e0036001f83208007e127e001f83218007e089a001f82258007e0dbe001f81528007e003e003981b8800e6099a003980f6800e603ae003981688008e045e0023833181232003f000f000fc1ec4003f07f1000fc0e4c003f0009000fc0034003f04bd000fc0584003f0641000fc24fc003f0643000fc00c4003f0397000fc11d4003f04d5000fc1624003f001b000fc14b4003f001f0011c1b7c004706690011c0b340047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3980ea800e603ae00398320800e602f600398266800e6016e00398004800e60062003981cb800e6001e003983d8800e608ea0039826a800e60b120039800d800e610360039840b800e6059a003984a2800e60072003d82f1800f60316003d8210800f60312003d82b7800f602da003d803b800f60a86003d826881de20073000d001cc12f40073) (ReplayFast.packedGroup 0 0x398006800e6097a00398334800e602c20039849f800e60c860039800f800e603ca))))
def a18 : List (Nat × Nat) := [(7,0x6c4070824c0e202f), (13,0x1d08e060e1049815005e00f), (15,0x25c0e104981c40bc02f), (17,0x1f40bb05902a813403a), (20,0x74238184b81c807f03d81dc0dc06401f00c005e00e), (28,0x1c20b604981c40bc02f), (31,0x188025e10005f02c014007d03881b80a003e01b80c004001d), (42,0x64809703fc12606e01800bc01c00b)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0015c1504005700150015c00ac008703c90021c0f1c008704d10021c161c008700430027c15f4009f01ab0027c041c009f01d70027c23f4009f01eb0027c07b4009f016f0027c1bc4009f01450027c20c4009f013d00304010e09a2004381e38010e07920043800f8010e0a820043800a8010e001a0043825e8010e02be004383348010e0fe2004381c98010e02420043823a8010e0b12004380078010e0062004381cb8010e10360043840b8010e0582004381668010e128a004382228010e0886004380798010e004a004381538010e10960043804e8010e0ad6004382ab8010e0a86004384098010e006a004380b78010e0de2004384978010e03d600a8801ac07b4006b0181001ac22bc03ad002b83e6800ae003e002b82a0800ae002a002b8006800ae097a002b80af800ae0cd2002b83d8800ae0fe2002b81c9800ae0242002b823a800ae09aa002b82c4800ae001e002b8018800ae072e002b840d800ae0582002b8166800ae128a002b849f800ae053e002b8222800ae0886002b8038800ae004a002b8153800ae1096002b8411800ae013a002b82b5800ae06ae002b82ab800ae0066002b82a1800ae0b0e002b8409800ae0f92002b83bc800ae0286002b8080800ae109e002b8394800ae00d2002b80f6800ae07fe01d48012c007c004b05410012c0054004b000d0012c12f4004b015f0012c19a4004b000f0012c11d4004b00310012c0e5c004b081b0012c019c004b00050012c0004004b001700214007e001e001f82608007e09320070800dc0b0c00370945000dc1b240037053f000dc01b4003707fb000dc0b6c003704b7000dc18e4003704a7000dc00941245000f844a8003e128a000f849f8003e001e001b800f8006e0f9a001b842c8006e0a7e001b825e8006e0036002b8158800ae00a6002b8490800ae00560035815c800d60e0e051c800dc22540037000f000dc24fc0037001f000dc2164003704bd000dc18ac003707cd000dc14fc003702d9000dc0b6c003702bf000dc00c400370397000dc1ec400370475000dc135400370589000dc006c006b07f1001ac0e4c006b0817001ac162c006b0641001ac190c006b02a9001ac206c006b0945001ac0a7c006b06c9001ac1114006b0443001ac2464006b004f001ac018c006b0065001ac21bc006b0059001ac0b1c006b0487001ac0a04006b0489001ac14a4006b06f7001ac03d4006b0741001ac08fc006b051d001ac15e4006b0609001ac182c006b01fd001ac150c006b0297001ac18cc006b06d1001ac1b3c006b056b001ac15bc006b046d001ac1594006b01ff001ac1574006b0291001ac21ec006b0033001ac00d400e707d50039c093400e700910039c154c00e705610039c192c00e700790039c189c00e7013b0039c03ac01110035849f800d6006a00738326801ce1286007380748189a00cb053f0032c0b6400cb02db0032c251400cb04750032c11cc00cb04770032c08d400cb08cb0032c1d3c1245006380078018e127e0063800f8018e10b20063825e8018e0c56006383e68018e0a7e0063816d8018e057e006380318019608fe0065823e80a3a00c708950031c013c00c7000f0031c007c00c707cd0031c246400c7093f0031c216400c704bd0031c18ac00c7053f0031c0b6400c702db0031c11cc00c704710031c1efc00c7057d0031c101c00c704010031c0afc00c707b10031c1fc400c703930031c11d400c704d50031c162400c706410031c190c00c700310031c0e5c00c7081b0031c205c00c702c10031c251400c7086f0031c0b1c00c700f50031c016400c705290031c21d400c706f70031c221400c706bd0031c147400c705790031c17f400c706630031c199400c702cf0031c243400c7053d0031c150c00c704a90031c09ec00c707410031c15ac00c7024d0031c09f400c706090031c182c00c705650031c201400c707d50031c1eec00c7055d0031c1fbc00c7087b02c9401660a7e0059816d801660582005984a2801660efa005984918016608a60059822a801660c6a025c8027c003c009f093f0027c007c009f08590027c12f4009f062b0027c1f34009f053f0027c0b6c009f02bf0027c00c4009f03970027c0b04009f09450027c11d4009f02ad0027c18c4009f01830027c013c00b30885002cc1df400b30923002cc114c00b30455002cc18d404b9004f844a8013e003e004f815f8013e001e004f83e68013e127e004f842c8013e097a004f83158013e0c62004f823a8013e128a004f81568013e0306004f84378013e058e004f801c8013e0a7e004f816d8013e05b2004f80188013e072e004f826a8013e0b12004f807a8013e102e004f82c58013e0f26004f82a98013e0cce004f848c8013e08e6004f82388013e0f7e004f82be8013e080a004f82038013e0802004f83d88013e0036004f83f88013e0c82004f83218013e0552004f840d8013e0532004f82438013e0502004f82448013e0e82004f83058013e009e005982058016609c60059807d80166016a0059807180166038e0059844580166092e0059804a80166108e00598490801660b8e00598486801660746005981d28016600b202dc8027c2254009f08170027c11d4009f07410027c2514009f086f0027c0b1c009f093f0027c0a7c009f04450027c110c009f05830027c1374009f04190027c1074009f083d0027c14a4009f01d10027c08fc009f01950027c07f4009f02bb03674010605120041824380a320073053f001cc0b6400730945001cc11d4007302cf001cc10ac00730887026e4007e08ea001f80078007e09aa001f82c48007e0f62001f83208007e127e001f83218007e0062001f81cb8007e102e001f81668007e128a001f80048007e001a001f825e8007e0cd2001f80b08007e003e003980bd800e603ca00398266800e603ae003980ea800e605a200398167800e600720041801e801061232004182a6801060a86004183e4801060de20041805481ca2007b044d001ec1124007b044b001ec18ec007b04ad001ec17fc0461) (ReplayFast.packedGroup 3 0x7710021c154c0087017f0021c192c0c4d00118222800460582001182218004608ea0011801880046072e0011840d8004600560011841c800460a86001182b5800460aca001182ae8004610f6001182ab8004610260011800780046098600118411800460a920011831c80046127e001183ee8004605620011800680046003e0011801280046097a0011802d800460a82001180388004600ee00118334800460a06001180338004609a2001183db800460022004383698010e03ba050c8015c003c005700310015c0e5c005708170015c0b34005709450015c24fc005704750015c11cc005704710015c1ec4005704d50015c1f34005705890015c04840057000d0015c12f4005706690015c057c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b0008c20e4002308090008c1f74002304c30008c150c002307450008c18e4002308230008c15ac002305650008c029c0023055d0008c15240023087b0008c00cc002300110021c0afc008704f70021c17bc008701330021c12f40087062b0021c240c008702750021c0a24008707410021c09e4008702770021c1824008708890021c187c0087) (ReplayFast.packedGroup 1 0x8c2254002304770008c003c002304750008c00c4002303970008c206c002308170008c0b34002309450008c24fc002302b10008c006c0023))))
def a19 : List (Nat × Nat) := [(7,0x70824c0e202f), (8,0xe707082ec126071), (15,0x38e0e104981c40bc04f), (18,0x7082ec15809303881780ae04f), (26,0xb883f810007f03701ac0bc050027811807c00e), (28,0x8003fc1bc0be04981dc0d404e), (30,0x1f40f605d82dc12603a), (32,0x4001fe0f6075837817c07e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x475000dc00c400370397000dc206c00370817000dc0b04003702cd000dc251400370445000dc110c0037001b0027c1ec4009f04d50027c1f34009f05890027c0484009f00090027c0034009f02e30027c0dc4009f054d0027c15b4009f091b0027c12f4009f05870027c1ce4009f05430027c1594009f00150027c19a4009f07c90027c1574009f087b0027c155c009f00330027c204c009f004b0027c010c009f05930027c1d3c009f07410027c067c009f01410027c075c009f01ed03944012e097a004b83348012e0242004b823a8012e0b12004b840b8012e059a004b84a28012e02ee004b80f08012e02de004b805481bc2008701210021c24fc0087029f0021c01ac008707830034400ae0cd2002b839c800ae0dae002b821881cba00370895000dc004400370477000dc003c00370475000dc00c400370397000dc206c00370945000dc24fc003706c9000dc11cc00370839000dc2024003707dd000dc130c00370543000dc1d140037056b000dc153400370565000dc00240037055d000dc0afc00370133000dc21ec003704bd000dc155c00370033000dc18ac0037062f000dc09d400370289000dc13d4003702cf000dc120400370279000dc11fc00370277000dc0b44003708cb000dc1e6400370771000dc0b6c00370553000dc1d3c003702a5000dc150400370667000dc192c00370503000dc026c003708c3000dc012c003706a7000dc1edc00370545000dc035400370605000dc036c0005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f82c98013e0d4e004f814f8013e0532004f82268013e0816004f807d8013e11ee004f84128013e0bf2004f82e18013e00ea004f80738013e01ba004f80e08013e00de004f83138013e01ae004f80dc8013e0192004f8060802f20037053f000dc0b64003702db000dc11d400370945000dc00440037086f000dc0b1c0037000f000dc00c400370397000dc24fc00370473000dc11c400370921000dc248c003707e1000dc13740037077d000dc0f1c00370635000dc128400370453000dc11540037057d000dc01c400370131000dc0afc003704bd000dc18ac09510011844a80046128a001180088006e0a7e001b83838006e096e001b828e8006e057209208008c22cc00230011000dc11dc0037) (ReplayFast.packedGroup 2 0x27c1004009f04070027c1014009f07f50027c18bc009f08ff0027c1c14009f06a70027c1edc009f06810027c1d04009f06050027c1824009f004f0029c160c00a7083d0029c070c00a701c10029c01bc00a705f90029c0ebc11d9004f849f8013e0d02004f83bc8013e0a86004f82b58013e0aca004f82ae8013e10f6004f82ab8013e0f6e))))
def a20 : List (Nat × Nat) := [(8,0x738384126071), (13,0xe1067024c0e204e), (21,0x3a11c0c1fc0e403f81c40d606402f014009e03e01e00e0060020), (33,0x6c52bf047812605e010007401c004), (37,0x1c0c23e0fe04981c80e206e03201780a0030), (39,0x1d08e827033241740afc0ff07903ac1cc0e4070833c18e0b2057827813809a04982400e407102f816c0a804c024011c05c022010007c03a00e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1189 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1189 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1189 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1189 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1189 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1189 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1189 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1189 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1189 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1189 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1189 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1189 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1189 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1189 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1189 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1189 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1189 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1189 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1189 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1189 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1189 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1189 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1189 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1189 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1189 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1189 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1189 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1189 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1189 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1189 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1189 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1189 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1189 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1189 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1189 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1189 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1189 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1189 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1189 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1189 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1189 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1189 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1189 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1189 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1189 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1189 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1189 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1189 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1189 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1189 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1189 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1189 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1189 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1189 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1189 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1189 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1189 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1189 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1189 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1189 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1189 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1189 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1189 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1189 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1189 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1189 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1189 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1189 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 45, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1189 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4397) : outRef i%2≠0 → outRef i/2<1189 ∧ newAt (outRef i/2)=i := by
  by_cases he0_34 : i<2176
  · by_cases he0_17 : i<1088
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
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
    · by_cases he17_25 : i<1600
      · by_cases he17_21 : i<1344
        · by_cases he17_19 : i<1216
          · by_cases he17_18 : i<1152
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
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
        · by_cases he21_23 : i<1472
          · by_cases he21_22 : i<1408
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_29 : i<1856
        · by_cases he25_27 : i<1728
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
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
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
  · by_cases he34_51 : i<3264
    · by_cases he34_42 : i<2688
      · by_cases he34_38 : i<2432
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
      · by_cases he42_46 : i<2944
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
    · by_cases he51_60 : i<3840
      · by_cases he51_55 : i<3520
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
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
          · by_cases he57_58 : i<3712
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
      · by_cases he60_64 : i<4096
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4397 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4397 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4397 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4397 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4397 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4397 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4397 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4397 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4397 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4397 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4397 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4397 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4397 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4397 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4397 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4397 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4397 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4397 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 37, newAt (1152+i.val)<4397 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1189) : newAt i<4397 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
