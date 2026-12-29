import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1c3c1581c241561c20e1e384ce040a5829712702ac0a78e12380c229121022f09b849107d81f514dc53614d41f2380817c05f448305fc17e0684490052414812bc4ae12b4145123c21005dc170066019706503040c141ef0bf42fc0bec021099826509901d6074c002000c19a066412c else (if page < 2 then 0x26d43d50f5c97d25f0e5438c02f20c30929248430e249096105809183998e533924e3e38bce24382ce613948e2e388ce181478527149452039444a0127c4b738b0e22385848512184893914e3a38ace21381c6fe0b682d40c203090c28e2a1bbc24c09201b408107691d98e290610187 else 0x3930e4138c8e26386ce0e27a883720f083920e081c20688262730ad11dfc98e1ecc98c2b3c74c256074f2558e7739b0e5d3954e313894e1a383467019b4a35176063018b063c18b49c039e855c16705991660a3f39c8942138450f145450e254c514144ca200f7c3d60f609800f6c3da)) else (if page < 4 then 0x12ac4a931ccb8f319c3870e2038c0be0c042f3cbcc2f2c1bb2eccb852e04e863a14e843a04e7939c0e6b3994e5938d4e1124109012400b303a00e5838d0e2723b08e7294ca542368a44236ca462b50e7f38cca2f226ca372b248942258a27225ca292b08e7e39e0e6d39a0e643978e56 else (if page < 5 then 0x296ccc73314db432c4caf3698da528ecc5126a09d82768d7f2774d8125d8bfa2fd493d24d493c24d093823348ca232088a2224860218c86234f07fb1fd879a3028c0b3420bed341cbeb1ce8ced2e6cb9a2e60ce933906721818c783264572301c53114cc5322f94be42f8c4f313d84a8 else 0x209c7b61dc47521c546fc19f463e167854014584bc125c3e30c44276082c1ac059cb622d60b572d58d5e3750d633598dd637bcb3f2cf8b3c3530d442c3cd2b34a8dec2b70adb2b60ad92b68d163454dab3470da92b2cac82b1cac52b18cfd3404d953400cff364cde32ae0a8f3378cdf))) else (if page < 9 then (if page < 7 then 0xdcc3740dc036f0db83710db036a0d603440ce83360cd03330cc832b0c8c3220c903200c7831d0c7031b0c683180c5c316044410304140e503600cd03240b135e09172dc8b6c2d78b4b2d14b312c94b1b2bb4ae02b54aca2b10a99298ca552920a3928b49f3263c95924388dc22b884b else (if page < 8 then 0x13744d1132047c11e447e11f447b11d847511dc47311c847111d047011b046a11b8469118045c116c45a1160449111444410fc44010f443c10d043310c84311098427108c422108041d107041b1060419105c41610444101028409102c4071018405101040310084010e0837d0e0437f else 0x22d48b22218885220c87c21d485d1f507d21e5c78f1e3078a1e2c7861de87731cd872d1cb87221c687161ba06e51b6c6da1b706d91b306c717e05f717d05ec17945e0177c5d317405c517005bc16ec5b716c056d15a4561158c560156054e151454113c84f113c04ea13984e813944e4)) else (if page < 11 then (if page < 10 then 0x6a895406a494d252c1a8247891c246811f04180fd28140f2262c0f1255494f1afc6a91a886a1112c40f0ff83fd08181f707681d5056c14c052812d034c095024842b07c014304cc0a83ac4eae3ab4b4d2cd8b342ab8aa82a9ca7529e4a7129d0a6b29a4a6a299ca0a2818a0328048c4 else 0x362cb962e38b882e18b892c88b201db077025c0ad21db8ad02b3871424c89311c489302af46fb2aacaa62a906e31b7cad31b78abe1b74aa52a8c53f25b453d290096b12ec92f28844962824a0027f84781190a451188a28288846128209ff27f427509d098a09cc98125fc96406e01ab) else (if page < 12 then 0x420d3602d030f02fc11533287fc19a40e719b801a24b816f084403327249bc2278dcd3700d3e37dcdf637d4d0d3430ded342cd9e37acdea33bcd88361ccf03618de437b8de63794ca03748d9d3738d8531f8dc43704dd53718dc3303cc0e36a0c0d3688d9b3660bbc2eecd9235f8d7c else 0x26c89410014a120f703eb27d0a7c316c9740b54ce20644261089c3ef0b7c5dc0b802d8324c9d631bc8fc240c8cb0ea822d37e4ab31baca172704d731c0404301342e61c00b06253889020f46be2524ac01870dba2e801c036ccc3231c4b64025cd6c3554d0e34dc31031c0d02359c0a4)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2ae8b372cd4b692d70eb63ad4eb42854a1d2858a1e28f0eb0251894725e0ea92230ea72020ea61cfcea53a90ea33a88b6e3a84ea03a7ce9e3a74e9b3a68e993a58e953a4ce8f3a38e8d3a30e8b3a28e893a20e872d38b422998a912a48a3d26b4979233c8671e80aa23aa001c00a0dad else (if page < 15 then 0x6309e627949e428d09ee27b49132448911244095c24588e0237c8de23748ed228c8a222848a0210484020fca50293c6ee1c186f31bc85342b88aea2ba4aeb12b048d2cb421a0be8b46131057515dc4f913ec3140c543fc0e64af02bc4b1d2c70b1e2c58a9a2ad4a9e2b30acd2a74ab9 else 0xf287491d0c7411d18a942d0cb5d2340a952c603cd0ee83d03368d5234e09de08a07e70a64aa127eca180c343e52ad873916b8a0f28949ba0a7ca9b29f881d26e092b2500a7d16901bc0fa806a00246981a540080218084020c08201ec07a1d7070214c052f12984a5129c4a4095018d)) else (if page < 18 then (if page < 17 then 0x210884a3134cf716046783480620242c84522948ef355cc843214c3a3108cd9336cb192a4cb1732fccdc34e8d6823448912d106242a58ce034ecd7737c47a61628509142861f142c4fe203080f187480a30fcca73518d21321ccaa32f4c4733086501ea07a10f2c7a71e945081d20747 else 0x2d50d90163402d23f8078167c2d72a4057f26109c727a0da136500890860a112a70c013478d8c260c2a805d0d6d20ec05420c0ad7089083110000461fbc03a1e8c1e50b58a5709f864f192890d0e8827905e82830f78282191c23219102e218ec2aa161458c16388f422908ad3124844) else (if page < 19 then 0x2be029c126450626dc64e3780c3d250c93f0f9863f1894ba41a3c9c40d746400ad89d005d468d2f1065429d8b4f007c0510f1468a2d30af600ec68e20447a9270c2ee0aec2ba0a3c68c20b003920b861519305831650c5820bcd3529e0aa00de43782ddc234295808a085004b14a427c else 0x120096815f42af1ec051b0ed49b32c9c8e32ac865c25302c20608c153aa84820b849b626bc2b82eb0b260afc2b536d8a2c36b02901ba8bc330a08f83acca7a0ab86e91274baf23d82b70bc43be18e051c208c656054017905949e9195c2ed19bc3e1059814404a405f2bf0ba62bec139))) else (if page < 23 then (if page < 21 then 0x36e0d243560db9317484f2140b7b37746f41bd47622dd83ec2f5008d2f54077078c2d3205cbc1077c9980e243d3259455b37e02ff11fc6d718dc7451fa4176024023e10b413d0c04429009ca3a27805d72348d4802388152c50b1335d89dc0bdc9b9345c02b2e945731d681a21d4c661 else (if page < 22 then 0x143035f0bd059d28a8b3d240848130b45db33587ff18d080323d4a490a34bf4058c38330ac08822546260ea43a8325004509e02f310686620a3805626c4d75309866435b83d21fa0c182004cc332f039c284c5ac30b8d5a01e45fa35ac3950d9c0600c94391017480030b069f1fb4c2f else 0x201c8661a806131ca073e1e7c71827f0871222c8ce3abc5ad27e09f618085d53164c5f3180d33317011636bcc5e36b8cd43148c86334ca85122cc5a1230a3228c0b292ca8dde3624c6119c464b2d848c70ba42bd1a248fd0f742a7247c1e607ecd5024749c62c0429233c81f81cec2f0)) else (if page < 25 then (if page < 24 then 0xe14c1125c8c382840c020194ab427d45ab013cc36306460d32cc33734d0c2a0c4cad60140052144007130d4c4f16a4a82313839b1fb8802211c3d13040c370e4039a34c4cc433d497b2c44ca325e86011830cd02990c562a7c3ae0ec40042c1cb0a2c143e416885c9171046f2640576 else 0x2da0b5b32002a50c483e7309c07500dc02a018862e018c3070a6c7721d3817b3628c821610025199c29d09dc29a2adc9ab35d0ca6277c38d140061831182c90110d702bd0c632c2c3b822983bf07743e233f8c57377c1140e583930e509f73ab092328505ca17189773188c12023caef) else (if page < 26 then 0x23fc0d02bb82a4335c2b10b9c2a1162c2e80e74d5c2fc421b0e78db12c241690e7ca981c5c933033cd2e03d81721d280c10cb48c52040b8b363481602a81bd2bf4d2f156860b03440fc17985e732a40c52a00a7f17a467531046112a309c530ec7b21d00c3c2a5cc3931102dc2ce476b else 0x3adc4661034467119446b11b464533744591020aff103840c2c0071d014cb782dcc68400e0517006442a1a1c9aa01bcdf40f08d9f353c0011c2805e1ec449b27e42a6061801e1fb090c34f463310dcd2d10d861904481133410cbb34602bc)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xd142e80c442ad0d942fe0fe82b32c7ccd719602bc0bec9ff0aa44082b949f02afc847012028c19d051201980330cc46a12d603241018b882d645040ab864e024cb670de85df3694eaa3aa842c0bfca862b000361bac30c0c400000c789ed11a4c720c009ec18d848a11c4cd209c83b3 else (if page < 2 then 0x1934eaa28c89b80a8ceaa0ad02b53aa82ec274ceaa2cecb733aa82ed2ff8eaa3aa80651cf82a10c14eaa1340af236e805f148cd6d32c8cf20c5035b0fac2c62bb026e1470ad22b448463aa835a3aa8a0d3aa832120a86481f20d6f224897a0efc3d63084ad330808900d9801b14c42a2 else 0x3aa8eaa3aa8eaa3aa8b7418c04b33aa8eaa3aa8eaa3aa8eaa3aa8eaa12c8eaa3aa8eaa0edceaa1074eaa15280513aa8b230134b2c2da084a2410a4f2434b242940eaa3aa88fd37b0eaa2b50d801d1871c345864c14ec53c2f0433a0ff82ee3aa882b0af47ed13f84382da429d3aa8eaa)) else (if page < 4 then 0x125cdd83aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa84a305e0eaa1bd4eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa1bd8eaa else (if page < 5 then 0x3aa8eaa3aa8eaa10d8eaa32d0eaa3aa8cd43aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa83b43aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8a7e3aa8eaa3aa84963aa8eaa3aa8eaa3aa8eaa32f8eaa3aa8eaa3aa8eaa2b04ac23aa8eaa3aa8eaa3aa8d3314f48533aa85303aa8eaa3aa8854 else 0x3aa8eaa3aa8eaa3aa8c2e3aa8eaa36b4eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8db034a8cc936cceaa3aa8eaa3aa8eaa3aa8eaa36a0eaa3658d1d36981083540eaa3aa8eaa3aa8cd33aa8cc7313cc773318db51878d053aa8eaa3aa8eaa3aa8eaa3aa8eaa))) else (if page < 9 then (if page < 7 then 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa87f83aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa32e0eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa else (if page < 8 then 0x3aa8eaa3aa8b002c0ceaa2bf8eaa2a6ca8429eceaa01805cf3aa8eaa3aa87eb3aa8eaa3aa8eaa3aa8eaa3aa8eaa1ffceaa2a5492c3aa8c2a2a7041429807262a50eaa3aa8eaa3aa8a983320eaa2be4eaa2a5ceaa0c7ceaa3aa84723aa84680c80a783aa8eaa183c5e03aa8eaa3aa8eaa else 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa)) else (if page < 11 then (if page < 10 then 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa0010eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa83a43aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa else 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8b043aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa26e4eaa3aa8eaa3aa8eaa3aa8eaa) else (if page < 12 then 0xeb83a83aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa0de4eaa0130eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8cc33aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa2b40eaa3aa8eaa0ccca5e else 0x3aa8eaa3aa8eaa3aa8eaa3aa8b0a283c8063aa8eaa3aa8eaa3aa8eaa3aa8d633aa8eaa3aa8eaa3aa8eaa3aa8eaa324ceaa3aa8eaa3aa8eaa182ceaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa86133aa8eaa3aa8eaa3aa8eaa)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3664eaa3aa8eaa3aa8eaa3aa8eaa3aa8cec3aa8eaa3aa8eaa else (if page < 15 then 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8a963aa8d523aa8eaa3aa8eaa3aa8eaa3aa807e3aa85fe3aa8eaa08b0eaa else 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa200ceaa3214eaa3aa8eaa3aa8eaa3aa83e73aa8eaa250ca113aa8bc03030eaa3aa8c4b3aa83a33aa8eaa3aa8eaa3aa8eaa0eb4eaa34a0eaa30b4cb620bcd403aa8eaa3aa8eaa3aa8eaa3aa8eaa2938eaa)) else (if page < 18 then (if page < 17 then 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa83b03aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa83ac3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa else 0x3aa8eaa3aa8eaa3aa8eaa3aa882d3aa8eaa270c82e3aa8c3b3aa8eaa3aa8c4c3aa868f1a44eaa2708eaa1948eaa3aa8eaa20800543aa8eaa3aa8eaa29e8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3128eaa32b0eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa) else (if page < 19 then 0x3aa8eaa3aa8eaa3aa8eaa3034eaa25c0eaa3aa8eaa3aa8eaa0c34c523aa8a0e3aa8eaa16046ed3a98d673aa8eaa300006a3aa82f73aa8eaa0fa4eaa1f985b130f42f43aa8eaa309861420a4eaa328cc240d18eaa2004d2b30a031d3aa8a9a3aa8acf015407600f0eaa32d40203aa8eaa else 0x3aa8eaa3aa8eaa3aa8eaa28d4eaa3aa8eaa3aa8eaa3aa8eaa2c34eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa2050eaa3aa81dd3aa8eaa3aa8eaa3aa85ca3aa89753aa8eaa36fceaa3aa8eaa303ceaa3aa8eaa024807c3aa8eaa3aa83973aa8eaa3aa8eaa3aa8eaa3aa8eaa))) else (if page < 23 then (if page < 21 then 0x3aa8d68332c2ef0e548fe30b0eaa30a47fe3aa8eaa18a8eaa3aa828b3aa892033a4eaa0244cf63aa8c5b3aa89963aa8eaa3aa8eaa3aa8eaa3a6ceaa3aa8eaa3aa8eaa3aa8eaa0458eaa3aa83a73aa8eaa3aa83a53aa8eaa0e98b0c35b8eaa3aa8eaa343ceaa34389f53aa8bbe3aa8eaa else (if page < 22 then 0x3aa8eaa3aa83b13aa8eaa3aa8eaa2a48eaa1c549343aa80d03aa8eaa03d8eaa3aa880e3610eaa3aa881302b4eaa3aa8eaa3aa8eaa2bd8eaa0cf05643aa8eaa0344eaa03f05ea17acc990318a7729d867a30f0a872710c351ebc73f30d8a9130cceaa3100c702ac49a93258eaa276cc42 else 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa044ccfb0b00eaa3aa8eaa2b98eaa3aa8ccc3aa8eaa3550eaa3aa8eaa3aa82140ebcda92c08eaa3aa8eaa)) else (if page < 25 then (if page < 24 then 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa else 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa) else (if page < 26 then 0x3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa else 0xeaa10dceaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa3aa8eaa)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x19c06e02f013ee02f013801f380bc052027bc052027003ee02f014809e3e11d8f84663e1118f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e84663a1118e027007802000e806802800c8e02700b803c01000740340148e02700b803c010007403400cba03d00e8036e80f403a015b601f00d802fb00f806c0176c07601d00ddb00f8074037d807c03a01bf807403600b8c84463009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00523009802c00e004001900b00223009802c00e004001900a0022c80e4032009b203900c8056b807c02e007dc03e017003d701b806402f5c03e01900bee01f00c805fe01900b801f500e806402b1004801400600200088038019100480140060020008803801110048014006002000880300114402200f004e20110078026200f0068027f017807c01f3c05e01f007cf017803c0173c05e011007cf00f804401f7807c02200f86023009802c00e00340140049a02d00880366807402200db403a011006da01d006802ed00880340170804401200500100048018009080440120050018004801800924032011004d2019008802648044012007,0xedd0eaf0e820e540e270dfa0de40dce0db80d540cf00c8c0c280bc40bae0b980b340ad00a6c0a3e0a1009e209b509870959092c090008ea0886082207be075a06f606c8069a066c063f061105e305b6058a055d04f904950431040303d603aa037d034f032102f302c502980234020601d801ab017e015100ed0089005b002e0000) else (if page < 2 then (0xe2061028813e8813c092011a204f02680478814409e04dc205102781369e12fa7847e9c06e02f014009e04a023003b3c09e047007e781bc09e047cf027812c08f9e051027803f3c0a204f023eb02781340978e04f023801eb813c092047a084ee8212fa084b682129a0847e8211da08446761379d84be7611f9d8476761199d02e807c03c01d80c805401a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401a9d02e80f403e01d80c805401a9b84be6c0b603b00f8070037013005a6c0b603b00f806e032013005bb80e406e0179a847e6a11d9a84666807401e00e006a0320120052680b401e00e006a0320120052680b403a00f007003501200525e12d9784a65e11f9784765e1119702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ebc056027007e202f013803f101780ac01f2d08fcb015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00c005a0240064a815406a01700b00560220056b01780ac017ac07602f015f602f01680ae5211f9402a00d003001480980480089402a00d003801800a404c008,0xd2c0cfe0cd00ca20c740c460c300c1a0bb60b870b580b290afa0acb0a9d0a6e0a400a2a0a1409fe09e809d209bc09a60990097a0964094e093808d40870080c07a80792072e06ca069c06860670065a05f60592052e0518050204ec04d604c0045c03f803940367033a030d02f70293022f01cb01670139010b00de00c800640000) else (0xb884b6e2129b8847ee211db88466e2111b803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030fe06f02780bf881bc09e02ffe07103780bff81c40de04ffe07103781aed80ec03e01b40d406402600b3e81c40da04de206d03580b7881b40d604dfa07103681af881a4092029f20710348127881a40ce029e20690338126c214fb08506c2135b084bec211fb08476c2119b08446c00e004001840bc05c02c0082c00e004001840bc05c02800830817c0ba059af03780c005f02d015809c01efe05f027807ef816c09e01ffe06102f807f0817c09e01ffe06102f813eba159ae03700f805d02d015009801cfa06102e8077e81740b601dc205d02d8077e81840ba05bac851eb00d803c01800b205602a0122b00d803c01640ac0540240063c8164092019f206102c806708164092019f206102c8127c81640ae019c205902b8067c81840b2057e2061028804708144092011c20510268047881840a204de205102780470814409e011,0xc880c720c5c0c460c300c1a0c040ba00b3c0ad80a740a1009e209b409860958092a08c60898086a083c080e07e007b2078407560740072a071406fe06e806d206bc06a6064205de05b0054c051e04f004c204940466045003ec03be039003620334031e02ba0256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x1ac0b604f026012e09200b6b02d813c097049021802dae09f04c825e7c132097043da8274132095b0050024411c08c0440043401600910470230110010d0058028012208e04400433815c09e048023c10c00ecd056824411b9a09d046822f3412208d045d6824411a08bca055026811c08c045802b24152091044e48264112087a9048822410f7f0bedfc2f37f0b8dfc2c37f0a7dfc2837f09ddfc26f7f097dfc23f7f088df81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f4081fc0f6077be8586fa12fbe847efa11dbe03f010007d03d01d00d803cbe03f010007d03d01b00b803cfa07b0368177e81ec0ea05dfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2161bc847ef00f804001e40ec0740340162f00f804001e40e806802c00e3c81dc0d2059f207703a81a7f81dc0ae037fe07703380dff81dc0ce057fe07903b80dff81e40ee057fe07903b819ee2161b8853ee2141b884eee2137b884d6e212f,0xbdd0b870b310b020ad30aa40a4e09f809a2094c091d08ee08bf0890083a080b07dc07ad07970781076b0755073f0729071306fd06e706d106bb065705f3058f0560054a0534051e050804a40440041203e403b60388035a032c02fe02e802d2026e020a01dc01ae01800152012400f600c8009a0084006e00580042002c00160000) else (if page < 5 then (0x7f03801be0da06b02780bdfe0df067827f7c1b60cf04fff837c1b60cffd06e833413bba0db0668277f41ba0db066f083741b60cdfa06f03701b60ca04d016bc41a20cd048f703781a00cf065023809dbe0cf063813f7c19e0cb027ef833c1960c7df068833c09fbe0d1067831fb01b80d0066832811804ceb06d832c1179e0cd065822f9c1ae0c7023e7831c10e047e7067831c08f920c7043811f3c1920c7023fd02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075ec0be05c02dc1640a601b7b02f81700b7059025806d780b805a82c814809401a7a02f01700b50590250069e80bc05c02d414809401a5d82dc16a0b3ee05f02c015e0aa04700bbb817c0b0057829811c02eec05e02c015a0a404600b3b415a0a5046f682b415608deb05d82bc157760af055822fac1760ad055dd82b415608be805c02c01520a604400a39c16e0af053db82bc14e087e7054829c10f5e0a9053821edc15e0a9053da82b41520a5e0050827813809804800837817c0a004f825811c01edf050827c12fbe0a104f826f701780a004e826811801cdd050827411bb409e04e026c12408a00d6d02e813c09c04d8248035b40ba04e026c12408a00d6d827c13608bbb04f826c117b609d04d822ee014009904b0250110018d805c028013209604400635813c09804b824810c016,0xf8f0f390f0a0edb0eac0e7d0e4e0e1f0df00d9a0d6b0d150ce60cb70c880c590c2a0bd40ba50b760b470b180ae90aba0a8b0a3509df0989093308dd0887083107db07ac0756070006aa067b064c061d05ee05bf0590053a050b04dc04ad047e044f042003ca03740345031602c00291023b01e5018f01600131010200ac00560000) else (0x5780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e0078003fc1ec0ee06f02f80fd0007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfb075836c177fe0fb075836ff41f60eb05dff83f41f60bbff07e83ec1b7fe0fd07d83ae000f907b03d01d00b803c4001f20f607a03601700788003e41ec0e806c02e00f1f20f707382dff41f20f505ac001e20ee0760340160070ff07783ac15fe20ef07582bffc1e20ef075fe03c01da0ea07203300d9f80f007683a81c80ac0367803b41d40e406602b00d9f80ed07503901980ac0367e03c01da0e406602b00d9fa0ed06682b7c41da0cd056fe83c41da0cdfd07683ac15be20ed0758337e81dc0ec075832815406af807803a41cc0e406401a3e01e00e90730390150068f007483981c80c805401a3e01d20e60720320150068f90748324153f20f107482a7e41e20e9064fc83a41ce0a9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cd0007083781b80d80680183841be0d9050f0837c1ba0a1,0xce70cd20cbd0ca80c930c7e0c690c540c3f0c2a0c150c000beb0bd60bc10bac0b970b820b6d0b580b010aaa0a5309fc09cd099e096f0940091108e2088b083407dd07ae077f072806f906ca069b064505ef0599054304ed04be048f04600431040203ac0356030002aa0254022501f601c701980169013a010b00b5005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3f812007e0328043cc1200650087f038012007e0300043f01c009003e0180021f00e004801e00c0010f307002400c0010f007002400e00600087982400aa010f305b024006c010f3048008c0215c090017008c021e609e0480078021c009e048018003c0109e048008c03c010f304e0240038010f304c0240030010fe04801f8026010fc04801f0026010f3048004c0212006500980433812004e0098042e812003a0098042d81200360098042b812002e0098042b012002c00980427812001e00980427012001c0098042601200180098043f81e607e002ff03800fc060002f983800c0005f305b00d800bc00ac03000b000be609e00f00178013c06000f0017cc130018002f1c18dc7023404103fe07ffd03efd81efe40f3ee077f3039f881c7bc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702be881473409b92049bf01fdd80eee407362031,0xa7e0a420a1309ca0981093808fc08b308840848081907dd07a10758071c06e006a40668062c05fd05ce05920556051a04de04a20466042a03ee03bf03830354032502e902ba027e024f02390223020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x1e60b604c00d8031e60980118063cc13c09800f0063f81f807e03e004ff01f007c03c004ff81e607e009fe03cc0f8013f807981e0027f80f003e01c0027f00f003c01c0027e60f0038004ff80fc065009fe01f00ca013f803c0194027e6065009f801c00ca013fe07001f80c0013fc07001f00c0013f30700180027e00e00380180027e60ce027004fc019c070027004f380ca04e009f003380c004e009f982e8074013fe05701f805c013e0057018005c013ce057013805c013fe05601f8058013f305600b002758065016004f80158060016004ff815007e014004ff015007c014004fc0150070014004f80150060014004ff813c07e00f004fcc13c01e009f802780e001e009cf019403c013ce04f013803c013ae04f00b803c013ac04f00b003c013a804f00a003c013fe04e01f8038013f304e0070027e009c03800700273806500e004eb013802c00e004e7813801e00e004ff813007e00c004fe013007800c004fcc130018009f802600e0018009cc0194030013e004c0180030013ce04c0138030013ac04c00b0030013a804c00a00300139e04c0078030013fe07982400fc010fe04801f80e6010fc07982400f8010f807982400f0010,0xdd50d990d6a0d2e0cf20cb60c870c580c290bed0bb10b820b530b240af50ad30aa40a680a2c09fd09c109920956092708eb08bc08800844080807cc079d076e073206f606ba067e0642060605d7059b056c053004f404b8047c0440041103d503a6036a032e02f202b60287024b021c01e001a40168012c00f000b40078003c0000) else (0x1e00e005d01c00c003af305d0154075fc0f305b01f806df80f305b01f006df00f305b01e006de60e005b018006de60b602a80dbe01e60b403c00d3c015c07003280bbf81c00ae03f018005dfc0f305601f8059e60ac03280b3c015807003280b3f81c00ac03f0180059e60e00560180059e60ac02a80b3cc16c0ac01b00b38015c0ac03000b8059fc0f305401f8051fc0e005401f80c0028f307002a00c0028f305b02a006c028e005702a00c002e0147002b015006001600a3f81e607e011fc03cc0f0023fe07001f80c0023fc07001f00c0023f30700180047e00e00380180047e60ba01d008fcc16c036011ff03cc13c07e00f7e03cc13c07c00f7c03cc13c07800f7982780ca01efe07002780fc06000f7002780ca06000f7982780aa01ef305b027806c01ee005b02780c003600f7002b813c060017007b8015809e03000b003dc00a804f018005001ef304f008c03de009e038008c03d5009e014008c03dfc0f304e01f8039f00f304e01e0039f80e004e01f00c001cf307002700c001cf007002700e006000e7982d813803600e79827004601cf304f027003c01c9e04e008c03c01cfe07982600fc018fc07982600f8018f807982600f0018f304c0194031f00e004c01e00c0018f307002600c0018f007002600e006000c7982600aa018,0xf0d0ec40e950e590e1d0de10da50d760d3a0cfe0cb50c790c4a0c0e0bc50b890b5a0b1e0ad50a990a500a1409d8098f0946091708e808ac08700841080507d607a7076b072f06f306c4067b063f061005d4058b054204f904b004810445040903cd03910348030c02c302870258021c01e001a40168012c00fd00b40078002f0000))) else (if page < 11 then (if page < 10 then (0x164092009d2059024d1024802748144093640a204992047004e9024811ec812408f44092047a301980ac04e024011c00d9400b5400b940ab3400b9409b2400b94093540939808eb011ce023940479804f6013b804ea0139602b005d601b005cb006802f600d005c7013801e3805c00f3805c00f7004801e5002e8016400b1804e600b9801ec00f3002f02377ec4358eb034eff03f01e607e03e7f03e01e607e03c7e03e01e607c03c7c03cc0f0065fc07801f00e0065f807801e00e0065fe07e03800fc07c0307f03cc1c007e0307f03800fc0730307c03cc1c00780307803800e60700307f03800fc0650307983800ca060f007001c00ca060fe07e01f80f8055fe07801f80e0055fe07001f80c0055f007001c00c0055fe07982e80fc03a,0x8f508d408b3089208710850082f080e07ed07cc07750761074d07390725071106fd06e906d506c206af069c06890676066406520640061f05ff05de05bf059e057d055d053e052b051a050904f604e404d204c104af0497047f0467042b03ef03b303840348030c02c30287024b020f01d301970168012c00f000b40078003c0000) else (0x3341938e097043e3823c10f8e089043d3822410f16087f6073ee073d604b015fb03580afd81ac097ec0de06bda06b015fb03681af781b40d7dc0ce027ee067023ef033811f4819c04fa40ce047ee069033e5012f5032ed032e9032f3011eb011f3035e7011eb033e5011eb032e7032fb02d806fd816c097740b601bf605d02ddd02d812fb815c02fdc0ae047ee05902bd500af502add02ad902af3009db009f302dd7009f302bdb02bd5009f302adb02ad702aed0268036e813401bb40ba04da204d006ed0288136e814409bb409a04ba503280d405a026012c015a4092009,0x6f606e106bf069d067b065906440630061c05fb05da05b90598057705560535051404f304d204b10490046f045b04470433041f040b03f703e303cf03bb03a70393037f035e033d031c02fb02da02b9029802770263024f023b0227021301ff01eb01d701c301af019b01870173015f013e011d00fc00db00ba0099007800210000)) else (if page < 12 then (0x1e00da06b02480e00058003c41d80e806802c23806102d808003a01a002df027803f681ac09c00e00174e19cc00bbe0d704ff3831c17c0b0057823805d6004001840bc0580280083a817404e01d0016c008003081780b805001055400500180099c0ae04788024009e030010004401800888014006002000880380192e05701c80dc06401f00ec06e030017808802400e00271c0ce04fe3815c09f7807c02000f207603280e3f81f80fb07903a81b5fc0f807b83c81cc0d6f3059fd83cfdc1e7ea0f3fb07582afbc1d60abfb07783afb41d60abed075832fec1da0ebef07683af9c18e0a7f7073831fbc1ce0c7e9073829fa41ce0c7f7074839fcc1d7e60e7eb073ef836c137f60df06def836c197be0dd06dfb835c18fbe0d704bfb837c1afbe0d906bf9836fcc1afb60d7ed06682377419a08ded06e83374419a08ddd0688337b419a0cbd1066832fa4192089d90648227a41b20c9e9064831f441920c7,0xaf10aa80a5e0a0709e609aa09850963090d08b6087a082307f107d0076c071506630640061d05c6057d0534051f050a04f504e004be049c047a04580436041403f203d003ae038c036a03480326031102fc02e702c502a30281025f023d021b01f901d701c201ad0198017601540132011000ee00cc00aa00880066004400220000) else (0x71809da68098048c805402601200440120050018009b141fc0f203f01900b4056d340510278047f81f40f606603201580a80220097001940c005a02b0152000f207083701a00a004f82480c10007c83c81c80e106f037419e0a00495700f806002e81680a804c9701b807c030017809801d580a8052e402a013008904300233015809c04682280191c01e008003a0130067c03901800ba05a02b0130025fc08003f81e80bc04f01f00ec06002f016803a000f2070837019e0a004901c00c004f00f4b80fe04f01f00ec06002f016803a5c07f02780f806002f015003bac1b60be05e02ec15409a8103df067832818c04ff605f02e016e0a604b5f810007f03d01d80ae03ebf02000fe07302f00fbcc17c0bc05d82680756004001f40c205e027808003a011ac04e01b00b803c01800b405402000e8068019bb8d8a0f3d34065aa8023ddc6c502d015b7817c09f0007f83e81dc0de05f7302000fe06e034019c0bc05701f009aaa04b815c06e01f00c005e02d014803800955009e02f00780125c0ae033811c07c030017803a6c07301f00e006e0268003c41dc0e806682c00e1c40a2049bf03f810007f037015c09e03e01bdc010007103701940612e05701b807c030017808f8e04f024ff037819f8c12e03701ac05e02d00ff1c1ce0cfe706782f81600af043d602280d804a01e00c005a02a00d003801800be3835c19fbe0cf047f982f81700b704b4001fe0f306f02f80fde0058003fc1d60de06d833c17dfc0fb075035c175e00ed07503901980ac8003c41dc0e806802c37813c01fec0be05c02dc164096fd07703ac1940bb05682aa000fd07d03d01d80bcda06b0240020005,0x1317130112dc126d121411e21173112a10b9103b0fe40f8d0f6b0f220ed90e8f0e2d0d960d0b0c9a0c360be00b940b4b0af40aaa0a6109f009590934091c090408d208b1086707ea075d071e06ba0670061905f80587053d04e604c304a2044b042803df03480325030302c7027d026c021501d901900146012500dc0086003c0000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x1cf81cc066ed20fe07c01f80f1da41f80f803e01e3b583f80fddac1f807ced4743ed0741e7c717d8a0da06b01680adbb8d8a0d602b6ee06d03580b4056dd80d602b6ee36283680b5bb0d8ba70ce60c802469a06401234e19cc19804cd34673c900b601b648310e2005700bb1017e6fc02a00517e0ba3740b536a0b03698aff35c2000809ac4af9a84ad95c48795848595448390c44b90844990444789440f89040d888409e706ebbb0d3f721a5e98325d28647920bf72217ddf82d5be85a7da41fc0fc03f01f3b583e00f1c581c80e00320183811bb41c0060dde0e00306ec06d016b581a6c19c04ed340cc02664805d00eb1002d00697e015802ce2c6ed0720193391926aa021800c004aa808a00500138c0ce,0x8990874083507f607d107ac0794077c0764072506f306b4068f065d0645061305ee05bc05a4057f05670542052a050504ed04d504bd04a504800468045004380420040803f003d803c003a8039003780361034a0333031c030502ee02d702c002a9026a0245020601d401af018a01580133010e00e900c40092007a004800160000) else (if page < 15 then (0x58419006802c014009204600444a20583601a005802844820483601a005802844620383601a005802844620483600b11188120d002844420383400a10387c60ca063012808d0307c20ca063012808d0287be0ca063012808d0207ba0ca063012808d0187ba0ca0254061ee831808df10e8c17c0bc01f00f3e01d082f817803e01e7bc39f05f02f007c03cf7073a0be05e00f8079ee0e7c17803ce886f20b801c74037705c00e39e1ba82e0071ce0dcc170038de069e0b00186ec34d05800c3741a582c006121088e0dc02e48222283700b9a70c8c14c0a401300934c191829804da70c94148024d306460a40126482fb04d006a6b12ac1e80ee03a01ba6b12b41dc06e9a84ab07701ba5783b80dd7e0b4c12c016bf05a609400a4d508003d8100076b5011c08c0070032d2047003a6a84001f408003d5a804e0260038018b5057f04e0072d302700396a0afe09800c5a604c0062c015541240900090042bf024812001200857e2aa82480255f8aaa09000876a39f83c81e007203874107903c00e4070ed474107901cbb41cfc1e4072e860f203974307801c38183a81cc0e403501980c9d08e2e0ea07301a80cdd08e060ea07201a80c9d00e2e0ea03573e07501aba11c0c1cc0e40330193a01c5c1cc066,0xe8b0e270ddb0d8f0d430d110cdf0cad0c610c150bc90b7d0b4b0b190ace0a830a3809ed09bc098b095a092908f808c7089608650833080107b607850754072306f206a606740642061d05ec05bb057c053e051a04db049c046a0445041303ee03a20363033102ff02b302740242021001eb01c6016d012100d500a3007e00320000) else (0xc4052011f2039014e202f014e202d014f101880a6040f20618103e81e6040fe07dfa03d01dc081f40c30207d038e202f008c201f008f10188046e41437e0b9b9058f1c19e04f8e017004001d0098033b817c0af056823811602eba011e04f017804402000d005801dd08e060ea07303900c9ac41e6054dd805a02b4f025803ee8155413c01e00974038b81a80cdce0b805802a41480880145d004f008803dbb00abdace8470307883a41c807f03b81900afd0038e0e406481900ac04f8f017807c02000f805801dd08e060e403501980c90007e83c81c80e106f034014009203074038b81bc09e02fde051027f4236283901c00c703301900c0056023e9c33981300910007e83c81c80e106f03401980a00490182e8038013c060011007b6c19e0aa04f823011600ae406a03301900b405602a0088025c80d406603201500980480110013901a80cc064011004801400600252c0e406a03301900452b03901a80cc0640117202d01580a8022009002800c004b681900a804c0240012be06402a0130090004ae81900a804c0240012b206402a01300900048681900a804c02400121206402a01300900049d83a80f406e03601ac09402ab883980ec06e034019c08c026bf83680f405e02e016c09401abe83680f405e02e016c09401abc83580ec05e02c015c08c016b083580ec05e02c015c08c016bf83580ec05e02c015c08c0168f83580ec05e02c015c08c0168883300d805c028013409400cb883200d0058028012408c008,0x1138111810f710d710b71096107410521030100f0fed0fcb0fab0f8b0f6a0f550f400f2b0f080ebe0e680df50da90d840d5f0d3e0cff0ccd0c770c450c2d0bad0b540afd0ab10a3309f409d3095309210896084a07f40785071606a7065d061305a4055a051004c6047c043203e80384032002bc025801f40190012c00c800640000))) else (if page < 18 then (if page < 17 then (0x1c80c604063e20b1048f882c41538404201df40437e0b7057fe03b00fc080fff018fe039fc07bfa0bd05dd082741334209f04cd082641234209f048d88286f41430207f038c081c40c302079038df82bc13f7e0a1bf058df82f7f80fc077fc07e0378103f81e7f80fc03f0207f030c0414301058c0417f0107c83c7d01a80b7d01a8077901a8067901b8067f01b807fc80e403308074033f80ec05ffc07e02ffc05e01fe2031017d082741234209f04edf82ec16f7e0bb057f08284133c20a104ef0828413fc20a1048ff82fc13f4004000f80780380180083e80f405b880bc05b880b4023e80ec05bc406202de4052019e406e029e406a029,0x7c507b2079d077b075907380725070306e306ce06bb06a8069506730651062f060d05eb05d605c1059f057d055b05390524050f04fa04d904b8049604750453043d0427041103ee03ce03ae038e036e034e032d030d02ed02cc02ac028b026902470225020301e101bf019d017b0159010200e100c100a100810060004000200000) else (0x4001fa0fa076037017607ce3835c193fc08003f81b80bc05c02d812807c03b00ed54088014009e0300100044018004bf03f810007f03c819c0bc03eaa817e0a704b81fc07f03381780a004f02500bc0099201e609a01d00b004401efe03f81e80e206e02f00bc04c00e8003f41e60e106e03601a0060b001fc0c204f026808003bd0038e0e406b015809bd08e061c707203240c804fbf05c01fc0f004001fc0e206e036019c0bc0508003f41e60f00720370199c70738326aa071c19204f0024f01780b803b010007c03a00e0066c507303901ac07203301900b4056e060f007201c80e00660325e02c015a0aa0520232000fd07d03d01e20ade3833c193d40d6067019c0b4056026cf019c0bc050027812806002f010007c03400e9801e00e003a01900980300110007f83ac1b60cf05f7410b803c81e008003901b80d005001857e0480040009d08e06170078039010007103601900a004f0187883b81d40e807203401980b005601b22005002780bc0400110065c00fe071032813c0614206000f006002755025c07f03380c005e02d0070013c81e20e406b03381900af04f823805d55025c11e037017806002f010007c01c004b801fc0e206e028013406002d9701fc09e03001780b401c00b9701fc0dc030017809801d7e07f01fc0e606e02f4780fe04f00f806802200efe04001fc0f406e02f00f80780380180083f810007f03c81b80bc03e01e00dc060020c900ba05b00fe3805c016807402801188014005202000c804401d10028013c05201f008802220050016807402200eb803c010007f03881b009e01188014006002d00e804401d4003f81c407c03c01c00a40411c04e017007602000f80740195c08003700f807803701800bc0540290104b815c06e03580f805e02d0075f80fe07603701840bc01f8002f00f8078038018008003e01a0077a02d00efa03b00efd01e80760407be80e604073620a9048fa031,0x160b15b415911507149414301389133012c0125c120511b9116010c81071104e100f0f9f0f2c0ed30e8a0e400e1d0dc70d300ccd0c830c030bd10b370aba0a630a1909dd096a08ed086007fc0798074106f706a00616058c055a051004b90462041803b4035d02f90295020b01a7015000d300b300930072005d004a003500130000)) else (if page < 19 then (0xfe07802440fc070dd811e02780f804001f00b003a3005802480a404001900b69a04e01840b202200ce9a030814409fc008003081780b005001f00f007003001074038183937819e0be04f82681239cc1cc0da06b027012405602467306d015c098048ba009e00f004b801ac0cf02b0134044020c900ee05f02c011c08b01f807f8e0cf043f2035819e056026808b8183cc1c807f037819009fe60bc04f826812003a0087903901ac0cf02b01340440208f01780b603b010007c01dd00e2e07f037813ec205e028008003e0160088038011c80d606781680ac04d0116d02e813c09b049022b8183f01e40f007202000c205e028013c09a03001074107e03c81c007c0304001fe0fd076036c17809d03e57e097047812406e01800bc04001f0070028012004b0012e08f024812007102f013c05e02000f8040009fc0e2061027813405e020008e4807903c41c80cf05f02c00fe03f01173f07f03f01e407e03e73f07e03c81e007c03857e08f02480bc03e01d80dc04001f0070012700ac04d01174238195502e014e07202000e205e027813409402fb801fc0e204f02680b7a11c0c1c8071037819009fd08e061700a7039010007102f014009e04d02500c001d7107f02000fe06e02f016c04001f0075841fc08003f81b80bc05b010007c01d6103f81c409e04d010004401dc80cf04e01680ac04d0116c50b083f81e40f007202000e206402f01680ac05002780f80615f82c209e04901b80bc030017808003e00e0026c50b803f81e40f007201b00c805a02b014009e030b001c40c205c028013c04001fe8470307202000e206c032014009e03e01e00e00600209c02b013404401db002000c205e02e014003bb40ba0558270136092e0617007f03c01c808003881b00c805002780c2000f107583a01a00b0e820fe07903800fc060e060f207803900e0064e820f207802400e0010b0055507802481200700086b02d8130097049021b901c009c02b013404402000e80338185f81fc0f807903900fe07a03901a80c805eaa81c706b813c0091004801c40a00200088038019600124090027807c02400f0027f02000fe07a03701780b805b02500f8035700a002d00e806802200e,0x191418d81872181b17cf179d171316ee16a5163f160015ce1578151214ef14a6144d13f71394133d12fe128d123711ee114710fb10970ff00f490ee70e670e1b0dcf0d420d130c6c0c220bc90b150a970a1909b5095f089107f7075006ec063805fc05a5055c04c20478042c03e00394033b02f2028201e801a9014500df00550000) else (0xddc69b009ef027812ee8047813c05e02d813c05e0220100076e8047813c05e01d808803a00eb803c010007d03881b80a002d8f017809e02f010007c0356003e81840bc04f00e804776013b7601cef80fc04001f40ca05c01e69c3398196c007d03081780a004d010610288126b810006e01d80e006002f016808001de00cf06401c40dc068030816009e0490180080011a00c9054828012208ed88673ddc6c5009cb815c06e01d80bc05a00ed38673030814409fbb8d8a6b034e19cc19e04e9781b80bc05b028013c08c03e010007c01da00bf0488238111bb8d8a073fe03f81c40c205e02b814009e03e00f803bf810007f03701780b603b010007c01dde0df067e9c339871c19e057d3867306b833a5c03e017808c02200ee060f2011ed027813809b049022a000f1075834017c0af0475f81fc07f03d01c40bc04f01f740381ec507f03800fc0608f02780bc03b00f807401d5f8124023fe04001fc0ec06e02f008003e01a00b7402e01600a905202232403ac15e0ab01ed3823c06e02f016c0a004f02300f804001f00774238185381c8071032017809e04d025011801d10027812405201f008df02b807e7403e01e00ec04601ae8470307201c40de064017de41fc08003f81d80c205e02c013c07c0208f017806e02000f801e000e2065030808002200e004742381871c1c80cf032001ee008003881b80ca050b882000fe06e03081780ae05001f0082b810007b03881b80d605001f00bc01d6004001840bc0550105c01000710328184023c7033801e3c06102f013c07c01f00b001ef016009e03e01c008003e019004001ed3027010e01f00d80138e0f0075821c0e1c7073821ff81e007e0386ec08f017807602000f806c01c007,0x13c4139f137e12fe1298123411dd1186116e115610ff10da108310620fe50f410ef80ee00ebb0e640e250dcc0d410d050ce00c560bd90bb70b780b460afc0ad70a8e0a3709d309bb097c092509000883083a07fb076306c9067f065e061405bb053004e60483042a03e0036202e5029b0251022e01ca014e010200c500a200730000)))) else (if page < 23 then (if page < 21 then (0x7903c41de0e4067f903bc1c80cf057c001fe0ee07203781ae0be05dff83c81de0e4067f902d81680b30497902e81680b304900cbc81740b60598248065cc0ae054029c10de40ea0730393901580a80528093901680ac0528093a81740ac05582280552408a0435d009701fc0dc0300178098025d60cf057828411c08bafc1c706782480ae004eb06782f81600af047022fa11c0caa812e072019009e03e01d80c005e004e8470309703900dc06401f00bc05200e005cb80ce03e01800bc04c00ee8470307201bc0c804f017ef036814009f04e025812408e0456782b809e03001780b404001f00e8038017d60e407003380cc06002768024411c08c04400431002ec062011a204f025f9827009804800e6ee34d83ceaa013c02200fd8a0f3009f981680ac023b001c40c205e02e014003f7003c81c40d805001800a7b81760b0057823811602eae04801fc0c204f01f00c005e026010004401c008ddc6c52aa071c19e004ae03700f807803001780b404600c9b02d807c03801b80980277803c00f60012409002780bc02400f8f017807c02000f804eaa04b80dc06702780f806002f00500136283cc1c807f03b81a80c805ab002000c205e02a8142780ca03b00f5f810007f037016c09e03b8003fc1c80d706782deaa071c19e0570025f81fc08003f81e80c204f017ec507983c01c8070e060f207803900e1c80e106d833c19a0bfddc673067013f4e19cc29c07103701b40d606902f013c01da70ce6071028813ff41e20e406b833c15b5f8220090038813c0600200070030009c706b821ee8027012401c9d01cc07c03c01d80abc00e206e03081780a004901800800132c03280f006002d0155800fa06102d814009e020,0x139b135f132312bf1283124711fe11b51179114a110e10d21089106710010fb80f6c0f160e7c0def0d980d3f0ccf0c450bef0ba60b740b530b170af20ac00a9b0a6c0a1509be096808c40878080807b10791073806ee066e060805be058f053804ee04af044b040c03cd0384035202c50286023d01bd019a0168011e00a100570000) else (if page < 22 then (0xb002000c205e02801240335c09e04801fc07e010a701ec0d605e028013c08c00eed617c07e01e80d806100ef6b08003a01b00b803f81dc0afdac2000f60740360170078ed617e07f02000f406e02f00fb58804f6817409e04d824811f7e07f02d815c09e04001fc0f406e02f013c03d0007483901c20de06d8340141e40f1072037819e0af050824805d7e04001fc0f406e027807fc81ce0e406f034019e0be05802bc12402ef706ea0a101edf82f80fe07e02000fe07d03d01b80d805e02e7f03881840a004f024808002200ef305f02f017608be3812400fc80c904882381180870084f824812208fd8869a2aa033c09c004bc03e010007f03c81a00b0037c90101077024811c03f00fcf02000fe071034013c03e01a008ff027810007f03d01b80bc04f00f8068023f40be05e02ec15409aaa812e05701b806e03001780b401c004aa8110048014006002000e806402200ea701ec0dc05b028013c08c00e8e017007802000e804ec007103081780b804f0107103701840bc050024808002200eb083c0120071030815009e04c01800b404401d0088013581a6c1ce04e8003fc1f40f607702fbac17c0b0057829811d6004001e40c20570280082000ff07b03c81c80de06782fb1004041e40e40678248062011c400f2072033c17c0ad047022c05de40e406782f815e0a9049023bc81c80cf05f02bc15a0920174001fe0e406b834019e0c604fc001fe0e406b833c14009fe406b833c1600a004c8244021d081d40e607203580c805a02b5d007903c41c20cf05f024804401ecf04f824811f0007f83901ae0cf05ddf82bf03841a00cf06482480e20310024001c20d6068033c19209f04d024810c01e8003fc1d40e406f035c19e0bed006482b41400920488238021e20e1068033c192092048813c0217e02000fe07902b014009002780c004401d0027983801a00c905002480e006000f006002101078833c1240910460042e8071c12408603380480098801dc0cf05f02c015409201767824812208fba05a70117903b81c80be05782a412408e0176782bc12408f,0x17bc1765171c16b8165f15f915a0153a152214d9144113dd136d1316128c125b11c31154111810f5109f107010240fc00f670ef70e6d0e240da40d240cc00c760c1f0bb00afe0acc0a820a3909e2097e091808a5084207df077b072406c1065b05e805b9056f04ef04640400039d032d0293020901b2015900f300c4009f002f0000) else (0x2fc82b805d7e4168034b52022b5209e00f69c08003c41dc0e406803300e004c0145d105400a2e882b0059580a801600a3621a6c0a9740b601d00db1082d806d88417403addc6b1b4e09e011007b5883680b4054d620d602b0153c81c20dd06c833c17c0a004f824811c01eba04f00e803de40df067827c125e40e106f833c125fe0f206f833c1250007883b81d00e406782c2000fb07b83c81e20e106f033c140092d88005f1072034419ffe0fb07b83c81c80cb0497203841a20cfff07203841b80cf05072034419e0918003901c20d706782801330007203841bc0dc0678282000e407083781b80cf0500182701300950490053c81c20df04f824ad01380950490053e01c00d906b02600b1c00d906b0320130058f807a83c81c80b403a7e03d41e40e405a01d3f01f00f50790393901980c8f206d0358125b102c007103081780b0020e8470307f03900fe07103581900bc05002780f80780380180082000ff07b03ac1bc0be03f7d02ec1640aa04d00eba11c0c25c0e403f81ec0ee06e03200f806002f00747c10007f03701ac09e030017807c01d7e07f02000fe07c03901b80d406402f015c07c03a01174238185f81fc0e404001fc0dc06d03481900bc03eb803c010007103701b009e0118f015c07c01f00c803ba11c0c1c80c7035012408f2e05701b807c03b01800bc01c00ba703380dc05e028013c03600b8003e41ec0f407402e33812408fd08e061c70790390142070032013f8183c81dc0e80720334142070e847030a703900e206402f013c094046008803b8e0f8074839019e0a89602b00d803c01800b403600bbf00e805c02c014c0880145f909702e815c07103701ac07c00e,0x1342131d12f812e012bb123b121611f111c2119d116e11491124110c10da10a810760fec0fbd0f810f450f090eb20e340e1c0ded0d970d680d1f0cf00c990c420bde0ba20b660b2a0ae10a980a4f0a0609ca09a809790920085207fb07b2070b068d05db053404d00486042d03bc0358030e02ed027a0214017a013000cc00730000))) else (if page < 25 then (if page < 24 then (0x39019e0cc048823010e010e406782c014009d049024411dac01c80cc0270132000f2070837019e092048ed035812406a03301900b40568003c81c80e106b833c14009204882374d15501c80cf06602c0124091044818409e02201000136201975881680ac054ba00f206782f814009a049023804401ea104e808803c01000278839019e0c904e82481230007f83c81c80db068033c1920be049023bc81b60cf05f028013e09d049007a000f207203841b60cf04eda6072033c1600a004882380c20210084001e40f1074039019e0b0f207883901bc0cf065031811d5f81c80cf05f82481180120084001e40f107203781b60cf06602c011c06ce1050808803c0100025f8072033c1920a004900b00440100026c40b001c40c205e0260066fc03f81e40ee06782f815e0a004f824809e02200272033c1920af04e82481230007203841ae0cf0648246d3836c19e0be050023811602200f4001c80e106f036c1a00c70500182000ff072035c19e0c605f0246000f2078839019e0c90500248122010bf20f2072033c17c0b0056824811c02ebf20f2072033c17c0ad04900bae883c81c80cf05f02c012408e03880c6e883c81c80cf05f02c0124031008f9033c17c09f04b024812208eee072037819e0ca0630248123c80cf05802801240910460043c81c80cf05f02c013e0920488042000f907883b81c80cf06482c2000e4070835c19209f8003c81e20e406783241600a9d8804e026c001f80f1075039c1c80cf06601c2020e407083681ae0cc04e6b816809c04df206782f814009f04d024811c01e8083c819e09f04d024803d0007203841ae0cf06482837683c81c80d106781c80e00640305a027012a092dda10007e03c81a00cf05802040fe0720380192000fe07901fc0e404f01800b403a0118003f81e407f039019009e02d00e8047c81c80c703901980c8054024011c04401200500180090007e83c81e20e4068033c1600708003c41dc0ec072033c1600708003c41d60e40678334160070aaa09e0110078025c0814206002d01580a802200f7903c419e0af050027c12402e00f5f9077033c17c0b004f00e806c02e00f69b07f03c80fc064009ec4067015009d60413801c,0x191e18c81865182617cf176c16ee163a162215f01570152714d1144613d6137f12ff12a8124511df1154110b108b10320f8b0f350ede0e6b0dfa0d960d180c980c320bb20b3f0adc0a790a1609a6094208f80894086f07fe07a70778070806b1065a05e705b8051e04a0042203710300029c023801f90193012300a3005700250000) else (0xe060fe07981fb8183f01e607ce407083781b60d60680320140098aa80ac04001b80d805e01e00e006002f016807c03200eafc0d006602c015808e0450220024010afc0d0058023811002100f804bb817c0b0057829811d920afc13a09702e80dc04f01800bc05a004afc17f037017807c030017808003e00e00257e04801b80a003e01780a804000e0060012aa053823c09e03701780ae05002780f804001f0026c507f03c80c805f027807eaa05c413c06e02b814009e03e010007c00955009e01f007cf02000bc03e01e00e006002000f805801d92007402e0165c01e008003c81c40dc050014c40120071030813c03e0110047c03801b20d60647003641ac0c804c4b00d804d01800b405401d8f01c80bc05a02a011c07c03b011008003e01d0050012c007103081780b00500104001840bc05501f008003e0160074780fe05e00f805802200e8f017805e02000f805801de00e406e836c19c09d0336c4358039019804e8003fc1f40f606f02fa000f307803981c80dd06c03581a00ce06602f815c0ac050027813bac438e0e6072035809f9e0cd04e82441100108c015c092029010007c033a68b4c11f070033c15e0a104882040ae02900ff9039019e0be0578280123c5cd345a608f83c81e00e406782f815e0a804882040fe07002f016c09e029013008801da68afc554088024010204f01680a401c0048003fc1f40f2072033c17dcfc1f00f207801e00e127fa0f2078839019e0b003844009e04d016808003e011b801c40dc06802800e6000e206e028013c09a02d00f8046f014007c03b01800b403e011007002fa085c01e407203881b80d0061008c001f20f1077039019e0a9a104f8254125c58d386730727160720017901a00b005682a414009104700439019e0af05002741240910470043c41c80cf050027412409104700435883900fe07703901a80c805a02a6ec34dec402c813008fac41d60d603301680ad5c09e017007bc819e0be057027412408e017007bb01c80dc067833419409d0488133fc1e40df06b824bfc1e40e406782f817609d049024411db1038e0cf049019c009d041e40ec06782fc0e4070,0x18781846181417a416f01670160a15c1153414a7141a1373131a128d125b11d1119f113b10d7109b105f10080f560eff0e8f0e380de10d8b0d4c0d020c290bdd0b940b3d0aa30a4d093108a4084d080107f907a3074c07020692061605a3054c051d04eb04c6045603e60376030302eb02b9026d023e01ce015e012200a500590000)) else (if page < 26 then (0xbf03f80fe07603881b80bc03ec4010007f03c81c80e006782c013c09c04c013c07a02f0100017b51cfc1fa0f2072033c1600720386ee36283580fe067030817807c02000f806401dfa0f207203841bc0d00506ee36285c41fc08003f81b80bc03e017808003e00efe03f81e80e206e036019c0bc04f01f00c005e00efe04001fc0f807203701a80c805e02b80f8074022010007c03200ec400fa05d82dc13403d01d0077a11c0c2820fe07202000fe07b03701900bc03e01800bc01dc80cf05682801220108003fc1f60f2072033c177d60cd05e02c015a08bee07203781ae0cf05802801220100064001e40f1077039019e0b005002440210007f83f41e20e406f035c19f0007c83c41dc0eb072033c1600708800bc040011007003001101072033c15a09100876b08003c81c80db06782f8102061e4068033c1920a004880b0051dac2000f207603901b80c705d81f008f7402000f207883901a00c705f02f01760b0056027012007001d00c005a020002c001e20eb064831c161c0c1e40e406b03380d404e002d7e088024009e0300100048018008c900f605f029812c039014de01d808003e01d002f9039018e0ad04e824408e01c0087982ec14209a01d70307503981c807f037819008e02fd0054828012208e043f203841a20c9e060ea07303900de06402780bfc81c80ce050018003c01c00c00176c19a0aa04d024411c08b0054001e40f1077039019a0c705802440e10007883b81920c705879039019a0c705802b414009d04d023011604700e79033c1760a004f823803d7401e40e40678184042005e84703377039009c005e4070833c14009f04e82440c001ef2072038419e0a004f82740c001ef2072038419e0b10500277c81c80e106782700c002100f0016000f2072038419e0a004c8183c81c80e106782c41400990307903841a00cf058828013e06000f72033c1600ae04880b8043c80cf0580274123e40de06782f813e09d00f4001fe0f207203841ae0cf0588183a11c0c1c807f037819009fc80cf0548264123dace8470308003901b80db05e01c40da064016f030b803c81e00e404001c80dc06402800c005a029e406782c0132091ed6703079039019e0b00408187c41c80cf0500264123c80cf06482b41400919702b80e206e01f00bc05400eed61000798324170078e0617e07982000fe07a032017807c02b,0x1afc1a9819ca195718bd186717c0171c164415de151d14d4147d143413b7133912d51264120d11c3115010ed106d0f6b0f210ebb0e480def0da70d370cfb0c880c3f0c100baa0b3a0ad70a590a0f096b091508bc087008000790073a06ca066606030593053d050104ab043a03e103a5030b0264022801c20179013000cc00800000) else (0xf1067828413207f03e817805a013f106b033c14207d02f004fc81e20cf05082000bc04c01f00f006002900c804fcc1e20cf05081f40bc013f105081f40c005e009f8833814207d030004f810338142060009f6b3a11c0c1fc0f1074839c19e07d032017807c03c01800a4041fe0f207683a419e0a1f3050826010006102f0124027e40cf05482840e0018009f903c419e0a905081c2300f2078833c14207002f01300320138c01e409202000c804fe41e40f10678334142070ba20f206782f811c02e01457e068023811808800800135813c09804b821b20130090044821b3812202c01157e07f02000fe07a037017806002f010007c01c004fc04e02000fa07a02a80f003e01d00d6a0330190098048011002800c004cc04e0138044013f106700b00459cc19c0c80276ee06701a809c04c0110013b51c0c1e57e0ba00a805082740d00500178090044020008fe03801ba0da0664001f20f306c02e3972403d817c0b804b00bc052027aa80130025c01e007d03881b80a002d8f027809e03e010007c034016d6207302a4780bc03e01b807c03200e9400d405a0290130022bf0440120050016808001c0080027702f81760b7057824411c02ec420ba05b00ffc81740b6059df80fe07d03d01b809e01f9d02e80f403c01d80a8027cf0d341700b09d02e807c03c01d80a80273a05d01ac0b603c01d80a803f5c005e40570017e81e40f1075839019e0cd06502abc819e0b7050027e000f2078839019e0ade846c50bf04b81fc0f207201b80c806102d015809e03e01800bc03e00e,0x11dc116c11161072101c0fd30f8a0f4b0e7d0e340dd10d7b0d320cb40c6a0c140bbb0b620b260aea0abb0a140997092808ec08bd088b0832080d0773073706fa06f2068c0667061005ac0587053004e60473041003de03af0358030102d002790215020001de016e013200e80000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1718 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3767 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x20000000080000000000202000000a0000000400000000000200000080000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3768 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3768 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3768 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3768 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3768 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3768 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3768 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3768 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3768 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3768 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3768 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3768 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3768 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3768 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3768 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3768 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3768 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3768 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3768 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3768 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3768 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3768 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3768 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3768 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3768 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<3768 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 54, refAt (1664+i.val)<3768 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1718) : refAt i<3768 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3768, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1718) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3768, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1718
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26d819b809b6096a026d869d809b605fa026d81cf809b60dc2026d85b7809b61486026d84ff809b60956026d869a809b6064a026d8597809b6074e026d8537809b6056a026d837c809b60732026d8343809b60db2026d815b809b60dae026d8414809b6101a026d813680a4e0a4a0293838880a4e161a029382aa80a4e0a9e0293836a80a4e0da20293854280a4e0d96029386b180a4e101e029381c980a4e0716029383f680a4e095a0293826880a4e05e60293841180a4e10420293846480a4e0f8e0293808080a4e00360293869980a4e11220293814980ede105e03e48136c34b404db0c310136c146404db03890136c1a0404db06270136c0cbc04db03370136c12d404db0d3b0136c0bf404db039f0136c1b8404db0b6f0136c290c04db03250136c2cbc04db09ff0136c12ac04db03a70136c29bc04db0d350136c0e6404db06870136c1b6404db06d50136c1b4404db0a850136c1b2c04db0d630136c203c04db03930136c0e2c04db07ed0136c12b404db04d10136c217404db02f30136c210404db09190136c2c2c04db030d0136c09b4076f032301dbc0adc076f02b501dbc0424076f08c901dbc1b5c076f06f901dbc2084076f080b01dbc20a4076f001b01dbc1f1c076f089101dbc28b4076f092901dbc01c4076f05ef01dbc00fc005503a7869680e9e0b6e03a782dd82c2a073f0d2d01cfc2174073f084101cfc15fc073f058101cfc160c073f0cd101cfc17f4073f0321015640e661a5a0399834080e660bbe0399831380e6615e20399825380e660a3e0399829280e660a46039984ef80e6613d6039984e380e660dc603998471823720727068101c9c2bc4072704a701c9c147c072704b501c9c0bcc0727086101c9c21940727093d01c9c0424072706d101c9c1b54072706d901c9c1a1c072706dd01c9c1ecc0727062703494042618620109828f80426096a0109849e804260fda0109857880426095a010985428042614120109836580426024e01098464804261586010980a18042613e60109848f804260d2601098084819f207170d2d01c5c1a040717052501c5c12d40717039701c5c0e3c0717072301c5c0e4c0717071101c5c2a1407170b0d01c5c1b44071704ab01c5c1b5407170a1501c5c1a1c0db10389869680e261ac6038983f680e26065e0389819280e2615e20389825380e26096a038985bd80e260a3e0389829280e2610ba0389817980e261082038985a780e261aca0389838880e2614fe0389815d80e260642038986b480e260c360389833f80e26073e038981d380e260712038b849e80e2e07160399834380e660dba039984f580e6613b20399836f80e660f66039984ff80e66171e039986a780e6609560399838480e661a6a039980d380e660d3a0399808980e660bde039980a080e66037e039986a980e6615f2072a81c5c34b40717051f01c5c12d40717038901c5c24f4071703a701c5c0e7c0717084101c5c359407170d0301c5c0c9407170d5501c5c358c071707ed01c5c21740717085101c5c1b640717094501c5c1b54071706d101c5c1a2c071706d301c5c2a140717080f01c5c1fe407170d67039140e26073e038986b480e260c360389833f80e261aca038986b180e26064a0389826780e2609a20389817980e2610460389841080e260712038b808080e2e01ee038b807480e2e0692038b81a680e2e1aa6038b8039801b207130d2d01c4c20840713082301c4c0e9c0713039f01c4c35a40713061b01c4c19fc07130d6501c4c21740713084101c4c2f7c07130b4f01c4c0c9407130a7f01c4c0aec07130d5b01c4c340c07130d5501c4c14940713071101c4c358c071307ed01c4c2bc4071304a701c4c1344071302f301c4c0edc0713068701c4c1b74071309eb01c4c27fc071304ab01c4c32540713064b01c4c0e340713038b01c4c0d240713038901ccc203c073307f901ccc006407330acd01ccc2114073301a701ccc22440733070901ccc1ff407330cdf01cc4192e1042064b81db8192e0d0e064b84118192e074e064b81cf8192e064a064b86b28192e1aaa064b86b18192e0fda064b85788192e094e064b82678192e099a064b81798192e0c960d6d86b5835b607520d6d81a6835b6100a0d6d8001835b600920d6d80a0835b615fe0d6d84f481eca1ad7084505164192e1aca064b86b18192e064a064b81798192e00e6064b80a28192e13d20d5281dbc34b4076f03a701dbc0e7c076f084101dbc3594076f0d0301dbc0c94076f0d5501dbc358c076f07ed01dbc12d4076f085d01dbc0bcc076f085101dbc1b64076f094501dbc1b54076f06d101dbc1a2c076f06d301dbc2a14076f07c701dbc203c076f07f901dbc1c8c076f0a2d01dbc359c076f014504f440e9e1a5a03a781cf80e9e1ad203a7830d80e9e0cfe03a786b280e9e10ba03a7842080e9e17be03a785a780e9e064a03a7853f80e9e057603a786ad80e9e1aaa03a786b180e9e099e03a7826680e9e05e603a781f480e9e077e03a781cd80e9e170a03a7840280e9e12ee03a781d380ede104603b7841080ede06be03b781db8192e0006064b84518192e0096004881d3c34b4074f0d6301d3c35a4074f061b01d3c19fc074f0d6501d3c2174074f084101d3c2f7c074f0b4f01d3c0c94074f0a7f01d3c0aec074f0d5b01d3c0fa4074f0b8501d3c25dc074f039f01d3c0e6c074f07ed01d3c147c074f04b501d3c0bcc074f093d01d3c25e4074f0d5301d3c05040bdd039f869680e7e1ad2039f830d80e7e0cfe039f86b280e7e10ba039f842080e7e17be039f85a780e7e064a039f853f80e7e0576039f86ad80e7e1a06039f86b180e7e09a2039f843080e7e10ca039f843180e7e073e03a781e380e9e06be03a781db80e9e074e064b80808192e0032064b809382402073f0d2d01cfc218c073f086501cfc2184073f0d6901cfc186c073f067f01cfc2104073f0d6501cfc340c073f0d6301cfc1fb4073f02f301cfc35ac073f03ab01cfc0d3c073f039f0325c21140c970a2d0325c05140c95) (ReplayFast.packedGroup 3 0x1b78597806de101e01b786b1806de0fda01b78192806de0a3201b78267806de0a4a01b78256806de09a201b7842e806de05e601b78420806de0c4e01b781cc806de0d0e01b7836c806de0daa01b78368806de150a01b78365806de0dc201b785b7806de13fe01b78521806de095601b78388806de161a01b782a0806de0aa201b782a9806de074e01b78537806de054201b780dc806de074201b78411806de104201b78136806de119201b783e3806de057601b78405806de003201b782c5806de0fae01b7804a806de037601b78501806de036e0293817d80a4e065a029e80dcc1fb40373032f00dcc049c03730ac300dcc06e413d9026d8696809b60a32026d81c4809b60d02026d8313809b6065e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52500dbc12d4036f032f00dbc0e24036f068100dbc34ec036f033700dbc0cd4036f02fd00dbc0e7c036f0b2f00dbc0c2c036f01b70136c2e0c04db06930136c0f4c04db03d70136c277404db067d0136c1c4404db04ab0136c2c3c04db03a70381406de1a5a01b78197806de071201b78340806de066e01b7825a806de1a7601b7817e806de073e) (ReplayFast.packedGroup 0 0x36f0d2d00dbc0c94036f0af100dbc1464036f))))
def a0 : List (Nat × Nat) := [(132,0xba00ce04e02400fa06102f00f0040013), (219,0xf105081f40bc013), (220,0x1f40ca06101e008003a013), (460,0x339833809e013), (467,0x1c0c1e40e7066831c142070), (1717,0x23c07f02f008003e013)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c9015bc2824056f07f905cc406e6019601b98052806e6096a01b98179806e60d0201b9869d806e61ac201b98104806e6101e01b98097806e6037202b781d880ade104203a08150c34b4054303250150c2174054308410150c2d3c05430a7f0150c2f7c05430d5b015d40a4604ee0291806580a46014a0291829180a460a3e029183e880a46096a029181f480a46170a0291837c80a460cfa0291869a80a46127a0291841080a461032029183e380a46025e0698813bc34b404ef0c31013bc12d404ef0a85013bc1b2c04ef00cb013bc029404ef0317013bc0c9404ef0523013bc147c04ef07d1013bc149404ef04ad013bc217404ef02f3013bc210404ef04df013bc0c2404ef0689013bc09b404ef0209013bc2cbc04ef06f1013bc1a0404ef0d4f013bc2e3c04ef0713013bc2d3c04ef0d55013bc29fc04ef0d03013bc30bc04ef0bdf013bc29bc04ef02bb013bc356c04ef05b7013bc163404ef0bb9013bc2f7404ef0273013bc232404ef0a81013bc1f1c04ef0135013bc0f1c04ef069f013bc0efc04ef06fd013bc0f3404ef080f013bc202c04ef07fd013bc26a404ef07f3013bc209c04ef00d304084032e186200cb80528032e062e00cb828f8032e0a3200cb82698032e095a00cb825a8032e09a200cb82918032e10b600cb81798032e10a200cb84208032e0b3600cb82e88032e0ba600cb82ce8032e148600cb81f18032e188e00cb83758032e13be00cb85b78032e07ea00cb83438032e0db200cb836a8032e0da200cb85428032e01ca00cb833f8032e054200cb81eb8032e175a00cb819a8032e180600cb84b28032e0cfa00cb827a8032e09e200cb85fb8032e14ce00cb80d38032e15ba00cb83478032e109600cb83f78032e018a00cb80648032e0196027780db809de10ca0277840d809de14120277834b809de024e0ac280dbc133c036f04cd00dbc011c0e4500e584208039610a200e5818b803960ba200e582e980396188e00e581fa803960a3e00e58291803960b3600e582ce803960dd600e5809a80396025a00e581da80396102e06968052c34b4014b0c310052c147c014b05190052c12d4014b05230052c216c014b02f30052c2104014b01b70052c0a84014b00a50072c166c01cb05d30072c167401cb05cf0072c16cc01cb0a430072c0f8c01cb03f30072c0b5c01cb02d50072c235c01cb09df0072c2dbc01cb03210072c0a9401cb03150072c0f1401cb06870072c1a4401cb06d90072c258c01cb093d0072c234c01cb06d50072c208c01cb08210072c2fdc01cb06d10072c0d6c01cb07c70072c039404ef00fb013bc004c04ef07830616402961a5a00a580db80296054200a58192802960a4600a5828f802960fa200a58267802960a4a00a5825a8029609a200a5842e8029605e600a5842080296014a02778344809de041202778340809de169e0277853f809de185e027785ef809de05760277837b809de1ab60277869a809de0e2a027781fc809de0956027784ac809de1736027784ff809de0dba02778343809de0db20277836a809de0da20277813b80a460afe0291814580a46052202b7834880ade0e0202b781fb80ade125a02b780c780ade104202b784d981f1a04ef0d2d013bc12d404ef01b7013bc0c9404ef085d013bc0a8404ef00a5013bc082404ef0681013bc30bc04ef06f7013bc34d404ef04ab013bc27fc04ef06dd013bc1a1c04ef06d9013bc1b5404ef06d1013bc2a1404ef0841013bc2f7c04ef0b4f013bc29fc04ef02bb013bc356c04ef03f9013bc0c7404ef0d55013bc0ef404ef02f3013bc2cbc04ef06e1013bc0c2c04ef0d4f013bc163404ef0297013bc16dc04ef0273013bc1f1c04ef0d6b013bc01c404ef0073013bc26a404ef0d53013bc0d7404ef08610391409ce186202738696809ce16b60273854f82f7204130d2d0104c1494041307110104c0c94041306270104c0a4c04130b0d0104c1b84041304ab04ff402961a5a00a580db80296054200a581928029615e200a582538029609a600a5829280296095a00a5825a8029609a200a5842e8029605e600a58420802960c8a00a584f58029607ce00a584ff802960d0e00a5861780296095600a5836c802960d0200a5869d802961a6a00a5836a80296066e00a58149802960da200a5859780296150a00a581d3802960d9600a5853780296014a02098196808260b920209816380826059a0209865b808260df2020983478082611920209842580826101202098062808261016020985cc80826019a020981d0808261ad60209841080ec2014b0d2d0052c30c4014b03250052c2174014b01b70052c0f9c014b0c2f0052c1a04014b03370052c1914014b09ff0052c12ac014b02930052c2cbc014b03a70052c29bc014b04b50052c2bc4014b04a70052c27ac014b06870052c1b64014b06d50052c1b44014b0a850052c1b2c014b02a50052c34d4014b0d3b0052c0a84014b04ad0052c216c014b02f30052c2144014b08410052c0b4c014b03150052c163c014b02730052c09dc014b02bb0052c2cb4014b0a090052c0c8c014b02b70052c0ad4014b05cb0052c282c014b088f0052c2b0c014b06d70052c1be4014b0a670052c01d4014b00a50104c032c0413080d0104c31c404130d6b0104c2b2c0413020901d840a861a5a02a1819280a8610ba02a1815080e2604da038981e980e26185e03e68150c34b405430af10150c216c054308410150c174c054305cf0150c290c054303f30150c0b5c054302a50624409b61a5a026d833f809b6066e026d8192809b610ba026d8420809b60526026d8597809b604da02a1853780a860b6e02a182dd818c204db0d2d0136c19fc04db02930136c2cbc04db030b0136c149404db07110136c0c9404db0af10136c12b404db04b50136c217404db08410136c0c7c04db0b8f0136c34dc04db06930136c09b409550293869680a4e066e0293842e80a4e10820293847180a4e19a20a6e8136c34b404db03350136c0cdc04db057f0136c0e9c04db06e10136c2c3c0e05) (ReplayFast.packedGroup 3 0x2b7840b819ca04db0d2d0136c095404db01b90136c032c04db00a50136c0c9404db051f0136c146404db04b50136c148c04db085d0136c30bc04db02a10136c1bdc04db02910136c34d404db01350136c04b4171502558696809560196025581928095610ba02558420809560cfe0255813680956066e0255819a809560526025582a78095607a60255812a80ade165e02b786aa80ade17be02b786a780a5a03730d2d00dcc30c4037304b500dcc2a14037306cb00dcc032c037300a500dcc0c5c0373032500dcc1494037304ad00dcc21440373084100dcc06e4056f0d55015bc340c056f02a1015bc0a44056f0135015bc04b4056f07c7015bc2a84056f085f015bc3264056f03b9015bc0f04056f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84100dcc09dc037301b90104c09b4041306810104c0cdc041302930104c082405230b2f0148c1b84052303e70148c27fc052304ab0148c0e9c05230a6f0148c0adc05230291015ac0b1c056b02b5031e40ade04aa02b7806580ade04da02b7834080ade041202b7805280ade0a3e02b7828c80ade096a02b7829180ade026a02b7809680ade0f8e) (ReplayFast.packedGroup 0 0xdcc34b40373025500dcc032c037300a500dcc0c5c0373032500dcc21440373))))
def a1 : List (Nat × Nat) := [(82,0x7882840bc013), (101,0x7983c4142013), (114,0xf3050817c09e013), (219,0x169823009802c0080026008), (220,0x2e803c4142013), (298,0x78828409c013), (313,0x1e40f1067832818c09f), (336,0xff07903c419e0a1)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2d013bc1b4404ef06d5013bc1b6404ef0687013bc286404ef0a11013bc1c4404ef09eb013bc24dc04ef09bb013bc349c04ef0b73013bc2f0404ef0825013bc232c04ef08c7013bc057404ef0157013bc1ecc04ef014f03de409b61a5a026d8618809b610a2026d8420809b6186a026d85ab809b6058e026d8164809b6152e0b2c8104c34b40413032d0104c0314041300c10104c2204041307ef0104c231c041306f70104c159c041302c70384406e61a5a01b98196806e605e201b98438806e61a4a01b98066806e602f601b98062806e6018201b98440806e6111201b983f7806e6118e01b9837b806e60ace01b9816381c2200270d2d0009c1b44002706d50009c1b64002706870009c2bc4002704a70009c0294002709df0009c290c002706dd0009c27fc002704ab0009c286400270a110009c1494002707110009c27ac002709370009c34d40027051f0009c133c002704b50009c1344002704cd0009c0bcc00270b850009c2164002700cb0009c004c037302f100dcc35ac0373084500dcc26cc0373007300dcc05140373017b00dcc072c037309bd00dcc05cc0373069700dcc20540373081b00dcc20640373093d00dcc1ecc037301b300dcc2b3c03730c2b00dcc0d240373004500dcc13fc009101b38696806ce13be01b38521806ce0dba01b384ff806ce095601b3850c806ce15e201b38253806ce13d601b385c2806ce10b201b38292806ce0e2201b3849b806ce099e01b38266806ce09fa01b38280806ce163a01b38023806ce113e034880b9c0ca402e702f300b9c210402e707e300b9c249402e70c5300b9c0c4402e701b300b9c05cc0373031d00dcc067415e901b3818a806ce065a01b3842d806ce108201b38190806ce036601b9816981bda00270c310009c34b4002706d10009c1b54002706d90009c1a1c002700cb0009c0294002709df0009c290c002706dd0009c27fc002704ab0009c286400270af10009c129c002709eb0009c2e14002708590009c2844002705250009c1c44002709370009c0e640027051f0009c133c002704b50009c13340027085d0009c0bcc002708510009c06e4002700130104c2d6c0413085f0104c3264041308630104c2a7c0413093d0104c2efc041307b30104c2814041302090136c0d2404db0aff0136c045404db01410023408261a5a02098618808260da20209836a808260db202098343808260dba020984ff808260956020982928082613be02098521808260e220209857880826094e020984f580826014a0209850c80826126e02098179808260196020985088082610ba020981cc8082610a20209800980826153e020985df8082603720209828f80826096a020985ad8082619320209849e808260f6602098502808260dbe020982bf8082610c6020985c28082616f6020984208082615be0209800d808261782020986a68082616e6020980aa808261732020984f180826022a072a8009c34b400270c310009c1b44002701b90009c1b54002706d90009c1a1c002700cb0009c0294002709df0009c290c002706dd0009c27fc002704ab0009c286400270af10009c129c002709eb0009c2e14002708590009c2844002703990009c12b4002704b50009c0bcc002708510009c2d94002702090009c208c002708650009c2fac002707230009c1f94002702550009c1ecc002709470009c2f04002703ad0009c2dcc00270a810009c24e4002700130136c353404db01750136c000c0051025583918095615fe0255808a80956000a025580a0806da04130c310104c34b4041304b50104c2d94041306cb0104c1b44041301b90104c1b54041306d90104c1a1c041300cb0104c0294041309df0104c290c041306dd0104c27fc041304ab0104c286404130af10104c129c041309eb0104c2e14041308590104c2844041305250104c1c44041309370104c0e640413051f0104c12b40413085d0104c0bcc041308510104c24f4041307b30104c082404ab08c9012ac2a1c04ab0861012ac2efc04ab0723012ac281404ab0aff012ac045404ab014100db408261a5a02098618808260daa0209836c808260d0e0209857880826094e0209828f80826096a0209849e808260f66020985b2808260e4e020980dc808260dba020984f58082613be0209852180826170a020980528082613fe0209825580826143202098508808260732020982928082610ba020981798082610a202098420808260fca0209856f80826173202098171808260036020985e180eaa03730c3100dcc34b4037306d500dcc1b640373068700dcc032c037300a500dcc277c03730a4300dcc1b74037309ff00dcc12ac03730a1900dcc2bc4037304a700dcc27ac03730b8500dcc216403730a1100dcc14940373071100dcc24dc0373039900dcc147c037304ad00dcc12d40373052300dcc0bcc0373085100dcc2104037308bf00dcc1a5c0373081500dcc205c0373081900dcc2f5c0373039d00dcc24f4037307e500dcc2e64037307b300dcc0eac0373000500dcc2f040373082900dcc006c0373002b00dcc05d4037301c900dcc249c03730b1d00b64032e1a5a00cb80528032e13be00cb85218032e0dba00cb84ff8032e095600cb850c8032e15e200cb82538032e13d600cb85c28032e10b200cb85088032e0a4a00cb83888032e126e00cb828f8032e095a00cb825a8032e05e600cb82fc8032e18d200cb80968032e117e00cb834b8032e05d600cb840a8032e102e00cb840c8032e17ae00cb85b28032e127a00cb83f28032e0f6600cb80028032e005600cb80258032e02ea00cb80db8032e09fa016c8052c34b4014b0af10052c129c014b05250052c12b4014b04b50052c2104014b03250052c0294019700cb00dcc0954037301b90104c1b44041306d50104c1b64041306870104c1b74041309df0104c27ac041303990104c27fc04130d550104c340c041302a10104c2dd404130b730104c2e1404130c690104c1fe40413012d0104c1a5c041308170104c206404130bd70104c2e640739) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4ad0148c1344052302f30148c0bc405230d6b0148c26cc052302770148c0514052301730148c069c052306970148c1ef4052308150148c155c05230acf0464409de1ad6027780e58345200270d2d0009c029400270af10009c129c002705250009c2144002708410009c1b44002706d50009c1b64002706870009c1b74002709df0009c0e64002709ff0009c290c002704ab0009c34d400270a190009c004c04ef0c35013bc29e404ef032d013bc33a404ef0b69013bc09b404ef06f7013bc1fbc04ef0291013bc1fac04ef0187013b40a4618620291836a80a4616d20291826980a4609a20291842e80a4610a20291806280a461a260291841580a4605f6029185bf80a461502023c813bc30c404ef) (ReplayFast.packedGroup 2 0x5230d2d0148c032c052306dd0148c2bc4052304a70148c27ac052309df0148c290c05230b850148c0294052309ff0148c12ac05230a190148c1fac05230a110148c1494052307110148c24dc05230d350148c12d4052300130148c2a14052306cb0148c133c0523))))
def a2 : List (Nat × Nat) := [(9,0x2e8828409e013), (82,0x3c4142013), (101,0xce60fe050817c09e013), (185,0x1dac2e0160078028410007b03b81c40dc06102f014009e01f), (217,0x19cc2fc17008c03f81e009804801a40bc04f02480f8040013), (220,0x76b3a11c0c1fe0fb07802e80e2064028013c076032010007c034016), (260,0xed674238185c02740ff07d83c017408003881900a004f01f00ec06401a), (298,0xb4c09804001840bc0500248080026011), (310,0xff07e83c819e0a1), (315,0x7f03e81e80dc05e027808003e013), (328,0x33985c01fc0a103e813c03e013)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x239015bc1f24056f08d9015bc171c14dd0293843880a4e104e0c608148c1b64052306d50148c1a2c0523085d0148c216c052302f30148c20440523088d0148c20dc05230c610148c1a34052302ff0148c059c0523009f0148c087c052302fb046c404ae05e2012b828f804ae0a32012b8267804ae09a2012b8266804ae0a46012b8437804ae110a012b8444804ae0fd6012b842a804ae1a4a012b8039804ae00ea012b8022804ae00be012b8188804ae023a012b8095819b202af02f100abc12d402af001300abc2a1402af06cb00abc133c02af04ad00abc134402af04cd00abc0bcc02af01570148c21bc052308850148c216405230d250148c0a44052700730149c20540527081b0149c2324052707230149c001400910157825a8055e0026015785428055e0d96015780528055e095a015781798055e02ae029382fc80a4e0c7e0293809a80a4e05220293840a80a4e10360293846480a4e0e46029383f280a4e000a0293801580a4e0096029380ba80a4e0366016c80abc0bc402af04b500abc004c02af0a8500abc1b2c02af04cf00abc12b402af04d100abc0bcc02af01570149c0a44052708150149c206c052708c90149c1c8c052707e50149c0064052700050149c00ac05270071003640a461a5a0291831380a460d020291826f80a4601960291834380a46014a0291829180a460a3e029183e880a4609a60291826780a460a4a0291826880a4605e60291842880a4610820291834c80a4607b6029181ef80a461a6a0291838880a46186a0291867480a460372068e80abc12d402af001300abc2a1402af06cb00abc133c02af04ad00abc134402af04cd00abc0bcc02af016300abc35ac02af007100abc01cc02af017b00abc055c052308c90148c2054052308610148c0e44052301b30148c30ac052300490148c13fc008901b38267806ce099a01b3827e806ce0a02004680abc0bc402af02e500abc1f9402af001900abc2b3c02af050100154032e1a5a00cb825a8032e002600cb85428032e0d9600cb80528032e15e200cb82538032e0a3e00cb82568032e09a200cb81798032e0dba00cb84ef8032e13d600cb81cc8032e13fe00cb85218032e095600cb869a8032e143200cb85088032e02ae00cb837b8032e04da00cb85c28032e019601b3842c806ce052201b38464806ce052601b3834b806ce102e01b3840d806ce103201b383e3806ce127a01b386b5806ce108a01b38567806ce0f6601b38039806ce02f601b380e5806ca05270d2d0149c12d4052700130149c2a14052706cb0149c12b405270af10149c129c052700a50149c277c05270a430149c1b74052709ff0149c12ac05270a190149c2844052709eb0149c0e6405270d350149c055c052706f70149c09b405270b850149c032c052702910149c2324052708590149c1494052707110149c24dc0527051f0149c133c052704d10149c0bcc05270293015bc1ecc056f093d015bc2084056f07c7015bc0064056f0d6b015bc26cc056f0acd015bc24bc056f017b00b940a4e1a5a0293825a80a4e00260293854280a4e0d960293825680a4e15e20293825380a4e014a029384ef80a4e14860293836e80a4e13fe0293825580a4e14320293850880a4e13d6029381cc80a4e1a6a029380ab80a4e0dee0293813680a4e170a0293806580a4e05220293846480a4e10b20293817980a4e15be0293812a80a4e00320293843181f1a05230d2d0148c0294052309df0148c290c052306dd0148c27fc052304ab0148c2864052308590148c12d405230a850148c2bc4052304a70148c147c052302f30148c217c052308150148c2184052308230148c1f1c052306970148c1c8c0523093d0148c35ac052307b30148c051415fd015786968055e1862015785788055e094e015780528055e13be015785218055e0dba015784ff8055e09560157850c8055e14220157825a8055e0026015785428055e0d96015782568055e05e6015780ab80a46031a0291814880a4e11920293842f80a4e102a0293841180a4e0f8e0293834b80a4e1412029380938249205230d2d0148c30c4052304b50148c004c05230a850148c1b74052309ff0148c055c052301790148c0a44052707230149c05dc052709df0149c290c052703990149c2bc4052704a70149c147c052702f30149c210405270293015bc24f4056f0a09015bc1ecc056f088b015bc2b0c056f0005015bc0c54056f0127015bc06dc056f0697015bc0c44056f0b4b015bc2d6405090293869680a4e0dba029384ff80a4e09560293829280a4e13be0293852180a4e0e220293857880a4e094e029384f580a4e014a0293850c80a4e126e0293800980a4e096a0293817980a4e10420293840c80a4e0f8e0293814981a5a05230c310148c0bcc052308650148c206c05230a090148c1a5c052301270148c222c1585015786188055e1a5a015780528055e13be015785218055e0dba015784ff8055e09560157850c8055e0fd6015785788055e094e015785088055e0a4a015783888055e13d60157849b8055e07320157825a8055e0026015785428055e0d96015782568055e10a2015784208055e0522015785ab8055e186a015785598055e14f2015785a68055e056a015785dc8055e1192015783f28055e1636015780b68055e02ba015780ab80ade0f6602b780a781ef2056b0c31015ac34b4056b0a43015ac2d5c056b0841015ac2144056b0ab3015ac147c056b0523015ac16f4056b05a5015ac29bc056b0611037740a4e1a5a0293809780a4e1432029383f580a4e065e0293850880a4e0fca0293800c80a4e12a20293855f81eca05230d2d0148c30c4052300a50148c277c05230a430148c1b74052309ff0148c12ac05230a190148c1fac05230af10148c129c05230a110148c0e64052304b50148c004c05230a850148c1b2c0523051f0148c12b4052302f30148c2144052300cb0148c0a44052707c70149c2d6c0527085f0149c3264052708170149c218c052708c90149c24f4052706970149c09540f65) (ReplayFast.packedGroup 3 0x17b00abc178c02af0511058d404ae1862012b80ab804ae05e2012b8065804ae0d0e012b825a804ae0026012b8542804ae0d96012b828c804ae099e012b8256804ae09a2012b8179804ae0cfa012b85b7804ae13fe012b8521804ae0d2e012b840a804ae1036012b840c804ae1192012b8391804ae1412012b83f2804ae0032012b809580a46052202b7869280ade10d202b7814980ade001e02b7844e80ade00c606628148c34b4052300190148c1f94052306d90148c1b540523085d0148c216c052302f30148c1f8c052300710148c029c052300d70148c00ac052305e30148c22940523089d0148c0b74052302e10148c1b4c0523068b0148c0a4c05230291015bc20d4056f068d015bc087c056f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12b8292804ae095a012b8268804ae05e6012b809580a4606160291827180a46127a0291859780a4610460291840c80a4611920291834c80a4607b60291869a80a460e220291849b80a4611d20291834080a4602ae0291842c80a460fd60291837c80a4604da03dc80abc006402af07e500abc0bc402af0c2900abc0a4c02af0d2500abc01c402af) (ReplayFast.packedGroup 1 0x12b8696804ae0196012b8343804ae096a012b8009804ae150a012b8365804ae014a012b8291804ae0a3e012b83e8804ae099e))))
def a3 : List (Nat × Nat) := [(101,0x339828409e013), (149,0x2840e2060028013c03e013), (171,0x64807802000e206e028013c09a02000f806802c011), (217,0x4601300690248080032013), (329,0x32400fc05801f), (346,0xd8a0ff067831c142013)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ab0072c286401cb07e50072c04ac01cb08570072c032c01cb06870072c1b6401cb06d50072c000c01cb06d30072c282401cb00230072c040401cb04d30072c133401cb02f30072c154c01cb05550072c264401cb01750072c05e401cb01830072c178c01cb005b0072c02c40365002386188008e1a5a002380468008e0256002380658008e0d0e0023836c8008e0daa0023825a8008e0026002385428008e0a3e0023828c8008e0a4a0023842e8008e10b6002381798008e10a2002384208008e05c6002382fc8008e00360023800c8008e004600e5836b803960f8e00e5843180396104200e5839180396127a00e5850480396000a00e58001803960cfa00e583698039616de00e584ff80396148600e58255803960e2200e5855680396150600e5834080396066e00e582ef80396052200e582f88039602f200e580c68039614de00e58381803960fb600e584f9803960b9200e582e08039607ce00e5818a80b4a011b012b0046c004c011b00a50046c147c011b05190046c12d4011b008d0072c290c01cb03eb0072c039404830b6f0120c215c04830241015bc0064056f07c7015bc218c056f0821015bc3564056f093d033e40906014a024180468090607d6024183f2809060a32024185218090616de02418072809060256024180808090605ca0241825a8090600260241854280906099e024182688090605e6024180158090600e20241809f809060fae024185958090610c6024184108090612f207228046c30c4011b0d2d0046c04ac011b01010046c0b94011b00cb0046c1a1c011b06d90046c1b54011b04b50046c004c011b0a850046c1b2c011b00a50046c134c011b05250046c12b4011b04d10046c12cc011b02f30046c2144011b02410046c012c011b00c90046c0adc011b002b0046c3474011b086d0046c2204011b07e90046c2934011b07e50046c1a2c011b0c610046c1b5c011b03e10046c2aac011b00c70046c0314011b06810046c0bec011b056d0046c177c011b07a3004640ade186202b7869680ade048202b780bb80ade009602b7809580ade020202b7817280ade019602b7834380ade0db202b7836a80ade002602b7825a80ade05e602b7842880ade05c602b7800d80ade003202b7836b80ade0f8e02b7841080ade141202b7814880ade0d0202b7855680ade155602b7836980ade0d1602b783fc80ade001e00288148c34b40523051f0148c12d4052300130148c0064052307c70148c20840523093d0148c032c052306870148c1b640523001b0148c1b5c052302e30148c04ac052300a50148c12b4052304b10148c12cc0523085d0148c2144052303370148c189c052305df0148c17c40523067d0148c29bc052309ff0148c0c7c052304ab0148c34fc05230a190148c215c132102418618809061a5a024180958090602020241817280906019602418343809060db20241836a80906096a0241800980906150a0241826780906099a0241842e8090605e6024184288090604820291814880ade0e4602b7802480ade10fe02b7840280ade106602b7801580ade0da602b7836d80ade05c602b7800d80ade0dae02b7855680ade044202b7834080ade156e02b7819b80ade0be20a6e8148c34b40523012b0148c0404052302e50148c004c052300a50148c147c052304cf0148c12d4052305230148c0bcc052302eb0148c2194052308630148c24f4052307c70148c04bc052300190148c3174052308a30148c255c0523002b0148c2864052303bb0148c21f4052304ab0148c355c052305ef0148c1904052306810148c30440669024180958090600260241826780906096a024182688090605e6024180388090604820291843180a460f8e0291809780a460032006c8120c018c048300710120c032c048306870120c1b64048306d50120c12d4048300130120c2a14048304cf0120c1344048304cd0120c0bcc048307230120c06dc048300490120c21ac048308870120c2014048308350120c1b4c048301b30120c34940f8d01b38618806ce019601b38343806ce0db201b38346806ce025601b3808b806ce0daa01b38009806ce096a01b38268806ce099a01b3842d806ce05e601b383f1806ce184201b38410806ce141201b384bc806ce00be01b38030806ce13fe01b38093806ce001e01b38255806ce0d1601b3869a806ce043e01b3834e806ce0dee01b3815e8090202570d2d0095c12d4025700130095c2a14025706cb0095c02940257051f0095c1464025704cf0095c1494025704ad0095c1334025705230095c0bcc0257012b00d9c1f1c036708bf00d9c2e2c0367085f00d9c205c0367086300d9c2084036708c900d9c0f640367069700d9c0f6c0367067300d9c24f40367010300d9c27fc0367071100d9c19f40367093700d9c00140367029100d9c012c0367017500d9c06cc056f0c2b002440a4618620291869680a460a3e0291825a80a4600260291809580a460f8e0291841080a46127a0291840b80a460d2e029184ff80a460cfa0291831380a460d020291854280a460d960291825680a4610be0291846480a46117e0291800280a46014a029181ec80a460206029183f280a461412029181ed80a4601960291834380a460db20291836a80a4605e60291842880a4600560291801480a4600360291800780a4607960291855581a2a02570d2d0095c30c4025700cb0095c1a1c025700a50095c12d402570b7b0095c1b34025704ad0095c34a40257051f0095c133c025704d10095c0bcc025702f10095c04ac052303eb0148c0f6405230a190148c20540523081b0148c2064052304ab0148c2444052303950148c24f4052303a30148c27fc052306770148c00640523067d0148c001405230291015bc3494056f0869015bc21ac056f0293015bc003c119d0291826780a46099a0291803880a4600e60291801580a4610fe00488095c12d4025700130095c2a14025706cb0095c12b40257012b0148c18bc052300f90148c040c0523067d0148c2324052309ff0148c20540d2d) (ReplayFast.packedGroup 4 0xe58618803961a5a00e58052803960a3200e5828f80396096a00e5841080396127a00e5804680396002600e585428039610c600e5839180396000a00e5833e8039616de00e585218039613fe00e5825580396143200e583f280396025600e5842b803961a6a00e58292803960e2200e58065803960d0e00e5836c803960daa00e58001803960da600e5850480396004600e5816e80396020200e582568039610b600e581798039610a200e5842080396158200e586298039613e600e5818a80396062200e5808b803960dee00e5834e8039601ca015f83cf8057e126e015f80d98057e0d02015f854f8057e04da015f85568057e170a015f836b8057e1732015f84148057e0d16015f81158057e0636015f82a28057e14de015f81518057e05a6015f80af80906065a0cf28115c34b40457067d0115c146404570b6f0115c290c04570b850115c20a4045700a50115c27fc045704ab0115c2864045705250115c1c44045704ad0115c12d4045704b10115c12cc0457085d0115c1f8c04570d3f0115c1c0c045709950115c0a3c045708f10115c0bdc045501b38696806ce108201b383f1806ce066e01b382ef806ce0e0601b382db806ce0b7a0af48072c30c401cb0d2d0072c12d401cb00130072c2a1401cb08630072c1c8c01cb008d0072c00fc01cb00a50072c146401cb051f0072c208401cb093d0072c001401cb067d0072c2dbc01cb0a430072c27fc01cb))
def a4 : List (Nat × Nat) := [(17,0xa1027804c02200f), (70,0xa1027804c022008), (114,0x58014209f02f013c026011), (149,0x50818009e013), (217,0x76b3a11c0c38e0d805081e00c804f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6090004c21ac0013086d0004c0a4c001309990004c012400130c8f0004c1e54001302dd0004400561a5a00158618800560a32001585b7800561486001584ff8005609560015869a8005602560015842b8005601fe0015825a80056002600158542800560d960015825680056000e001584648005610be001583e380056025e0015841180056141200158430800560e4600158065800560d0e0015836c800560daa001580528005605e60015842880056147e0015862980056062a0015809380056022e0015834e80056002a002382a78008e0aa2002382a98008e0aaa002380118016e1332005b80b58016e02ce005b83fb8016e100e005b836b8016e0da6005b86a28016e15020aac8011c1bdc0047012b0011c12d4004700130011c2a14004706cb0011c12b4004700070011c23240047085f0011c1f1c0047012f0011c032c004706870011c1b64004704d30011c133c004704d10011c13340047085b0011c0bcc004708410011c05ec004701830011c01ac00470d6b0011c21a40047086b0011c21c4004706f90011c02c40047068f0011c0b2c0047068d0011c0af405a900158618800561a5a0015828c8005616de001585218005613fe00158255800561a6a0015800980056096a00158542800560d960015825680056000e00158464800561046001585048005602560015842f800560f8e001580978005601fe0015851f80056024e0015837b8005610c2001583918005605e60015862980056022e00158188800560a4a001583888005610ae0015805280056099e0015826880056126e001580d9800560d020015813680056170a00158422800561ad6001584d98005602f6001580e58005602e609bc8003c30c4000f0d2d0003c04ac000f04b50003c004c000f0a850003c0294000f05190003c133c000f05250003c12b4000f04d10003c148c000f04b30003c0bcc000f02e50003c0404000f008d0003c008c000f00af0003c1f1c000f012f0003c01b4000f00710003c0514000f017b0003c001c002b0a09000ac2194002b0723000ac0014002b005b000ac215c002b0907000ac28fc002b0991000ac0b84002b0315000ac143c002b067d000ac1e5c002b079b000ac2f4c002b09ff000ac0054016701290059c290c016704ab0059c349c01670711049b4016e1862005b86968016e0196005b83438016e0db2005b836a8016e011a005b825a8016e0026005b85428016e000e005b85048016e10ca005b83918016e0006005b83698016e000a005b81798016e0046005b82688016e099e005b80958016e015e005b83e38016e025e005b80368016e0396005b80a28016e0202005b80528016e0a46005b828f8016e0fa2005b82928016e1082005b83f18016e07c2005b81f58016e1432005b838b8016e0d12005b82558016e0de2005b84ff8016e0e32005b833e8016e0dc2005b84f48016e0f82005b81f78016e0d02005b81368016e1306005b84ac8016e1086005b84498016e0bde005b81948016e0622005b808b8016e15ea005b814a80fb2000f0d2d0003c0bcc000f00230003c1344000f04cf0003c04ac000f04b50003c004c000f00af0003c1f1c000f012f0003c01b4000f00710003c0234000f01010003c0b94000f03190003c032c000f06870003c1b64000f06d50003c0294000f051f0003c0bbc000f09210003c2284000f021d0003c0a4c000f02eb0003c001c00b703eb002dc286400b704ab002dc27fc00b7067d002dc189c00b709a9002dc1a0400b70d5703694001e05de0007825a8001e0a3e000784908001e09a2000782678001e00da000780bd8001e028a000780388001e05ba000781728001e0a32000782568001e09620007842b8001e0fca000784838001e147e000786298001e13220007802d8001e06220007827f8001e0f2a000783cc8001e18c600078003802ce0ffa011a8057c30c4015f0d2d0057c008c015f008d0057c0b74015f012b0057c0404015f00cb0057c1a1c015f06d90057c1b54015f04b50057c004c015f0a850057c0294015f051f0057c1464015f085d0057c0bcc015f08510057c2104015f07e30057c218c015f08210057c1c8c015f093d0057c2824015f00050057c000c015f067d0057c1b4c015f0b6f0057c27fc015f0a430057c12ac015f0a190057c34d4015f07e50057c0524015f00e50057c0c5c015f012d0057c1be4015f00b50057c1a2c015f00b30057c02bc027307c9009cc29bc027305c1009cc170c0c7900b58268802d6099a00b58447802d6001e00b5844e802d600c600608059c30c401670d2d0059c0524016700e50059c18fc016700a50059c14640167051f0059c12d4016708210059c24f40167008d0059c004c01670a850059c218c016707230059c00140167067d0059c2dbc01670a430059c27fc016704ab0059c2864016707e50059c04ac016708570059c26ec016700cb0059c1a1c016706d90059c1b54016700030059c1b4c01670a090059c008c016702dd0059c0404016702e50059c1b2c016705250059c12b40167085d0059c216c016702f30059c1f8c0167068b0059c02bc016702390059c26c4016702e10059c0c7401670a0d0059c05d4119500af8269802be099e00af8268802be099a00af817a802be043e00af8346802be106e00af841a802be015e00b38059802d6016a01398022804e60272005e80a4c30c402930d2d00a4c02940293051900a4c147c029304b500a4c20840293093d00a4c02340293001300a4c2a140293086300a4c1c8c0293000500a4c19f402930b6f00a4c290c029309ff00a4c12ac02930a1900a4c1f940293012b00a4c215c0293052500a4c1c44029300cb00a4c1a1c029306d900a4c1b540293000300a4c1b4c02930a0900a4c008c0293010100a4c0b94029304d300a4c12b4029304cd00a4c21740293085b00a4c0bcc0293013f00a4c052402bf018d00afc2af402bf05e300afc264402bf068b00afc0b8402bf08c700afc0c8402bf023900afc0bd402bf021f00afc1a3402bf083700afc20d4015d) (ReplayFast.packedGroup 3 0x98542800260d960009825680026000e000984648002610be000983e380026025e00098430800260e46000982678002609a2000982668002605e60009807f8002610ae000980048005615fe0015808a80056028a001580a080056008a00158435801aa00130d2d0004c04ac001308570004c03fc001304b50004c004c00130a850004c1b2c001304ad0004c001c001308c90004c217c001307c70004c04bc0013051f0004c208c0013093d0004c2184001307230004c032c001306870004c0294001305190004c133c001305250004c1344001304cd0004c12c4001302f30004c19f400130b6f0004c27fc00130a430004c12ac001300150004c0514001301410004c0634001307d70004c01ac0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9842f8002610c200098411800260f8e0009839180026127a00098097800260012001581f5800561432001582558005613fe001584bb8005612f20015833e80056002a0023857f8008e10de002384428008e145a0023803980112002b04cf000ac1344002b04cd000ac0514002b0141000ac01ac002b086b00224002602560009825a800260026) (ReplayFast.packedGroup 1 0x786968001e014a0007828f8001e099e000782568001e096a000782668001e05e6000780098001e150a000783658001e025600078003800261192))))
def a5 : List (Nat × Nat) := [(3,0x28409e013), (90,0x9c02800c005a02000e804c02200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x395842c80e5607b20395840d80e5207bf03db01efc206c072d039b81ef80e6e1036039a8598c001c1663038f0598c206c07a10b2f869683422165b0d2d068342cae1a5a0d008594c34b419f90b238696833ea163b0d2d067b42c6e1a5a0cec858bc34b419d10b0d86968339216170d2d067142c261a5a0ce08583c34b419bd0af986968336a15df0d2d066c42bae1a5a0cd68574c34b419a90ae586968334a15bf0d2d066742b661a5a0cc2856bc34b4197d0ad18696832f2159f0d2d065d42b0e1a5a0cb6855fc34b4198d0abd8696832ca156f0d2d065742ace1a5a0cac8558c34b419550aaf8696832a2155b0d2d065342aae1a5a0ca48554c34b419450aa7869683282154b0d2d064e42a8e1a5a0c9a8550c34b4192d0a9f869683252153b0d2d064942a6e1a5a0c90854cc34b4191d0a97869683232152b0d2d064542a4e1a5a0c888547c34b4190d0a8d8696831ea15170d2d062542a261a5a0c488543c34b418890a8386968310a15030d2d061d429fe1a5a0c38853ec34b418690a7b869682baa14f30d2d0591429de1a5a0ad8853ac34b416390a73861882bba14df0c31056b429b61a5a0a6d861882ba214d70d2d05944299e18620ad08530c34b416110a5d869682c5a14b70d2d05834295e18620a60852ac34b418450a51861883082149b0d2d0528428fe1a5a0c1e850cc34b414310a1786968285a145f0d2d060e428a61a5a0c1a8510c34b414430c31060c4286e1a5a0a1b86188305a141f0d2d06814282e1a5a0a0e8504c34b418290a0586188295213e70d2d05144278e1a5a0a1a84e3c34b414ad09c186968296a136b0c310605426c61a5a0c0884d5c30c4180d09a386968268e18620c0484cdc30c41805099986968297213230d2d05ff425ce18620973869682ff212df0d2d05fd4258e18620a2e84b0c30c417f1095d861882fda12af0c31050442556186209b48495c34b4125509538696825ca12a30d2d05594252e1a5a094b861882fd212930d2d04a4c30c417e509358696824d2128b0d2d04d5424561a5a0914849fc30c4127f0d2d0558424ee1a5a0aae849cc30c417d909378696824de18620be88494c30c41251092f8696824be18620be68496c30c417c90927869682f8a124b0c310492c34b415590923869682f8212430d2d04cd4247e1a5a091f861882aaa123b0d2d05ef4246e1a5a0bdc848cc30c412330d2d05ed424461a5a0bd88487c34b4121f0c3105ea4243618620bd08485c30c4127d0907869682aa2120b0c3104a5423c61a5a09268475c34b412c108e986968246a11cb0c310472c34b4179d08dd869682f3211b70d2d04ae423661a5a0954846bc34b412c508d38696824da119f0d2d04914231e1a5a09a28462c30c4129108bf8696824ea11770d2d05e44228e1a5a0bc6844fc34b4154d089d86188244210d30d2d0434c30c417890855869682a9210570c310415c34b4178507db861881f6e1a5a0bc083ebc30c4123907d5869681f5618620bbe83e4c34b40f930c3105de41f0e1862096e83e0c34b4154507bd8618827020f770c3105dd41ed6186207b5869682ee20f630c3103d8c34b4176d07a3861881e8e1a5a0bb483cfc34b41765079b861882a7a0f330d2d05d841e5e1a5a08c683cac34b41441078386968242a0e430d2d046d41c7e1a5a0944838ec34b41539070d861882a6a0e130c31054c41c0e1a5a090c834dc34b411c90689869682eba0ce30d2d05d5419be1a5a08dc8336c30c40cdb0d2d0572419761a5a0a968325c34b41751063f861882e920c1b0c3105d1417fe1a5a0cea82fec30c4152905e3861882a4a0bbf0c310482416961a5a0ba082c5c34b411890583861882a3a0b030d2d05cf415161a5a0c2e8288c34b40f85050f869681f0209db0c3105ce4138e1a5a0b948258c30c4151903f9869682e4a07ef0d2d05c840fce1a5a0b8e81f7c34b40fa903ed869680fb6186207ba81f5c30c407d70d2d03d840f9e18620a8a81f2c30c4171103dd8696822ea07970c31054440f1e1a5a07bc81e2c34b40f6903c1861882a1a077f0d2d034440ef61862071c81ddc34b40d3503b9869682dda076f0d2d038640eb61a5a070881d5c34b407570c31033740e8e1a5a070281cfc30c40e410393861881c7a07230c31033840e2e18620b5e81c4c30c40cb9035d861880d761a5a0a828191c30c416b502f5861882a0205df0c3105ac40b3618620b568165c34b416a902c9861882d4a058f0d2d053f40ade1a5a0b4e8159c30c405670d2d05a640ac61a5a0a7c8157c34b4169502ad8618817fa05570d2d053d40a761a5a0b48814dc34b4168d0299869682d12052f0d2d05a140a561a5a0a788148c34b40c190241869682d0204730c31059f4083e1862020e8115c30c41679021f869680a6a043b0d2d014e4084618620a768106c30c414e902018618829ca03ff0c31059d407f61a5a0a6e80d9c34b414d901838696829aa02eb0c310487405c6186201fe80b3c30c40401015f8618807f202930d2d059a404e61a5a0b328097c34b41661012b869680aca02530d2d05974047e18620210808ec30c40419011b86188254a01cb0c3105334032e18620b2c8059c34b4055d00b1869680aaa015f0d2d0156402361a5a02b0802dc34b405310023869680a5a002b0d2d000ac0024002b0885000ac21f4002b0007000ac19fc002b0335000ac0294002b051f000ac1464002b04cf000ac12b4002b04b5000ac1334002b04b1000ac148c002b085b000ac0bcc002b0841000ac0bac002b0049000ac0114002b04f5000ac0c44002b0013000ac2164002b07eb000ac2154002b011d000ac047c002b04ed000ac14fc002b055d000ac1564002b0799000ac05c4002b0ba7000ac2eb4002b093d000ac0c84002b06ef000ac23ac002b0a43000ac19e4002b0819000ac2534129d001386968004e0cfe001381f58004e1432001381ea8004e09560013846a8004e13fe06e08004c001c001300a50004c215c001308430004c1fb4001303eb0004c0f54001309830004c09b407dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x38d828f80e360a4a038d826880e36099a038d842e80e3610b6038d817980e3610a2038d842080e361662038d81ef80e360c42038d830d80e3612ca038d846a80e360e22038d846d80e3603fa038d806580e3601ca038d809480e36063e038d867380e36119a038d81cd80e361ad6038d803a80e36072a038d840a80e361036038d840c80e360692038d81c680f660e5603d9844780f66001e006081cac148c072b051f01cac1f44072b069701cac1a64072b09ff01cac29740cf900158003800560cfe001580528005605e6001584288005610820015843780056145a001580398005602f60015800480056002a0395859880e560c420395830d80e5607be039580fe80e5601960395846680e560736) (ReplayFast.packedGroup 2 0x73702eb01cdc01cc0737007501cdc01140737004701cdc221c073704f501cdc1b8c0737068701cdc1b64073706d501cdc1b440737068b01cdc2a140737095701cdc1b2c0737006101cdc003c1191038d800380e360cfe038d819a80e36066e038d825a80e3616f6))))
def a6 : List (Nat × Nat) := [(4,0x5082040c2013), (9,0xf00380138090013), (10,0x14208102f014003e013), (17,0x1f00e90730320150068), (45,0x1e00e90730320150068), (70,0x1f80f007683a815806c), (87,0x1f80ed075033015806c), (88,0x1f80f0076833015806c), (89,0x1e00ed075033015806c), (101,0x3c81b40d6), (114,0x114086), (141,0xda05d027813608a), (142,0x1b40ba04e026c11401a), (143,0x1b409e04e026c11401a), (148,0x1980c8), (149,0x1f80f007683a819806c), (151,0x7e03e01ea0f2), (156,0xfc07a83c8168074), (164,0xf807a83c8168074), (175,0x1ac0b604f025c10c016), (179,0x1ac09e04c025c10c016), (184,0x1ac0b604f026012e016), (186,0xd605b026012e086), (193,0x5a02b014a024), (217,0x5602a014a024), (254,0x3c81d40e6), (255,0x5a027012a014), (256,0xf205d02d8166032), (262,0xf205d02d0166032), (263,0x1b40ba04f027013601a), (264,0x7902d81680b3), (270,0x1f00f00748398190068), (271,0x1f00f00748398150068), (277,0x7903841be09f), (284,0x4e026012a014), (288,0x4001c20de06e033c140060), (328,0xf007683a81980ac), (330,0x7f83c81de0cf), (331,0x2000e106f037019e0a0), (332,0x2000e106b833c140099), (333,0x34419e091), (334,0xff070837019e0a0), (341,0x4001fe0ee06f035c17c0bb), (342,0xf006d03580e0005), (343,0x3841a20cf), (344,0x7903bc19e0af), (345,0xff07d83dc1e40cb), (347,0x3c41a20cf), (355,0x7903c41de0cf), (356,0x10007d83dc1e40f1070837819e0a0), (357,0x2000f107703a019e0b0), (358,0x7f83c81be0cf), (375,0x7903841be0cf), (378,0x33c15e08f), (401,0x79037c19e09f), (430,0x3c81dc0be05782a411c02e), (452,0x2000f2070837019e0a0038018009e01e), (453,0x1e40e106e836419e0be050027c11c01e), (454,0x14206002f007c030013), (456,0x8003c81c20dc068028013e060), (457,0x2bf0240024010), (458,0x3a1038018e06a030013008e013), (461,0x1a7023e0c80560270120058023808804001a00c8058028004), (463,0x5802aa8240024010), (465,0x74238183980cc064), (469,0x8003e41e40e106f037419e0a0), (470,0x74238183a80d4064), (475,0xe060ea07301a80cc064), (476,0x69c08003c41dc0d006601c0098028), (477,0x38b03800c8060), (478,0x15f8aaa012), (479,0x1c58dda064), (480,0x33c12208f), (482,0x742362838018e06603201800ac047), (483,0x74238181a80cc064), (485,0x18801dc0cf05f02c015402e), (494,0xf2078835819c0c8057827c11c02e), (495,0xf30508180030013), (498,0x7903c419e0af050027c05c01e), (499,0xba01c7043019c024004), (501,0x10007e83c81c20de0680330140060), (502,0x8003f41e40e106f0340140060), (503,0x74238183a81cc064), (505,0x4001e20eb0678334160070), (507,0x4001e20ee076033c160070), (508,0x8003f41e40f1068033c160070), (600,0x2020f10678244118010), (625,0xf206381c80cc06402a012008e022009002800c004), (630,0x2d0138095), (647,0xe801c706481900ac04f), (648,0x76b3a11c0c1e20e903f81dc0c8057), (674,0x1fa0f2078833c160070), (704,0x37683c81a20cf03901c00c8060), (705,0x1e60e006803241400700300078030010), (709,0xf107703a81d00d006602c015806c), (722,0x2000e106b833c1920a0), (751,0x160012004f00f804801e004), (753,0x7883841a00cf064824409e010), (766,0x3401920ad050024411c010), (767,0xcf0568280122010), (774,0x2020f2067827c13401e), (799,0x79033c17c0a004f826811c01e), (805,0x2020e106d035c19809c), (814,0x4001fe0ea06f035c19e0be), (822,0xf207383781a00cf05f02c015e02e), (823,0x36283981ac07203301900b4056), (824,0x8003f01e20ea073833c198070), (836,0x4001e40f106783241600a9), (845,0x2000fd07983c01b80cc), (897,0x7002700ac04d011008003a00c), (900,0x2000e106b034019e0c904f826810c01e), (902,0x5f82bf03841a00cf06481c4062004), (910,0x10007f835c19e0bb), (911,0x64807903c419e0be05801fc07e022), (912,0xe060f003901c00cc064), (961,0x1c0c2fc0fe07c03c80fe07a03901a80c805e), (970,0x10007f835c19e0b7), (971,0x1d08e0617007802000e206c032014009e030), (972,0x100070835c19209f), (973,0x33c13e08f), (975,0x4001f20f1077033c1920b0), (977,0x3c819e0be058027c122010), (984,0x19e0b00500244118010), (986,0x1dc0de067832818c091), (989,0x3c819e0be04f825812208e), (990,0xda04f027013608a), (992,0x1d081d40e606b01900b4056), (993,0x19cc1cc0da06b02700ac048), (996,0x17441e40cf05f02c0062011), (1002,0x2e883c819e0be05802380e2031), (1003,0xda05d02ac13809b), (1005,0xbf20f206782f815a02e), (1045,0x2fc83c819e0be05802b411c02e), (1066,0x35c19e0b00500264122010), (1076,0x8003c81e20cf0648280122010), (1102,0xb0055507802400e0010), (1103,0x2000ff06b833c14009f), (1105,0x4001fe0d7067831817c091), (1117,0x8003841bc0db068031c140060), (1119,0x3a11c0caa81700a702000e205e027813409402f), (1122,0x2c004b823c090038817809e02f010007c020004), (1123,0xe8470303881bc0c802f), (1127,0x74238182000e206c032014009e03e01e00e0060020), (1129,0xe8470303881bc0c804f), (1131,0xd6067815809a022), (1132,0x1ac0cf02d015809a022), (1134,0x2000e106b833c192091), (1138,0xcf06482bc13a091), (1140,0x1c0c2e00fe07802000e206c032014009e030), (1141,0xe060f303f81bc0c804f), (1144,0x36285c01fc0f207801b00c805a02b014009e030), (1154,0x2bf04b823c06e01800bc04001f0070028012004), (1155,0x4001fe0d7068033c18c09f), (1157,0xafc11e02f00f8076037010007c01c004), (1158,0x2fc03f81e40ee06782f815e0a004f813c044004), (1159,0x2fc033c1920a00160088020004), (1160,0x2000f207883781b60cf06602c011c06c), (1162,0x70307903c00e0064), (1164,0xafc0cf05f8230024010), (1165,0x3c81e20de067832818c08e), (1166,0x2000f207883a019e0b0), (1167,0x1e40cf05f02bc15a02e), (1168,0xe847030e3833c0c8007), (1169,0x5a606782c01400910470184042010), (1170,0x1e40cf05f02bc15208e), (1171,0x2000f2070836c19e09d), (1172,0x15f82c209e037017806002f010007c01c004), (1173,0x1b142c20fe07903c010007103201780b4056028013c07c030), (1174,0x79036c19e0be050027c13a01e), (1175,0x10007f83c81b60d0067832417c08e), (1178,0x74238185c029c08003881780a004f026812806000e), (1179,0xf1067832413a091), (1180,0x5d0079033c17c0a004d023804401e), (1181,0x31003c819e0be056823811602e), (1183,0xc40101079033c062011), (1186,0x1d08e0614e03881900bc04f026812808c00e), (1188,0x34d155019e0cc05802441120610278088040004), (1189,0x8003c81c20d7067828012208d), (1192,0x4001fe0f6079037819e0be), (1193,0xe80703), (1194,0xafc023), (1195,0x174013801c), (1198,0x3681ac06a03301900b4056), (1200,0x2000f2070837019e091), (1201,0xb0009002780bc02400f), (1207,0x358033009c04c), (1209,0x19e0b0050027412208e), (1224,0x19e0cc048823010e010), (1228,0x1d08e06554097019009e03e01d80c005e004), (1229,0x6c40e3833c0ce004), (1233,0x7f83c819e0be05d827412208e), (1237,0x7f83c81be0d7), (1240,0x76037019e0cd065027412204c), (1242,0x79033c17c0ae04e823805c01e), (1248,0xe8470309701b80c803e01780a401c00b), (1251,0xe84703037819009e02f), (1265,0x36283cc1e0070), (1273,0x1b141e607f03b81a80c805a), (1282,0x6f036814009f04e025811c08a), (1284,0x35881fc0ee07203501900b4054), (1285,0xfd078835c19e0ad), (1287,0x10007903c419e0ad), (1291,0xe106d833c19a0bf), (1292,0x38183c81e0070), (1293,0x3c419e0a004e824411c010), (1296,0x33c15e0a004e824411c010), (1300,0x6802c015a0a9050024411c010), (1303,0xe2c005), (1311,0x1c58d38673), (1318,0x1d60e006701980c004e), (1320,0x28413e095), (1322,0x2000f907883b819e0a9), (1323,0x57e0e3833c0ae004), (1325,0x1c707c03a419e0a8), (1326,0xe8470306381a8092047), (1328,0x1d08e0614e03881900bc04f025011802200e), (1331,0xc90101077023807e01f), (1333,0x1d08e060fe03f81c40d606402f014009e03e01e00e0060020), (1334,0x3c81e20de06782bc14202e), (1335,0x27c12208f), (1337,0xda05d027813608f), (1338,0x3a11c0c2fc0fe04001fc0dc06d03481900bc03e), (1339,0x192091047023010e010), (1340,0x3a11c0c25c07f03d81dc0dc06401f00c005e00e), (1341,0x4001d20e106f036c1a00a0), (1342,0x2000ff07d03c819e0be), (1343,0x71734d169823e0f2078033c17c0af054024410207f03801780b604f014809804400e), (1344,0x1e40cf05f02bc140091), (1345,0x6b10e383981ac04f), (1347,0x8003cc1e00e606e83601ac0d0067033017c0ae056028013c09d), (1348,0x3621ac019804e), (1349,0x1e00dd06d833813a066), (1350,0x7083781b60d60680320140098), (1351,0xcf06482b4140091), (1353,0xf10678280132091), (1354,0x1dace060f206782c0102061), (1355,0x6782c0132091), (1356,0x38185c01e40f004001c80dc06402800c005a029), (1357,0x1dace8470308003701b60bc03881b40c802d), (1358,0x6782a4132091), (1359,0xe8470303f81bc0c804f), (1360,0x8003fc1e40e106b833c162060), (1361,0x6782c013a091), (1362,0x19e0b0057024405c021), (1363,0x3c81c20cf0588280132060), (1364,0x4001e40e10678280132060), (1365,0x79038419e09c030008403c005), (1366,0x1e40e106782c414009d), (1367,0x79038419e0a004f82740c001e), (1368,0x70833c14009f04e82440c001e), (1369,0x7423819bb809c005), (1371,0xba00f20678184042005), (1374,0x79033418e0b0056828013a09a046022c08e01c), (1375,0x79031c15a09d048811c038010), (1377,0x10007903c41dc0cd06382c0122070), (1383,0x79033814006000f0070030005), (1384,0x1c0c1d40e6037819009e02f), (1387,0x3841a20c9), (1388,0x38183a81cc07f037819008e02f), (1391,0x1c0c1e40d606701a809c005), (1394,0x17402000f2078834018e0be05e02ec1600ac04e02400e003a01800b4040005), (1396,0x76b08003c81d80dc06382ec0f8047), (1397,0x34019e0c90500244058028), (1399,0x3b584001e40db06782f8102061), (1404,0x10106782b4122010), (1411,0x8003e41e20ee075833c160070), (1412,0x4001fe0fd07883781ae0cf), (1413,0x10007903c41dc0cf0580280122010), (1414,0xee06f035c19e0b0050024402000c), (1419,0x2000ff07d83c819e0bb), (1421,0xe847030a083f810007f03d81b80c805e01f00c005e00e), (1422,0x1fa0f207083781a00a0), (1425,0x3b51cfc1fa0f206782c00e4070), (1428,0x18802000fe079038019e0b004f027013004f01e80bc040005), (1429,0x74236285f825c0fe07901b80c806102d015809e03e01800bc03e00e), (1430,0x7d03c81e20eb06783341940aa), (1431,0x15c005), (1432,0xce0508180030013)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6210010c2c3c074500158003800560cfe00158291800560a3e001583e8800560a320015829280056095a0015800a8008600520021840b800860042003f834b800fe0d32003f81ed800fe0ce6003f81e8800fe0c82003f8388800fe0c42003f84cd80e8a0053067f0014c0cd400530af10014c129c0053051f0014c1494005304b50014c148c005307c70014c0ec4005303af0014c1b44005306210014c186c005306d50014c235c005306d90014c1a1c005309df0014c1ecc00530b0f0337400860012002180038008615e20021828f80086099e0021825a80086099a002181798008610be002184318008610420021849e80086004200298349800a606ae002981c7800a612f20029833e800a6000a0029857f800a6028200468010c0054004300210014c0bcc005300070014c19fc005303350014c0024005308630014c147c005304b50014c20840053093d0014c01b4005309dd0014c12ac00530d350014c029400530a190014c34f40053057f0014c217c005305250014c1c44005303370014c2bc4005304a70014c12b40053085d0014c216c005308510014c2104005306210014c186c005309650014c0c8c0053079b0014c07f4005300cb0014c0394005306110014c298c0053031f0014c339c00530a5d0014c1be4005306e30014c1a1c005306d90014c1b54005306d70014c1b440053068b0014c20a4005308250014c2a14005309570014c1b2c005307230014c223c005308c90014c003c005306630014c0354005300630014c050c005308110014c00a4007f003f02f7401b60a32006d825a801b613be006d85b7801b61822006d8343801b60cfa006d82f7801b60db2006d827a801b60282006d836a801b6036e006d836882a12004300090010c001c0043051f0010c1464004304b50010c166c00430a430010c0f5c004303b50010c235c00430b6f0010c218c00430d59033e40056000e0015833f80056066a0015828f80056099e0015825a8005609a20015842d8005605e6001584288005605e20015800a800860042006d80368059e0b36016785218059e07ae0167846b8059e1822016784b28059e0bde016780728059e028a0167856e8059e00d60167843880f3a00db00210036c005400db02f10036c001c00db067f0036c0cd400db03370036c2bc400db04cf0036c134400db085d0036c0bcc00db08510036c059c00db06930036c1b7400db06870036c0bac00db08e30036c261400db05bb0036c1b8400db00e50036c13c400db05ef0036c051400db006d01adc01ac06b702e304b340bae096a02eb800380bae15e202eb80b380bae0d2602eb836e80bae0d0e02eb836c80bae0daa02eb836880bae150a02eb836580bae0a3202eb85c180bae13ba02eb825580bae1a6a02eb84dd80bae07a602eb805280bae07aa02eb829280bae0e2202eb801080bae05e202eb833f80bae066a02eb819b80bae0a3e02eb826780bae095a02eb826880bae10ba02eb842d80bae05e602eb842880bae108202eb80fe80bae074602eb82ae80bae161e02eb82ac80bae0dc202eb833e80bae11fa02eb812980bae127a02eb806580bae01ca02eb841180bae119202eb861280bae02f602eb80c680bae00da02eb803580bae1ad602eb84f480bae05c602eb837c80bae0dee02eb84b380bae0b82094c80b3c149402cf071100b3c008402cf031900b3c005402cf000700b3c19fc02cf033500b3c0cdc02cf00a500b3c2bc402cf04a700b3c217402cf085b00b3c0bcc02cf085100b3c210402cf062100b3c186c02cf096500b3c235402cf01fd00b3c032c02cf00e500b3c04a402cf031f00b3c339c02cf08cd00b3c059c05d709dd0175c12ac05d70a190175c34d405d70a5d0175c1be405d706e30175c35ac05d706870175c051405d7017b0175c072c05d706d90175c04ec05d706d50175c0c5405d7068b0175c201c05d702eb01adc153c06b7055100b540bae0df202eb84ee80bae095602eb805280bae0a3e02eb829280bae0a4602eb842d80bae108202eb833780bae153602eb83128239a02cf04b500b3c147c02cf061b00b3c235c02cf062100b3c0cd402cf052300b3c1f4402cf052500b3c12b402cf0bf100b3c304402cf099b00b3c0efc02cf05ef00b3c1c0402cf014500b3c1c5402cf0d6b037c40086000e0021833f800860a460021828f800860fa20021828c800860a4a002182568008600420167834b8059e0d32016781ed8059e0ce6016781e88059e0c82016783888059e0c42016784cd80e8a0043038d0010c0bac004302f10010c001c0043067f0010c0cd40043051f0010c1464004304cf0010c1494004304ad0010c12d4004304cd0010c148c004304b30010c216c004302f30010c2144004307e30010c2054004308190010c24f40043002100b3c166c02cf0a4300b3c0f5c02cf035b00b3c0e9402cf09df00b3c2dbc02cf0c1100b3c259402cf068700b3c19f402cf00e500b3c059c079b000501e6c2b74079b061701e6c011c079b03cf01e6c22a4079b0073062a40086096a002180038008610320021869e800860afe0021828f80086127a0021840a80086071a002181758008605e20021833f80086066a0021819b8008615e200218267800860a4a0021826880086099a0021842e8008605e600218428800860e220021801080f360d2603cd81e980f361abe03cd81ab80f361a7203cd833e80f360d0e03cd800280f36161e03cd827880f36008e03cd81d180f3600e603cd84c280f360b7603cd803680f3600d603cd807280f3605c609668010c12d4004300070010c206400430d3d0010c15fc004308150010c0e34004302f10010c19fc004303350010c2bc4004304a70010c133c004304ad0010c1344004304cd0010c21740043085b0010c0bcc004308510010c2104004306210010c186c004309650010c0bbc004302af0010c07f4004300cb0010c039400430ce70010c2334004302710010c0a14004303110010c0e6c0043006d0010c01ac00430d6b0010c0b8c0043002101e6c298c0799) (ReplayFast.packedGroup 3 0x3f830d800fe0a4a003f8310800fe0cde003f84ef800fe0d0e003f836c800fe0daa003f8368800fe150a003f8365800fe066a003f846b800fe0a32003f85b7800fe0cfa003f827a800fe1822003f846a800fe0252003f84b2800fe01ca003f83e8800fe095a003f842e800fe10b6003f8179800fe0e22003f80fe800fe0746003f8673800fe0d32003f8345800fe102a003f840d800fe1032003f8464800fe036e003f8393800fe001e003f8032800fe111e06628010c0c5c004300070010c19fc004303350010c147c004305190010c1494004304ad0010c12d4004305230010c0bc4004308170010c208400430b8b0010c04dc004303db0010c19cc004303d10010c24f40043079d0010c1c440043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f3001fc2144007f0841001fc19bc007f0b6f001fc3044007f067d001fc13d4007f003f0031c174400c705d30031c167400c703db0031c0f7c00c70add0031c311c00c7095d0031c206c00c708190031c011c00c703cf0031c0fd400c703a50031c032400c7084b0031c223400c701af0062400fe096a003f828f800fe0a46003f8003800fe0cfe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x965001fc0394007f04b5001fc147c007f061b001fc235c007f0621001fc0cd4007f0519001fc134c007f04cf001fc1494007f04d1001fc1334007f0523001fc216c007f) (ReplayFast.packedGroup 0 0x7f0007001fc19fc007f))))))
def a7 : List (Nat × Nat) := [(10,0x5081780a0013), (16,0xa104f81800be013), (20,0x4f013803c013), (31,0x37819e0a103301900c0013)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21828f800860a320021825a800861706002183498008613ba0021833e80086127a002180828008610320696800bc0294002f0007000bc19fc002f0335000bc0054002f04ef000bc004c002f030d000bc2bc4002f04a7000bc147c002f0519000bc12b4002f04b5000bc1344002f04cd000bc2174002f085b000bc0bcc002f0621000bc186c002f0965000bc2354002f08d7000bc0394002f0129000bc1b84002f06e3000bc096c002f0b6f000bc27fc002f0687000bc290c002f04ab000bc1b64002f01fd000bc012c002f0d35000bc1b54002f0ce7000bc00a4002f0047000bc1b44002f068b000bc2a14002f06cb000bc005c0043010b0010c04c4004308c90010c35ac004308230010c0f04004301e90010c01d4004309570010c09ac0043088f0010c17040043005f0010c0c5404bd0017825a8005e15e2001782538005e000e0017833f8005e066a0017800a8005e09de0017846a8005e0dc6001783438005e0db20017836a8005e0da2001785428005e0d96001783108005e0c360017828c8005e0dc2001785b78005e1486001784ff8005e09560017869a8005e008e001780258005e0052001784228005e10b60017842e8005e12ca001780728005e0252001780fe8005e19ce001783458005e0a460017828f8005e0dde001781868005e099e001782568005e09a2001782668005e05e6001784208005e0d2e0017840a8005e10360017840c8005e04e2001784648005e0e46001784ab8005e050a001780078005e111e001781888005e0cc6001781cd8005e00ca001780378005e004e01b6800ac001c002b067f000ac148c002b051f000ac1f44002b0525000ac12b4002b0851000ac2104002b0015000bc0c5c002f0021000bc1884002f061b000bc005c00c300470030c018400c701fd0031c032c00c707150031c233400c703e90031c19e400c703bf0031c266c0e010061800b80186002a0061818b8018610a200618420801860c2a03f4800bc001c002f067f000bc0084002f0965000bc0394002f08d5000bc186c002f00170030c0c6400c300150030c0c5c00c3051f0030c146400c304d30030c12b400c304d10030c148c00c3085b0030c0bcc00c308510030c210400c307e30030c04c400c300290030c218c00c308210030c316400c3004b0030c167400c30a430030c0f8c00c30add0030c0e5c00c303a50030c34bc00c30b6f0030c266c00c303cf0030c0fc400c306e10030c257400c3084b0030c223400c301af0030c354400c300c900624012e0f36004b833f8012e11aa004b80948012e12ca004b80728012e04b6004b830d8012e0c42004b82918012e0966004b80fe8012e0196004b81058012e009600618135801860b92006182e58018604de006182ca81eb20097020b0025c096c009705230025c12cc0097058f0025c16440097026f0025c17340f59004784288011e10820047837c8011e0c2a004780fe8011e0c2200ca8010c005c004300150010c0c5c004300070010c19fc004303350010c0cdc00430af10010c147c004305190010c1494004304b50010c148c004304b30010c2144004308410010c2e0c004306930010c0f4c004303d70010c2774004307110010c12ac00430d350010c0084008f01fd0023c0e8c008f0b0f0023c1b84008f067d0023c23f4008f02530023c24f4008f06ef0023c0394008f08230023c2084008f02070023c0974008f00290023c04c4008f06f90023c0b3c008f026f0023c18f4008f02130023c172c008f02b90023c0794008f02e300f740086000e002181eb800860a32002185c18008613ba00218255800861a6a0021800b80086002a0021818b800860cfe0021819b800860b7a002182dd80086007e002180988008600520021842f8008610c60020801fc2144007f0841001fc0b640df10021800380086014a002181ea8008606ae002183f2800860cfe0021819a8008615e2002183498008611c6002183708008609e20021827a800860a32002185c18008613ba002182558008607a6002182928008607ae00218388800860b5e002181d680086066e002182de800860b6e0021812c800860b7e002184c280086096a0021836e800860d0e0021836c800860daa0021836880086150a0021869a80086002e002180048008606320021842e8008605e600218420800860fc60021862c800861a8e002180db8008615ea002185818008602ee0021851e800860ac60c5e800bc0054002f0007000bc19fc002f0335000bc0cdc002f00a5000bc2bc4002f051f000bc133c002f0525000bc12d4002f04cd000bc2174002f02f3000bc2144002f0021000bc00a4002f003f000bc0f54002f0693000bc0f4c002f03d7000bc357c002f03d1000bc2cc4002f0711000bc2054002f081b000bc2064002f0357000bc24f4002f07e5000bc19f4002f0b0f000bc13d4002f04f1000bc0e8c002f0047000bc012c002f002b000bc0b8c002f00170030c17c40791003f8003800fe0cfe003f819b800fe014a003f828f800fe0a32003f8291800fe10ba003f842d800fe0c42003f84b2800fe11aa003f8072800fe0252003f801f801860a9e006182a8801860aaa006185f88018607c6006181f0801860ce60061815a8018603fa0061840a801861032006181f48018619ce006181ac8018607420061842c801860786006183f280186001e006184478018602d6006180bf8023a007f0007001fc19fc007f08d5001fc04a4007f0965001fc0394007f0621001fc0054007f0317001fc0cd4007f0337001fc0294007f0af1001fc129c007f051f001fc12b4007f04b5001fc1344007f04cd001fc148c007f085d001fc216c007f02f3001fc00fc00c3055d0030c2c3c00c305590030c266c00c300130030c1b8c00c309dd0030c290c00c302b50030c19e400c306870030c1a5c00c301fd0030c216400c306d90030c205400c308190030c339c00c306d50030c1a2c00c306d10030c201c00c30a850030c255c00c3016d0030c1b2c00c3088f0030c05e400c308c90030c003c00c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f30004c148c001304d10004c1494001304cf0004c14640013051f0004c2bc4001304a70004c0294001300070004c19fc001303370004c0cd4001300150004c13bc001300130004c0084001306210004c186c001309650004c2354001300170004c0394001301290004c1b84001306e30004c0c5c001306190004c2dbc001309ff0004c1a1c00130a430004c0ad4001304ab0004c1b64001301fd0004c0c8c001302ef0004c34d4001306d50004c339c00130a630004c00a4001306970004c1be40013068b0004c1b5c001300090013c35ac004f08070013c0594004f017b0013c26cc004f062b0013c157c0cdd0021805280086000e0021833f80086066a0021800a8008609de002180098008615e2) (ReplayFast.packedGroup 2 0x15846a800560252001581858005612ca001580728005605be0015819b8005604ca00158310800560c32001582ce800560b5a001582d38005603fa001584e18005614c600158542800561a1600158365800561192001580f4800561972001582e38097a0013085d0004c216c0013))))
def a8 : List (Nat × Nat) := [(4,0x142013), (10,0x7032e8071c1be0db068033c142010), (31,0xed60f6077037814207e), (35,0x1dac1cc0de06b033c14207e), (37,0x1e40de067827c09c013)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f30037c214400df08410037c166c00df05d10037c174c00df05b10037c16cc00df00210037c2ae400df03ef0037c217c00df08210037c31fc00df00170037c255c00df08430037c040400df01070037c042c00df0a890037c19f400df070f0037c2dbc00df02bb0037c14b400df05290037c264c00df02a70037c050c00df08a702304003e13ce000f818b8003e10b6000f8007801be0cfe006f83db801be1496006f8080801be01ee006f8030801be10be006f8410801be0646006f813d801be042e006f813e801be0be6006f8524801be0dde006f84af801be18fe006f8091801be1096006f8421823ea00c303190030c272c00c300610037c166c00410061830c8018601d200618397801860d4200618352801860d520061807f80186020200618525801860f6e006181338018601ce0061813480186061a006184e580186062e0061842e8018605e600618428801861082006183f180186059a006184e1801861a6a0061850c801860df20061854a801861aaa0061850780186123a006181fc8018605760061837b8018600c2006f82d1801be0b42006f8047801be1a16006f803780356094e00d584ec803560d0e00d5836c803560e3e00d5836a803560dae00d58368803560da600d5834580356101a00d58542803561a5600d58407803560d9600d5845980356119200d5806e8035610c200d5840880356100a07228047c2174011f08510047c2104011f09bf0047c31cc011f05b900fe401be10ba006f869a801be152a006f82cc801be011e006f8420801be0dee006f837c801be0642006f8032801be16c6006f80d4801be0e5a006f839d801be0d7e006f8052801be05da006f8090801be1432006f848e801be141e006f842d801be10a2006f83f1801be00de00d58565803560b8e00d580fe80356015e00d582dc803560b2600d58329803560e9600d58359803560ed600d5803680356036a00d580ee8035615ce0aec8032c217400cb08410032c286400cb091d0032c0c7400cb0d350032c2a5400cb02f30032c145c00cb04e70032c014c00cb0065006ac1c4401ab031b006ac2c1c07dd00a580d480296024200a583c6802960f1e0ae08047c170c0bb1006f82cc801be0642006f869a801be0dee006f842e801be1082006f850c801be123a006f8507801be152a006f837c801be05e6006f8428801be0fc6006f80378023e03fa008f83078023e015e008f818d8023e0b72008f82c98023e00a6008f83298023e16c6008f80d48023e0242008f83968023e0e76008f835f8023e0e96008f83598023e0ed6008f80368023e036a008f80ee8023e15ce0aec8037c0c8400df0d350037c1bdc00df085d0037c210400df0a190037c247400df031d0037c2a5400df06f90037c0c6400df02f30037c0fcc00df0b070037c170c00df0d310037c019400df0b630037c06a400df01210037c1cb400df073b0037c1afc00df074b0037c1acc00df076b0037c01b400df01b50037c077400df0a230037c2b9c16b9006d842e801b61102006d857181d3a00cb0d350032c1a7400cb06f90032c149c00cb052b0032c264c00cb00530032c069400cb018f00d040186061a0061842e801861082006184e58018601fe0061850c80186057600618190801861a6a006181fc801860dee0061848e80186063a0061850780186152a00618166801860df2006184e18018601ee006180748018613ce0061830c80186062e0061842d8018605e60061842880186019600618189801860b5a0061803080196025200658057801960f3e006584df801960b8e0065834e801960cae00658031801960d0e006583d980196094e006585b080196181e00658293801960a56006584c980196031e006580d28068200c708410031c283c00c7085d0031c214400c706d90031c1c7c00c7068f0031c1b5400c706d70031c06ac00c7068b0031c20340cbd006181868018610ba006184208018601fe0061850c80186057600618190801861a6a006181fc801860dee0061848e80186063a00618507801861aaa0061854a801860df2006184e1801860f6e00618074801860012006181798018610a2006183f1801860afe006186a78018600460061834e801860636006182da801860b72006186398018600a6006185b080186094e006184ec801860d0e0061836c801860e3e0061836a801860dae00618368801860da60061834580186101a006184b5801860ffa0061840780186115600618631801860db6006181748194a00a70d350029c1bdc00a706f90029c14a400a705170029c139c00a709930029c1c4400a701d70029c06fc00a703c70029c069c15c1000f84f38003e062e000f80048003e10ba000f81798003e066a000f83108003e0c36000f84b28003e11aa000f80728003e0252000f816f8003e0616000f80078014e0d0e005383d98014e094e005385b08014e0a2a005382748014e0a2e005382738014e0dde005383378014e0b3a0053813d8014e04f2005382a38014e131e005382ae8014e0abe0053869a8014e0cf2005382f48014e152a005385c68014e1326005380eb8224a001f09650007c0394001f02df0007c2354001f01290007c0cdc001f02650007c186c001f03190007c0c34001f09cb0007c1864001f085d0007c216c001f02f30007c2144001f08410007c1b64001f06d50007c1b44001f00150007c042c001f00270007c1674001f09e30007c2b74001f00210007c1bbc001f02bb0007c1a3c001f08210007c085c001f03210007c0a94001f02a70007c165c001f09570007c31f4001f068b0007c0794001f088f0007c0494001f00530007c202c001f000f0030c0bec0c910027846a8009e0252002783108009e10ba002784208009e03fa002781f982862004303170010c2144004308410010c1744004305d30010c167400430ab9013f400560c36001584e580056062e001580048005610a20015842080056002a00218065800860ba2002182e980086002e0021855c8008610be027e800bc0db4002f0393000bc2a140d95) (ReplayFast.packedGroup 3 0x6183a1801860e8e00618353801860aaa0061839b80186097e067a8013c270c004f0b7b0013c1b34004f051d0013c1c44004f030f0013c032c004f030d0013c0024004f03350013c1884004f09650013c2354004f00270030c179c00c301fd0030c0e8c00c300e50030c04a400c301050030c042c00c304eb0030c0b7c00c30a1f0030c0e7c00c301e90030c32e400c305c7012f4003e0632000f81868003e1396000f80078018613be00618343801860db20061836a801860da20061803780186064600618030803560cfe00d5800a80356021600268037c277c00df06870037c1b6400df06d50037c1b4400df0bf10037c12a400df09e70037c0c6400df030d0037c0c5c00df00090037c217400df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61828980186061e006180048018610b6006183f1801860b5e006181f980186160e00618094801860d3a006182eb801860b12006182c280186032200618086801860e66006180f9801860e7600618170801860cca0061835f8018605be006182ba801860d72006186a48018614e2006183bb801860ed600618036801860eba00618688801860d56) (ReplayFast.packedGroup 1 0x6184118018610c20061842e8018610820061848e80186011e00618685801860d4200618352801860d5200618507801861aaa00618334801860df2))))
def a9 : List (Nat × Nat) := [(7,0x1c0c1be0cf05081840ac051), (10,0x7032e8071c1c00df068033c142010), (11,0x5d00798240024010), (16,0x3cc1dc0e006f835814209e), (19,0x381871c1e40dc067832814209a04701840ae051), (41,0x38183f81f80f204001b80d806603081780aa020), (48,0xed62d307f03c81e20ee075834019e0ca063028413c09104702000e006e030815c09804a0240118044010), (49,0x19201fc0f2078833c1740ae05082000fe07d02f013c04400e), (50,0x70307f03f01e40ee06782840e006e03601840bc055), (54,0x1ee0d2c14203d), (55,0x3819b101e60ee06f82840c2051), (71,0x7903c41dc0e906802bc14208e), (82,0xfe07e036810007f03e81b80d806102f016c09401a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa584028067a0127085d0049c2104012708430049c1fb4012704870049c0fe40911006f828b801be13a20b6e8006c16bc001b06ff0006c0024001b03230006c1b64001b06d50006c1b44001b096b0006c0b34001b09cb0006c1864001b03170006c2174001b006f0006c1c04001b0a2f0006c0efc001b05430006c2a14001b06cb0006c2324001b08230006c0034012700930052c210c014b07ed0052c1be4014b0b2304a14024e0db20093836b8024e0daa009383688024e1046009384ab8024e0a86009385428024e10c2009383918024e0012009383658024e077a009382a88024e0e26009381918024e12d6009381668024e062e0093842e8024e108200938049802960df200a584bf80296164600a586aa80296141e00a5834f802960da600a5834580296101e00a58402802960ff60c788049c1b64012706d50049c1b44012705430049c2a14012706cb0049c1554012705510049c0024012703230049c25ac012702cd0049c0c5c012708410049c024c014b00a5006ac1a2c01ab0a0f038c400360db2000d836a800360da2000d84ab800360012000d82a180036150a000d836580036077a000d82a88003610ba000d8428800361082000d817f80036137e000d848f80036124a000d852f80036047a000d8233800360da6000d8072800360d06000d817d80036135e000d83fc800361312000d800681872014b00090052c0c8c014b06d90052c1b54014b06d10052c25ac014b08450052c150c014b0a850052c1b2c014b0bf10052c1554014b05510052c099c014b02cd0052c272c014b03170052c0bcc014b08410052c1b5c014b00930052c1a2c014b0a0f0052c029401ab0af3006ac072c01ab0b19006ac27ec0c8100a585f880296062e00a5842d8029605e600a5842080296065a00a5805280356139a00d580d5803560dce00d584a0803560b4e00d5815180b4a014b0bf10052c1544014b03170052c216c014b08510052c1a3c014b022f0052c092c014b06050052c0bb4014b05ad0052c2504014b00a503734024e0db20093836b8024e108a009380048024e077a0093842d8024e05e6009384288024e05fa009384478024e101a0093863c8024e1a86009385298024e106a009384198024e065a009382f48024e0d1a0093836d8024e0062009384c68024e012a009380538024e019a00938049803560cb600d586388035605f600d5811f8093a00df06d90037c1b5400df085d0037c216c00df02f30037c214400df08410037c1c5400df07170037c1be400df0d550037c283c00df03f90037c0aec00df09bf0037c2c1c00df08430037c211400df06d30037c1a2c00df06f70037c170c00df05c70037c1b5c00df069d0037c1fe400df080f0037c1ff400df08910037c279400df02ed0037c092c0d1d002785b38009e094e002780048009e10ba0027842d8009e10a2002784208009e0cfe002784f88009e066a002783108009e0c36002784b28009e11aa002780fe8009e0196002780728009e0252002783718009e19ce002781898009e14c6002783438009e1a160027836c8009e0daa0027836b8009e0da2002783458009e101a002784b58009e07ce002784b38009e00de002784e88009e0c82002782988009e14ae002783658009e150a002782a18009e077e002783808009e0e2a00278013803560df200d585778035602ca00d580e180356039a06288037c342c00df00090037c259400df03e70037c235400df01290037c0c2c00df00e50037c0b7c00df06210037c07f400df031f0037c1b8400df061b0037c032c00df03350037c0bcc00df08510037c210400df0bf10037c2dbc00df03bf0037c145c00df07010037c1c5400df06f90037c2bbc00df09930037c051c00df00270037c059400df06290037c299400df04c3069f4009e11aa002780948009e0c42002780fe8009e10ba002784208009e07e60716800ac279c002b0647000ac291c002b0977000ac2eb40cf9000f84f38003e0632000f81868003e1396000f80048003e10ba000f842d8003e10a2000f84208003e0fc6000f800780056061e0015828980056004e001582e8800560ba600158037800560042001583e98005615720015842f8005610420015810c80056094e0015863f800560c2e001584218005600c20015833f80056066a001584b28005611aa001584e4800560a6200158072800560252001583438005615ba00158185800560db20015834780056115200158524800560daa00158446800560da20015800a80356021600d584f180356057600d5819080356054a00d5863e80356035600d58093803560ca200d580ee806d200c301010030c276400c300170030c1a1c00c306d10030c1b640da9002780078009e061e002784f38009e061a002784e58009e0c320027818b8009e00120027842e8009e05e6002784208009e0646002781668009e13860027869a8009e0196002785bd8009e0df20027854a8009e0b5a002782d38009e0b52002783668009e004e0061833f8018604d2006180738018601d2006183db801861496006180808018601fe0061807b801861432006186aa80186141e0061848e80186011e006186858018600c200d5846480356073e00d5857e803560d9600d585428035616ca00d583688035616ea00d585b98035616fe00d583fc803560c7200d5805380356039a00d58626803560a6601c28030c217400c308410030c247400c3008f0030c342c00c3072f0030c1a8400c306a50030c1aa400c302bb0030c0c8400c30a0f0030c355400c306690030c0fe400c306f90030c144c00c3030f0030c0c6400c300090030c216c00c307e30030c218400c30061006ac07f401ab00af006ac0a2401ab028b006ac16d401ab0597006ac316c01ab069d006ac293c01ab0191006ac043401ab02dd006ac1ccc01ab0667006ac1cec01ab02db006ac1afc01ab06b9006ac1ddc01ab076b006ac01b401ab075d006ac344401ab06ab006ac1d0c01ab06a7006ac1d0401ab0555006ac1a8c01ab067b006ac13140e61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd585428035610c200d58391803560e2600d580048035612d600d5842e8035605e600d5842880356108200d5818780356006a00d5806a804160df2010584bf804161646010586aa80416141e010584df80416160e0105834f804160da601058345804160dae0105837e80416101e01058402804160ff601058413804160fe60c62806ac211419f100a5828a802960a2606408049c0024012706cb0049c0ef4012706d10049c25ac012702f30049c2d4401270b6f0049c024c014b09930052c0514014b01a50052c029401ab0845006ac314401ab0069006ac00c401ab09890342402960a5600a582938029610ba00a5842080296090e00a586aa80296123a00a58583802960da600a5818e802960dfa) (ReplayFast.packedGroup 2 0x20b07130082c1b54020b085d0082c0bcc020b08510082c2104020b06f90082c25fc020b0b230082c3554020b0a0f0082c26fc020b069f0082c1b4c020b068b0082c1b5c020b07ed0082c203c020b08050082c1fec020b08270448403560daa00d58368803560a8e))))
def a10 : List (Nat × Nat) := [(6,0xddc6ed32403c81d60df068033c14207203801b80cc061027812802000e), (7,0xe060df06782840c2051), (10,0x37703cc0c2051), (19,0x37703f81e40ee067828413c08e030817809c048), (48,0x1a701e6090030814409e012), (55,0x1bb8d36073), (73,0x1da4d8869b2fc16981fc0f207703ac1a00cf0508278138070030817803200e), (82,0x1bb8d8a055), (106,0x73f3771b14c400fe07903b81d60d0067828413c09104701c80e006703081780ae00e), (130,0x1cfcc400fe07903ac1a00cf050824411c07e03901c00c205e00f806803200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8186800361396000d830c80036062e000d80048003610ba000d842d8003610a2000d8420800360fc6000d84f380036001e000d82558003616ce000d825380036002a000d819180036059a000d80138003604d2000d80738003601d2000d8133800360f6e000d85258003612ee000d80808003601fe000d807b8003613b2000d8397800360e72000d8609800360d0e000d8350800360d86000d836c800360d4a000d835e800360daa000d835b800360da2000d83b8800360d9e000d84b5800360d9a000d803780036001a005980fe80166063600598049801660e260059802c802b6150a00ad826a802b609ae00ad82a1802b60a9600ad8321802b612aa00ad81df802b6073e00ad83e5802b610c200ad8411802b60e2a00ad838b802b600be00ad8392802b612ae00ad837c802b61aaa00ad8507802b6123a00ad8445802b6108a00ad8369802b60d1600ad8334802b60b7200ad83b2802b6100a00ad83fc802b60e9200ad83ad81d4a012706f10049c1c140127054101df401660db20059836a801660da200598004801660d96005981c9801661046005984ab8016610c20059839180166077a005981918016612d6005981668016613960059830c80166062e0059842e8016610820059802c8024e12fe009386aa8024e141e0093848e8024e07f20093815d8024e0da6009383458024e011e0093834f8024e0642009384028024e111e009383fc8024e0dae009383f6831e200b306d9002cc1b5400b306d1002cc002400b306cb002cc0e4c00b30823002cc255c00b30861002cc1c8c00b303bd002cc255400b30317002cc186400b309cb002cc0c8c00b302cd002cc009c00b3000d002cc07f400b3096b002cc099c00b30269002cc0c6400b302f3002cc210400b30843002cc211400b306c9002cc1cf400b306c1002cc1aec00b306b5002cc1dbc00b300ad002cc02cc00b30105002cc190400b30b19002cc035400b30145002cc04f400b30127002cc024c00b306d9002cc1b5400b306d1002cc002400b306cb002cc0e4c00b30823002cc255c00b30843002cc0c5c00b302f3002cc218400b30723002cc02cc00b30319002cc0c8c00b3096b002cc211400b303bd002cc041400b30641002cc2c6400b30145002cc04f400b30127002cc1b9c00b305ab002cc304c00b300b7002cc0164020f09410083c1274020f06f101df40416108a010584218041616a2010585b78041613260105862880416028a010580188041600d2010584c481a1201ab0845006ac0c3c01ab0035006ac2c6401ab019103c2402de186600b7824d802de0de203be8059c149c0167010f0059c190416dd0059819780166001200598191801660db20059836a801660da2005984b580166108a00598421801660d96005981c9801661046005984ab8016610c2005983918016603fa0059830c801660e5e0059813480166059a0059818c8016613960059818b8016610ba0059842d8016610a200598420801660fc6005981958016600b200b3805b802ce0ec600b38082802ce058200b38162802ce0b3e00b3815e802ce019600b38276802ce0d1a00b382d3802ce106a00b38017802ce05a600b383ac802ce0e6a00b38357802ce0d4e00b38355802ce0ea200b38188802ce064200b383f1802ce108200b38195802ce058200b382cf802ce001200b381c9802ce10c200b3830c802ce10ba00b3859b802ce0b0e00b382bf802ce016600d5806a8041e03e60107811b8041e09760744806ac002401ab0393006ac218401ab07e3006ac210401ab032b006ac0b0401ab059f006ac2cdc01ab0587006ac1b5401ab09cb006ac186401ab085d006ac214401ab0d4b006ac0354020f02350083c1b4c020f07fb01e540416108a0105819480416057e010580e1804160db6010580e58348201ab032b006ac002401ab0393006ac218401ab031b006ac272c01ab0619006ac210401ab07e3006ac0b0401ab0287006ac167c01ab0b37006ac161c01ab0225006ac352c01ab01e70072402de065600b78004802de0db200b7836a802de0da200b784b5802de108a00b784ab802de063200b7842e802de05e600b78420802de0fc600b78440802de111a00b7841b802de111e00b78346802de18c200b7815e802de165200b78637802de058a00b781948224a00b30009002cc1b5400b306d1002cc25ac00b30319002cc217400b302f3002cc214400b3028f002cc16e400b306d3002cc31cc00b30805002cc342c00b306d7002cc1fec00b30929002cc264c00b30b6f002cc190400b30035002cc043c00b30b19002cc318c00b3013d002cc01cc00b300590022402b6001200ad8191802b60db200ad836a802b60da200ad84b5802b6108a00ad8421802b603fa00ad818d802b600de00ad8166802b6063200ad818b802b605e600ad8428802b6108200ad83f1802b60a2a00ad828d802b6024600ad8028802b6126200ad85b7802b60dda00ad8481802b600d200ad809e802b60b3e00ad82d1802b60b4200ad80d6802b6035200ad803a802b6016e00ad808b802b60e0a00ad82fd802b60f5200ad82a9802b60aaa00ad8049802b60e3200ad8619802b6128200ad857a802b6058600ad8147802b60b7200ad815e802b60da600ad8665802b60d1a00ad841b802b6005e00ac8049c2174012708410049c2474012703f90049c0a240df5005f842e8017e1082005f838a8017e0e2e005f81fc81bda001b006f0006c0024001b03230006c1b64001b06d50006c1b44001b096b0006c304c001b02cd0006c272c001b06190006c0c5c001b02f30006c2144001b07e30006c003400bf0547002fc14fc00bf0a85002fc0efc00bf06cb002fc1bc400bf0393002fc1c4c00bf0861002fc208c00bf0723002fc255c00bf0093002fc035400bf0641002fc1bb400bf0123002fc014400bf05a3002fc168400bf0105002fc210c00bf0845002fc273400bf0069002fc1a3c00bf0075002fc072c00bf0893002fc065c00bf06db002fc181c00bf023f002fc1a3400bf0837002fc00bc00bd) (ReplayFast.packedGroup 3 0xd43002cc31bc00b301a9002cc070c00b3051103204009e0fe20027842e8009e10820027850c8009e123a0027869a8009e05e6002786ae8009e03fa002781d18009e160e0027834e8009e11ee002783fe8009e03a608108007c342c001f09bb0007c245c001f07f10007c2104001f0a0f0007c270c001f00090007c2174001f085b0007c0bcc001f08510007c1b64001f071f0007c018c001f06d50007c1b5c001f03050007c1b44001f06d30007c1a2c001f07fb0007c1ebc001f0a850007c203c001f06cb0007c0ef4001f0d430007c31bc001f06390007c0cb4001f01c30007c029c001f00dd0007c3134001f00690007c2044001f00b90007c0bb4001f08010007c1b6c001f024d0007c08fc0d19))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x59850c80166123a00598507801661aaa0059869a801660d2e00598037801660e22005981798016600b20093822e8024e08a6009384078009a00b30845002cc1fc400b3) (ReplayFast.packedGroup 0 0x598609801660d32005984dd80166122e00598422801661a160059842e801661082))))
def a11 : List (Nat × Nat) := [(6,0xdf06782840c2051), (7,0x70332403f81e40f1070033c15c0a805082780fa06e030017809e00e), (19,0x3a11c0c1fc0f2077033c14207f03e81c00c805e01f00f0060029), (44,0x1b14d3657e07f03c81dc0e006782b814207d03801b80c806002f00c003e00e), (47,0x3a083c81a00cf05081f00e4070), (89,0xddc69b03081680b2019), (91,0xdda0f807903c00f0070), (106,0x7f03c81780b0057023007c03200e), (130,0x6c434d9698aa809e04e01fc0c205e010007c03200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6384078018e0fe6006383fe8018e0c460063806e8204200bb02ef002ec003400bb00f7002ec191400bb03bb002ec1bc400bb0317002ec186400bb09cb002ec0c3400bb0323002ec0b3400bb00e9002ec1edc00bb06dd002ec1a1c00bb00f9002ec003c00bb0699002ec27bc00bb0713002ec002400bb06d9002ec1b5400bb06d1002ec25ac00bb0677002ec217400bb0841002ec1b8400bb067d002ec142400bb005d0031c1be400c709830031c112c00c7037b0031c2c8c00c70d550031c283c00c7091d0031c1e7c00c70a850031c218400c704990031c116400c704650031c023c00c706fd0031c1b2c00c707230031c203c00c700930031c11b400c707f30031c1ff400c703bd063c4017601ee005d833e801760a12005d807c801760012005d8191801760dba005d8343801760db2005d836a801760da2005d84b5801760cee005d80748017605de005d800680176061a005d84e5801760c32005d842e8017610a2005d842080176108a005d802e8018e05fe0063848f8018e124a0063811e8018e0d16006383698018e05f6006383fc8018e00c6009580478247200c704450031c0dcc00c708610031c208c00c704030031c106400c7093d0031c315c00c70095058c401760012005d81918017601ee005d836e801760d0e005d836c801760daa005d83688017612d6005d8422801760cfa005d8283801760a16005d8272801760dc2005d807c801760cee005d83db8017601d2005d817780176001a005d8186801760c32005d842e8017605e6005d836b8017600c6005d8369801761aaa005d82228017606e6005d808580176150a005d8430801761046005d80f1801761102005d8406801760806005d820c80176127a005d80f9801760d16005d858c8017603ce005d803a8017601ca005d84c48017200c700f70031c1b7400c706870031c1b6400c706d70031c0c5c00c706190031c272c00c7030d0031c003400c702ef0031c0b3400c700e90031c1edc00c700090031c0c8c00c706d50031c1b4400c7096b0031c03e400c7000f0031c1a6400c709ef0031c1b8400c7067d0031c142c00c705090031c018c020f08450083c141c020f057f0083c1914020f03bb0083c1bc4020f07130083c19dc020f085d0083c2104020f07fb0083c042c020f0a0f0083c0fe4020f02bb0083c1e7c020f068b0083c02bc020f031f0083c0434020f0107048e404360ff6010d84228043605e6010d81bc804360892010d837d8043610c2010d841180436150a010d8423804360ffa010d839180436127a010d84f2833c2021703170085c216c021702f30085c2144021704450085c0dcc021708610085c208c021704030085c10640217093d0085c237c0217030f0085c2c640217047f0085c032c021700a70085c16ac021705ad0085c027c021702fb05654041e0fe2010781978041e063a010783fd8041e0012010783688041e12d6010784228041e05e6010784208041e141e010781458041e0d16010783808041e101e0107803d8041e14b20107831d8041e014e010780de8041e0fa2010780348041e0a7a01b48031c211400c7057f0031c1b6400c706d50031c217400c7085b0031c0bcc00c708510031c210400c707150031c1c5c00c7005f0031c355400c70a0f0031c247400c703f90031c0aec00c7079f0031c1fc400c706d30031c1a2c00c700af0031c023c00c7069d0031c024c00c7080f0031c170c00c705c70031c1b5c00c707fd0031c28d400c708910031c279400c700630083c0bb40495000f842e8003e1082000f84dd8003e1432000f86aa8003e123a000f81fc8003e011e000f80078253a01f3062f007cc03e40cf900f783db803de01d200f78006803de05de00f7834b803de16ce00f78253803de059a00f78191803de061a00f784e5803de0c3200f7818b803de001200f7842e803de05e600f78428803de108200f78609803de00de00f7834c803de0e2200f784dd803de138600f7848b803de004e00f78508803de020600f7842c803de0d0e00f7836c803de0daa00f78368803de0f5e00f78542803de108a00f78365803de072600f78430803de104600f78391803de12ae00f7802c803de017200f78446803de111e00f78347803de18c200f78594803de1a8600f78637803de065a00f7867f803de01ee0107836d8041e1a42010780bd8041e014e01078315829e201ef06d5007bc1b4401ef0957007bc223c01ef068b007bc20dc01ef068d007bc223401ef085b007bc214401ef0cef007bc08fc01ef02ed007bc16b401ef011f007bc08b4049d00b98428802e60db200b9802c802e60daa00b98368802e6104600b984ab802e6138600b98542802e610c200b98391802e6108a00b9842c802e605e600b9805c803de05fe00f78492803de0da600f78402803de18c600f78448803de006600f78027803de0db600f7868d81a3a017306d9005cc1b54017306d1005cc2a14017306cb005cc211401730859005cc0bcc01730d0b005cc1b5c01730d43005cc31bc01730cff005cc02e401ef0bf1007bc33d4118100b98194802e6108a00b9836c802e60daa00b98368802e605e600b98428802e60fc600b9858d802e614f200b98408802e6014e00b9841a802e6106600b984fc802e6189a00b98346802e60db600b98347802e605d200b9811f8181a00b306d5002cc1fdc00b30825002cc1b4c00b3035d036b4009e18260027834c8009e13760027848b8009e13860027834b8009e00de002783888009e16ce002782538009e10ba002784208009e14320027802f8009e1aaa002785078009e123a002780478009e001e002783438009e13be002784f58009e015a0027805c8009e108a0027802c8009e0d96002785428009e16e6002785ba8009e101e0026805cc304c01730699005cc286401730d55005cc210401730a0f005cc02b4017309bb005cc245c01730697005cc01bc01730711005cc303401730429005cc10ac01730829005cc203c004d00ad8049802b608a200ad84068114a012707fb0049c1fe408b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2e90049c00cc012706e90049c0bdc012706db0049c16840ca5006380948018e00120063836c8018e0daa006383688018e12d60063842e8018e05e6006384208018e1aaa006385078018e123a006381fc8018e1a9e006381f98018e0da6006383458018e011e006380118018e01260063836b8018e0b6a006380318025601b20095808380256012a010b84078042e111e010b81bc8042e1046041c8083c1fc4020f0847037d40366100a00d983fe80366080e00d9843080dda012b0009004ac1b64012b06d5004ac1b44012b096b004ac209c012b06d3004ac0bcc012b0851004ac1f8c012b0c63004ac2044012b02e9004ac0364012b0d2b00404018e104e0063848b8018e09320063837e8018e0e0e) (ReplayFast.packedGroup 2 0x10300090040c1b2c010303bd0040c1b9401030b510040c1b64010306d50040c1b440103096b0040c0c5c010302f30040c2144010307e30040c0be4010308050040c262c010306850040c2624010300690040c01cc010300850040c25ec01030c3f0040c02040127))))
def a12 : List (Nat × Nat) := [(7,0x70332403f81e40ee070034019e0a104f02380e006e030017809e00e), (19,0x34d83f81e40ee070034019e0a104f02380e006e030017809e00e), (44,0x18801e40ee05f02380e2031), (46,0x3c81be0cf050814409e048), (49,0x1da4e2e6480e303f81e40f107703801a00cf064028413c08e03801b80d006002f004001c008), (64,0x6ec32416981be0a104f02700d0058027812407c030014806401c008), (86,0x1c00ae05602a00c0031), (92,0x3a11c0cddc64807f03c81dc0cf050827812208e03f81c40dc05e02780f003e00e), (123,0x1a6c1e40df06782840a204f), (124,0x34d01c40a204f), (131,0x76907e03e010207f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d1007dc002401f7085d007dc216c01f70851007dc03ec021f096b0087c0fec021f04390087c104c021f043d0087c10ec021f06d10087c1fc4021f088b0087c0644021f082f0087c0444021f06d50087c1ccc021f07550087c1b64021f06870087c1b74021f0a470087c12ac021f08eb0087c1cec021f06bf0087c1ae4021f07790087c03ac021f075d0087c1d7c021f07570087c21b40e9d00eb83b3803ae01d60768807dc210401f70851007dc174401f705d3007dc2ae401f700d9007dc002401f702f3007dc211401f700fb0087c12ac021f06470087c277c021f06870087c1b64021f06d50087c1b44021f09570087c042c021f0b190087c01c4021f00a70087c2294021f08a10087c1b4c021f068b0087c0434021f07e90087c2714021f0ac70087c2a14021f06cb01de4043610ba010d8428804360dae010d811d804360fb2010d811180392021703fd0085c2a140e4500fb8422803ee001200fb8179803ee18fa00fb83f8803ee01ce00fb80c8803ee01ee00fb81fe803ee081200fb85bd803ee11d600fb8392803ee038600fb81de803ee039600fb80ea803ee06720c6a807bc039c01ef0845007bc2c6401ef01a3007bc072c01c100e782d98039e0b6200e7834e8039e093e00e7837a80fba01c3082f0070c064401c305db0070c23ac038500d982ce803660b3600d980048036605e600d9800b8036606d200d981b6803660c0200d981be80366070e00d981b08036606c600d981c180366070200d9836880366108a00d985bd803660fe200d9836a803660d9a00d9836c803660bbe00d98343803660dba00d984ef80366148e00d982558036611d600d98031803660dde00d9858c80366032200d980e58070a010301190040c038401a9006383f88018e108a006380288018e0352006380348018e039601c4802ec272c00bb0317002ec002400bb0851002ec210400bb07e3002ec0c3400bb000d002ec017400c705d10031c174c00c70ab90031c018c010308150040c205c0103081b0040c2064010302810040c0a0c010308ef0040c34bc01030081006cc19fc01b300d90073c1b7401cf06770073c1a1c01cf00170073c1b6401cf06d5036840366010200d9833f80366149600d983db8036601d200d98073803660b3a00d982cd80366148e00d9825580366137600d9863f8036618fa00d9837980366020e00d9804a8036600ce00d9826e8036601fa00d9827b8036616de00d981b48036606c200d981b180366070200d984228036601aa00d983778036600a200d980d480366024a0902804ac03a4012b00e7004ac166c012b00fb004ac0da4012b036d004ac0d84012b0381004ac235c012b0111006a4019e0b62006782ce8019e0b36006785248019e00ce009583de80256012a00d983438036612da07c2804ac0024012b06d9004ac1b54012b06d1004ac25ac012b0017004ac024c012b0cc503474024e03560093802782b3200cf0a490033c166c00cf00090033c216c00cf08510033c1f8c00cf05750033c2b7400cf0d490033c019c012706170049c1f4c012704a70049c1ecc012706870049c1b640127068f0049c22a4012706d50049c06ac012706d10049c07140127096b0049c072c136d008182d9802060b62008182cd8020600120081842d8020605e600818428802060fc60081819a8020612ca0081846a8020609de00818072802061a9200818094802060dc20081856e802060c2e0081818580206148e00818524802060956008184dd8020618fe0081863e802060de6008180838020600ce008183e98020616de00818253802060dc600818343802060db2008183478020611520081836d802060daa008183688020612d6008186648020607ce008180408024e150a009382a18024e0a9603b68040c33240103004f0040c31f4010301ab0040c222c0103059d0040c166c010306cb0040c1c8c01030a570040c00cc010306ef0040c01ac010301250040c0334010301bb0040c072c010300c30040c27b41901006784458019e08660067823e8019e009e006780d58350200c7059b0031c1a5c00c700210031c191c00c70a470031c217c00c703750031c19dc00c7067f0031c2eb400c703350031c13bc0cf9005d8006801760c32005d80048017605de005d834b8017616ce005d82538017600ba0063833f8018e13e20063819a8018e0c420063830d8018e12ca0063846a8018e0d32006382778018e03fa006380658018e01ca006384e18018e0dc6006383708018e063e006381898018e14c6006383438018e00de006386858018e0db2006383888018e0daa006383688018e150a006381f38018e0d96006381e38018e14ae00638273819ca00bb02cd002ec0bbc00bb0323002ec003400bb030d002ec272c00bb0619002ec0c5c00bb0009002ec0bcc00bb0851002ec1f8c00bb07dd002ec03a400bb07b7002ec03dc00bb0645002ec1b7400bb0677002ec0eec00bb0687002ec1bc400bb06d9002ec1b5400bb06d1002ec25ac00bb00f9002ec003c00bb0699002ec1b9400bb09ef002ec1c4c00bb005d0031c2d4400c703090031c13e400c704fb0031c13dc00c700630033c111400cf07170033c260c00cf03730033c2a1400cf08450033c218400cf08230033c1b2c00cf04030033c106400cf03bd0033c019c0103087d0040c21fc0103098b0040c1a14010309890040c01a4010300730040c072c010300430040c0104010301c30040c0ba4010300330040c00d40103002f0040c0ca4010306db0040c1f440103068d0040c181c010309cd0040c08fc08fd006780048019e0d96006781de8019e1046006781918019e0db20067836a8019e0da2006784b58019e108a006781848019e0252006783728019e16a20067830c8019e062e006781798019e10a2006780408019e0da6006784928019e0dae006780428019e095e006780188019e1316006780338024e110a009380538024e16420093851581f2a010b085d0042c0bcc010b06850042c17a4010b01df0042c294c010b01f30042c07b40d15) (ReplayFast.packedGroup 3 0x137839f804de0e7a01378396804de0d82013783a6804de0a6e013780d8804de0cc20137852082362026306d90098c1b540263085d0098c2144026306d70098c043402630c730098c1a2c026302210098c2284026306db0098c01c41a41012182d8804860b3a012182e9804860b360121836e8048613be012183e180486148e012183778048609be012182558048618fa012184758048603520121839681cea021f06ad0087c2174021f085b0087c2144021f07e30087c043c0243074f0090c21b40243087f0090c1d7c0ea9010f842d8043e0eba010f84288043e0fc6010f83588043e0eae010f843581d7a01f7072f007dc1a8401f706a5007dc1aa401f706ad007dc210401f707e3007dc34bc01f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6a9009ec043c027b00eb009ec1de4027b085b009ec2144027b0841009ec1f8c027b06c9009ec1b1c027b06c3009ec1af4027b077d009ec04dc027b09fd009ec05a4027b00ed009ec1db4027b0131009ec1d84027b06d3009ec20140ead01378420804de0d920137835c804de0d7e01378193804de0b9e013782e9804de0b3601378004804de0e76) (ReplayFast.packedGroup 0 0x27b0845009ec1b64027b06d5009ec1cbc027b06a1009ec1a94027b))))
def a13 : List (Nat × Nat) := [(46,0x6f833c142051), (49,0x3f813c07f03e81b80bc05b010007c03a00e), (51,0xfe07e03cc14209e04e026012008003f81f40dc05e027813009000e), (64,0x7f03c81780ae04f024807c03200e), (66,0x17e0aa80d0067833415c0a9050824411c04f01800bc03e01d008003800c004), (73,0x7f027810007f03e81b80bc04f01d807c03a011), (74,0x3e01e60cf04f026012007f02f014409e04d), (108,0x7f03f01f00f30508278138098048017809e010), (112,0xe0617e0bc03f81f00f304001fc0f205e02b813c07c019), (115,0x38183e01e6078), (117,0x80c3dd067832818c04f), (123,0x38183f81f00f304001fc0bc057027807c03200e), (125,0x7e03cc1dc0d8068033c1940c6050827813809804802380fe05e02b814009e00e), (133,0x2e803cc130018), (134,0x18801dc0ad054828411c02e), (135,0x1ee0d2c14203c), (144,0x19cc95610007e03cc1dc09c04001fc0ac04f), (152,0xc900ee054828411c05e02800f805c01f00e806402200e), (155,0x88e0f3077037019e0a104001b80c0056), (158,0xc9037507983b81b80d8068033c1940c6050823810007f03001780b0056028013c07801f00e806402200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358424800d6066a0035833f800d605e600358420800d6022e003580c9800d60bde00358399800d603ae00358362800d6038600358360800d60c12003584fe800d60d7600358397800d60ef600358350800d60ed600358352800d600da06a88019c2084006708630019c217c006705b30019c16c40067059b0019c00240067085b0019c2104006707e30019c005c0067095f0019c0dc4006703750019c0df4006703610019c0d8c0067036f0019c1b440067084b0019c1f4c006708430019c1b54006704a70019c1b64006706870019c1b7400670a470019c12ac006703ef0019c1bd4006700350019c3164006706e30019c00cc007b0d2f001ec2bfc007b0335001ec0e04007b01d7001ec19fc007b0193001ec23ac03850035836e800d6148e00358255800d61086003582d8800d60b3a003582cd800d605e600358420800d60fc6003582bf800d6061200358641800d611aa0035836f800d60f8600358195800d6022e003580c9800d60cfe00358476800d61342003580eb80382006700090019c005c006706d10019c1b54006706d90019c1a1c006703710019c1f4c006704a70019c0dd4006708430019c0d840067059b0019c2104006707e30019c3164006706e30019c34bc006701150019c2bfc006704f30019c0e04006701a50569400961396002584208009610a2002582e8800960ba60025855c800960b360025802e800960c320025818b8009600120025842d8009605e6002583f18009606320025840a80096102e0025840d80096103200258157800960502002581418009611de0025869780096006a0025833f80096066a002584b28009611aa00258072800961a92002580948009615ba0025830b8009606160025801e80096028600258021800961096002580398009601b20025802780096199200258012800ce06c2003381c1800ce0702003381b7800ce0066006b80d5801ae0326006b8035803ee039601c6806cc212c01b30143006cc109c01b3033d006cc0fec01b3043d006cc10ec01b30431006cc2e3401b30051006cc06ac01b30193006cc1a1401b301c7006cc130401b304c3006cc073c017900258425800960286002583f18009610a2002582cd800961a920025830b800961082002582e8800960ba60025855c80096001200258179800961992002580128036607fa00d9820580366081a00d981ff8036616f600d980d580366032600d9839280366038e00d981de80366039600d984cf81a12004b01430012c1f8c004b08510012c166c004b0d490012c185c004b00510012401ce0b3a007382cd801ce082a007382fb801ce1492007385bd801ce15b600738394801ce077a06848012c1f8c004b08510012c166c004b0d490012c185c004b085b0012c0394004b0add0012c0024004b02f30012c3324004b0033001240146105e00518419811da006704c10019c00cc00a306850028c110400a30b6b0028c0ef400a306d50028c1b2c00a306d105424010e0cfe004382d98010e0bda004385b48010e0d1e004382218010e08fa0043836a8010e0d0e004383e98010e0da2004382538010e150a004383d98010e0d960043856d8010e077a06848012c2114004b030b0012c2174004b02f30012c2104004b088d0012c013c004b006b0012c01cc004b00cd0012c035c004b01cb0012c2044004b07e50012c202c004b00250021c191c008709e30021c12ac008702bb0021c31f4008702a70021c06ac008704690021c32040185002581798009613be00258608800960d0e0025802180096004a0144801ec04a4007b030b001ec10fc007b040f001ec31fc007b0421001ec0e1c007b04a3001ec1204007b047b001ec12ac007b082f001ec21c4007b004f001ec00cc007b0647001ec291c007b006b001ec3044007b06e1001ec01cc007b00050021400d61082003583f1800d6050600358697800d6063200358157800d6050200358477800d610320035840d800d6102e0035840a800d6139600358428800d60ba2003582e9800d61572003582ce800d60b360035802e800d60c320035818b800d600120035842e800d610b600358134800d604ce0035806c800d601a60035801e800d6087e00358252800d6081e0035863f800d6084200358251800d6111600358255800d60fe600358417800d60c8e003584ef800d60d0e00358028800d60dd60035801a803ee01f6010f84388043e12ce010f83478043e0f7a064c807dc0bcc01f701450631401461116005181798014600a200fb8092803ee120200fb8149803ee028a08908069c291401a700190069c109c1719003d8420800f60632003d8157800f611de003d83f1800f61a5e003d80a1800f610a2003d82e8800f60ba6003d855c800f6102a003d840b800f61036003d840c800f601b2003d82ce800f60012003d842e800f610b6003d8397800f60d42003d8352800f60d52003d807d800f600da003d8075800f6021e003d8343800f60db2003d809e800f60daa003d8368800f612d6003d84ab800f60216003d8422800f6028a003d83a7800f6007a00d3806980486111a012183478048615ba012183de8193201a708450069c051401a706d90069c1b5401a7085b0069c0bcc01a708510069c1d8401a706550069c1dd401a701370069c05a401a701310069c1b4c01a708a50069c201401a700d30408400f61032003d840d800f610ba003d83f1800f61a22003d83ab800f60d56003d801e804860d4e0121811c81cd2021f07730087c16c4021f059d0087c166c021f09df0087c1f0c021f01210087c1bbc021f06bf0087c1ae4021f074b0087c1dd4021f07790087c14d4021f04f103b5401b600da010e809ec1cbc027b06a1009ec1a94027b06a9009ec1674027b0009009ec2174027b085b009ec2144027b06d9009ec1b54027b06d1009ec25ac027b0957009ec042c027b0845009ec0514027b074f009ec04f402cb088d00b2c1a3c02cb0add00b2c1ef40c990145836c805160daa014583f4805160ffe0145809881b4a028707f100a1c211c0941) (ReplayFast.packedGroup 3 0x6d9001ec1b04007b06d5001ec1aec007b06d1001ec1dec007b0a85001ec1b2c007b03bd001ec2914007b072f001ec1a84007b06a5001ec1aa4007b006d001ec03ac007b076b001ec1de4007b09fd001ec1ae4007b073b035f4001600a2000584208001610a2000582e8800160ba60005855c8001610ba0005817980016005e0005808b80016006a000582f7800160db600058239800160d0e000583e98001613be00058253800160dc600058002800f60efe003d818e800f602a6003d83058278a005f05d50017c173c005f085b0017c0bcc005f07e30017c1134005f041f0017c039c005f04ab0017c291c005f06e10017c25e4005f0aff0017c0014005f01410017c0104005f002f001ec090c08e1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d80c9800f60cfa003d84b4800f60a36003d8088800f6006e003d834a800f60f0e003d83c5800f601c206988002c0cd4000b067f0002c1744000b059b0002c0024000b08410002c3164000b0005001ec1a5c007b0447001ec11d4007b0493001ec191c007b0a47001ec064c007b09df001ec1b84007b0733001ec1a1c007b0119001ec1b14007b) (ReplayFast.packedGroup 1 0x3d819a800f60cfe003d82ce800f60b36003d834b800f6088e003d823a800f60926003d8523800f61092))))
def a14 : List (Nat × Nat) := [(2,0x1f00f307703801a00cf065032018c0b6050827013009404702000fe05e0280118032011), (18,0xf3070837c19e0a1), (23,0x3e01e60c8050827013009404001e00c205e02800e0032011), (25,0x7f03cc1c00cf05b028413e09a03f81780a0010), (26,0xfe07b03601a00ca063028411c08003f81e40c205e028011806e019), (30,0x1fc0f8079838019e0b604001fc0c005e0240118040019), (33,0x3cc1740860270130074012), (40,0xf807982d8072019), (54,0xf706960a1), (57,0x71c1e609c0430130038012), (105,0x1e609e027804802200f), (161,0xfc07c03cc10207f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4806cc190c01b309b9006cc277c01b30687006cc1b6401b306d5006cc1b4401b30a85006cc1b2c01b30437006cc0d1401b30485006cc2dbc01b30ad5006cc319401b3048f006cc0eec01b30917006cc217401b302f3006cc214401b3004f006cc11b401b303cb006cc01ac01b300e5006cc1a1401b30967006cc00ec0f7d006b842e801ae05e6006b8428801ae0c3e006b8020801ae03fa006b836d801ae0466006b8418801ae1216068e8027c209c009f07b906354010610ba0041842880106044e0c72801ec17bc007b013b001ec25e4007b01230059400960db20025836a800960da2002584ab800960c8600258542800960012002584b58009605e60025842880096136e00258347800960042002584138009610620025836b800961a3606da8010c01a4004307bf0010c26240043003103424001600ba000584e5800160c320005818b800160012000581798001610a200058420800160b36000582e8800160ba60005855c80016004a000580108001610be000584318001610420005800880016000a003d8227800f6068e003d8207800f6092e003d863f800f60842003d81c3800f60946003d8255800f60fea003d808b800f60c8e003d8523800f60bde003d84ef800f6027e003d8343800f60db2003d836a800f60da2003d8542800f60d96003d81de800f615aa003d8522800f6114a003d8450800f6158e003d822d800f608d6003d83f480432000b00250002c272c000b059b0002c0084000b08630002c0044000b07e30002c2144000b02190002c185c000b08210002c2104000b05d10002c174c000b0ab90002c16c4000b059d0002c00bc000b005d0002c0c5c000b00090002c0bcc000b00350002c0014007b0339001ec1004007b03fd001ec1024007b040b001ec1014007b010b001ec0ffc007b07d3001ec2dec007b06d1001ec2124007b0193001ec129c007b0725001ec1b54007b03bd001ec1b64007b0687001ec1b74007b0a47001ec12ac007b0037001ec19fc007b08eb001ec070c007b01d7001ec17bc007b0ab5001ec044c0f85003784b2800de11aa00378342800de15b606e28017c098c005f02610017c0cdc0cfd00058002800be004a002f84e5800be0b36002f8010800be10c6002f8008800be006a002f818b800be00ba002f8420800be10a2002f82e8800be0ba6002f855c800be042e002f83f1800be0432002f830b800be0066002f8410800be14a2002f82d9800be0b62002f830c800be0012002f842d800be006e002f8134800be04a2002f812b800be0cfe002f84f8800be0252002f8072800be0616002f856e800be00e6002f8021800be1096002f8446800be005e003d81a1800f60d2e003d8246800f608ea003d8249800f60d32003d8323800f6148e003d80c9800f61336003d8608800f60cfa003d81db800f609e6003d80d7800f615a6003d80ed8071a005f00110017c0144005f00350017c2104005f08510017c1744005f05d30017c2ae4005f05b30017c16c4005f02f30017c00bc007b0117001ec17bc007b0975001ec075c007b01a5001ec1f94007b07e9001ec1ffc007b080b001ec00f400830b6b0020c11540083010d022f400f611ee003d842e800f61082003d80c9800f615a6003d82ed800f60386003d80e3800f6063a003d81df800f60ad2003d8305800f60e1e070a801bc0014006f0025001bc272c006f059b001bc0084006f0863001bc0044006f07e3001bc2144006f0219001bc185c006f0051001bc00d4006f0317001bc0174006f0841001bc1744006f05d3001bc2ae4006f0217001bc00cc006f0821001bc2944006f02f1001bc1864006f02f3001bc0cdc006f067f001bc099c006f00ed001bc03bc006f072f001bc1a84006f06a5001bc1aa4006f006d001bc03ac006f0037001ec00f40083044d0020c039c008304770020c00bc008304ab0020c21240083057f0020c291c008309790020c1a44008305ef0020c25a4008301d70316400f61082003d8008800f6006a003d8364800f60b9e003d82e9800f60ba2003d82cd800f60012003d842d800f605e6003d808b800f60bde003d859c800f6027e003d83bc800f60d72003d835f800f60e76003d839f800f60e66003d8396800f60aa6003d8295800f60a62003d80c9800f6031e003d83e9800f60882003d820b800f60db6003d8253800f612d2003d833a800f61142003d8343800f60dbe003d823c800f608be003d81548180a006f0035001bc2104006f0851001bc1744006f05d3001bc2ae4006f0327001bc0024006f02f3001bc0d0c006f0697001bc1234006f0447001bc106c006f0475001bc124c006f0647001bc2124006f0193001bc277c006f01c3001bc1a1c006f01c9001bc0734006f06d9001bc2294006f08a1001bc115c006f0463001bc23cc006f010d001bc0bfc006f07e902f040016004a000584e5800160b36000580108001610c60005800880016006a0005818b8001600ba000584208001610a2000582e8800160ba60005855c80016042e000583f18001604320005830b800160066000584108001614a20005830c80016066a0005833f8001604d2000581318001604ce0004801ac210c006b08470249400460b9e001182e8800460b3600118420800460fc60011869780046162200118188800460b0a0b368002c0cd4000b067f0002c2104000b08510002c1744000b05d30002c2ae4000b05b10002c1674000b059b0002c0024000b02f30002c0014002303090008c00f4002300350008c1104002303410008c105c002304770008c1b6c00230b6b0008c045c002306870008c1b54002305ef0008c1b74002307c30008c1b440023013f0008c075c002301a50008c291c0023096d0008c2a14002304ab0008c0044006f06cb001bc0384006f03bd001bc21b411f10035819a800d60cfe003582e8800d60b3600358179800d6006a00378226800de083e00378073800de095600378523800de0cfa003784bc800de11da003784b4800de03320037801b81e22006b0117001ac2ce40069) (ReplayFast.packedGroup 3 0xd982428036616de00d9856a8036618ca00d984ef803660d0e00d9836c80366091e00d981dd80366122e00d981798036610a200d983dc80366117200d9802c803660ff600d984c1803661aaa0458802bc190c00af09b9002bc277c00af0687002bc1b6400af06d5002bc1b4400af0a85002bc1b2c00af0437002bc0d1400af0485002bc2dbc00af0ad5002bc319400af06f9002bc34d400af0699002bc123c00af03bb002bc245c00af02f3002bc036400af07d1002bc256c00af068f002bc038400af0827002bc27d400af0c4d002bc1ee400af00570076c26b401db04c102f440386137200e184ef803860d0e00e1836c80386068a00e1842e8038610a200e1823680386079600e1851d8038600d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9df002bc1a1c00af06d9002bc1b5400af06d1002bc2a1400af06cb002bc10dc00af0345002bc121400af0b6f002bc2b5400af0c65002bc1be400af0d35002bc1a6400af085d002bc0bcc00af0851002bc015c01b300f5006cc036401c3046d0070c0f2c01c300e10076c01ac01db068f0076c1a1401db08710076c260400d100d984dc80366068a) (ReplayFast.packedGroup 0 0xaf0643002bc26e400af))))
def a15 : List (Nat × Nat) := [(2,0x79837c19e0a1), (8,0xf90798380142098), (16,0x2d3155023c09e04e017807c02000f806401c004), (18,0x6482aa04781dc0a104f027012208e02f006401c004), (23,0x37c1a20cf), (26,0xf8079838010207f), (27,0xd386732aa071c19e004), (30,0x37705801c009c04001840bc050011008003a019), (32,0x1dc0b7057828411c087), (39,0xe807172aa053823c09e02f015c0a004f017808003e004), (43,0xaa811e07f03c81dc0e0067828413c08e03f01800bc050), (53,0x1920afc11e07903b819e0af055828411c08702f007c01c004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf10090c1414024305030090c131c0243067d0090c2834024303090090c218418b10119818b80466000a011981668046611620119838a804661396011981918046601f6011980e1804660aae0119818e804660f8a0119819480466065a011981778046600120119842d8046610a201198420804660fc6011983e8804660dd20119833a804661446011982cf804660b46011984a7804660d1e0119857a8046605ae01198195804660326011980cd8046602920119836d80466047e0246808bc3194022f0c67008bc24cc0fa101158321804560db20115836a804560da201158542804560d96011586328045602c601158458804560e220115842c804560386011584de8045610ba011581798045610a20115804f804560f7e01158088804560302011580c58045614f2011581e5804560dae011580358045601ca011583428045614c6011582608045615f603ac8088c058c022308590088c0c94022308e90088c29d402d900e180b180386116200e183888038610b200e1807d80386038600e184de803860d2e00e18179803860dca00e1834c803861a6a00e180708044618ca011180878044602f6011183158027a021f00690087c1efc021f053d0087c14cc0c8100e18372803860d3200e1807d80386086a00e1819d8038201f70009007dc217401f70851007dc211401f7084b007dc212401f70829007dc25ac01f70b870368403b60bea00ed84f5803b6064a00ed8004803b610a200ed80ea803b603b200ed8474803b602da00ed8076803ee078e00fb80ac803ee142600fb83d9803ee18ca00fb831b803ee02aa00fb86a6825aa01db00090076c214401db014f0076c054401db05590076c1ecc01db05050076c22fc01db00f10076c353401db0c6504b54038602c600e1842c80386064a00e1834b8038610a200e1857980386038600e18070803b602da00ed80c5803b601da00fb81e3803ee032a00fb80cb803ee00ea00fb8320803ee148a00fb8632803ee0c6e00fb8511803ee06ce00fb85ae803ee085e00fb868d810b201db018b0076c070c01db00090076c217401db02f30076c214401db01af0076c06b401db056b0076c190401db0c670076c18b401db05310076c25ac01db00f10076c1b4401db063705c34038602c600e1842c80386038600e1819280386001200e1842e8038605e600e18428803860aae00e1853a80386078e00e180b780386035e00e180d6803860ad600e180c5803860c8200e18633803860c5a00e182988038612d600e18078803860da200e1831b82e1a013f0163004fc2164013f0325004fc05ec013f01cb004fc23a4013f0a7500b64009600ae0025834b8009616ce00258253800960c86002580048009610ba002581798009610a2002584368009610fa002580128027e00b2009f83ea8027e0fca009f836c8027e12d6009f85428027e0d0e009f83658027e0dba009f84ef8027e13d6009f82fa8027e0726009f86098027e00de009f84eb8027e10c2009f84118027e0d32009f83888027e02c6009f86328027e0e46009f869a8027e0042009f80798027e0396009f85798027e0386009f803a8027e078e009f80d68027e15f6009f82988190200eb0195003ac157c00eb0ac503204009600ae0025842e80096108200258012801d60db200758343801d60dba00758609801d60d320075850c801d61aaa00758507801d6123a00758047802b2004b08510012c1b54004b0025003ac1b5c00eb091f003ac249400eb068b003ac1fe40da500258321800960da200258542800960d96002580048009612d60025843e8009610da0025817f800960fd2002583fd800961a16002581c9800960da600258430800961046002586aa800960e460025824880096143200258245800960e2e0025834c800960776002583728009613e2002583788009612b2002584ef8009618ca0025838c800960d0e00258012801d6014e00758079801d6039600758579801d603860075803a8027e0f96009f80d68027e15f6009f829881f4200eb09f1003ac0bfc00eb0d0b003ac065400eb08f5003ac14ec0fa1005781798015e10a2005781a28015e086e005784dc8015e091e005782428015e122e005784ef8015e16de005781dd8015e0d0e0057856a8015e0db2005786328015e00ae00758053801d601e60075803a8027e104e009f83dc8027e013e00e1806c8038600b200e183fd80386019a0458806cc1ee401b30827006cc319401b3066b006cc036401c305e90070c28ac01c304c30070c1f2c01c3056f007840366099200d9826580366011600d9846881f2a019b0d5504c14027e05fe009f804f80336190a00cd83fd80336130600cd86aa8116200eb09b9003ac277c00eb0687003ac1b6400eb085d003ac214400eb046d003ac0f2c00eb00750066c1a3c019b0a3b0066c08cc019b00e50066c187c03f9007584dc801d613be00758343801d60db20075836a801d610a200758236801d6123e00758345801d6124a00758369801d60ff20075842e801d607960075817d801d618e60075802b801d601ae00758066801d600ea00d98321803660da200d98542803660d9600d9821b80366068a00d982428036616de00d9856a8036618ca00d9837c803661a6a00d9834c80366091e00d981dd80366122e00d9824a80366001200d9817980366108200d981828036610e200d9840480366007200d98342803660bd200d982ba80366008200d982bb8036600aa00d986138036614d200d9836d80366018600d981bd8036618ee00d986a580366137e00d9840180366104600d981858036605c200d984c180366102200d984ab80366113200d983f580366187a00d9829b8198200730809001cc21c400730305001cc1b64007306d5001cc214400730925001cc1b4c007307f9001cc033400730071001cc190c007306d1001cc2a14007306cb001cc3194007302f3001cc12bc00730683001cc298c007301fd001cc1c1c00730229001cc3434007306db001cc1f4400730803001cc00e401b30c63006cc30f4186d) (ReplayFast.packedGroup 3 0x31801880456097a0115868e8045610c207228070c0c5c01c306190070c272c01c3005d0070c00bc01c300050070c0c8c01c302ef0070c0b3401c300570070c058c01c302670070c216401c303250070c03ec01c300250070c190c01c300090070c0bcc01c308410070c1f8c01c308b10070c26f401c301c30070c0384022b09df008ac2d44022b0bf1008ac1a1c022b03bb008ac1b64022b06d5008ac1b44022b096b008ac2a14022b0c65008ac1b2c022b0115008bc1a64022f0c13008bc045c0233016f008cc05b402330321008cc15940233031d008cc155c023307a5008cc1f2c02330715008cc04640243030f0090c146c024305330090c14c402430af70090c25f4024300710090c03cc0243))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x851008ac22e4022b0c6b008ac0f2c022b06d7008ac1904022b006b008ac26b4022b04c10342400c60c8600318004800c610ba00318179800c610a2003184ef800c616a200318343800c60db20031836a800c60da2003184b5800c6150a00318632800c60f7e0031845c800c60d96003181e5800c60dae00318035800c6123e00318342800c60d16) (ReplayFast.packedGroup 1 0x22b0643008ac1b64022b06d5008ac1b44022b0a85008ac1b2c022b02f3008ac0024022b096b008ac3194022b07bf008ac2174022b))))
def a16 : List (Nat × Nat) := [(18,0xaa80fe07903b81c00d0067828413c08e03001780a0031), (24,0x6c42aa04b823c11007903b819e0a104f02380dc05e028013c07c030), (28,0x1d00e2e6ec34d1920aa811f079038019e0af053828413c08e02f013c07602d015007c00e004), (43,0xaa80fe07903b81c00d0067828413c08e03f01800bc050), (58,0x1bb8d8a14e03f81ec0ee06e033814009e00e), (79,0x3a11c0c23e0fe03f81c40c805e028013c07c030), (102,0x3f81e40cf05482840fc070), (108,0x1d00e2e5540a704b813c05e028013c06002f015808003e004), (112,0x2aa05f81be0cf05081c40c004f), (118,0x1d08e0669c33995502fe0fe079033c14209e04702000e206e02f014009e030), (125,0x1dc0cf05082780fe03f), (135,0x1bb8d8a11e04f01ec0ee05e01f008003e00e), (136,0x74238185f82e00fe03f81c40c805e028013c07c030), (138,0x3771b14c905540a704b823c0f2077033c14209e04701b80bc05002780f8060004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3250038c190c00e30b650038c1b2c00e306d10038c210c00e300fb0038c0bcc00e306130038c291400e306370038c2fac00e303930038c303400e30d4d0038c20ac00e307270038c218400e3023d0038c2dcc00e3088f0038c1c8c00e302fb0038c201400e3089b0038c22b400e300db0038c052c00e301890038c15cc00e30a030038c00f400e30a990255400c60012003184b5800c60da20031836a800c60db200318343800c60dba00318421800c601f600318018801c60956007185b3801c600de00718253801c6147e007182fa801c600e2009d8606802760c6e003a8038c002400e3096b0038c03ec00e3085d0038c214400e302ff0038c247c00e30c730038c08f400e30d4d0038c2dcc00e3008b0038c1c5c00e309590038c01ac00e1008b842e8022e1082008b80478247200e307f90038c0bfc00e308510038c217400e3023d0038c002400e3096b0038c1b4400e306d50038c03ec00e302f30038c1f2c00e307070038c08cc00e30a5f0038c2d7400e300e50038c202400e300410038c2dac00e308030038c065c00e308110038c074c0385006b8004801ae12d6006b8428801ae05fe006b848f801ae16e6006b83fc801ae0da2006b836a801ae10ba006b8179801ae063e006b80fe801ae0c3e006b8114801ae01ca006b85b5801ae0462006b8401801ae16ba006b8404801ae035e08ac801dc00240077096b001dc1b44007706d5001dc1b6400770687001dc2d9c007704a7001dc17d400770a3f001dc1b740077006f001dc277c00770643001dc2d94007706cb001dc210c0077085d001dc0bcc00770851001dc303400770169001dc00e40077003b0035c1f2400d707fb0035c2fac00d703930035c2dd400d707270035c218400d70d550035c1c8c00d707170035c00f400d701d70035c053400d70a1d0035c070c00d700750035c1f2c00d701ad0035c2bec00d705310320400ee02d2003b8421800ee1082003b804e800ee0cb2003b801d801ae16e6006b8507801ae0e2e006b802b801ae0f96006b82b7801ae0ada006b8045801ae143a006b82f4801ae03aa006b8261803c200af0659002bc05a400af009d002bc158400af0a2b002bc18d400af01c3002bc132c00af01d50078400ee117a003b844a800ee0c72003b83e5800ee16ea003b86aa81c5a00730169001cc210c00730147001cc0734007305ef001cc04ec00730a1d001cc070c0073052f001cc14dc0c8100318321800c616ca00318004800c612d600318421800c601f60031842e800c605e600318420800c61a6a0031850c800c61aaa00318507800c6123a003181fc800c616ea003185b9800c6011e0031837b800c60ff200318407800c61a1600318606800c602d20031831b800c60c720031806e800c6028e00318408800c6027600318402800c6024e00318391800c610ca07268012c0014004b02cd0012c0bbc004b03230012c00bc004b005d0012c272c004b06190012c0c5c004b085d0012c2104004b06970012c015c004b00b90012c00c4004b0025001cc1b94007309d1001cc1a6400730711001cc28640073091d001cc023c00730d0b001cc003c00730c65001cc18dc1819000f834b8003e16ce000f82538003e001e00398343800e60dba003984f5800e6153e00268007c2864001f085d0007c2104001f091d0007c023c001f06d90007c003c00730169036b4009601720025802b8009601f600258012800e600120039842e800e605e600398428800e61082003984ef800e616a2003985f8800e60d0e003981dd800e60db20039836a800e60da2003984b5800e600760039817f800e6123e00398639800e6047a00398345800e605f600398035800e601ca00398342800e614c600398118800e603fa00398347800e60b7200398114800e6123a0039836d800e609220039850c800e609060039838b800e6133e0039834c800e616de00388035c217400d708510035c31cc00d702f70035c277c00d706870035c1b6400d706d50035c249400d706d30035c0bfc00d7091f0035c1a2c00d7023d0035c190c00d706d10035c2a1400d706cb0035c02e400d70c650035c2fc400d703bb0035c2d4400d702f30035c210400d7006b0038c187c00e300410038c01c401af00d70070c07f401c306db0070c26fc01c309af0070c200c01c30a190070c120c01c308110070c1a6401c30b6f0070c30dc01c30c3d0070c29fc0fa1003b8321800ee13be003b8343800ee0db2003b836a800ee0da2003b8542800ee0d96003b805c800ee0012003b84b5800ee18ca003b85f8800ee0776003b85a8800ee00ae003b807d800ee004a003b8179800ee0dae003b80b4800ee001e003b8637800ee0d32003b8458800ee007600e18342803860bd200e18070803b600d200ed84c4803b6098a00ed8264803b610460c6c8070c002401c306d10070c25ac01c30c650070c0bcc01c308410070c029c01c300f30070c196401c308b50070c036401c3068b0070c283c0e2d003b80b4800ee0012003b8368800ee12d6003b8632800ee05e6003b801d80386014e00e1807980386013a00e1832c8038600f200e1806c803860da600e186aa81c5a00770c65001dc25f4007708b9001dc13040077003b0070c27540fa100b9834b802e60cfe00b984f8802e60c4200b984b2802e60d3200b980fe802e601ca00b98531802e61a1600b9851b802e60d0a00b985f8802e615aa00b98490802e600de07108018c0c5c006306190018c272c0063005d0018c00bc006300050018c0c8c006302ef0018c0b34006300570018c2164006300fb0018c0094006306970018c2d9c006304a70018c190c006300090018c0bcc006308510018c058c006300e10018c072c006301c90018c0734006301d50018c00c4017306e5005cc274401730699005cc1c44017300ed005cc1a1c017306d9005cc1b54017306d1005cc25ac01730a85005cc3194017306cb005cc0454017304b9005cc12dc01730b2f005cc3334017302ff005cc247c01730823005cc02e4022f033f008bc223c12ad) (ReplayFast.packedGroup 3 0xd7828b8035e1a4600d784588035e094e00d780ec8035e116e00d780b68035e02aa07b2805cc0bec01730009005cc25ac01730851005cc0bfc0173091f005cc2dcc01730163005cc1b2c01730843005cc03ec017302f3005cc1c44017300b9006bc027401af088f006bc202401af0727006bc2d7401af0823006bc219401af0233006bc1c8c01af03ad006bc0e4c0007000304ce40276064a009d804e8226a017306cb005cc00240173096b005cc1b440173085d005cc214401730841005cc201401730803005cc1c8c01730b87005cc218401730865005cc289401730393005cc2e5c0e4d009d806d802760312009d850182a6200e301630038c217400e308510038c002400e3096b0038c1f5400e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b836a801ae0db2006b8343801ae13be006b8421801ae01f6006b8179801ae05fe006b848f801ae18e6006b811e801ae1a9a006b85b9801ae00d600b9806b802e6017200e182558038616ce00e182538038601c200ed80ec803b6031a00ed84cb803b6137a00ed809d803b60a6e06408070c0c9401c308b70070c05b401c3015503d94035e064a) (ReplayFast.packedGroup 0 0x1ae02c6006b842e801ae10a2006b8004801ae12d6006b83ea801ae0da2))))
def a17 : List (Nat × Nat) := [(1,0x8003881940c2029010006402200e), (7,0x74238183f81e40ee070034019e0a104f02380fe070030017809e00e), (18,0x55406f833c142060), (24,0x55407f03c81dc0e0068033c14209e04701fc0e006102f014009e01e), (28,0x6ee36284bc1fc0e003f81840bc05002780f805e020), (29,0xddc55407f03c81c00cf057028413c07f03801840bc05002780f803c00e), (43,0x155025c0fe05702000fe06702f014009e03e01800bc01c004), (53,0xb4c0fe07903b81c00cf057828413c08e03f81c40c205e028013c03c00e), (56,0x55407f03c81dc0e0067828413c08e03f81c40c205e028013c03c00f), (69,0x7903c41dc0d006782bc14208e), (78,0x38183c810007f03901c40dc05001f00f007003001680a8052020), (107,0x33983f810007f03981c40dc05e02800c005a029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b3003dc27fc00f70155003dc12ac00f7014b003dc016c00f703c7003dc34d400f70781003dc01ec022703110089c044c02bb079100aec0ca415e90083817f8020e1a160083831b8020e003e008383048020e063e008382d98020e028e008383e68020e09aa0083826b8020e0a8e008382a68020e1386008382128020e0846008383688020e09560083836a8020e16ce0083836c8020e094e008383438020e147e008383718020e0f96008380aa8020e1196008380be8020a02b302ff00acc342c02b3063700acc007c02b3015300acc051c02b307cd00acc270c02b306d100acc12ac02b306d500acc2d9c02b306d900acc129c02b306df03434054e096a015385788054e029e015382538054e0da20153836f8054e0daa0153834381b6202a3001b00a8c007c02a3096300a8c0d3402a3034b00a8c0c8c1931014f83e38053e12ae014f819183262029b069700a6c0abc029b02ef00a6c2f5c07d9014b84dd8052e1432014b85088232a028f001f00a3c2e340c6d01458192805160a8a0145837d8051610760b0680a0c049c028308250092404fe0dba013f8609804fe0c9e013f8198804fe0e2e013f850c804fe016e013f8255804fe11ee013f85b3804fe0e02013f8253828fa027b0331009ec04ec027b01c3009ec22c4027b0711009ec1b54027b06d9009ec1a1c027b09df009ec04dc027b0d35009ec1c54027b04ab009ec2d9c027b04a7009ec28fc027b06f1009ec1f2c027b0713009ec23dc027b0195009ec1bec027b01a90320404ee108a013b8425804ee1092013b841482e1a026f06d5009bc1b64026f0687009bc1bdc026f069d009bc06a4026f01ab009bc04c4026f0845009bc2124026f082905c3404c613be01318198804c603860131847b804c6032201318320804c60956013181e3804c609ce013184f5804c617de04a68093c1b44024f07fb0093c1fe4024f07db05b9404960da2012585bf8049605ea0d4c8091c0bfc024702f50091c0ac4024702290091c21cc047500ff80b1803fe01fe012380968048e10b2012381988048e064a012384fb8048e03b2012380c68048e132e012384588048e15e6012385008048e0e22012380d38048e0c82012381e3812aa024308590090c0e8c024306210090c19fc024300ff0090c04b4024303310090c0f1c0243015b0090c0c94024308e90090c063402430a270090c26ec024305b10090c1524024307150090c0584024301d90090c2bcc024301ad0090c265c02430bef0090c129c02430ac10090c0c54024305ef0090c1b44024306d50090c06bc02430b690090c069c0243032d0090c33fc024303290090c06240243031f0090c0bf4024306d90090c1a1c024302ff0090c0bd4024302b10090c207402430d4d0090c0484024708390091c2df4024701230092c20fc024b0a3b0092c187c01c90123837b8048e10ce0123847f8048e05aa012381488048e057a012382bf8048e0d3a0123808981b8a0243081d0090c0e8c024306210090c19fc0243012d0090c2164024306d50090c0484024708110091c0c0c024708030091c200402470b6b0091c2df40247023f0124404860662012181e3804860746012183108048604520121833f8048616d60121807f8048610060a6a808cc0024023306cb008cc1c8c0233086101c94045e17de011782538045e05fe011786858045e0ae20117836e8045e13d60117853c8045e0746011785188045e15760117800e81e8201f70329007dc0c4401f70841007dc1f8c01f7031d007dc067415e90069829c801a60a6e00698034803ee03960ae68079c273c01e708430079c12a401e70b670079c01c401e704ab0079c04ec01e709930079c2fbc01e70d230079c14e401e707110079c027c00d100f18421803c6064a00f180b1803c602da00f180b7803c60c5600f184e7803c613be00f18035803c60e2200f18038803c6027600f184c9803c601e200f38253803ce16ce00f385f7803ce095600f3829c803ce013e00688038c058c00e303250038c24c41255006b84ef801ae064a006b8290801ae0a2e006b8691801ae1256006b8253803c2006308430018c03ec006306430018c00240063085d0018c0bcc006308510018c25ac00630b650018c1b44006306d50018c1b64006306870018c277c006300310035c0c9400d707d50035c058c00d700710035c01ac01e70c0d0079c03b401e7062b0079c05bc01e7016d0079c045401e700f3008bc1c44022f0521008bc145c022f051d008bc348c022f092b008bc129c01e1011586858045600ae011582ab80456039a01c28079c210c01e703250079c058c01e7016d0079c0c7401e7016f0079c0c8401e7062b0079c277c01e700e10079c12ac01e70b670079c00e401e704a70079c321401e7066b0079c0bec01e705670079c0bdc01e700f10079c075c01e709bd0079c33fc01e7032d0079c0ca401e7029f0079c0a1c03f900f182f7803c6027600f1827e803c60a1a07b28076c342c01db01630076c210c01db06430076c002401db02f30076c060401db01d90076c063401db09970076c015c01db09bd0076c193c01db013b0076c264c01db09950076c14dc01db0bef0076c1eac01db04a704f5401e602c600798192801e613be00798421801e605e600798315801e602de007980b6801e602aa007980a8801e600f200ed8255803b601c200ed8388803b60a4200ed828b803b60a3a00ed8691803b6125600ed8253803b6027600ed828681eca01c301630070c0f1c01c301110070c159c01c301cd0642401e6108600798192801e602c6007980b6801e602aa007980b7801e60c5600798685801e613be0079836e801e60c8600798179801e616ce00798037801e6007200798253801e6190a00798335801e60f66007982b3801e600f200e184a38038602ba00e18286803860bd200e185f580386158200e1858a80386127a00e180eb82c7a01730d0b005cc058c017309df005cc210c01730639005cc035c01730181005cc073401730039005cc1c440173062b005cc04440955) (ReplayFast.packedGroup 3 0xcb10041c3414010702ed0041c0c04010708830041c2dcc01070b690041c2dac01070d190041c2dd4010708090041c021c010708030041c01dc010700a10041c02fc010700cf0041c28cc010709a50041c0ef401070b7b0394401ee003e007b817f801ee1a16007b803d8020e073a008382088051a00f705b3003dc056400f7057f003dc007c00f70b79003dc1b3400f70151003dc006c00f700ef003dc182400f700e9003dc0c7c00f705af003dc2a8c00f707df003dc20fc00f70301003dc220c00f7087b003dc310400f702dd003dc020c00f704b5003dc149400f70af1003dc0ecc00f703b1003dc0ea400f7014f003dc1c4400f704a7003dc1b4400f706d5003dc1b6400f70687003dc1b7400f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8384018020e00ee0083843b8020e01420083864f8020e01560083805f8020e03020083834c8020e14060083831982a6200f7001b003dc0bfc00f70d0b003dc18dc00f7001f003dc182400f702e3003dc16cc00f7007b0041c0c8c01070c990041c255c01070b810041c1b44010701510041c1b540107085f0041c25c4010707a30041c17fc0107) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x83842f8020e0bfe008385b98020e101a008386828020e16d60083814d8020e06460083817f8020e1932008383d18020e0e52008384418020e10f6008385ba8020e112e) (ReplayFast.packedGroup 0 0x8383688020e0daa0083836c8020e0d0e0083836e8020e1826))))))
def a18 : List (Nat × Nat) := [(24,0xaa80fe07903b81c00d0067832818c0a104f02380fe06102f014009e01e), (52,0x4f02000fe06e02f01740b604f01f008003e00e), (53,0xce60fe079038010007303881b40d206403081780ac05002780f8060020), (56,0x6c50b083f81e408003f81c40c805e02b014009e03e018008003e00e), (60,0x33995502e00fe079038015c0a103f81c40c205e028013c07c03001780a403c00e), (61,0x1d60cf05f02000c204f02600bc03800f), (65,0x5d12d415fc1e40cf05f027c122080037014007c03c01780a803c010), (92,0x19ccaa80fe079038015c07f03881840bc05002780f806002f01680a404000e), (112,0x74238185c01fc0ae03f81c40da06603201780a004f01f00c005e00e), (118,0x6732aa05c41fc0e005702840fe07103081780a004f01f00c005e00e), (120,0x6730b803f81e40e004f01fc0e206102f014009e03e018008003e00e), (121,0x6b107f03c81c009e03f81c40c806102f014009e03e018008003e00e), (125,0x76b05081dc0d2059), (127,0x76b36283c80fe07d03881980c806102780f805a020), (138,0x15501fc0ae04001fc0dc06903381780a004f01f00c005e00e), (139,0x74238199cc25c07f03d81dc0dc06602d01580a803e01800bc044012), (140,0x2d30284030010), (144,0xe847032e8833c15e07f03881980c806101f00c005a020), (145,0x1e40e706782dc1600af), (146,0xba20f206782f805c028), (147,0xba20f206782f8062029), (152,0x1d08ce617e04001fc0f206e03501780b403e), (155,0x76b3a117e42fc0fc07c03b819e0be058027810007f03d81b80d405e), (157,0x2fc83b819e0be05802780fe03f), (158,0x2fc85f81f80f807903b819e0be058027810007f03d81b80d405e), (159,0x19cc2fc0f807903c01cc08003f81c00bc03e), (160,0xba20f206782f80e2031), (162,0x76907903c41dc0eb06782c00f8078), (163,0x27809e02f011004801e004), (166,0xdde10007e83c819e0600110078020004), (167,0x17401e40cf05f008803c01c), (168,0x580079033c17c09002780bc03800f), (169,0x79033c1980be0260078038013)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77836a801de0db200778343801de0dba007784ff801de0956007784dd801de0a4a00778388801de1026007781af801de06a200778178801de0f3600778658801de06aa00778191801de009600778682801de06a6007781ac801de09a600778267801de109a00778183801de107a007782fc801de01d20077803b8021e01060087804b8021e01120087804d8021e010e009981e380266069e009980cb80266141e0099805d802661226009980e780266030a01108041c2324010706cb0041c12d401070a850041c1b44010706d50041c1b64010706870041c1b74010709ff0041c12ac01070d350041c26ec010709df0041c1494010707110041c0d7c010703550041c0d640107051f0041c134c010704d10041c148c01070d0f0041c0304010708750041c2204010708890041c2024010707ef0041c0cb4010701af0041c0d3c010706f70041c0eb401070a0f0041c0a8c0107014d0041c244c0107092b0041c0b4c0107031502f5401de10a6007781a8801de1a0a007781a9801de060e00778068801de00ee0083843f8020e01320a32803bc061c00ef01d1003bc0c8c00ef004b003bc03a400ef05f9003bc214c00ef0d0b003bc232400ef06cb003bc12d400ef0a85003bc1b4400ef06d5003bc1b6400ef0687003bc1b7400ef09ff003bc12ac00ef0b7b003bc1b3400ef0525003bc1c4400ef0813003bc0d7c00ef0351003bc0d6400ef0d29003bc134400ef0307003bc20f400ef001b003bc044400ef034f003bc283c1139001b836c8006e0d0e001b836e8006e05e2001b83cd8006e1962001b86828006e1a32001b85b58006e16d2001b80748006e00360077817f801de1a160077831b801de0c12007783e7801de0bf2007785bd801de0d9a00778404801de010e0077803b8020e010600a1805e8028612c600a182928028606b200a186878028613fe00a1838880286019e00a180e880286019200a180c380286095600a180508030e137600c3803f8030e074600c381e38030e0b5e00c3805f8030e102600c385c28030e022200c380d78030e180200c3819081e4a017f0b7b005fc1b34017f0963005fc2bc4017f04a7005fc006c017f02ff005fc342c017f08c9005fc1b2c017f051f005fc1b64017f0687005fc3414017f0b6b005fc0c8c017f02f1005fc3264017f0151005fc24f4017f07b3005fc0124017f0349005fc20cc008900498178801260f3600498191801260436004980fd8012603f20049806580126179600e48022c133c008b04cd0022c0d24008b082d0022c0124008b04ff0022402f605e200bd83cd802f6196200bd8682802f61a3200bd85b5802f61a2e00bd805481e8a01070a850041c1b2c010703bd0041c1c6c010704cd0041c133c01070d0f0041c0a6c01070a970041c2a8c010701f10041c0324010707230041c255c010702dd0041c20b4010708330024401de05e2007783cd801de1962007785b4801de010e00778404801de0db200778343801de0dba00778682801de1a32007785b5801de01d20077800d801de05fe00778685801de0c6e00778304801de107e0077803b8020e150a008383658020e077a0083838d8020e0a4a008385788020e1a1e008384ff8020e10f6008383888020e094e008380678020e030e008382558020e1432008384f58020e01420083869a8020e1a4e0083803f8020e0dee008381e38020e029a008380ad8020e10ae016e803bc20fc00ef02f1003bc1e6c00ef0cb1003bc2da400ef0087003bc202400ef06d9003bc1a1c00ef06dd003bc341400ef0d19003bc2dac00ef00e9003bc006c00ef02ff003bc342c00ef0637003bc182400ef0b7b003bc1b3400ef0083003bc258c00ef0525003bc0d6400ef0d0f003bc27fc00ef0711003bc033c00ef0187003bc12ac00ef00a1003bc26ec00ef0d35003bc01fc00ef0077005ec0f1c017b0b75005ec21e4017b0913005ec349c017b015b005ec1bdc017b016f005ec215c0299008381788020e0f36008381918020e109e0083810d8020e05d20083841f8020e1962008385b48020e010e008384048020e0db2008383438020e13be008386828020e1a32008385b58020e05fe0083814d8020e11060083843d8020e16ea008384018020e00ee008380508020e017e008380678020e14660083805e8020e0186008381de8020e0652008380418036e12a200db80e08036e12fe00db842b8036e193e09b88063c136c018f04d90063c0bfc018f06290063c033c018d001f82a58007e0a8e001f82a18007e0b62001f82d98007e148e001f81db812aa003b02ff000ec342c003b0637000ec0ef4003b06cb000ec0074003f001b000fc007c01b70a31006dc182401b700e9006dc0b8c01b7031f006dc16cc01b70b7b006dc2d9401b70a85006dc1b3401b70323006dc1b4401b70963006dc1b5401b7085f006dc0a6c01b706d9006dc17fc01b70cb1006dc341401b70687006dc2dcc01b70b69006dc2dac01b70d19006dc345c01b706dd006dc203401b70809006dc021c01b70c13006dc036c01bb00dd0077c0ccc01df08850077c02a401df07bb0077c1e8c01df02e90077c220c01df087b0077c2dd401df00770077c028401df00ab0077c02fc01df0a030077c18cc01df00bd0077c1e9c01df03290077c065c01df0b270077c1be401df097f0077c34d401df08570077c327c0d3100a982ff802a616e600a98406802a6053600a98368802a605fe00a983f0802a6109a00a98427802a613a600a9854b802a6154600a983d8802a605ba00a9806f802a60cd200a985ba802a600ee00a98050802a6015200ef868f803be16fa00ef8122803be05ce0238806fc330401bf09e1006fc039401bf01e900944037610be00dd82ff8037616e600dd8406803760da200dd836a803761a0a00dd85b580376010600dd842780376152e00dd8551803760e4a00dd839480376105a00dd84198204201b70087006dc202401b7080d006dc0bfc01b70d0b006dc036c01bb00dd006fc037c01df0a030077c028401df0a070077c01fc0f4d) (ReplayFast.packedGroup 3 0x7f8464801fe0d96007f825a801fe150a007f8368801fe0daa007f836c801fe0d0e007f836e801fe13fe007f8255801fe1a6a007f85bd801fe0d9a007f81af801fe06aa007f8694801fe09a6007f8268801fe0106007f837b801fe029a007f8096801fe010e007f8412801fa010f0545044e4020e0fde008380d58031200ff08c9003fc1b2c00ff04b5003fc2a1400ff06d1003fc1b5400ff06d9003fc1a1c00ff0af1003fc129c00ff0a11003fc1b7400ff09ff003fc12ac00ff035f003fc05a400ff0525003fc1c4400ff0355003fc0d6400ff0083003fc022400ff03c7003fc01fc010f01970043c2964010f01cd067f401de10a600778685801de119200778365801de096a00778542801de0da2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3530025c012c00ef0355003bc0d4400ef035f003bc2a1400ef0711003bc129c00ef0169003bc1b4400ef06d5003bc1b6400ef0687003bc1b7400ef09ff003bc12ac00ef09bb003bc01dc00ff007f0043c033c010f01870043c276c010f034f0043c283c010f09130043c2094010f0a110043c2164010f0b010043c05b4010f066b0043c156c078d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8c90025c1b2c009708130025c213c0097084d0025c0c1c0097083d0025c3414009702f10025c1e6c00970cb10025c0c8c009704b50025c149400970af10025c0d640097) (ReplayFast.packedGroup 0 0x9708530025c342c0097))))))
def a19 : List (Nat × Nat) := [(13,0x31083c819e0a004f813c06002f016808803400f), (14,0x3ac19e04f017808802400f), (15,0x1a6c1e6023), (34,0x8c026012004901c0074026010), (36,0x2d383c819e0be050027c132022), (37,0x79033c17e0a004f8240026010), (65,0x9d02e80fe07d01f00ec06401a), (84,0x5d106782fc1640a004882380dc03e01b80bc054010), (94,0x31097441e40cf058028013e09103700bc054010), (95,0x31084601e40cf05f028013e09002780bc04400f), (99,0xba03700f807803b01800bc04601a), (111,0x1a00a9050024411c08d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xcf84288033e109e00cf83f08033e01ba00cf83408033e066e00cf819a8033e01c600cf83428033e0bd200cf82be8033e0af200cf82bd8033e040a00cf8067803a605ca00e980f8803a60b2201f4806ec1b4401bb0a85006ec1c8c01bb0169006ec04d401bb0331006ec073401bb08b1006ec02ac01bb00a3006ec029c01bb0d0b006ec18dc01bb068b006ec203401bb0851006ec213c01bb083d006ec1f8401bb06cb006ec2a5c01bb0a91006ec232401bb0957006ec1f9c01bb08af006ec313c01bb02ed006ec0ba401bb00dd0074c17a401d300cf0074c002c01d302050074c0b7419b900dd842780376152e00dd8685803760c6e00dd842880376109a00dd818380376107a00dd825780376097e00dd825e803760d0600dd801580376147200dd80f580376020600dd833b80376155200dd810a80376182600dd82c9803760d3200dd86008254a01b70135006dc342c01b70637006dc029c01b706d1006dc2a1401b706cb006dc213c01b70723006dc2a5c01b708c9006dc313c01b7068b006dc028c01b707e7006dc30b401b7080d006dc214401b70307006dc20f401b70129006dc1a4401b70c13006dc034401b704bf006dc12f401b70a39006dc2aa40d3100d1809a803460c6e00d18053803460da200d18542803460d9600d1846480346189e00d18174803460e4600d18055803460d1600d184068034610a200d183f0803460d0a00d182f48034603c200d181028033e0da200cf85428033e0d9600cf81988033e0d1600cf84288033e107a00cf85488033e119200cf84ab8033e115e00cf80fb8033e160a00cf841c81a32019305dd0064c150c01930bf10064c2a14019306ed0064c1b2c019303bd048440316064a00c5842780316107a00c582db803160b7606308061c0c940187084f0061c20f4018705450061c283c018702c70061c0fdc018703210061c030c018b01290062c02bc018b0cb50062c171404e500c381638030e107a00c381928030e109e00c381fb8030e123a00c381f98030e0b1a00c380fe8030e0b6e02728060c213c0183083d0060c2474018303250060c1a240183028d0060c04a4018303f300fe402ee148a00bb8685802ee16d200bb85b6802ee0daa00bb836b802ee0d1600bb83f4802ee02d20ac88050c0b1c014306cf0050c1b34014308510050c213c0143083d0050c2c2c0143039f0050c0e4c014306430050c2a140d95009b836b8026e0db2009b83438026e0dba009b86098026e0e2e009b82378026e12b203be804cc21440133083d004cc0c64013302af01f64025e13be0097836e8025e1026009784288025e109e009781838025e107a009782558025e142a009780378025e0646009780448025e10b2009784218025e0d32009782c08025e07da0b9a8044c288c0113062d0320401f61a16007d8335801f6162a007d803e817a2010f01690043c1be4010f03870043c0dfc010f03850043c1c54010f07b901df401fe06ca0b64803bc2dfc00ef036b003bc1b441509) (ReplayFast.packedGroup 4 0x55841e801560992005582628015618da00558506801560cee0055808080156182600558554801560d32005584dd80156143200558600801560a8a00558507801560642005584a7801560d160055840780242009b07230026c1b2c009b08510026c213c009b07e10026c1a04009b03370026c0cd4009b06270026c2384009b09090026c038c009b01290026c032c009b06850026c17a4009b057d0026c2614009b05790026c15ec009b0a830026c0814009b04a70026c1b8c009b06870026c013400ab07e7002ac31d400ab0393002ac164403e9004d834080136130a004d80fe80136066e004d82bd801360af2004d83658013601ea004d805180136014e004d842880136109e004d842680136107a004d84fa8013605da004d84c480136009a0055802a80346098a00d185898034604ea00d180fb803460d1e00d1818680346042a00d1840f8034605a200d184e9803460b2e00d1810880346141a00d1859280346130e00d182e580aea019f00a30067c029c019f01350067c342c019f06370067c1a2c019f080d0067c2144019f084f0067c20f4019f07e10067c1b44019f0a850067c1b2c019f07230067c033c01a301290068c238401a306810068c2a5c01a300db0068c232401a300d1006ec1f9c01bb0c4f006ec12f401bb02e9006ec00ac01bb0103006ec286401bb091d006ec162401bb058501014033e0da200cf85428033e0e4600cf80558033e014e00cf86858033e0c6e00cf83458033e101a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x91828080246184a00918465802460d2e009183f580246055e009181778024607da06f6802ac05a400ab01cd002ac0cc400ab0135002ac22c400ab00a3002ac029c00ab0851002ac213c00ab0307002ac20f400ab0d0b002ac1b4400ab0643002ac2a1400ab06cb002ac1c8c00ab004d002ac2a5c00ab08c9002ac1f9c00ab08af002ac313c00ab00550048c17a4012304bf0048c12f40123002b0048c179401230a390048c142c012306770048c03f4012301030048c2aa401230c130048c1a5c012306990048c2d9c012309bb0048c2864012304a70048c300401230a0f0048c1ecc012303210048c1a1c012306d9006740156109e0055854b801561192005580558015601460055842880156060e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x190000c0b940003083d0000c0244000300c10000c283c00030b750000c2dc400030a850000c202c000306cb0000c00b40003002b0000c0ef40003000b0000c00040bd100918388802461a6a009184dd8024601fa0091826f802460fce0091800c802460302009180518024605ca0091842880246107a0091850c802460fca00918469802460056) (ReplayFast.packedGroup 1 0x3308c3000cc13140bd1000b82ce8002e0b36000b84d38002e026606ee8000c028c000309a90000c03f4000304e10000c1f9c0003))))))
def a20 : List (Nat × Nat) := [(0,0x70337784bc1e40cf05f81c809e049011007c024011), (5,0x6c5079817c09e01f), (12,0xaa8110028013c05e02000d804400c004), (38,0x2d3155025e0f206702fc0dc05e02780c005e01f00c004801c004), (42,0xbf055409783c817e0ae03f813c06002f00f806002400e), (59,0x5a7057024005c010), (62,0xaa812e05701b807c03b01b80c005e00e), (63,0x5a704f024003c010), (67,0x1bb41fc090037813c05e010), (68,0x1bb8d8a17e07f02000fe06e02780f8076037), (72,0x3819bbc25e0f2078033c17e072027812403e011), (75,0x70237699cc2fc0f205f827c0fe06e032013c076037), (76,0x1fa0f2070837819e0bf), (77,0xf207802b80fe07203801bc09e02e), (80,0x17401e40f106782fc024010), (93,0xaa812e05d02d815c0ac03f813c074011), (96,0xf2078833c17e0a9), (97,0xf2078833c17e09f), (98,0xf1073833418e0bf), (100,0x1bb8ba01c7032813c024004), (103,0x1880bf055409783c817e0ae05601fc0d804f017808803e018)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1719 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1719 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1719 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1719 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1719 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1719 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1719 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1719 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1719 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1719 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1719 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1719 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1719 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1719 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1719 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1719 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1719 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1719 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1719 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1719 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1719 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1719 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1719 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1719 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1719 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1719 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1719 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1719 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1719 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1719 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1719 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1719 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1719 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1719 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1719 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1719 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1719 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1719 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1719 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1719 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1719 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1719 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1719 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1719 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1719 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1719 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1719 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1719 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1719 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1719 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1719 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1719 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1719 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1719 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1719 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1719 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1719 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1719 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 42, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1719 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3754) : outRef i%2≠0 → outRef i/2<1719 ∧ newAt (outRef i/2)=i := by
  by_cases he0_29 : i<1856
  · by_cases he0_14 : i<896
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
      · by_cases he7_10 : i<640
        · by_cases he7_8 : i<512
          · have h := routePg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
        · by_cases he10_12 : i<768
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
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
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
      · by_cases he21_25 : i<1600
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
  · by_cases he29_44 : i<2816
    · by_cases he29_36 : i<2304
      · by_cases he29_32 : i<2048
        · by_cases he29_30 : i<1920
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
      · by_cases he36_40 : i<2560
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
    · by_cases he44_51 : i<3264
      · by_cases he44_47 : i<3008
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
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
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
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3754 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3754 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3754 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3754 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3754 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3754 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3754 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3754 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3754 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3754 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3754 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3754 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3754 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3754 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3754 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3754 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3754 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3754 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3754 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3754 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3754 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3754 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3754 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3754 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3754 → wantedMask (newAt (1536+i.val))=get4 s21 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<3754 → wantedMask (newAt (1600+i.val))=get4 s21 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 55, newAt (1664+i.val)<3754 → wantedMask (newAt (1664+i.val))=get4 s21 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1719) : newAt i<3754 → wantedMask (newAt i)=get4 s21 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
